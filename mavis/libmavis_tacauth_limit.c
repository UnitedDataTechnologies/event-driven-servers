/*
 * libmavis_tacauth_limit.c
 * Limits MAVIS-TACACS+ failed authentications.
 * (C)2002-2024 by Marc Huber <Marc.Huber@web.de>
 * All rights reserved.
 * 
 * $Id$
 *
 */

#define MAVIS_name "tacauth_limit"

#include "misc/sysconf.h"

#include <stdio.h>
#include <sys/types.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <errno.h>
#include <signal.h>
#include <dlfcn.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

#include "misc/io.h"
#include "debug.h"
#include "log.h"
#include "ids.h"
#include "misc/strops.h"
#include "misc/tohex.h"
#include "misc/mymd5.h"

static const char rcsid[] __attribute__((used)) = "$Id$";

#define MAVIS_CTX_PRIVATE		\
		char *hashdir;		\
		char *hashfile;		\
		int dir;		\
		int refusal;		\
		u_int blacklist_count;	\
		time_t blacklist_period; \
		uid_t uid;		\
		gid_t gid;		\
		int ids_failed;		\
		struct mavis_lock_file lock; \
		uint64_t hashbits;

#include "mavis.h"

#define HAVE_mavis_new
static void mavis_new(mavis_ctx *mcx)
{
    mcx->dir = -1;
    mcx->lock.fd = -1;
}

#define HAVE_mavis_init_in
static int mavis_init_in(mavis_ctx *mcx)
{
    DebugIn(DEBUG_MAVIS);

    if (!mcx->hashdir)
	logmsg("Warning: %s module lacks directory definition", MAVIS_name);
    else {
	struct mavis_ids ids;
	char *msg = NULL;
	size_t dirlen = strlen(mcx->hashdir);
	while (dirlen > 1 && mcx->hashdir[dirlen - 1] == '/')
	    dirlen--;
	mcx->hashdir[dirlen] = 0;

	if (mavis_ids_switch(mcx->uid, mcx->gid, &ids)) {
	    logmsg("Warning: %s module uses no directory and refuses each AUTH request", MAVIS_name);
	    mcx->ids_failed = 1;
	    Xfree(&mcx->hashdir);
	    DebugOut(DEBUG_MAVIS);
	    return MAVIS_INIT_ERR;
	}

	// the module uses the directory of this check: the file names are relative to mcx->dir
	mcx->dir = mavis_private_dir(MAVIS_name, mcx->hashdir, &msg);

	int probe = mcx->dir > -1 ? mavis_private_probe(MAVIS_name, mcx->hashdir, mcx->dir, &msg) : -1;
	// the lock file stays open from the start: the first count update needs no descriptor for it
	if (probe > -1)
	    mavis_private_lock_open(MAVIS_name, mcx->hashdir, mcx->dir, &mcx->lock, &msg);

	// log after the restore: syslog() can block
	mavis_ids_restore(&ids);
	if (msg) {
	    logmsg("%s", msg);
	    free(msg);
	}

	if (probe < 0) {
	    if (mcx->dir > -1)
		close(mcx->dir);
	    mcx->dir = -1;
	    Xfree(&mcx->hashdir);
	    DebugOut(DEBUG_MAVIS);
	    return MAVIS_INIT_ERR;
	}
	// "xx/<32 hex digits>" and its NUL
	mcx->hashfile = Xcalloc(1, 36);
	mcx->hashfile[2] = '/';
    }

    DebugOut(DEBUG_MAVIS);
    return MAVIS_INIT_OK;
}

#define HAVE_mavis_parse_in
static int mavis_parse_in(mavis_ctx *mcx, struct sym *sym)
{
    DebugIn(DEBUG_MAVIS);
    mcx->blacklist_period = (time_t) 15 *60;
    mcx->blacklist_count = (u_int) 5;
    mcx->hashbits = (1ULL << AV_A_USER) | (1ULL << AV_A_IPADDR) | (1ULL << AV_A_REALM);

    while (1) {
	switch (sym->code) {
	case S_script:
	    mavis_script_parse(mcx, NULL, sym);
	    continue;
	case S_userid:
	    parse_userid(sym, &mcx->uid, &mcx->gid);
	    continue;
	case S_groupid:
	    parse_groupid(sym, &mcx->gid);
	    continue;
	case S_directory:
	    sym_get(sym);
	    parse(sym, S_equal);
	    strset(&mcx->hashdir, sym->buf);
	    sym_get(sym);
	    continue;
	case S_blacklist:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_time:
		sym_get(sym);
		parse(sym, S_equal);
		mcx->blacklist_period = (time_t) parse_int(sym);;
		break;
	    case S_count:
		sym_get(sym);
		parse(sym, S_equal);
		mcx->blacklist_count = (u_int) parse_int(sym);;
		break;
	    default:
		parse_error_expect(sym, S_time, S_count, S_unknown);
	    }
	    continue;
	case S_hash:
	    sym_get(sym);
	    parse(sym, S_equal);
	    mcx->hashbits = 0;
	    do {
		int i = av_attr_token_to_i(sym);
		if (i < 0)
		    parse_error(sym, "%s is not a recognized MAVIS attribute", sym->buf);
		sym_get(sym);
		mcx->hashbits |= (1ULL << i);
	    } while (parse_comma(sym));
	    continue;
	case S_eof:
	case S_closebra:
	    DebugOut(DEBUG_MAVIS);
	    return MAVIS_CONF_OK;
	case S_action:
	    mavis_module_parse_action(mcx, sym);
	    continue;
	default:
	    parse_error_expect(sym, S_script, S_userid, S_groupid, S_directory, S_hash, S_action, S_closebra, S_blacklist, S_unknown);
	}
    }
    DebugOut(DEBUG_MAVIS);
}

#define HAVE_mavis_drop_in
static void mavis_drop_in(mavis_ctx *mcx)
{
    Xfree(&mcx->hashdir);
    Xfree(&mcx->hashfile);
    if (mcx->dir > -1)
	close(mcx->dir);
    mcx->dir = -1;
    mavis_private_lock_close(&mcx->lock);
}

static void get_hash(mavis_ctx *mcx, av_ctx *ac, char *buf)
{
    u_char u[16];
    myMD5_CTX m;
    DebugIn(DEBUG_MAVIS);
    myMD5Init(&m);
    uint64_t hashbits = mcx->hashbits;
    for (int i = 0; i < AV_A_ARRAYSIZE; i++) {
	if (hashbits & 1) {
	    // a tag, and a value with its NUL: a missing attribute or a space in a value gives another input
	    char *t = av_get(ac, i);
	    myMD5Update(&m, (u_char *) (t ? "+" : "-"), 1);
	    if (t)
		myMD5Update(&m, (u_char *) t, strlen(t) + 1);
	}
	hashbits >>= 1;
    }
    myMD5Final(u, &m);
    tohex(u, 16, buf);
    DebugOut(DEBUG_MAVIS);
}

// The count is on the first line; the attribute lines after it can make the file longer than buf.
// -1: a read error (errno), -2: the file does not start with "count = N"
static int read_count(int fn, uint32_t *count)
{
    char buf[80];
    ssize_t len = Read(fn, buf, sizeof(buf) - 1);
    *count = 0;
    if (len < 0)
	return -1;
    buf[len] = 0;
    return sscanf(buf, "count = %u", count) == 1 ? 0 : -2;
}

// the module cannot read the count: the limit cannot apply, so the login fails, and mavis_recv_out() does not count it
static int refuse(mavis_ctx *mcx, av_ctx *ac, char *id)
{
    if (id)
	av_setf(ac, AV_A_USER_RESPONSE, "Authentication failure (try again later) [id: %s]", id);
    else
	av_set(ac, AV_A_USER_RESPONSE, "Authentication failure (try again later)");
    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
    mcx->refusal = 1;
    DebugOut(DEBUG_MAVIS);
    return MAVIS_FINAL;
}

// the byte of the lock file for the count file: its first 7 hex digits, below 2^31 also for a 32-bit off_t
static off_t lock_key(mavis_ctx *mcx)
{
    char digits[8];
    memcpy(digits, mcx->hashfile + 3, 7);
    digits[7] = 0;
    return (off_t) strtol(digits, NULL, 16);
}

// the seconds of the blacklist period of the count file st that are left, negative after its end; the current time, not
// io_now: a wait for the lock, also in an earlier callback of this loop pass, can take 1 s
static time_t count_left(mavis_ctx *mcx, struct stat *st)
{
    return st->st_mtime + mcx->blacklist_period - time(NULL);
}

#define HAVE_mavis_send_in
static int mavis_send_in(mavis_ctx *mcx, av_ctx **ac)
{
    int fn;

    DebugIn(DEBUG_MAVIS);
    if (!mcx->hashfile && !mcx->ids_failed)
	return MAVIS_DOWN;
    char *t = av_get(*ac, AV_A_TYPE);
    if (!t || strcmp(t, AV_V_TYPE_TACPLUS))
	return MAVIS_DOWN;
    t = av_get(*ac, AV_A_TACTYPE);
    if (!t || strcmp(t, AV_V_TACTYPE_AUTH))
	return MAVIS_DOWN;
    // the init could not change to the ids of the module user
    if (mcx->ids_failed)
	return refuse(mcx, *ac, NULL);

    get_hash(mcx, *ac, mcx->hashfile + 3);
    mcx->hashfile[0] = mcx->hashfile[3];
    mcx->hashfile[1] = mcx->hashfile[4];
    struct mavis_ids ids;
    char *msg = NULL;
    if (mavis_ids_switch(mcx->uid, mcx->gid, &ids))
	return refuse(mcx, *ac, mcx->hashfile + 3);
    fn = mavis_private_file(MAVIS_name, mcx->hashdir, mcx->dir, mcx->hashfile, &msg);
    int res = MAVIS_DOWN;
    int banned = 0;
    time_t remaining = 0;
    // an error of the open (-2), of fstat() or of read(): the module cannot read the count
    int unreadable = fn == -2, read_errno = 0, no_count = 0;
    if (fn > -1) {
	struct stat st;
	time_t left = 0;
	if (fstat(fn, &st)) {
	    read_errno = errno;
	    unreadable = 1;
	} else if ((left = count_left(mcx, &st)) >= 0) {
	    // after the blacklist period the count is not valid; mavis_recv_out() starts a new one
	    uint32_t i;
	    int r = read_count(fn, &i);
	    if (r) {
		no_count = r == -2;
		read_errno = errno;
		unreadable = 1;
	    } else if (i >= mcx->blacklist_count) {
		banned = 1;
		remaining = left;
	    }
	}
	close(fn);
    }
    mavis_ids_restore(&ids);
    if (msg) {
	logmsg("%s", msg);
	free(msg);
    }
    // the log and the av_*() calls after the restore: syslog() can block, and the av_*() calls can write debug output
    if (unreadable && no_count)
	logmsg("module %s: %s/%s has no count", MAVIS_name, mcx->hashdir, mcx->hashfile);
    else if (unreadable && fn > -1) {
	errno = read_errno;
	logerr("module %s: can't read %s/%s", MAVIS_name, mcx->hashdir, mcx->hashfile);
    }
    if (unreadable) {
	// the module cannot read the count: the limit cannot apply, so the request does not go on
	logmsg("module %s: can't read the failed-login count %s/%s, the request fails", MAVIS_name, mcx->hashdir, mcx->hashfile);
	return refuse(mcx, *ac, mcx->hashfile + 3);
    }
    if (banned) {
	av_setf(*ac, AV_A_USER_RESPONSE, "Authentication failure (banned for another %lld seconds) [id: %s]", (long long) remaining,
		mcx->hashfile + 3);
	av_set(*ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	mcx->refusal = 1;
	res = MAVIS_FINAL;
    }

    DebugOut(DEBUG_MAVIS);
    return res;
}

#define HAVE_mavis_recv_out
static int mavis_recv_out(mavis_ctx *mcx, av_ctx **ac)
{
    // the refusal of mavis_send_in() in this call of Mavis_send(): a flag, not SERIAL, which a script can remove
    if (mcx->refusal) {
	mcx->refusal = 0;
	return MAVIS_DOWN;
    }

    if (!mcx->hashdir)
	return MAVIS_DOWN;

    DebugIn(DEBUG_MAVIS);

    char *t = av_get(*ac, AV_A_TYPE);
    if (!t || strcmp(t, AV_V_TYPE_TACPLUS))
	return MAVIS_DOWN;
    t = av_get(*ac, AV_A_TACTYPE);
    if (!t || strcmp(t, AV_V_TACTYPE_AUTH))
	return MAVIS_DOWN;

    get_hash(mcx, *ac, mcx->hashfile + 3);
    mcx->hashfile[0] = mcx->hashfile[3];
    mcx->hashfile[1] = mcx->hashfile[4];

    t = av_get(*ac, AV_A_RESULT);
    if (!t)
	return MAVIS_DOWN;

    if (!strcmp(t, AV_V_RESULT_OK)) {
	struct mavis_ids ids;
	char *msg = NULL;
	// the checks compare with the effective uid; without the ids of the module user, the count stays
	if (!mavis_ids_switch(mcx->uid, mcx->gid, &ids)) {
	    if (!mavis_private_subdir(MAVIS_name, mcx->hashdir, mcx->dir, mcx->hashfile, 0, &msg)) {
		off_t key = lock_key(mcx);
		int locked = !mavis_private_lock(MAVIS_name, mcx->hashdir, mcx->dir, &mcx->lock, key, &msg);
		unlinkat(mcx->dir, mcx->hashfile, 0);
		if (locked)
		    mavis_private_unlock(&mcx->lock, key);
	    }
	    mavis_ids_restore(&ids);
	    if (msg) {
		logmsg("%s", msg);
		free(msg);
	    }
	}
	return MAVIS_DOWN;
    }

    if (strcmp(t, AV_V_RESULT_FAIL))
	return MAVIS_DOWN;

    // the values and the buffer before the switch: av_get() can write debug output, Xcalloc() can log
    char *val[AV_A_ARRAYSIZE];
    uint64_t hashbits = mcx->hashbits;
    size_t size = sizeof("count = 4294967295\n");
    for (int j = 0; j < AV_A_ARRAYSIZE; j++, hashbits >>= 1)
	if ((val[j] = (hashbits & 1) ? av_get(*ac, j) : NULL))
	    size += strlen(av_char[j].name) + 3 + strlen(val[j]) + 1;
    char *buf = Xcalloc(1, size);

    struct mavis_ids ids;
    char *msg = NULL, *lock_msg = NULL, *write_msg = NULL;
    // without the ids of the module user, the count does not change
    if (mavis_ids_switch(mcx->uid, mcx->gid, &ids)) {
	free(buf);
	DebugOut(DEBUG_MAVIS);
	return MAVIS_DOWN;
    }

    int private = !mavis_private_subdir(MAVIS_name, mcx->hashdir, mcx->dir, mcx->hashfile, 1, &msg);
    // without the lock (an error, or a wait that is too long) the update continues
    off_t key = lock_key(mcx);
    int locked = private && !mavis_private_lock(MAVIS_name, mcx->hashdir, mcx->dir, &mcx->lock, key, &lock_msg);
    int fn = private ? mavis_private_file(MAVIS_name, mcx->hashdir, mcx->dir, mcx->hashfile, &msg) : -1;
    uint32_t i = 0;
    struct stat st;
    // a count that the module cannot read stays: a new file would start again at count 1
    int unreadable = fn == -2 || (fn > -1 && fstat(fn, &st));
    if (fn > -1 && !unreadable && count_left(mcx, &st) >= 0)
	unreadable = read_count(fn, &i) < 0;
    if (fn > -1)
	close(fn);
    if (!unreadable && private) {
	char *b = buf + snprintf(buf, size, "count = %u\n", i + 1);
	for (int j = 0; j < AV_A_ARRAYSIZE; j++)
	    if (val[j])
		b += snprintf(b, size - (size_t) (b - buf), "%s = %s\n", av_char[j].name, val[j]);
	mavis_private_write(MAVIS_name, mcx->hashdir, mcx->dir, mcx->hashfile, buf, (size_t) (b - buf), &write_msg);
    }
    if (locked)
	mavis_private_unlock(&mcx->lock, key);

    mavis_ids_restore(&ids);
    free(buf);
    if (lock_msg) {
	logmsg("%s", lock_msg);
	free(lock_msg);
    }
    if (msg) {
	logmsg("%s", msg);
	free(msg);
    }
    if (unreadable)
	logmsg("module %s: can't read the failed-login count %s/%s, the count does not change", MAVIS_name, mcx->hashdir,
	       mcx->hashfile);
    if (write_msg) {
	logmsg("%s", write_msg);
	free(write_msg);
    }

    DebugOut(DEBUG_MAVIS);
    return MAVIS_DOWN;
}

// Mavis_send() ends: a refusal that "script interim" kept away from mavis_recv_out() does not stay for the next answer
#define HAVE_mavis_send_out
static void mavis_send_out(mavis_ctx *mcx)
{
    mcx->refusal = 0;
}

#include "mavis_glue.c"

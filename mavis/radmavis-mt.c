/*
 * radmavis-mt [ -s service ]
 '
 ' multithread-enabled radmavis variant, for use with external-mt
 *
 * $Id$
 */

#include "misc/sysconf.h"
#include "mavis.h"
#include <stdlib.h>
#include <sysexits.h>
#include <stdio.h>
#include <unistd.h>
#include <pthread.h>
#include "mavis_mt.h"
#include "misc/memops.h"
#ifdef DEBUG
#define MAVISDEBUG 1
#undef DEBUG
#endif
#ifdef WITH_RADCLI
#include <radcli/radcli.h>
#include <radcli/version.h>
#define RADLIB "radcli"
#define RADLIB_VERSION RADLIB " " RADCLI_VERSION
#else
#include <freeradius-client.h>
#define RADLIB "freeradius-client"
#define RADLIB_VERSION RADLIB
#endif
#undef DEBUG
#ifdef MAVISDEBUG
#undef MAVISDEBUG
#define DEBUG
#endif
#include "misc/version.h"
#include "misc/sig_segv.h"

#define TRISTATE_DUNNO  0
#define TRISTATE_YES    1
#define TRISTATE_NO     2
static int is_mt = TRISTATE_DUNNO;

static void usage(void)
{
    fprintf(stderr,		// The comments are here to keep indent(1) from messing with code formatting.
	    "\n"		//
	    "Usage: radmavis-mt <options>\n"	//
	    "\n"		//
	    "Options:\n"	//
#ifdef WITH_RADCLI
	    "  -c <configfile>          Path to " RADLIB " configuration file (mandatory)\n"
#else
	    "  -c <configfile>          Path to " RADLIB " configuration file\n"
#endif
	    "  <option>=<value>         Set " RADLIB " option <option> to <value>\n"	//
	    "  group_attribute=<attr>   Use attribute <attr> to determine user groups\n"	//
	    "\n"		//
	    "This program uses the " RADLIB " library from\n"	//
#ifdef WITH_RADCLI
	    "  https://github.com/radcli/radcli\n"
#else
	    "  https://github.com/FreeRADIUS/freeradius-client\n"
#endif
	    "\n"		//
	    "Please have a look there about " RADLIB " configuration syntax.\n"	//
	    "The RADIUS settings section in etc/radiusclient.conf.in might be a good\n"	//
	    "starting point.\n"	//
	    "\n"		//
	    "Version: " VERSION "/" RADLIB_VERSION "\n"	//
	    "\n"		//
	    "Sample usage:\n"
#ifdef WITH_RADCLI
	    "  radmavis-mt -c /etc/radcli/radiusclient.conf\n"
#else
	    "  radmavis-mt authserver=localhost:1812:mysecret dictionary=/path/to/dictionary\n"
#endif
	    "\n");
    exit(-1);
}

static void set_rc(rc_handle *rh, char *a, char *v)
{
    if (!rc_add_config(rh, a, v, "config", 0))
	return;
    fprintf(stderr, "Unable to set '%s'\n", a);
    exit(-1);
}

static pthread_mutex_t mutex_lock;

static void av_write(av_ctx *ac, uint32_t result)
{
    size_t len = av_array_to_char_len(ac);
    char *buf = Xcalloc(1, len + sizeof(struct mavis_ext_hdr_v1));
    if (is_mt == TRISTATE_YES) {
	len = av_array_to_char(ac, buf + sizeof(struct mavis_ext_hdr_v1), len, NULL);

	struct mavis_ext_hdr_v1 *h = (struct mavis_ext_hdr_v1 *) buf;
	h->magic = htonl(MAVIS_EXT_MAGIC_V1);
	h->body_len = htonl((uint32_t) len);
	h->result = htonl(result);

	len += sizeof(struct mavis_ext_hdr_v1);
	pthread_mutex_lock(&mutex_lock);
	UNUSED_RESULT(Write(1, buf, len));
	pthread_mutex_unlock(&mutex_lock);
    } else {
	len = av_array_to_char(ac, buf, len, NULL);
	len += snprintf(buf + len, sizeof(struct mavis_ext_hdr_v1), "=%u\n", result);
	UNUSED_RESULT(Write(1, buf, len));
    }
    free(buf);
    av_free(ac);
}

static rc_handle *rh = NULL;
static int group_attribute = -1;
static char *group_attribute_name = NULL;

static void *run_thread(void *arg)
{
    char buf[4096];
#ifdef WITH_RADCLI
    *buf = 0;
#else
    strcpy(buf, "-");		/* freeradius-client clears it for a reply that passes the check, and adds "\n" to each message */
#endif
    av_ctx *ac = (av_ctx *) arg;

    int service = PW_AUTHENTICATE_ONLY;
    VALUE_PAIR *send = NULL, *received = NULL;
    rc_avpair_add(rh, &send, PW_SERVICE_TYPE, &service, -1, 0);
    rc_avpair_add(rh, &send, PW_USER_NAME, av_get(ac, AV_A_USER), -1, 0);

    char *tactype = av_get(ac, AV_A_TACTYPE);
    int mfa = 0;
    if (tactype && !strcmp(tactype, AV_V_TACTYPE_MFA))
	mfa = -1;
    // MFA: the RADIUS server asks the user for the second factor; a refused reply keeps the password of the request
    rc_avpair_add(rh, &send, PW_USER_PASSWORD, mfa ? "push" : av_get(ac, AV_A_PASSWORD), -1, 0);

    int result = rc_auth(rh, 0, send, &received, buf);
#ifndef WITH_RADCLI
    if (!strcmp(buf, "-"))
	*buf = 0;
    else if (result != OK_RC && result != REJECT_RC)
	result = BADRESP_RC;	/* a server sent a challenge: the TIMEOUT_RC of the next server is no backend failure */
#endif
    if (*buf)
	av_set(ac, AV_A_COMMENT, buf);
    if (received) {
	if (!mfa && (group_attribute_name || group_attribute > -1)) {
	    int first = 1, refused = 0;
	    for (VALUE_PAIR *r = received; r; r = r->next)
		if ((!strcmp(r->name, group_attribute_name) || ((int) group_attribute == (int) r->attribute))
		    && strncmp("CACS:", r->strvalue, 5)) {
		    // the groups of the RADIUS answer replace the TACMEMBER of the request; "CACS:" is no group, as in radmavis
		    if (first)
			av_set(ac, AV_A_TACMEMBER, NULL);
		    first = 0;
		    // radcli keeps the length of a string in lvalue: a NUL in the value is refused, not a cut
		    if (av_add_quoted(ac, AV_A_TACMEMBER, r->strvalue, r->type == PW_TYPE_STRING ? r->lvalue : strlen(r->strvalue))) {
			fprintf(stderr, "user %s: a TACMEMBER value cannot be quoted, the answer fails\n", av_get(ac, AV_A_USER));
			refused = 1;
		    }
		}
	    // without one of its groups, a user could pass a rule that denies by group
	    if (refused) {
		av_unset(ac, AV_A_TACMEMBER);
		result = REJECT_RC;
	    }
	}
    }

    rc_avpair_free(send);
    rc_avpair_free(received);

    switch (result) {
    case OK_RC: {
	if (mfa) {
	    av_unset(ac, AV_A_PASSWORD);
	} else {
	    av_set(ac, AV_A_PASSWORD_ONESHOT, "1");
	    av_set(ac, AV_A_DBPASSWORD, av_get(ac, AV_A_PASSWORD));
	}
	av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
	break;
    }
    case REJECT_RC:
#ifdef WITH_RADCLI		/* freeradius-client has no CHALLENGE_RC */
    case CHALLENGE_RC:		/* radmavis-mt can't relay a challenge: a failed login, not a backend failure */
#else
    case BADRESP_RC:		/* freeradius-client: a challenge, or a reply that fails the check */
#endif
	av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	break;
    default:
	/* A second factor that isn't accepted (push not approved, timeout, bad
	 * response) is a failed login. A backend failure would open the fallback. */
	av_set(ac, AV_A_RESULT, mfa ? AV_V_RESULT_FAIL : AV_V_RESULT_ERROR);
	break;
    }

    av_write(ac, MAVIS_FINAL);
    return NULL;
}

int main(int argc, char **argv)
{
    extern char *optarg;
    extern int optind;
    struct mavis_ext_hdr_v1 hdr;
    char **a = argv;

    backend_set_not_dumpable();

    if (argc < 2)
	usage();

#ifdef LOG_PERROR
    // rc_openlog() plus LOG_PERROR: the daemon log gets the radcli messages too
    openlog("radmavis", LOG_PID | LOG_PERROR, LOG_DAEMON);
#else
    rc_openlog("radmavis");
#endif

    while (*a && strcmp(*a, "-c"))
	a++;
    if (*a)
	a++;

    char *cfg = *a;
#if defined(WITH_RADCLI)
    if (!cfg) {
	char *cfgs[] = { "/etc/radcli/radiusclient.conf", "/usr/local/etc/radcli/radiusclient.conf", NULL };
	for (char **c = cfgs; *c && !cfg; c++)
	    if (!access(*c, R_OK))
		cfg = *c;
	if (cfg)
	    fprintf(stderr, "Configuration file found: %s\n", cfg);
	else {
	    fprintf(stderr, "No configuration file found, exiting.\n");
	    exit(-1);
	}
    }
#endif

    if (cfg) {
	rh = rc_read_config(cfg);
	if (!rh) {
	    fprintf(stderr, "Reading or applying %s failed. See the radcli log for details.\n", cfg);
	    exit(-1);
	}
    }
#ifndef WITH_RADCLI
    if (!rh) {
	// set some defaults
	rh = rc_new();
	rh = rc_config_init(rh);

	set_rc(rh, "auth_order", "radius");
	set_rc(rh, "login_tries", "4");
	set_rc(rh, "radius_retries", "3");
	set_rc(rh, "radius_timeout", "5");
	set_rc(rh, "radius_deadtime", "10");

	char *dicts[] = { "/etc/radiusclient/dictionary", "/usr/local/etc/radiusclient/dictionary", NULL };
	for (char **d = dicts; *d; d++)
	    if (!access(*d, R_OK)) {
		set_rc(rh, "dictionary", *d);
		break;
	    }
    }
#endif

    int rc_options = 0;
    a = argv;
    a++;
    while (*a) {
	char *eq = strchr(*a, '=');
	if (eq) {
	    *eq = 0;
	    if (!strcmp(*a, "group_attribute")) {
		group_attribute_name = strdup(eq + 1);
		group_attribute = atoi(group_attribute_name);
	    } else {		// assume this is a freeradius-client option:
		set_rc(rh, *a, eq + 1);
		rc_options = 1;
	    }
	    *eq = '=';
	} else if (!strcmp(*a, "-h")) {
	    usage();
	} else if (!strcmp(*a, "-c")) {	// skip argument, processed before
	    a++;
	} else {
	    fprintf(stderr, "Unable to parse '%s'\n", *a);
	    usage();
	}
	a++;
    }

#if defined(WITH_RADCLI) && RADCLI_VERSION_NUMBER >= 0x01020a
    // rc_read_config() applied the file already, so apply again for the command line options
    if (rc_options && rc_apply_config(rh)) {
	fprintf(stderr, "Applying the command line options failed.\n");
	exit(-1);
    }
#else
    (void) rc_options;	// freeradius-client and radcli before 1.2.10 have no rc_apply_config()
#endif

    if (rc_read_dictionary(rh, rc_conf_str(rh, "dictionary"))) {
	fprintf(stderr, "reading %s failed\n", rc_conf_str(rh, "dictionary"));
	exit(-1);
    }

    while (1) {
	size_t hdr_off = 0;
	av_ctx *ac = NULL;

	if (is_mt != TRISTATE_NO) {
	    while (sizeof(struct mavis_ext_hdr_v1) != hdr_off) {
		int len = Read(0, (char *) &hdr + hdr_off, sizeof(struct mavis_ext_hdr_v1) - hdr_off);
		if (len < 1) {
		    exit(-1);
		}
		hdr_off += len;
	    }
	}

	if (is_mt != TRISTATE_NO && ntohl(hdr.magic) == MAVIS_EXT_MAGIC_V1) {
	    if (is_mt == TRISTATE_DUNNO) {
		if (pthread_mutex_init(&mutex_lock, NULL))
		    fprintf(stderr, "pthread_mutex_init() failed, expect trouble\n");
		is_mt = TRISTATE_YES;
	    }
	    size_t len = ntohl(hdr.body_len);
	    char *b = calloc(1, len + 1);
	    size_t off = 0;
	    while (len - off > 0) {
		size_t nlen = Read(0, b + off, len - off);
		if (nlen < 1) {
		    fprintf(stderr, "Short read (body).\n");
		    exit(1);
		}
		off += nlen;
	    }
	    ac = av_new(NULL, NULL);
	    av_char_to_array(ac, b, NULL);
	    free(b);
	} else {
	    if (is_mt == TRISTATE_YES) {
		fprintf(stderr, "Bad magic.\n");
		exit(-1);
	    } else {
		static char *buf = NULL;
#define BUFSIZE 8191
		if (!buf)
		    buf = calloc(1, BUFSIZE + 1);
		static size_t off = 0;
		if (is_mt == TRISTATE_DUNNO) {
		    memcpy(buf, &hdr, sizeof(hdr));
		    off = sizeof(hdr);
		    fcntl(0, F_SETFL, O_NONBLOCK);
		    is_mt = TRISTATE_NO;
		}
		struct pollfd pfd = {.events = POLLIN };
		char *end = strstr(buf, "\n=\n");
		while (end || (1 == poll(&pfd, 1, -1) && off < BUFSIZE)) {
		    if (!end) {
			ssize_t len = Read(0, buf + off, BUFSIZE - off);
			if (len < 1) {
			    exit(-1);
			}
			off += len;
			buf[off] = 0;
			end = strstr(buf, "\n=\n");
		    }
		    if (end) {
			*(end + 1) = 0;
			ac = av_new(NULL, NULL);
			av_char_to_array(ac, buf, NULL);
			end += 3;
			memmove(buf, end, off - (end - buf) + 1);
			off -= end - buf;
			break;
		    }
		}
		if (!ac) {
		    fprintf(stderr, "Legacy read buffer too small\n");
		    exit(-1);
		}
	    }
	}

	char *tactype = av_get(ac, AV_A_TACTYPE);
	if (tactype && !strcmp(tactype, AV_V_TACTYPE_CHPW)) {	// RADIUS has no password change
	    av_set(ac, AV_A_USER_RESPONSE, "Password change is not supported.");
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	    av_write(ac, MAVIS_FINAL);
	} else if (!tactype || (strcmp(tactype, AV_V_TACTYPE_AUTH) && strcmp(tactype, AV_V_TACTYPE_MFA))) {
	    av_write(ac, MAVIS_DOWN);
	} else if (!av_get(ac, AV_A_PASSWORD) && !strcmp(tactype, AV_V_TACTYPE_AUTH)) {
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	    av_write(ac, MAVIS_FINAL);
	} else if (is_mt == TRISTATE_YES) {
	    pthread_t thread;
	    pthread_attr_t thread_attr;
	    pthread_attr_init(&thread_attr);
	    char *fname = "pthread_create";
	    int res = pthread_attr_setdetachstate(&thread_attr, PTHREAD_CREATE_DETACHED);
	    if (res)
		fname = "pthread_attr_setdetachstate";
	    else if ((res = mavis_mt_raise_stack(&thread_attr)))
		fname = "mavis_mt_raise_stack";
	    else
		res = pthread_create(&thread, &thread_attr, run_thread, ac);
	    if (res) {
		char *err = strerror(res);
		av_setf(ac, AV_A_COMMENT, "%s(): %s%s[%d]", fname, err ? err : "", err ? " " : "", res);
		fprintf(stderr, "%s\n", av_get(ac, AV_A_COMMENT));
		av_set(ac, AV_A_RESULT, AV_V_RESULT_ERROR);
		av_write(ac, MAVIS_FINAL);
	    }
	} else {
	    run_thread(ac);
	}
    }
    exit(EX_OK);
}

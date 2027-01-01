/*
 * libmavis.c
 * (C)1998-2011 by Marc Huber <Marc.Huber@web.de>
 *
 * $Id$
 *
 */

#define __MAVIS_MAIN__

#include "misc/sysconf.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <dlfcn.h>
#include <sysexits.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/stat.h>
#include <time.h>
#include "misc/io.h"
#include "misc/io_sched.h"
#include "misc/memops.h"
#include "misc/mymd5.h"
#include "log.h"
#include "misc/base64.h"
#include "debug.h"
#include "mavis.h"
#include "misc/version.h"

static const char rcsid[] __attribute__((used)) = "$Id$";

int mavis_method_add(mavis_ctx **mcx, struct io_context *ioctx, char *path, char *id)
{
    Debug((DEBUG_MAVIS, "+ %s(%s)\n", __func__, path));

    mavis_ctx *(*mn)(void *, struct io_context *, char *);

    void *handle = dlopen(path, RTLD_LAZY | RTLD_GLOBAL);

    if (!handle) {
	Debug((DEBUG_MAVIS, "- %s(%s): dlopen failed.\n", __func__, path));
	return -1;
    }

    if (!(mn = (mavis_ctx *(*)(void *, struct io_context *, char *))
	  dlsym(handle, DLSYM_PREFIX "Mavis_new"))) {
	Debug( (DEBUG_MAVIS, "- %s(%s): dlsym (%s) failed: %s\n", __func__, path, DLSYM_PREFIX "Mavis_new", dlerror()));
	return -1;
    }

    if (!*mcx) {
	*mcx = mn(handle, ioctx, id);
	(*mcx)->top = *mcx;
    } else
	(*mcx)->append(*mcx, mn(handle, ioctx, id));

    Debug((DEBUG_MAVIS, "- %s (OK)\n", __func__));
    return 0;
}

int mavis_init(mavis_ctx *mcx, char *version, char *token_version)
{
    DebugIn(DEBUG_MAVIS);

    mavis_check_version(version, token_version);

    if (!mcx) {
	Debug((DEBUG_MAVIS, "- %s: FATAL: no modules configured\n", __func__));
	logmsg("Fatal: No modules configured");
	exit(EX_USAGE);
    }

    int result = mcx->init(mcx);
    Debug((DEBUG_MAVIS, "- %s = %d\n", __func__, result));
    return result;
}

int mavis_drop(mavis_ctx *mcx)
{
    DebugIn(DEBUG_MAVIS);

    void *handle = NULL;

    if (mcx)
	handle = mcx->drop(mcx);
    if (handle)
	dlclose(handle);

    DebugOut(DEBUG_MAVIS);
    return 0;
}

int mavis_parse(mavis_ctx *mcx, struct sym *sym, char *id)
{
    DebugIn(DEBUG_MAVIS);

    int result = MAVIS_CONF_ERR;

    if (mcx)
	result = mcx->parse(mcx, sym, id);

    DebugOut(DEBUG_MAVIS);
    return result;
}

// 1: TYPE is FTP or TACPLUS, and an attribute of that type is missing
static int av_incomplete(av_ctx *ac)
{
    char *t = ac->arr[AV_A_TYPE];
    if (!t)
	return 0;
    if (!strcmp(t, AV_V_TYPE_FTP))
	return !ac->arr[AV_A_USER] || !ac->arr[AV_A_PASSWORD] || !ac->arr[AV_A_IPADDR];
    if (!strcmp(t, AV_V_TYPE_TACPLUS))
	return !ac->arr[AV_A_USER] || !ac->arr[AV_A_TACTYPE];
    return 0;
}

int mavis_av_valid(av_ctx *ac)
{
    char *t = ac->arr[AV_A_TYPE];
    return t && (!strcmp(t, AV_V_TYPE_LOGSTATS)
		 || ((!strcmp(t, AV_V_TYPE_FTP) || !strcmp(t, AV_V_TYPE_TACPLUS)) && !av_incomplete(ac)));
}

int mavis_av_refuse_incomplete(av_ctx *ac)
{
    if (!av_incomplete(ac))
	return 0;
    av_set(ac, AV_A_RESULT, AV_V_RESULT_ERROR);
    av_set(ac, AV_A_COMMENT, "invalid request");
    return -1;
}

static int mavis_sanitycheck(mavis_ctx *mcx, av_ctx *ac)
{
    if (!mcx) {
	av_set(ac, AV_A_RESULT, AV_V_RESULT_ERROR);
	av_set(ac, AV_A_COMMENT, "no modules installed");
	return -1;
    }
    if (mavis_av_valid(ac))
	return 0;
    av_set(ac, AV_A_RESULT, AV_V_RESULT_ERROR);
    av_set(ac, AV_A_COMMENT, "invalid request");
    return -1;
}

char *av_addserial(av_ctx *ac)
{
    if (!ac->arr[AV_A_SERIAL]) {
	u_char u[16];

	myMD5_CTX m;
	myMD5Init(&m);
	for (size_t i = 0; i < AV_A_ARRAYSIZE; i++)
	    if (ac->arr[i])
		myMD5Update(&m, (u_char *) ac->arr[i], strlen(ac->arr[i]));
	static u_int serial = 0;
	myMD5Update(&m, (u_char *) &serial, sizeof(serial));
	serial++;
	myMD5Update(&m, (u_char *) &io_now.tv_sec, sizeof(io_now.tv_sec));
	myMD5Update(&m, (u_char *) &io_now.tv_usec, sizeof(io_now.tv_usec));
	myMD5Final(u, &m);

	char b[30];
	size_t len = (int) sizeof(b);
	base64enc((char *) u, (size_t) 16, b, &len);
	av_set(ac, AV_A_SERIAL, b);
    }
    return ac->arr[AV_A_SERIAL];
}

int mavis_send(mavis_ctx *mcx, av_ctx **ac)
{
    DebugIn(DEBUG_MAVIS);

    int result = MAVIS_IGNORE;

    if (mcx) {
	if (!mavis_sanitycheck(mcx, *ac)) {
	    av_addserial(*ac);
	    if (!strcmp((*ac)->arr[AV_A_TYPE], AV_V_TYPE_LOGSTATS))
		av_set(*ac, AV_A_RESULT, AV_V_RESULT_OK);

	    result = mcx->send(mcx, ac);

	    if (result == MAVIS_FINAL && !(*ac)->arr[AV_A_RESULT])
		av_set(*ac, AV_A_RESULT, AV_V_RESULT_NOTFOUND);
	}
    }
    Debug((DEBUG_MAVIS, "- %s (%d)\n", __func__, result));
    return result;
}

// a module gives back the answer to a pending request: the application waits for it, so a refused answer is an error
int mavis_send_answer(mavis_ctx *mcx, av_ctx **ac)
{
    if (mavis_av_valid(*ac))
	return mavis_send(mcx->top, ac);
    av_unset(*ac, AV_A_CURRENT_MODULE);
    av_set(*ac, AV_A_RESULT, AV_V_RESULT_ERROR);
    av_set(*ac, AV_A_COMMENT, "invalid answer");
    return MAVIS_FINAL;
}

int mavis_cancel(mavis_ctx *mcx, void *app_ctx)
{
    DebugIn(DEBUG_MAVIS);

    int result = mcx->cancel(mcx, app_ctx);

    Debug((DEBUG_MAVIS, "- %s (%d)\n", __func__, result));
    return result;
}

int mavis_unqueue(mavis_ctx *mcx, void *app_ctx)
{
    DebugIn(DEBUG_MAVIS);

    int result = MAVIS_DOWN;
    for (; mcx && result == MAVIS_DOWN; mcx = mcx->down) {
	int (*unqueue)(mavis_ctx *, void *) = (int (*)(mavis_ctx *, void *)) dlsym(mcx->handle, DLSYM_PREFIX "Mavis_unqueue");
	if (unqueue)
	    result = unqueue(mcx, app_ctx);
    }

    Debug((DEBUG_MAVIS, "- %s (%d)\n", __func__, result));
    return result;
}

int mavis_recv(mavis_ctx *mcx, av_ctx **ac, void *app_ctx)
{
    DebugIn(DEBUG_MAVIS);
    int result = mcx->recv(mcx, ac, app_ctx);
    if (result == MAVIS_FINAL_DEFERRED)
	result = MAVIS_FINAL;
    DebugOut(DEBUG_MAVIS);
    return result;
}

// free a value; the value of a password attribute is erased first
static void av_free_value(av_ctx *ac, int av_attribute)
{
    char *v = ac->arr[av_attribute];
    if (v && (av_attribute == AV_A_PASSWORD || av_attribute == AV_A_PASSWORD_NEW || av_attribute == AV_A_DBPASSWORD
	      || av_attribute == AV_A_TACPROFILE))
	memwipe(v, strlen(v));
    Xfree(&ac->arr[av_attribute]);
}

void av_clear(av_ctx *ac)
{
    DebugIn(DEBUG_AV);
    if (ac)
	for (int i = 0; i < AV_A_ARRAYSIZE; i++)
	    av_free_value(ac, i);
    DebugOut(DEBUG_AV);
}

void av_move(av_ctx *ac_out, av_ctx *ac_in)
{
    DebugIn(DEBUG_AV);
    av_clear(ac_out);

    for (int i = 0; i < AV_A_ARRAYSIZE; i++) {
	ac_out->arr[i] = ac_in->arr[i];
	ac_in->arr[i] = NULL;
    }

    DebugOut(DEBUG_AV);
}

void av_copy(av_ctx *ac_out, av_ctx *ac_in)
{
    DebugIn(DEBUG_AV);
    av_clear(ac_out);

    for (int i = 0; i < AV_A_ARRAYSIZE; i++) {
	if (ac_in->arr[i])
	    ac_out->arr[i] = strdup(ac_in->arr[i]);
    }

    DebugOut(DEBUG_AV);
}

void av_merge(av_ctx *ac_out, av_ctx *ac_in)
{
    DebugIn(DEBUG_AV);

    for (int i = 0; i < AV_A_ARRAYSIZE; i++)
	if (!ac_out->arr[i] && ac_in->arr[i])
	    ac_out->arr[i] = strdup(ac_in->arr[i]);

    DebugOut(DEBUG_AV);
}

void av_set(av_ctx *ac, int av_attribute, char *av_value)
{
    if (av_attribute < 0 || av_attribute >= AV_A_ARRAYSIZE) {
	Debug((DEBUG_AV, "%s(%d) out of bounds\n", __func__, av_attribute));
	return;
    }

    Debug((DEBUG_AV, " %s(%s) = %-20s\n", __func__, av_char[av_attribute].name, av_value ? av_value : "(NULL)"));

    av_free_value(ac, av_attribute);

    if (av_value)
	ac->arr[av_attribute] = Xstrdup(av_value);
    else
	ac->arr[av_attribute] = NULL;
}

// The text on the heap: a back-end value may be larger than the stack; NULL (logged) if vsnprintf() fails
static char *av_vformat(char *format, va_list ap)
{
    va_list aq;
    va_copy(aq, ap);
    int n = vsnprintf(NULL, 0, format, aq);
    va_end(aq);
    if (n < 0) {
	logerr("vsnprintf (%s)", format);
	return NULL;
    }
    size_t len = (size_t) n + 1;
    char *s = Xcalloc(1, len);
    vsnprintf(s, len, format, ap);
    return s;
}

// A text that does not format unsets av_attribute
void av_setf(av_ctx *ac, int av_attribute, char *format, ...)
{
    va_list ap;
    va_start(ap, format);
    char *s = av_vformat(format, ap);
    va_end(ap);
    av_set(ac, av_attribute, s);
    free(s);
}

void av_add(av_ctx *ac, int av_attribute, char *separator, char *format, ...)
{
    va_list ap;
    va_start(ap, format);
    char *s = av_vformat(format, ap);
    va_end(ap);
    char *val = av_get(ac, av_attribute);
    if (s && val)
	av_setf(ac, av_attribute, "%s%s%s", val, separator ? separator : "", s);
    else
	av_set(ac, av_attribute, s);
    free(s);
}

// Append value as it is to the list in l
void av_list_add(struct av_list *l, char *value, size_t len)
{
    if (l->len + len + 2 > l->size) {
	l->size = 2 * (l->len + len + 2);
	l->buf = Xrealloc(l->buf, l->size);
    }
    if (l->len)
	l->buf[l->len++] = ',';
    memcpy(l->buf + l->len, value, len);
    l->len += len;
    l->buf[l->len] = 0;
}

// Append value in double quotes to the list in l. -1: the list cannot carry a CR, LF or NUL, or a backslash before
// the closing quote
int av_list_add_quoted(struct av_list *l, char *value, size_t len)
{
    if (memchr(value, '\n', len) || memchr(value, '\r', len) || memchr(value, 0, len) || (len && value[len - 1] == '\\'))
	return -1;
    char *buf = Xcalloc(1, 2 * len + 3);
    char *b = buf;
    *b++ = '"';
    for (size_t i = 0; i < len; i++) {
	if (value[i] == '"')
	    *b++ = '\\';
	*b++ = value[i];
    }
    *b++ = '"';
    av_list_add(l, buf, (size_t) (b - buf));
    free(buf);
    return 0;
}

// The list in l into av_attribute (no list: unset); frees l
void av_list_set(av_ctx *ac, int av_attribute, struct av_list *l)
{
    av_set(ac, av_attribute, l->len ? l->buf : NULL);
    free(l->buf);
    *l = (struct av_list) { 0 };
}

// -1: the list cannot carry a CR, LF or NUL, or a backslash before the closing quote
int av_add_quoted(av_ctx *ac, int av_attribute, char *value, size_t len)
{
    struct av_list l = { 0 };
    if (av_list_add_quoted(&l, value, len))
	return -1;
    av_list_append(ac, av_attribute, l.buf);
    free(l.buf);
    return 0;
}

// Append value to the list in av_attribute; blanks are an empty list
void av_list_append(av_ctx *ac, int av_attribute, char *value)
{
    char *old = av_get(ac, av_attribute);
    if (!old || !old[strspn(old, " \t")]) {
	av_set(ac, av_attribute, value);
	return;
    }
    size_t ol = strlen(old), vl = strlen(value);
    char *s = Xcalloc(1, ol + vl + 2);
    memcpy(s, old, ol);
    s[ol] = ',';
    memcpy(s + ol + 1, value, vl);
    av_set(ac, av_attribute, s);
    free(s);
}

static int av_lists[] = { AV_A_MEMBEROF, AV_A_TACMEMBER, AV_A_SSHKEY, AV_A_SSHKEYHASH, AV_A_SSHKEYID, -1 };

// The answer is a FAIL because of the malformed list in av_attribute (logged once)
static void av_list_fail(av_ctx *ac, int av_attribute, char *who)
{
    char *r = av_get(ac, AV_A_RESULT);
    if (!r || strcmp(r, AV_V_RESULT_FAIL)) {
	logmsg("%s: %s of user %s is malformed, the answer fails", who, av_char[av_attribute].name, av_get(ac, AV_A_USER));
	av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
    }
}

// The list in av_attribute is malformed, so that no reader uses it (each list logged once): an ERR answer stays a
// backend error with each malformed list as "\r" (a wire value has no CR), another answer is a FAIL
void av_list_refuse(av_ctx *ac, int av_attribute, char *who)
{
    char *r = av_get(ac, AV_A_RESULT);
    if (!r || strcmp(r, AV_V_RESULT_ERROR)) {
	av_list_fail(ac, av_attribute, who);
	return;
    }
    for (int i = 0; av_lists[i] > -1; i++) {
	char *v = av_get(ac, av_lists[i]);
	if (v && strcmp(v, "\r") && av_list_check(v, av_lists[i] == AV_A_MEMBEROF)) {
	    logmsg("%s: %s of user %s is malformed, the answer stays a backend error", who, av_char[av_lists[i]].name, av_get(ac, AV_A_USER));
	    av_set(ac, av_lists[i], "\r");
	}
    }
}

// The answer fails, also an ERR answer, as one with a malformed list: the scripts and modules after this one, and the
// application, refuse it
void av_refuse_answer(av_ctx *ac)
{
    av_set(ac, AV_A_TACMEMBER, "\n");
    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
}

// 1 if the answer is refused: a FAIL with a malformed list, see av_refuse_answer()
int av_answer_refused(av_ctx *ac)
{
    char *r = av_get(ac, AV_A_RESULT);
    return r && !strcmp(r, AV_V_RESULT_FAIL) && av_lists_check(ac) > -1;
}

// Make the list in av_attribute malformed and the answer a FAIL, also an ERR answer; a list never has a LF, so its
// readers refuse it too
void av_list_set_malformed(av_ctx *ac, int av_attribute, char *who)
{
    av_set(ac, av_attribute, "\n");
    av_list_fail(ac, av_attribute, who);
}

// Decode the line "<attribute> <value>" (it ends at its NUL) into ac, when ac and set allow; a CR of the value is a
// LF. The attribute, or -1: not an attribute line.
static int av_line_to_array(av_ctx *ac, char *line, fd_set *set)
{
    char *v = strchr(line, ' '), *end;
    if (!v)
	return -1;
    *v = 0;
    // as sscanf("%d"), but a number out of the range of int is not an attribute
    long l = strtol(line, &end, 10);
    *v = ' ';
    if (end == line || l < 0 || l >= AV_A_ARRAYSIZE)
	return -1;
    int a = (int) l;
    if (ac && (!set || FD_ISSET(a, set))) {
	av_set(ac, a, v + 1);
	for (char *t = av_get(ac, a); *t; t++)
	    if (*t == '\r')
		*t = '\n';
    }
    return a;
}

// Parse the answer of len bytes (buf has len + 1 bytes) into ac. 0: "<attribute> <value>" lines (and empty lines),
// each with its LF; -1: a NUL, another line (as a LF in a value makes) or no final LF. Of such an answer only the
// serial is taken, from its one whole line without a NUL that av_char_to_array() reads as SERIAL, so the module can
// refuse the answer for its request.
int av_wire_to_array(av_ctx *ac, char *buf, size_t len)
{
    int bad = memchr(buf, 0, len) || (len && buf[len - 1] != '\n');
    buf[len] = 0;
    for (char *l = buf; !bad && l < buf + len; l = strchr(l, '\n') + 1) {
	char *t = l;
	while (isdigit((unsigned char) *t))
	    t++;
	bad = !(t > l && *t == ' ') && *l != '\n';
    }
    if (!bad) {
	av_char_to_array(ac, buf, NULL);
	return 0;
    }
    char *serial = NULL;
    int serials = 0;
    for (char *l = buf; l < buf + len;) {
	char *e = memchr(l, '\n', (size_t) (buf + len - l));
	if (!e)
	    e = buf + len;
	*e = 0;
	if (!memchr(l, 0, (size_t) (e - l)) && av_line_to_array(NULL, l, NULL) == AV_A_SERIAL) {
	    serial = l;
	    serials++;
	}
	l = e + 1;
    }
    if (serials == 1)
	av_line_to_array(ac, serial, NULL);
    return -1;
}

// Cut the next value off *list and decode it in place: 1 a value, 0 the end, -1 malformed
int av_list_next(char **list, char **value, int *quoted)
{
    char *s = *list + strspn(*list, " \t"), *e = NULL;
    if (!*s)
	return 0;
    if (quoted)
	*quoted = (*s == '"' || *s == '\'');
    if (*s == '"' || *s == '\'') {
	char q = *s;
	char *o = ++s;
	*value = o;
	for (; *s != q; s++) {
	    if (!*s || *s == '\r' || *s == '\n')
		return -1;
	    if (*s == '\\' && s[1] == q)
		s++;
	    *o++ = *s;
	}
	*o = 0;
	s++;
	s += strspn(s, " \t");
    } else {
	*value = s;
	s += strcspn(s, ",\r\n");
	for (e = s; e > *value && (e[-1] == ' ' || e[-1] == '\t'); e--);
	if (e == *value)
	    return -1;
    }
    char separator = *s;
    if (separator && separator != ',')
	return -1;
    if (e)
	*e = 0;
    if (separator) {
	s++;
	if (!s[strspn(s, " \t")])
	    return -1;
    }
    *list = s;
    return 1;
}

// 1 for the attributes in the list format
int av_list_attribute(int av_attribute)
{
    for (int i = 0; av_lists[i] > -1; i++)
	if (av_lists[i] == av_attribute)
	    return 1;
    return 0;
}

// The list attribute of ac that is malformed, or -1; MEMBEROF needs quoted values
int av_lists_check(av_ctx *ac)
{
    for (int i = 0; av_lists[i] > -1; i++) {
	char *v = av_get(ac, av_lists[i]);
	if (v && av_list_check(v, av_lists[i] == AV_A_MEMBEROF))
	    return av_lists[i];
    }
    return -1;
}

// 0: a well-formed list (with quoted values only if quoted_only), -1: malformed
int av_list_check(char *list, int quoted_only)
{
    char *copy = Xstrdup(list), *s = copy, *v;
    int res, quoted;
    while ((res = av_list_next(&s, &v, &quoted)) > 0)
	if (quoted_only && !quoted) {
	    res = -1;
	    break;
	}
    free(copy);
    return res;
}

char *av_get(av_ctx *ac, int av_attribute)
{
    if (av_attribute < 0 || av_attribute >= AV_A_ARRAYSIZE) {
	Debug((DEBUG_AV, "%s(%d): out of bounds\n", __func__, av_attribute));
	return NULL;
    }
#ifdef DEBUG
    if (ac->arr[av_attribute])
	Debug((DEBUG_AV, " %s(%s) = %-20s\n", __func__, av_char[av_attribute].name, ac->arr[av_attribute] ? ac->arr[av_attribute] : "(NULL)"));
#endif

    return ac->arr[av_attribute];
}

void av_dump(av_ctx *ac)
{
    fprintf(stderr, "attribute-value-pairs:\n");
    for (int i = 0; i < AV_A_ARRAYSIZE; i++)
	if (ac->arr[i])
	    fprintf(stderr, "%-20s%s\n", av_char[i].name, ac->arr[i]);
    fprintf(stderr, "\n");
}

int av_attribute_to_i(char *s)
{
    for (int i = 0; i < AV_A_ARRAYSIZE; i++)
	if (!strcasecmp(av_char[i].name, s) || (av_char[i].token && !strcmp(codestring[av_char[i].token].txt, s)))
	    return i;
    return -1;
}

int av_attr_token_to_i(struct sym *sym)
{
    char *b = sym->buf;
    if (sym->code)
	for (int i = 0; i < AV_A_ARRAYSIZE; i++)
	    if (av_char[i].token && (av_char[i].token == sym->code))
		return i;
    if (*b == '$')
	b++;
    return av_attribute_to_i(b);
}

size_t av_array_to_char_len(av_ctx *ac)
{
    size_t j = 1;		// terminating \0
    for (int i = 0; i < AV_A_ARRAYSIZE; i++) {
	char *u = av_get(ac, i);
	if (u) {
	    j += 3 + ((i > 9) ? 1 : 0);
	    j += strlen(u);
	}
    }
    return j;
}

int av_array_to_char(av_ctx *ac, char *buffer, size_t buflen, fd_set *set)
{
    char *u;
    char *t = buffer;

    buffer[0] = 0;

    for (int i = 0; i < AV_A_ARRAYSIZE; i++)
	if ((!set || FD_ISSET(i, set)) && (u = av_get(ac, i))) {
	    int j = snprintf(t, (size_t) (buffer + buflen - t), "%d %s\n", i, u);
	    if (j >= buffer + buflen - t)
		return -1;
	    for (int k = 0; k < j - 1; k++)
		if (t[k] == '\n')
		    t[k] = '\r';
	    t += j;
	}

    return (int) (t - buffer);
}

int av_char_to_array(av_ctx *ac, char *buffer, fd_set *set)
{
    for (char *e; (e = strchr(buffer, '\n')); buffer = e + 1) {
	*e = 0;
	av_line_to_array(ac, buffer, set);
	*e = '\n';
    }
    return 0;
}

av_ctx *av_new(void *cb, void *ctx)
{
    av_ctx *a = Xcalloc((size_t) 1, sizeof(av_ctx));
    a->app_cb = cb;
    a->app_ctx = ctx;
    return a;
}

void av_setcb(av_ctx *a, void *cb, void *ctx)
{
    a->app_cb = cb;
    a->app_ctx = ctx;
}

void av_free(av_ctx *ac)
{
    if (ac) {
	av_clear(ac);
	free(ac);
    }
}

void av_free_private(av_ctx *ac)
{
    if (ac) {
	for (int i = 0; i < AV_A_ARRAYSIZE; i++)
	    switch (i) {
	    case AV_A_PATH:
	    case AV_A_UID:
	    case AV_A_GID:
	    case AV_A_HOME:
	    case AV_A_ROOT:
	    case AV_A_SHELL:
	    case AV_A_GIDS:
	    case AV_A_MEMBEROF:
	    case AV_A_DN:
	    case AV_A_IDENTITY_SOURCE:
	    case AV_A_SSHKEYHASH:
	    case AV_A_SSHKEY:
	    case AV_A_SSHKEYID:
	    case AV_A_ARGS:
	    case AV_A_RARGS:
	    case AV_A_VERDICT:
	    case AV_A_CUSTOM_0:
	    case AV_A_CUSTOM_1:
	    case AV_A_CUSTOM_2:
	    case AV_A_CUSTOM_3:
		break;
	    default:
		av_free_value(ac, i);
	    }
    }
}

// the message of a failed check goes to *msg (allocated), with the text of e if e is not 0
static void private_msg(char **msg, int e, char *format, ...) __attribute__((format(printf, 3, 4)));
static void private_msg(char **msg, int e, char *format, ...)
{
    char *reason = e ? strerror(e) : NULL;
    va_list ap;
    va_start(ap, format);
    int len = vsnprintf(NULL, 0, format, ap);
    va_end(ap);
    size_t size = (size_t) (len > 0 ? len : 0) + (reason ? strlen(reason) + 2 : 0) + 1;
    free(*msg);
    // not Xcalloc(): its logerr() would run with the ids of the module user
    *msg = calloc(1, size);
    if (!*msg)
	exit(EX_OSERR);
    va_start(ap, format);
    vsnprintf(*msg, size, format, ap);
    va_end(ap);
    if (reason) {
	size_t used = strlen(*msg);
	snprintf(*msg + used, size - used, ": %s", reason);
    }
}

// st of name below dir: a directory (or a regular file) of the effective uid that no other user can write to; else a message
static int private_check(char *module, char *dir, char *name, struct stat *st, int directory, char **msg)
{
    char *what = directory ? "directory" : "file";
    char *sep = dir ? "/" : "";
    dir = dir ? dir : "";
    if (S_ISLNK(st->st_mode))
	private_msg(msg, 0, "module %s: %s %s%s%s is a symbolic link", module, what, dir, sep, name);
    else if (directory ? !S_ISDIR(st->st_mode) : !S_ISREG(st->st_mode))
	private_msg(msg, 0, "module %s: %s%s%s is not a %s", module, dir, sep, name, directory ? "directory" : "regular file");
    else if (st->st_uid != geteuid())
	private_msg(msg, 0, "module %s: %s %s%s%s belongs to uid %lu, not to uid %lu", module, what, dir, sep, name, (u_long) st->st_uid,
		    (u_long) geteuid());
    else if (st->st_mode & (S_IWGRP | S_IWOTH))
	private_msg(msg, 0, "module %s: group or other users can write to %s %s%s%s (mode %04o)", module, what, dir, sep, name,
		    (u_int) (st->st_mode & 07777));
    else
	return 0;
    return -1;
}

// the *at() calls need search permission on a directory, not read permission (mode 0300)
#if defined(O_SEARCH)
#define PRIVATE_DIR_ACCESS O_SEARCH
#elif defined(O_PATH)
#define PRIVATE_DIR_ACCESS O_PATH
#else
#define PRIVATE_DIR_ACCESS 0
#endif

// a descriptor of name below at after private_check(); O_DIRECTORY in flags for a directory, O_CREAT makes a missing one
// (a file with mode 0600); without O_CREAT a missing name gives -1 without a message; -1 after the message of the check,
// -2 after the message of an error
static int private_openat(char *module, char *dir, int at, char *name, int flags, char **msg)
{
    struct stat st;
    int directory = flags & O_DIRECTORY;
    int open_flags = (directory ? (flags & ~O_CREAT) | PRIVATE_DIR_ACCESS : flags) | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC;
    int fd = openat(at, name, open_flags, 0600);
    if (fd < 0 && errno == ENOENT && directory && (flags & O_CREAT) && (!mkdirat(at, name, 0700) || errno == EEXIST))
	fd = openat(at, name, open_flags);
    if (fd < 0) {
	int e = errno;
	if (e == ENOENT && !(flags & O_CREAT))
	    return -1;
	if (fstatat(at, name, &st, AT_SYMLINK_NOFOLLOW)) {
	    // missing, also if the open failed for another cause (for example EMFILE)
	    if (errno == ENOENT && !(flags & O_CREAT))
		return -1;
	} else if (private_check(module, dir, name, &st, directory, msg))
	    return -1;		// the message of the check, for example for a symbolic link
	private_msg(msg, e, "module %s: can't use %s %s%s%s", module, directory ? "directory" : "file", dir ? dir : "", dir ? "/" : "", name);
	return -2;
    }
    if (fstat(fd, &st)) {
	private_msg(msg, errno, "module %s: can't use %s %s%s%s", module, directory ? "directory" : "file", dir ? dir : "", dir ? "/" : "", name);
	close(fd);
	return -2;
    }
    if (private_check(module, dir, name, &st, directory, msg)) {
	close(fd);
	return -1;
    }
    return fd;
}

int mavis_private_dir(char *module, char *path, char **msg)
{
    // O_NOFOLLOW does not apply to a symbolic link before a last "." or ".."
    char *last = strrchr(path, '/');
    last = last ? last + 1 : path;
    if (!strcmp(last, ".") || !strcmp(last, "..")) {
	private_msg(msg, 0, "module %s: directory %s ends in %s", module, path, last);
	return -1;
    }
    return private_openat(module, NULL, AT_FDCWD, path, O_DIRECTORY | O_CREAT, msg);
}

int mavis_private_subdir(char *module, char *dir, int at, char *path, int create, char **msg)
{
    // no descriptor: a removal must not fail for want of one
    char name[3] = { path[0], path[1], 0 };
    struct stat st;
    if (fstatat(at, name, &st, AT_SYMLINK_NOFOLLOW)
	&& (errno != ENOENT || !create || (mkdirat(at, name, 0700) && errno != EEXIST) || fstatat(at, name, &st, AT_SYMLINK_NOFOLLOW))) {
	if (errno == ENOENT && !create)
	    return -1;
	private_msg(msg, errno, "module %s: can't use directory %s/%s", module, dir, name);
	return -2;
    }
    return private_check(module, dir, name, &st, 1, msg);
}

int mavis_private_file(char *module, char *dir, int at, char *path, char **msg)
{
    // no other user can change the checked subdirectory: at is private
    int res = mavis_private_subdir(module, dir, at, path, 0, msg);
    return res ? res : private_openat(module, dir, at, path, O_RDONLY, msg);
}

// "<path>-<32 random hex digits>" (an empty path: without "<path>-") below at, made with O_EXCL: no other process has the name
static int private_tmp_open(char *module, char *dir, int at, char *path, char *tmp, size_t size, char **msg)
{
    u_char r[16];
    if (random_bytes(r, sizeof(r))) {
	private_msg(msg, errno, "module %s: no random bytes for a temporary file name in %s", module, dir);
	return -1;
    }
    size_t len = strlen(path);
    if (len + 2 + 2 * sizeof(r) > size) {
	private_msg(msg, 0, "module %s: file name %s/%s is too long", module, dir, path);
	return -1;
    }
    memcpy(tmp, path, len);
    if (len)
	tmp[len++] = '-';
    for (size_t i = 0; i < sizeof(r); i++) {
	tmp[len++] = "0123456789abcdef"[r[i] >> 4];
	tmp[len++] = "0123456789abcdef"[r[i] & 15];
    }
    tmp[len] = 0;
    int fd = openat(at, tmp, O_CREAT | O_EXCL | O_WRONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC, 0600);
    if (fd < 0)
	private_msg(msg, errno, "module %s: can't write to directory %s", module, dir);
    return fd;
}

int mavis_private_probe(char *module, char *dir, int at, char **msg)
{
    char tmp[64];
    int fd = private_tmp_open(module, dir, at, "", tmp, sizeof(tmp), msg);
    if (fd < 0)
	return -1;
    close(fd);
    // a directory where the module cannot remove its files would keep each failed temporary file
    if (unlinkat(at, tmp, 0)) {
	private_msg(msg, errno, "module %s: can't remove %s/%s", module, dir, tmp);
	return -1;
    }
    return 0;
}

// a temporary file that mavis_private_write() could not remove; for all modules of the process (realms can share a directory)
struct private_left {
    struct private_left *next;
    dev_t dev;			// of the subdirectory
    ino_t ino;
    char name[128];		// "<file>-<random>", without the subdirectory: the subdirectory can have more than one name
};
static struct private_left *private_left = NULL;

int mavis_private_write(char *module, char *dir, int at, char *path, char *buf, size_t len, char **msg)
{
    char tmp[128];
    // the subdirectory itself: another path to the directory can have another file system mounted at the subdirectory
    char subdir[3] = { path[0], path[1], 0 };
    struct stat st;
    if (fstatat(at, subdir, &st, AT_SYMLINK_NOFOLLOW)) {
	private_msg(msg, errno, "module %s: can't use directory %s/%s", module, dir, subdir);
	return -1;
    }
    // in a subdirectory where a removal failed (for example append-only), each write would keep one more file
    struct private_left **l = &private_left;
    while (*l && ((*l)->dev != st.st_dev || (*l)->ino != st.st_ino))
	l = &(*l)->next;
    if (*l) {
	char left[3 + sizeof((*l)->name)];
	snprintf(left, sizeof(left), "%s/%s", subdir, (*l)->name);
	if (unlinkat(at, left, 0) && errno != ENOENT) {
	    private_msg(msg, errno, "module %s: can't remove %s/%s, no write in its subdirectory", module, dir, left);
	    return -1;
	}
	struct private_left *removed = *l;
	*l = removed->next;
	free(removed);
    }
    int fd = private_tmp_open(module, dir, at, path, tmp, sizeof(tmp), msg);
    if (fd < 0)
	return -1;
    ssize_t n = Write(fd, buf, len);
    if ((size_t) n != len) {
	if (n < 0)
	    private_msg(msg, errno, "module %s: can't write %s/%s", module, dir, tmp);
	else			// no errno: the cause comes with the next write
	    private_msg(msg, 0, "module %s: can't write %s/%s: %zd of %zu bytes written", module, dir, tmp, n, len);
	close(fd);
    } else if (close(fd))
	private_msg(msg, errno, "module %s: can't write %s/%s", module, dir, tmp);
    else if (renameat(at, tmp, at, path))
	private_msg(msg, errno, "module %s: can't rename %s/%s to %s", module, dir, tmp, path);
    else
	return 0;
    if (unlinkat(at, tmp, 0)) {
	// the message keeps the cause of the failed write
	int e = errno;
	char *cause = *msg;
	*msg = NULL;
	private_msg(msg, e, "%s; module %s: can't remove %s/%s", cause, module, dir, tmp);
	free(cause);
	// not Xcalloc(): its logerr() would run with the ids of the module user
	struct private_left *new = calloc(1, sizeof(struct private_left));
	if (!new)
	    exit(EX_OSERR);
	new->dev = st.st_dev;
	new->ino = st.st_ino;
	strcpy(new->name, tmp + 3);
	new->next = private_left;
	private_left = new;
    }
    return -1;
}

#ifdef F_OFD_SETLK
#define PRIVATE_SETLK F_OFD_SETLK
#else
#define PRIVATE_SETLK F_SETLK
#endif
#define PRIVATE_LOCK_WAIT_MS 1000
#define PRIVATE_LOCK_REOPEN_MAX 10

void mavis_private_lock_close(struct mavis_lock_file *l)
{
    if (l->fd > -1)
	close(l->fd);
    l->fd = -1;
}

int mavis_private_lock_open(char *module, char *dir, int at, struct mavis_lock_file *l, char **msg)
{
    // a descriptor from before a fork() shares the OFD lock with the other process
    if (l->fd > -1 && l->pid == getpid())
	return 0;
    mavis_private_lock_close(l);
    l->fd = private_openat(module, dir, at, "lock", O_RDWR | O_CREAT, msg);
    if (l->fd < 0)
	return -1;
    l->pid = getpid();
    return 0;
}

int mavis_private_lock(char *module, char *dir, int at, struct mavis_lock_file *l, off_t key, char **msg)
{
    // l_pid 0, as an OFD lock needs it
    struct flock fl = {.l_type = F_WRLCK,.l_whence = SEEK_SET,.l_start = key,.l_len = 1 };
    struct timespec start, now, pause = {.tv_nsec = 1000000 };
    int waiting = 0, reopened = 0;
    for (;;) {
	if (mavis_private_lock_open(module, dir, at, l, msg))
	    return -1;
	int busy = fcntl(l->fd, PRIVATE_SETLK, &fl);
	if (busy && errno != EAGAIN && errno != EACCES) {
	    private_msg(msg, errno, "module %s: can't lock %s/lock", module, dir);
	    mavis_private_lock_close(l);
	    return -1;
	}
	struct stat st, path_st;
	int removed = 0;
	if (fstat(l->fd, &st) || (fstatat(at, "lock", &path_st, AT_SYMLINK_NOFOLLOW) && !(removed = errno == ENOENT))) {
	    private_msg(msg, errno, "module %s: can't stat %s/lock", module, dir);
	    mavis_private_lock_close(l);
	    return -1;
	}
	// after a removal or a replacement of the file, other processes lock the new file
	if (removed || st.st_ino != path_st.st_ino || st.st_dev != path_st.st_dev) {
	    mavis_private_lock_close(l);
	    if (++reopened > PRIVATE_LOCK_REOPEN_MAX) {
		private_msg(msg, 0, "module %s: %s/lock changed %d times during one lock", module, dir, PRIVATE_LOCK_REOPEN_MAX);
		return -1;
	    }
	    continue;
	}
	// the open file can have a new owner or mode since the open
	if (private_check(module, dir, "lock", &st, 0, msg)) {
	    mavis_private_lock_close(l);
	    return -1;
	}
	if (!busy)
	    return 0;
	if (clock_gettime(CLOCK_MONOTONIC, waiting ? &now : &start)) {
	    private_msg(msg, errno, "module %s: clock_gettime", module);
	    return -1;
	}
	if (waiting && (now.tv_sec - start.tv_sec) * 1000000000LL + (now.tv_nsec - start.tv_nsec) >= PRIVATE_LOCK_WAIT_MS * 1000000LL) {
	    private_msg(msg, 0, "module %s: another process holds the lock in %s/lock for more than %d ms", module, dir,
			PRIVATE_LOCK_WAIT_MS);
	    return -1;
	}
	waiting = 1;
	nanosleep(&pause, NULL);
    }
}

void mavis_private_unlock(struct mavis_lock_file *l, off_t key)
{
    struct flock fl = {.l_type = F_UNLCK,.l_whence = SEEK_SET,.l_start = key,.l_len = 1 };
    // the close() releases the lock too, if no child process has the open file
    if (fcntl(l->fd, PRIVATE_SETLK, &fl))
	mavis_private_lock_close(l);
}

int mavis_check_version(char *version, char *token_version)
{
    if (strcmp(version, MAVIS_API_VERSION)) {
	char *format = "Warning: MAVIS library API version mismatch (%s vs. %s). Expect trouble.";
	logmsg(format, version, MAVIS_API_VERSION);
	fprintf(stderr, format, version, MAVIS_API_VERSION);
	return -1;
    }
    if (strcmp(token_version, MAVIS_TOKEN_VERSION)) {
	char *format = "Warning: MAVIS token hash mismatch (%s vs. %s). Expect trouble.";
	logmsg(format, token_version, MAVIS_TOKEN_VERSION);
	fprintf(stderr, format, token_version, MAVIS_TOKEN_VERSION);
	return -1;
    }
    return 0;
}

void mavis_detach(void)
{
    setsid();
    int devnull = open("/dev/null", O_RDWR);
    dup2(devnull, 1);
    close(devnull);
    fcntl(0, F_SETFD, fcntl(0, F_GETFD, 0) | FD_CLOEXEC);
    fcntl(1, F_SETFD, fcntl(1, F_GETFD, 0) | FD_CLOEXEC);
}

// the length of the valid UTF-8 character at text (RFC 3629: no overlong form, no surrogate, not above U+10FFFF), 0 for none
static size_t utf8_char_len(u_char *t, size_t len)
{
    u_char lo = 0x80, hi = 0xBF;	// the range of the second byte
    size_t wlen;
    if (len > 0 && t[0] < 0x80)
	return 1;
    if (len > 1 && t[0] >= 0xC2 && t[0] <= 0xDF)
	wlen = 2;
    else if (len > 2 && t[0] >= 0xE0 && t[0] <= 0xEF) {
	wlen = 3;
	if (t[0] == 0xE0)
	    lo = 0xA0;
	else if (t[0] == 0xED)
	    hi = 0x9F;
    } else if (len > 3 && t[0] >= 0xF0 && t[0] <= 0xF4) {
	wlen = 4;
	if (t[0] == 0xF0)
	    lo = 0x90;
	else if (t[0] == 0xF4)
	    hi = 0x8F;
    } else
	return 0;

    if (t[1] < lo || t[1] > hi)
	return 0;
    for (size_t i = 2; i < wlen; i++)
	if ((t[i] & 0xC0) != 0x80)
	    return 0;
    return wlen;
}

// TRUE for a printable ASCII character and a valid UTF-8 character
static int is_print(char *text, size_t len, size_t *wlen)
{
    *wlen = utf8_char_len((u_char *) text, len);
    if (*wlen == 1)
	return isprint((u_char) * text);
    return *wlen ? -1 : 0;
}

size_t escape_invalid_utf8(char *dest, char *src, size_t n)
{
    char *d = dest;
    while (n) {
	size_t wlen = utf8_char_len((u_char *) src, n);
	if (wlen) {
	    memcpy(d, src, wlen);
	    d += wlen, src += wlen, n -= wlen;
	} else {
	    d += sprintf(d, "\\%03o", (u_char) * src);
	    src++, n--;
	}
    }
    *d = 0;
    return (size_t) (d - dest);
}

size_t ememcpy(char *dest, char *src, size_t n, size_t remaining)
{
    size_t res = 0;
    size_t wlen;

    while (n && remaining - res > 10) {
	if (*src == '\\') {
	    *dest++ = *src;
	    *dest++ = *src;
	    res += 2;
	    src++, n--;
	} else if (is_print(src, n, &wlen)) {
	    if (wlen > n)
		break;
	    while (wlen > 0) {
		*dest = *src;
		dest++, src++, wlen--, res++, n--;
	    }
	} else {
	    *dest++ = '\\';
	    *dest++ = '0' + (7 & ((*src & 0xff) >> 6));
	    *dest++ = '0' + (7 & ((*src & 0xff) >> 3));
	    *dest++ = '0' + (7 & *src);
	    res += 4;
	    src++, n--;
	}
    }
    return res;
}

char *escape_string(char *in, size_t inlen, char *out, size_t *outlen)
{
    char *v = out;
    size_t outlen_max = *outlen - 4, len = 0;
    for (char *t = in; inlen && len < outlen_max; t++, inlen--) {
	int c = (u_char) *t;
	if (!isprint(c)) {
	    *v++ = '\\';
	    switch (c) {
	    case '\a':
		*v++ = 'a';
		break;
	    case '\b':
		*v++ = 'b';
		break;
	    case '\v':
		*v++ = 'v';
		break;
	    case '\f':
		*v++ = 'f';
		break;
	    case '\n':
		*v++ = 'n';
		break;
	    case '\r':
		*v++ = 'r';
		break;
	    case '\t':
		*v++ = 't';
		break;
	    default:
		*v++ = '0' + ((c >> 6) & 7);
		*v++ = '0' + ((c >> 3) & 7);
		*v++ = '0' + (c & 7);
		len++;
		len++;
	    }
	    len++;
	} else {
	    if (*t == '\\') {
		*v++ = *t;
		len++;
	    }
	    *v++ = *t;
	}
	len++;
    }

    *v = 0;
    *outlen = len;
    return out;
}

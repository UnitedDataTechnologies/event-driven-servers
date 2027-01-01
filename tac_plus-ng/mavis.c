/*
   Copyright (C) 1999-2022 Marc Huber (Marc.Huber@web.de)
   All rights reserved.

   Redistribution and use in source and binary  forms,  with or without
   modification, are permitted provided  that  the following conditions
   are met:

   1. Redistributions of source code  must  retain  the above copyright
      notice, this list of conditions and the following disclaimer.

   2. Redistributions in binary form must reproduce the above copyright
      notice, this list of conditions  and  the following disclaimer in
      the  documentation  and/or  other  materials  provided  with  the
      distribution.

   3. The end-user documentation  included with the redistribution,  if
      any, must include the following acknowledgment:

          This product includes software developed by Marc Huber
	  (Marc.Huber@web.de).

      Alternately,  this  acknowledgment  may  appear  in  the software
      itself, if and wherever such third-party acknowledgments normally
      appear.

   THIS SOFTWARE IS  PROVIDED  ``AS IS''  AND  ANY EXPRESSED OR IMPLIED
   WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF
   MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.
   IN NO EVENT SHALL  ITS  AUTHOR  BE  LIABLE FOR ANY DIRECT, INDIRECT,
   INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING,
   BUT NOT LIMITED  TO,  PROCUREMENT OF  SUBSTITUTE  GOODS OR SERVICES;
   LOSS OF USE,  DATA,  OR PROFITS;  OR  BUSINESS INTERRUPTION) HOWEVER
   CAUSED AND ON ANY THEORY OF LIABILITY,  WHETHER IN CONTRACT,  STRICT
   LIABILITY,  OR TORT  (INCLUDING NEGLIGENCE OR OTHERWISE)  ARISING IN
   ANY WAY OUT OF THE  USE  OF  THIS  SOFTWARE,  EVEN IF ADVISED OF THE
   POSSIBILITY OF SUCH DAMAGE.
 */

#include "headers.h"
#include "misc/md5crypt.h"
#include <utime.h>

static const char rcsid[] __attribute__((used)) = "$Id$";

struct mavis_chpw_request {
    tac_session *session;
    mavis_ctx *mcx;
    str_t username;
    struct mavis_chpw_request *next;
    struct mavis_chpw_request **prev;
    int uncertain;
};

// for all realms: a password change concerns the user name, not one realm
static struct mavis_chpw_request *mavis_chpw_requests = NULL;

static void mavis_lookup_final(tac_session *, av_ctx *);
static void mavis_chpw_request_free(struct mavis_chpw_request *);
static void dump_av_pairs(tac_session * session, av_ctx * avc, char *what);

static void mavis_unlink_user_request(tac_session *session)
{
    struct mavis_data *data = session->mavis_data;
    if (data->prev) {
	*data->prev = data->next;
	if (data->next)
	    data->next->mavis_data->prev = data->prev;
	data->prev = NULL;
	data->next = NULL;
    }
}

// an endpoint with the name of the user has no password: its requests stay valid
static void mavis_mark_user_requests_stale(tac_realm *r, const str_t *username)
{
    for (tac_session *s = r->mavis_user_requests; s; s = s->mavis_data->next)
	if (!s->is_callcheck && s->username.len == username->len && !memcmp(s->username.txt, username->txt, username->len))
	    s->mavis_data->stale = 1;
}

// the answers of each module that can answer for the realm: its own and the modules of its parent realms
static void mavis_expire_user(tac_realm *r, const str_t *username)
{
    for (tac_realm * b = r; b; b = b->parent) {
	tac_user *u = lookup_cached(r->usertable, username, b->mcx);
	if (u)
	    u->dynamic = 1;
    }
}

// The password of the user can change in the backend: older answers and cached entries of all realms are not valid.
static void mavis_forget_user(tac_realm *r, const str_t *username)
{
    mavis_mark_user_requests_stale(r, username);
    mavis_expire_user(r, username);
    if (r->realms)
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    mavis_forget_user(RB_payload(rbn, tac_realm *), username);
}

static int mavis_realm_caches(tac_realm *r)
{
    if (r->caching_period)
	return 1;
    if (r->realms)
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    if (mavis_realm_caches(RB_payload(rbn, tac_realm *)))
		return 1;
    return 0;
}

void mavis_session_cancel(tac_session *session)
{
    if (!strcmp(session->mavis_data->mavistype, AV_V_TACTYPE_CHPW)) {
	struct mavis_chpw_request *request = session->mavis_data->chpw_request;
	mavis_forget_user(config.default_realm, &session->username);
	mavis_unlink_user_request(session);
	session->mavis_data->chpw_request = NULL;
	// A queued change does not go to the backend. A sent change can finish after the session ends, without a new copy.
	if (mavis_unqueue(request->mcx, request) == MAVIS_FINAL)
	    mavis_chpw_request_free(request);
	else
	    request->session = NULL;
	return;
    }
    mavis_unlink_user_request(session);
    mavis_cancel(session->mavis_data->mcx, session);
}

static void mavis_parse_error(tac_session *session)
{
    session->mavisauth_res = S_deny;
    session->bad_backend_data = 1;
    static struct log_item *li_mavis_parse_error = NULL;
    if (!li_mavis_parse_error)
	li_mavis_parse_error = parse_log_format_inline(session->ctx->host->user_messages[UM_MAVIS_PARSE_ERROR], __FILE__, __LINE__);
    session->user_msg.txt = eval_log_format(session, session->ctx, NULL, li_mavis_parse_error, io_now.tv_sec, &session->user_msg.len);
}

static int profile_lists[] = { AV_A_TACMEMBER, AV_A_SSHKEY, AV_A_SSHKEYHASH, AV_A_SSHKEYID, -1 };

// The RESULT of an answer to the current request of the session, or NULL
static char *mavis_answer_result(tac_session *session, av_ctx *avc, char *username)
{
    char *t;
    if ((t = av_get(avc, AV_A_TYPE)) && !strcmp(t, AV_V_TYPE_TACPLUS) &&	//
	(t = av_get(avc, AV_A_TACTYPE)) && !strcmp(t, session->mavis_data->mavistype) &&	//
	(t = av_get(avc, AV_A_USER)) && !strcmp(t, username) &&	//
	(t = av_get(avc, AV_A_TIMESTAMP)) && (atoi(t) == session->session_id))
	return av_get(avc, AV_A_RESULT);
    return NULL;
}

// A malformed list reaches no user, script or log format: an ERR answer stays a backend error that the session does not keep (1), another answer is a FAIL (-1)
static int mavis_lists_malformed(tac_session *session, av_ctx *avc)
{
    int a = av_lists_check(avc);
    // the values that go to the profile parser: all of them fit, before the parser takes the first one
    for (int i = 0; a < 0 && profile_lists[i] > -1; i++)
	if (av_get(avc, profile_lists[i]) && parse_user_profile_list_check(av_get(avc, profile_lists[i])))
	    a = profile_lists[i];
    if (a < 0)
	return 0;
    char *result = mavis_answer_result(session, avc, session->username.txt);
    if (result && !strcmp(result, AV_V_RESULT_ERROR)) {
	report(session, LOG_ERR, ~0, "user %s: %s from the backend is malformed, the backend error answer is not kept", session->username.txt, av_char[a].name);
	// only the result: a script of a module can have copied a part of the list to the user response
	av_unset(avc, AV_A_USER_RESPONSE);
	return 1;
    }
    report(session, LOG_ERR, ~0, "user %s: %s from the backend is malformed", session->username.txt, av_char[a].name);
    av_set(avc, AV_A_RESULT, AV_V_RESULT_FAIL);
    mavis_parse_error(session);
    return -1;
}

// the next login of the user asks the backend; the session keeps the user whose profile it can still use
static void mavis_uncache_user(tac_session *session)
{
    mavis_ctx *backend = session_backend(session);
    for (tac_realm * r = session->ctx->realm; r; r = r->parent) {
	rb_tree_t *usertable = session->is_callcheck ? r->endpointtable : r->usertable;
	for (tac_realm * b = r; b; b = b->parent) {
	    tac_user *u = lookup_cached(usertable, &session->username, b->mcx);
	    if (!u)
		continue;
	    // lookup_user() takes a MAVIS user from the session realm and the module of the session only
	    if (r == session->ctx->realm && b->mcx == backend && !session->user_is_session_specific) {
		RB_delete_but_keep_data(usertable, RB_search(usertable, u));
		// in no user table now: the release at the session end frees it
		u->dropped = 1;
		session->user = u;
		hold_session_user(session);
		session->user_is_session_specific = 1;
	    } else
		u->dynamic = 1;
	}
    }
}

static void mavis_switch(tac_session *session, av_ctx *avc, int result)
{
    if (!session->user_is_session_specific)
	session->user = NULL;	/* may be outdated */

    if (result != MAVIS_DEFERRED && result != MAVIS_IGNORE)
	mavis_unlink_user_request(session);

    switch (result) {
    case MAVIS_FINAL:
	session->mavis_pending = 0;
	int malformed = mavis_lists_malformed(session, avc);
	mavis_lookup_final(session, avc);
	if (!session->user_msg.txt) {
	    char *comment = av_get(avc, AV_A_USER_RESPONSE);
	    if (comment) {
		size_t len = strlen(comment);
		session->user_msg.txt = mem_alloc(session->mem, len + 2);
		memcpy(session->user_msg.txt, comment, len);
		if (len && session->user_msg.txt[len - 1] != '\n')
		    session->user_msg.txt[len++] = '\n';
		session->user_msg.len = len;
	    }
	}
	av_free_private(avc);
	// as a cached user, a session-specific user of a realm with a cache period keeps the attributes of its answer
	int keep = session->user && session->user->avc && session->user_is_session_specific && session->user->realm->caching_period;
	// the user keeps the attributes of the answer that made it: these replies only confirm a response
	const char *type = session->mavis_data->mavistype;
	int keep_avc = session->user && session->user->avc
	    && (!strcmp(type, AV_V_TACTYPE_MSCHAP) || !strcmp(type, AV_V_TACTYPE_CHAP) || !strcmp(type, AV_V_TACTYPE_MFA));
	// a CRL answer has no user data
	if (session->user && !malformed && !keep && !keep_avc && strcmp(type, AV_V_TACTYPE_CRL)) {
	    if (session->user->avc)
		av_free(session->user->avc);
	    session->user->avc = avc;
	} else
	    av_free(avc);
	session->mavis_data->mavisfn(session);
	break;
    case MAVIS_TIMEOUT:
	report(session, LOG_INFO_MAVIS, ~0, "auth_mavis: giving up (%s)", session->username.txt);
	io_sched_pop(session->ctx->io, session);
	session->mavis_pending = 0;
	session->mavis_noanswer = 1;
	// the backend can have changed the password, but did not confirm the change
	if (!strcmp(session->mavis_data->mavistype, AV_V_TACTYPE_CHPW)) {
	    mavis_uncache_user(session);
	    session->mavisauth_res = S_deny;
	}
	av_free(avc);
	session->mavis_data->mavisfn(session);
	break;
    case MAVIS_DEFERRED:
	session->mavis_pending = 1;
    case MAVIS_IGNORE:
	break;
    default:
	session->mavis_pending = 0;
	av_free(avc);
	session->mavis_data->mavisfn(session);
    }
}

static void mavis_callback(void *ctx)
{
    tac_session *session = ctx;
    av_ctx *avc = NULL;
    int rc = mavis_recv(session->mavis_data->mcx, &avc, session);
    mavis_switch(session, avc, rc);
}

static void mavis_chpw_request_free(struct mavis_chpw_request *request)
{
    *request->prev = request->next;
    if (request->next)
	request->next->prev = request->prev;
    free(request->username.txt);
    free(request);
}

static int mavis_chpw_pending(const str_t *username)
{
    for (struct mavis_chpw_request *request = mavis_chpw_requests; request; request = request->next)
	if (request->username.len == username->len && !memcmp(request->username.txt, username->txt, username->len))
	    return 1;
    return 0;
}

static void mavis_chpw_request_finish(struct mavis_chpw_request *request, int result)
{
    if (request->session) {
	mavis_unlink_user_request(request->session);
	request->session->mavis_data->chpw_request = NULL;
    }
    mavis_forget_user(config.default_realm, &request->username);
    if (result == MAVIS_TIMEOUT && mavis_realm_caches(config.default_realm)) {
	for (struct mavis_chpw_request *other = mavis_chpw_requests; other; other = other->next)
	    if (other != request && other->uncertain && other->username.len == request->username.len
		&& !memcmp(other->username.txt, request->username.txt, request->username.len)) {
		mavis_chpw_request_free(request);
		return;
	    }
	// The change can still finish. Keep one marker until the worker ends.
	request->session = NULL;
	request->uncertain = 1;
    } else
	mavis_chpw_request_free(request);
}

static void mavis_chpw_callback(void *ctx)
{
    struct mavis_chpw_request *request = ctx;
    av_ctx *avc = NULL;
    int result = mavis_recv(request->mcx, &avc, request);
    if (result == MAVIS_DEFERRED) {
	// a later module has the change now: after the session ends, it does not queue it or send a new copy
	if (request->session || mavis_unqueue(request->mcx, request) != MAVIS_FINAL)
	    return;
	// an earlier module can have made the change: the record ends as for an answer
	result = MAVIS_DOWN;
    }
    if (result == MAVIS_IGNORE)
	result = MAVIS_DOWN;
    tac_session *session = request->session;
    mavis_chpw_request_finish(request, result);
    report(session, LOG_DEBUG, DEBUG_MAVIS_FLAG, "CHPW records pending: %s", mavis_chpw_requests ? "yes" : "no");
    if (session)
	mavis_switch(session, avc, result);
    else
	av_free(avc);
}

void dump_hex_mschap(u_char *data, size_t data_len, char **buf)
{
    char *hex = "0123456789ABCDEF";
    for (size_t i = 0; i < data_len; i++) {
	*(*buf)++ = hex[data[i] >> 4];
	*(*buf)++ = hex[data[i] & 15];
    }
}

#ifdef WITH_SSL
static void set_tls_data(av_ctx *avc, struct tls_data *tls_data);
#endif

// 65507 bytes (one UDP datagram over IPv4), less 8 bytes of blowfish padding and 28 bytes of the SERIAL from mavis_send()
#define MAVIS_REQUEST_MAX 65471

// a request with certificate data that does not fit gets no module, as when no module sends it (MAVIS_IGNORE)
static int mavis_send_fitting(mavis_ctx *mcx, av_ctx **avc, tac_session *session, const char *what, const char *name)
{
    size_t len = av_array_to_char_len(*avc);
    if (av_get(*avc, AV_A_CERTDATA) && len > MAVIS_REQUEST_MAX) {
	report(session, LOG_INFO, ~0, "MAVIS request for %s %s too long (%zu bytes)", what, name, len);
	return MAVIS_IGNORE;
    }
    return mavis_send(mcx, avc);
}

void mavis_lookup(tac_session *session, void (*f)(tac_session *), const char *const type, enum pw_ix pw_ix)
{
    if (session->ctx->ended)	// a caller on the stack: no request and no continuation for an ended connection
	return;
    mavis_ctx *mcx = session_backend(session);

    if (!mcx) {
	f(session);
	return;
    }

    if (session->mavis_pending)
	return;

    if (session->username_rewrite_error) {	// before the bad_backend_data check: a rewrite error sets both flags
	report(session, LOG_ERR, ~0, "username '%s' not rewritten, no MAVIS request", session->username.txt);
	f(session);
	return;
    }

    // the session fails, so a query cannot change its result, but a CHPW can change the password at the backend
    if (session->bad_backend_data) {
	report(session, LOG_ERR, ~0, "user %s: malformed backend data, no MAVIS query", session->username.txt);
	f(session);
	return;
    }

    if (((session->is_callcheck ? session->ctx->realm->mavis_endpointdb : session->ctx->realm->mavis_userdb) != TRISTATE_YES) && !session->user) {
	f(session);
	return;
    }

    if (session->ctx->realm->mavis_user_acl) {
	enum token token = eval_tac_acl(session, session->ctx->realm->mavis_user_acl, S_realm);
	if (token != S_permit) {
	    report(session, LOG_ERR, ~0, "username '%s' looks bogus", session->username.txt);
	    f(session);
	    return;
	}
    }

    // A CHAP or MS-CHAP reply only confirms the response: the session keeps its user, also if the cache drops it.
    if ((!strcmp(type, AV_V_TACTYPE_CHAP) || !strcmp(type, AV_V_TACTYPE_MSCHAP)) && session->user && session->user->dynamic
	&& session->user->key.name.len == session->username.len && !strcmp(session->user->key.name.txt, session->username.txt))
	session->user_is_session_specific = 1;
    // An MFA reply confirms the user that passed the first step, also after a rewrite of the user name.
    if (!strcmp(type, AV_V_TACTYPE_MFA) && session->user && session->user->dynamic)
	session->user_is_session_specific = 1;

    report(session, LOG_INFO_MAVIS, ~0, "looking for user %s in MAVIS backend", session->username.txt);

    if (!session->mavis_data)
	session->mavis_data = mem_alloc(session->mem, sizeof(struct mavis_data));

    // the module of this request: the answer, a cancel and the cache entry use it
    session->mavis_data->mcx = mcx;
    session->mavis_data->mavisfn = f;
    session->mavis_data->mavistype = type;
    session->mavis_data->pw_ix = pw_ix;
    session->mavis_data->start = io_now;
    session->mavis_data->stale = 0;

    struct mavis_chpw_request *request = NULL;
    if (!strcmp(type, AV_V_TACTYPE_CHPW)) {
	request = Xcalloc(1, sizeof(*request));
	request->session = session;
	request->mcx = mcx;
	str_set(&request->username, Xstrdup(session->username.txt), session->username.len);
	request->prev = &mavis_chpw_requests;
	request->next = mavis_chpw_requests;
	if (request->next)
	    request->next->prev = &request->next;
	mavis_chpw_requests = request;
	session->mavis_data->chpw_request = request;
	mavis_forget_user(config.default_realm, &session->username);
    }
    av_ctx *avc = request ? av_new((void *) mavis_chpw_callback, request) : av_new((void *) mavis_callback, session);
    av_set(avc, AV_A_TYPE, AV_V_TYPE_TACPLUS);
    av_set(avc, AV_A_USER, session->username.txt);
    av_setf(avc, AV_A_TIMESTAMP, "%d", session->session_id);
    av_set(avc, AV_A_TACTYPE, (char *) type);
    av_set(avc, AV_A_SERVERIP, session->ctx->device_addr_ascii.txt);
    if (session->passwd_changeable)
	av_set(avc, AV_A_CALLER_CAP, ":chpw:");
    if (session->nac_addr_valid)
	av_set(avc, AV_A_IPADDR, session->nac_addr_ascii.txt);
    if (session->ctx->realm->name.txt)
	av_set(avc, AV_A_REALM, session->ctx->realm->name.txt);

    if (strcmp(type, AV_V_TACTYPE_INFO)) {
	if (session->password)
	    av_set(avc, AV_A_PASSWORD, session->password);
	if (session->password_new)
	    av_set(avc, AV_A_PASSWORD_NEW, session->password_new);
    }

    if (!strcmp(type, AV_V_TACTYPE_CHAP)) {
	if (session->chap.challenge_len && session->chap.response_len) {
	    char buf[((session->chap.challenge_len + session->chap.response_len) << 1) + 5];
	    char *b = buf;
	    if (!strcmp(type, AV_V_TACTYPE_CHAP)) {
		dump_hex_mschap(&session->chap.pppid, 1, &b);
		*b++ = ' ';
	    }
	    dump_hex_mschap(session->chap.challenge, session->chap.challenge_len, &b);
	    *b++ = ' ';
	    dump_hex_mschap(session->chap.response, session->chap.response_len, &b);
	    *b = 0;
	    av_set(avc, AV_A_CHALLENGE, buf);
	}
    }

    if (!strcmp(type, AV_V_TACTYPE_MSCHAP)) {
	if (session->mschap.challenge_len && session->mschap.nt_response) {
#ifndef MSCHAP_NT_RESPONSE_LEN
#define MSCHAP_NT_RESPONSE_LEN 24
#endif
	    char buf[((session->mschap.challenge_len + MSCHAP_NT_RESPONSE_LEN) << 1) + 5];
	    char *b = buf;
	    dump_hex_mschap(session->mschap.challenge, session->mschap.challenge_len, &b);
	    *b++ = ' ';
	    dump_hex_mschap(session->mschap.nt_response, MSCHAP_NT_RESPONSE_LEN, &b);
	    *b = 0;
	    av_set(avc, AV_A_CHALLENGE, buf);
	}
    }

#if defined(WITH_SSL)
    if (session->tls_data)
	set_tls_data(avc, session->tls_data);
#endif

    if (!session->ctx->realm->caching_period && !strcmp(type, AV_V_TACTYPE_INFO) && session->author_data) {
	struct author_data *data = session->author_data;
	int len = 0, cnt = data->in_cnt - 1;
	size_t arglen[data->in_cnt + 1];
	for (int i = 0; i < data->in_cnt; i++) {
	    arglen[i] = strlen(data->in_args[i]);
	    len += arglen[i] + 1;
	}
	char args[len + 1];
	char *p = args;
	for (int i = 0; i <= cnt; i++) {
	    memcpy(p, data->in_args[i], arglen[i]);
	    p += arglen[i];
	    *p++ = (i == cnt) ? 0 : '\n';
	}
	av_set(avc, AV_A_ARGS, args);
    }

    int custom_attrs[4] = { AV_A_CUSTOM_0, AV_A_CUSTOM_1, AV_A_CUSTOM_2, AV_A_CUSTOM_3 };

    session->eval_log_raw = 1;
    for (int i = 0; i < 4; i++)
	if (session->mavis_custom_attr[i])
	    av_set(avc, custom_attrs[i], session->mavis_custom_attr[i]);
	else if (session->ctx->realm->mavis_custom_attr[i])
	    av_set(avc, custom_attrs[i], eval_log_format(session, session->ctx, NULL, session->ctx->realm->mavis_custom_attr[i], io_now.tv_sec, NULL));
    session->eval_log_raw = 0;

    dump_av_pairs(session, avc, ">>> sent user");
    int result = mavis_send_fitting(mcx, &avc, session, "user", session->username.txt);
    // MAVIS_IGNORE: no module sent the request, so no answer comes
    if (result == MAVIS_IGNORE) {
	// no answer, so no permit: also not from a password in the cache
	session->mavisauth_res = S_deny;
	session->mavis_noanswer = 1;
	result = MAVIS_DOWN;
    }

    switch (result) {
    case MAVIS_DEFERRED:
	session->mavis_pending = 1;
	if (session->ctx->realm->caching_period) {
	    struct mavis_data *data = session->mavis_data;
	    tac_realm *sr = session->ctx->realm;
	    data->prev = &sr->mavis_user_requests;
	    data->next = sr->mavis_user_requests;
	    if (data->next)
		data->next->mavis_data->prev = &data->next;
	    sr->mavis_user_requests = session;
	}
	break;
    default:
	if (request)
	    mavis_chpw_request_finish(request, result);
	mavis_switch(session, avc, result);
    }
}

static int parse_user_profile_multi(av_ctx *avc, struct sym *sym, tac_user *u, enum token token, int attribute)
{
    char *a = av_get(avc, attribute);
    return a ? parse_user_profile_list(sym, u, token, a, strlen(a)) : 0;
}

static inline int parse_user_profile_single(av_ctx *avc, struct sym *sym, tac_user *u, char *format, int attribute)
{
    char *a = av_get(avc, attribute);
    if (a)
	return parse_user_profile_fmt(sym, u, format, (int) strlen(a), a);
    return 0;
}

static int mavis_reply_profile_inactive(tac_session *session, av_ctx *avc)
{
    char *profile = av_get(avc, AV_A_TACPROFILE);
    if (!profile)
	return 0;
    tac_user reply = {.realm = session->ctx->realm };
    struct sym sym = {.filename = session->username.txt,.line = 1,.flag_prohibit_include = 1,.flag_prohibit_envvar = 1,
	.regex_budget = REGEX_POSIX_BUDGET };
    if (parse_user_profile_validity(&sym, &reply, av_get(avc, AV_A_TACMEMBER), profile)) {
	mavis_parse_error(session);
	return -1;
    }
    return (reply.valid_from && reply.valid_from > io_now.tv_sec)
	|| (reply.valid_until && reply.valid_until <= io_now.tv_sec);
}

static __inline__ long long timediff(struct timeval *start)
{
    return (io_now.tv_sec - start->tv_sec) * 1000 + (io_now.tv_usec - start->tv_usec) / 1000;
}

static void dump_av_pairs(tac_session *session, av_ctx *avc, char *what)
{
    if (common_data.debug & (DEBUG_MAVIS_FLAG | DEBUG_TACTRACE_FLAG)) {
	int show[] = { AV_A_USER, AV_A_DN, AV_A_TACMEMBER, AV_A_MEMBEROF, AV_A_USER_RESPONSE, AV_A_SERVERIP,
	    AV_A_IPADDR, AV_A_REALM, AV_A_TACPROFILE, AV_A_SSHKEY, AV_A_SSHKEYHASH, AV_A_SSHKEYID, AV_A_PATH,
	    AV_A_UID, AV_A_GID, AV_A_HOME, AV_A_ROOT, AV_A_SHELL, AV_A_GIDS, AV_A_PASSWORD_MUSTCHANGE, AV_A_ARGS,
	    AV_A_RARGS, AV_A_VERDICT, AV_A_IDENTITY_SOURCE, AV_A_CUSTOM_0, AV_A_CUSTOM_1, AV_A_CUSTOM_2, AV_A_CUSTOM_3,
	    AV_A_CERTSUBJ, AV_A_CERTDATA, AV_A_COMMENT, AV_A_CHALLENGE, -1
	};
	report(session, LOG_DEBUG, ~0, "%s av pairs:", what);
	for (int i = 0; show[i] > -1; i++)
	    if (avc->arr[show[i]])
		report_string(session, LOG_DEBUG, DEBUG_MAVIS_FLAG | DEBUG_TACTRACE_FLAG, av_char[show[i]].name, avc->arr[show[i]],
			      strlen(avc->arr[show[i]]));
    }
}

// a back-end ERROR starts the failure period (authentication fallback)
static void mavis_backend_failed(tac_session *session, tac_realm *r)
{
    if (session->ctx->realm->backend_failure_file) {
	if (utime(session->ctx->realm->backend_failure_file, NULL)) {
	    int fd = open(session->ctx->realm->backend_failure_file, O_WRONLY | O_CREAT | O_EXCL, 0644);
	    if (fd > -1)
		close(fd);
	}
    }
    r->last_backend_failure = io_now.tv_sec;
}

// the answer to a CRL request: only OK to a sent request gives CERT_CHECK_OK (result NULL: no valid answer)
static void mavis_cert_check_answer(enum cert_check *state, const char *result)
{
    *state = (*state == CERT_CHECK_SENT && result && !strcmp(result, AV_V_RESULT_OK)) ? CERT_CHECK_OK : CERT_CHECK_FAILED;
}

static void mavis_lookup_final(tac_session *session, av_ctx *avc)
{
    char *t, *result = NULL;
    tac_realm *r = session->ctx->realm;
    rb_tree_t **usertable = session->is_callcheck ? &r->endpointtable : &r->usertable;

    session->mavisauth_res = S_unknown;

    char aggregate[13];
    str_t username;
    if (session->is_callcheck && check_endpoint_aggregate(session->ctx->realm, session->username.txt, session->username.len, aggregate)) {
	username.txt = aggregate;
	username.len = sizeof(aggregate) - 1;;
    } else
	username = session->username;

    dump_av_pairs(session, avc, "<<< received user");
    // the request has the MAC of the station, the base MAC of an aggregate is the cache key only
    result = mavis_answer_result(session, avc, session->username.txt);

    const char *type = session->mavis_data->mavistype;
    int is_info = !strcmp(type, AV_V_TACTYPE_INFO);
    int is_auth = !strcmp(type, AV_V_TACTYPE_AUTH);
    int is_chpw = !strcmp(type, AV_V_TACTYPE_CHPW);
    int is_mschap = !strcmp(type, AV_V_TACTYPE_MSCHAP);
    int is_chap = !strcmp(type, AV_V_TACTYPE_CHAP);
    int is_chal = !strcmp(type, AV_V_TACTYPE_CHAL);
    int is_mfa = !strcmp(type, AV_V_TACTYPE_MFA);
    int is_mab = !strcmp(type, AV_V_TACTYPE_MAB);
    int is_crl = !strcmp(type, AV_V_TACTYPE_CRL);
    // crl backend = mavis: only an OK answer to the CRL request approves the certificate; the answer does not change the user
    if (is_crl) {
	mavis_cert_check_answer(&session->cert_check, result);
	session->mavis_latency = timediff(&session->mavis_data->start);
	report(session, LOG_INFO_MAVIS, ~0, "certificate check for user %s: %s [%lu ms]", session->username.txt, result ? result : "no result",
	       session->mavis_latency);
	if (result && !strcmp(result, AV_V_RESULT_ERROR)) {
	    session->mavisauth_res = S_error;	// the log hint of eap_authorize()
	    mavis_backend_failed(session, r);
	}
	return;
    }
    // only an ACK permits an AUTH request: a cached hash of another login type must not decide it
    if (is_auth)
	session->mavisauth_res = S_deny;
    // an answer for another module than the module of the session does not go into the cache
    int stale = session->mavis_data->stale || !session->backend_set || session->backend != session->mavis_data->mcx;
    // an endpoint has no password to change
    int mustchange = !is_mab && (av_get(avc, AV_A_PASSWORD_MUSTCHANGE) || (session->passwd_mustchange && !is_chpw));
    if (result && !strcmp(result, AV_V_RESULT_OK) && mustchange && !stale)
	mavis_mark_user_requests_stale(session->ctx->realm, &session->username);
    // INFO still supplies the profile. MFA occurs after the password change check.
    if (result && !strcmp(result, AV_V_RESULT_OK) && mustchange && !is_info && (!session->passwd_changeable || is_mfa || !is_chal)) {
	// also for a stale reply, and before a change dialog: a newer cache entry can hold the password that must change;
	// a CHAL answer with a change dialog keeps the INFO user below
	mavis_expire_user(session->ctx->realm, &session->username);
	if (!session->passwd_changeable || is_mfa)
	    result = AV_V_RESULT_FAIL;
    }

    int reply_inactive = 0;
    int made_user = 0;
    if (result && !strcmp(result, AV_V_RESULT_OK) && is_mfa && !session->user_is_session_specific) {
	// only the result: a session without a dynamic user (a configured user) gets no user from the answer
	session->mavisauth_res = S_permit;
    } else if (result && !strcmp(result, AV_V_RESULT_OK)) {
	if (is_mfa)
	    session->mavisauth_res = S_permit;

	tac_user *u = session->is_callcheck ? lookup_endpoint(session) : lookup_user(session);

	if (is_chal) {
	    if (mustchange && !stale && u && u->dynamic) {
		if (!session->user_is_session_specific) {
		    session->user = u;
		    hold_session_user(session);
		    session->user_is_session_specific = 1;
		}
		RB_search_and_delete(r->usertable, u);
	    }
	    session->passwd_oneshot = av_get(avc, AV_A_PASSWORD_ONESHOT) != NULL;
	    session->passwd_mustchange = mustchange;
	    t = av_get(avc, AV_A_PASSWORD_EXPIRY);
	    if (t)
		session->password_expiry = (time_t) strtol(t, NULL, 10);
	    char *chal = av_get(avc, AV_A_CHALLENGE);
	    if (chal)
		session->challenge = mem_strdup(session->mem, chal);
	    else
		session->challenge_not_required = 1;
	    // Without a user, the profile of the answer stays in the session only.
	    if (u || session->user_is_session_specific || r->mavis_userdb != TRISTATE_YES)
		return;
	}

	if (is_chpw && stale && u && u->dynamic) {
	    RB_search_and_delete(r->usertable, u);
	    u = NULL;
	}

	if (session->user_is_session_specific)
	    u = session->user;
	else if (stale && u && u->dynamic)
	    u = NULL;

	// a cached or kept user does not take the account dates of the final reply
	if ((is_mschap || is_chap) && u && u->dynamic) {
	    reply_inactive = mavis_reply_profile_inactive(session, avc);
	    if (reply_inactive < 0)
		return;
	}

	// Use the realm of the configuration for a static user.
	if (u && !u->dynamic)
	    r = u->realm;

	// Keep the profile in the session while a password change is pending.
	int caching_period = r->caching_period;
	if (caching_period && (mustchange || stale || is_chal || (!session->is_callcheck && mavis_chpw_pending(&session->username))))
	    caching_period = 0;
	int use_db = session->is_callcheck ? r->mavis_endpointdb : r->mavis_userdb;
	if ((use_db == TRISTATE_YES) && (!u || u->dynamic)) {
	    char *verdict = av_get(avc, AV_A_VERDICT);
	    if (verdict && !is_chal && !r->caching_period && !strcmp(verdict, AV_V_BOOL_TRUE))
		session->authorized = 1;

	    if (!u || (u->dynamic && (is_info || is_auth || is_chpw || is_mab))) {
		struct sym sym = {.filename = session->username.txt,.line = 1,.flag_prohibit_include = 1,.flag_prohibit_envvar = 1,
		    .regex_budget = REGEX_POSIX_BUDGET };

		// mavis_switch() keeps only a session-specific user, it stays held until the end of the session
		session->user = NULL;

		u = new_user(username.txt, S_mavis, r);
		u->key.backend = session->mavis_data->mcx;
		made_user = 1;
		// a configured user decides, else the cached answer of the module; the answer replaces that cached answer
		tac_user *uf = lookup_static(*usertable, &u->key.name);
		tac_user *cached = stale ? NULL : lookup_cached(*usertable, &u->key.name, u->key.backend);
		if (!uf)
		    uf = cached;
		if (uf && uf->fallback_only) {
		    free_user(u);
		    report(session, LOG_DEBUG, DEBUG_AUTHEN_FLAG, "Not in emergency mode, ignoring user %s", uf->key.name.txt);
		    return;
		}
		if (cached)
		    RB_search_and_delete(*usertable, cached);

		u->dynamic = io_now.tv_sec + caching_period;

		u->is_endpoint = session->is_callcheck;

		// an answer that the daemon refuses adds no group to the realm
		backend_groups_begin();
		if (parse_user_profile_multi(avc, &sym, u, S_ssh_key, AV_A_SSHKEY) ||
		    parse_user_profile_multi(avc, &sym, u, S_ssh_key_hash, AV_A_SSHKEYHASH) ||
		    parse_user_profile_multi(avc, &sym, u, S_ssh_key_id, AV_A_SSHKEYID) ||
		    parse_user_profile_multi(avc, &sym, u, S_member, AV_A_TACMEMBER) ||
		    parse_user_profile_single(avc, &sym, u, "%.*s", AV_A_TACPROFILE)
		    ) {

		    free_user(u);
		    backend_groups_end(0);
		    session->user = NULL;
		    mavis_parse_error(session);
		    return;
		}

		session->user = u;
		hold_session_user(session);

		if (is_auth || is_chpw) {
		    enum pw_ix pw_ix = session->mavis_data->pw_ix;
		    struct pwdat *pwdat = u->passwd[pw_ix];
		    if (pw_ix == PW_PAP && pwdat && pwdat->type == S_login)
			pwdat = u->passwd[PW_LOGIN];
		    if ((pw_ix == PW_PAP || pw_ix == PW_LOGIN) && pwdat && pwdat->type != S_mavis
			&& !(is_chpw && session->passwd_mustchange && pwdat->type == S_clear
			     && session->password_new && !strcmp(pwdat->value, session->password_new))) {
			const char *method = pw_ix == PW_PAP ? "pap" : "login";
			report(session, LOG_ERR, ~0, "profile for user %s conflicts with MAVIS authentication", session->username.txt);
			report(session, LOG_ERR, ~0,
			       "('%s backend = mavis' at realm or global level or "
			       "'password %s = mavis' in the user profile may be required)", method, method);
			free_user(u);
			backend_groups_end(0);
			session->user = NULL;
			session->mavisauth_res = S_deny;
			return;
		    }
		}
		backend_groups_end(1);

		if (caching_period && u->key.backend) {
		    if (!*usertable)
			*usertable = RB_tree_new(compare_cache_key, (void (*)(void *)) free_user);
		    RB_insert(*usertable, u);
		    u->dropped = 0;
		    session->user_is_session_specific = 0;
		} else
		    session->user_is_session_specific = 1;
	    }
	}

	if (u->dynamic) {
	    static uint32_t serial = 1;
	    if (mustchange && !session->user_is_session_specific) {
		session->user = u;
		hold_session_user(session);
		session->user_is_session_specific = 1;
		RB_search_and_delete(*usertable, u);
	    } else if (!session->user_is_session_specific)
		u->dynamic = io_now.tv_sec + caching_period;
	    u->serial = serial;
	    serial += 2;
	}

	if (is_chal)
	    return;

	if (is_chap) {
	    session->mavisauth_res = reply_inactive ? S_deny : S_permit;
	} else if (!strcmp(type, AV_V_TACTYPE_MSCHAP)) {
	    session->mavisauth_res = reply_inactive ? S_deny : S_permit;
	    char *s = av_get(avc, AV_A_PASSWORD);
	    if (s) {
		session->mschap.key_is_hashhash = !strncmp(s, "hashhash:", 9);
		if (session->mschap.key_is_hashhash)
		    s += 9;
	        session->mschap.nt_key = mem_strdup(session->mem, s);
	    }
	}

	session->passwd_mustchange = mustchange;

	t = av_get(avc, AV_A_PASSWORD_EXPIRY);
	if (t)
	    session->password_expiry = (time_t) strtol(t, NULL, 10);

	// a CHAP, MS-CHAP or MFA reply for a kept user only confirms the response
	if (u->dynamic && (made_user || !(is_chap || is_mschap || is_mfa))) {
	    // "mavis authcache" keeps the password of an AUTH or CHPW answer with PASSWORD_ONESHOT
	    int oneshot = av_get(avc, AV_A_PASSWORD_ONESHOT) && !((is_auth || is_chpw) && r->mavis_noauthcache == TRISTATE_NO);
	    u->passwd_oneshot = (r->mavis_noauthcache == TRISTATE_YES) || oneshot || session->passwd_oneshot || mustchange;
	}

	if (is_auth || is_chpw) {
	    session->mavisauth_res = S_permit;
	    // Keep the challenge across attempts so retries cannot cache the response.
	    if (u->dynamic && session->challenge)
		u->chalresp = TRISTATE_YES;
	    int cache_password = r->chalresp != TRISTATE_YES || session->mavis_data->pw_ix != PW_LOGIN || session->challenge_not_required;
	    if (is_chpw && u->passwd[PW_LOGIN]->type != S_mavis)
		cache_password = 0;
	    if (u->dynamic && (TRISTATE_YES != u->chalresp) && session->password && !u->passwd_oneshot && cache_password) {
		char *pass = session->password_new ? session->password_new : session->password;

		// try to hash the password with SHA-512 ...
		char *hash;
	        char salt[21];
		salt[0] = '$';
		salt[1] = '6';
		salt[2] = '$';
		for (int i = 3; i < 19; i++)
		     salt[i] = "./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"[arc4random_uniform(64)];
		salt[19] = '$';
		salt[20] = 0;
		hash = crypt(pass, salt);

		if (!hash || strncmp(hash, "$6$", 3)) {
		    // ... but fall back to MD5 if that doesn't work (libxcrypt gives a failure token, other systems a DES hash).
		    salt[1] = '1';
		    salt[11] = '$';
		    salt[12] = 0;
		    hash = md5crypt(pass, salt);
		}

		size_t hash_len = strlen(hash);
		u->passwd[PW_MAVIS] = mem_alloc(u->mem, sizeof(struct pwdat) + hash_len);
		memcpy(u->passwd[PW_MAVIS]->value, hash, hash_len);
		u->passwd[PW_MAVIS]->value[hash_len] = 0;
		u->passwd[PW_MAVIS]->type = S_crypt;
		u->passwd[session->mavis_data->pw_ix] = u->passwd[PW_MAVIS];
	    }
	}
    } else if (result && !strcmp(result, AV_V_RESULT_ERROR)) {
	session->mavisauth_res = S_error;
	mavis_backend_failed(session, r);
	tac_user *u = lookup_user(session);
	if (u && u->fallback_only) {
	    report(session, LOG_DEBUG, DEBUG_AUTHEN_FLAG, "Entering emergency mode");
	    session->mavisauth_res = S_unknown;
	    av_set(avc, AV_A_USER_RESPONSE, NULL);
	}
    } else if (result && !strcmp(result, AV_V_RESULT_FAIL)) {
	session->mavisauth_res = S_deny;
    }
    if (result) {
	session->mavis_latency = timediff(&session->mavis_data->start);
	report(session, LOG_INFO_MAVIS, ~0, "result for user %s is %s [%lu ms]", session->username.txt, result, session->mavis_latency);
    }
}

static void mavis_ctx_lookup_final(struct context *, av_ctx *);

static void mavis_ctx_switch(struct context *ctx, av_ctx *avc, int result)
{
    if (ctx->dying && result != MAVIS_DEFERRED && result != MAVIS_IGNORE) {	// the connection closes after its output: do not read from the socket again
	ctx->mavis_pending = 0;
	av_free(avc);
	return;
    }
    switch (result) {
    case MAVIS_FINAL:
	ctx->mavis_pending = 0;
	if (av_lists_check(avc) > -1) {
	    report_cfg_error(LOG_ERR, ~0, "host %s: malformed list from the backend", ctx->device_addr_ascii.txt);
	    av_set(avc, AV_A_RESULT, AV_V_RESULT_FAIL);
	}
	mavis_ctx_lookup_final(ctx, avc);
	av_free(avc);
	ctx->mavis_data->mavisfn(ctx);
	break;
    case MAVIS_TIMEOUT:
	// report(session, LOG_INFO_MAVIS, ~0, "auth_mavis: giving up (%s)", session->username);
	io_sched_pop(ctx->io, ctx);
	ctx->mavis_pending = 0;
	av_free(avc);
	ctx->mavis_data->mavisfn(ctx);
	break;
    case MAVIS_DEFERRED:
	ctx->mavis_pending = 1;
    case MAVIS_IGNORE:
	break;
    default:
	ctx->mavis_pending = 0;
	av_free(avc);
	ctx->mavis_data->mavisfn(ctx);
    }
}

// the modules call it as void (*)(void *)
static void mavis_ctx_callback(void *arg)
{
    struct context *ctx = arg;
    av_ctx *avc = NULL;
    int rc = mavis_recv(ctx->mavis_data->mcx, &avc, ctx);
    mavis_ctx_switch(ctx, avc, rc);
}

void dump_hex(u_char *data, size_t data_len, char **buf)
{
    char *b = *buf;
    static const char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < data_len; i++) {
	if (i)
	    *b++ = ':';
	*b++ = hex[data[i] >> 4];
	*b++ = hex[data[i] & 15];
    }
    *buf = b;
}

#ifdef WITH_SSL
static void set_tls_data(av_ctx *avc, struct tls_data *tls_data)
{
    if (tls_data->tls_psk_identity.len) {
	if (memchr(tls_data->tls_psk_identity.txt, '"', tls_data->tls_psk_identity.len))
	    return;		// a quote would end the field
	char t[40 + tls_data->tls_psk_identity.len];
	snprintf(t, 40 + tls_data->tls_psk_identity.len, "pskid=\"%s\"", tls_data->tls_psk_identity.txt);
	av_set(avc, AV_A_CERTDATA, t);
    } else {
	if (tls_data->tls_peer_cert_subject.txt)
	    av_set(avc, AV_A_CERTSUBJ, (char *) tls_data->tls_peer_cert_subject.txt);

#define SAN_PREFIX "san=\""
#define SHA1_PREFIX "sha1=\""
#define SHA256_PREFIX "sha256=\""
#define RPK_PREFIX "rpk=\""
#define ISSUER_PREFIX "issuer=\""
#define SERIAL_PREFIX "serial=\""
#define ISSUERAKI_PREFIX "issueraki=\""
#define CHAIN_PREFIX "chain=\""
#define SEQ_SUFFIX "\","
	size_t len = 1;

	if (tls_data->tls_peer_cert_issuer.txt)
	   len += sizeof(ISSUER_PREFIX) + sizeof(SEQ_SUFFIX) + tls_data->tls_peer_cert_issuer.len;
	if (tls_data->tls_peer_cert_aki.txt)
	    len += sizeof(ISSUERAKI_PREFIX) + sizeof(SEQ_SUFFIX) + tls_data->tls_peer_cert_aki.len;
	if (tls_data->tls_peer_serial.txt)
	    len += sizeof(SERIAL_PREFIX) + sizeof(SEQ_SUFFIX) + tls_data->tls_peer_serial.len;
	if (tls_data->tls_peer_chain.txt)
	    len += sizeof(CHAIN_PREFIX) + sizeof(SEQ_SUFFIX) + tls_data->tls_peer_chain.len;

	for (struct fingerprint * fp = tls_data->fingerprint; fp; fp = fp->next) {
	    if (fp->type == S_tls_peer_cert_sha1) {
		len += sizeof(SHA1_PREFIX) + sizeof(SEQ_SUFFIX) + 3 * SHA_DIGEST_LENGTH;
		continue;
	    }
	    if (fp->type == S_tls_peer_cert_sha256) {
		len += sizeof(SHA256_PREFIX) + sizeof(SEQ_SUFFIX) + 3 * SHA256_DIGEST_LENGTH;
		continue;
	    }
	    if (fp->type == S_tls_peer_cert_rpk) {
		len += sizeof(RPK_PREFIX) + sizeof(SEQ_SUFFIX) + 3 * fp->rpk_len;
		continue;
	    }
	}

        size_t la[tls_data->tls_peer_cert_san_count + 1];
	if (tls_data->tls_peer_cert_san_count) {
	    len += tls_data->tls_peer_cert_san_count * (sizeof(SAN_PREFIX) + sizeof(SEQ_SUFFIX));
	    for (size_t i = 0; i < tls_data->tls_peer_cert_san_count; i++) {
		la[i] = strlen(tls_data->tls_peer_cert_san[i]);
		len += la[i];
	    }
	}

	char t[len];
	char *u = t;

	if (tls_data->tls_peer_cert_san_count) {
	    for (size_t i = 0; i < tls_data->tls_peer_cert_san_count; i++) {
		if (memchr(tls_data->tls_peer_cert_san[i], '"', la[i]))
		    continue;	// a quote would end the field: the back-end could read a part of the value as another field
		memcpy(u, SAN_PREFIX, sizeof(SAN_PREFIX) - 1);
		u += sizeof(SAN_PREFIX) - 1;
		memcpy(u, tls_data->tls_peer_cert_san[i], la[i]);
		u += la[i];
		memcpy(u, SEQ_SUFFIX, sizeof(SEQ_SUFFIX) - 1);
		u += sizeof(SEQ_SUFFIX) - 1;
	    }
	}

	if (tls_data->tls_peer_cert_issuer.txt && !memchr(tls_data->tls_peer_cert_issuer.txt, '"', tls_data->tls_peer_cert_issuer.len)) {
	    memcpy(u, ISSUER_PREFIX, sizeof(ISSUER_PREFIX) - 1);
	    u += sizeof(ISSUER_PREFIX) - 1;
	    memcpy(u, tls_data->tls_peer_cert_issuer.txt, tls_data->tls_peer_cert_issuer.len);
	    u += tls_data->tls_peer_cert_issuer.len;
	    memcpy(u, SEQ_SUFFIX, sizeof(SEQ_SUFFIX) - 1);
	    u += sizeof(SEQ_SUFFIX) - 1;
	}

	if (tls_data->tls_peer_cert_aki.txt) {
	    memcpy(u, ISSUERAKI_PREFIX, sizeof(ISSUERAKI_PREFIX) - 1);
	    u += sizeof(ISSUERAKI_PREFIX) - 1;
	    memcpy(u, tls_data->tls_peer_cert_aki.txt, tls_data->tls_peer_cert_aki.len);
	    u += tls_data->tls_peer_cert_aki.len;
	    memcpy(u, SEQ_SUFFIX, sizeof(SEQ_SUFFIX) - 1);
	    u += sizeof(SEQ_SUFFIX) - 1;
	}

	if (tls_data->tls_peer_serial.txt) {
	    memcpy(u, SERIAL_PREFIX, sizeof(SERIAL_PREFIX) - 1);
	    u += sizeof(SERIAL_PREFIX) - 1;
	    memcpy(u, tls_data->tls_peer_serial.txt, tls_data->tls_peer_serial.len);
	    u += tls_data->tls_peer_serial.len;
	    memcpy(u, SEQ_SUFFIX, sizeof(SEQ_SUFFIX) - 1);
	    u += sizeof(SEQ_SUFFIX) - 1;
	}

	if (tls_data->tls_peer_chain.txt) {
	    memcpy(u, CHAIN_PREFIX, sizeof(CHAIN_PREFIX) - 1);
	    u += sizeof(CHAIN_PREFIX) - 1;
	    memcpy(u, tls_data->tls_peer_chain.txt, tls_data->tls_peer_chain.len);
	    u += tls_data->tls_peer_chain.len;
	    memcpy(u, SEQ_SUFFIX, sizeof(SEQ_SUFFIX) - 1);
	    u += sizeof(SEQ_SUFFIX) - 1;
	}

	for (struct fingerprint * fp = tls_data->fingerprint; fp; fp = fp->next) {
	    if (fp->type == S_tls_peer_cert_sha1) {
		memcpy(u, SHA1_PREFIX, sizeof(SHA1_PREFIX) - 1);
		u += sizeof(SHA1_PREFIX) - 1;
		dump_hex(fp->hash, SHA_DIGEST_LENGTH, &u);
		memcpy(u, SEQ_SUFFIX, sizeof(SEQ_SUFFIX) - 1);
		u += sizeof(SEQ_SUFFIX) - 1;
		continue;
	    }
	    if (fp->type == S_tls_peer_cert_sha256) {
		memcpy(u, SHA256_PREFIX, sizeof(SHA256_PREFIX) - 1);
		u += sizeof(SHA256_PREFIX) - 1;
		dump_hex(fp->hash, SHA256_DIGEST_LENGTH, &u);
		memcpy(u, SEQ_SUFFIX, sizeof(SEQ_SUFFIX) - 1);
		u += sizeof(SEQ_SUFFIX) - 1;
		continue;
	    }
	    if (fp->type == S_tls_peer_cert_rpk) {
		memcpy(u, RPK_PREFIX, sizeof(RPK_PREFIX) - 1);
		u += sizeof(RPK_PREFIX) - 1;
		dump_hex(fp->rpk, fp->rpk_len, &u);
		memcpy(u, SEQ_SUFFIX, sizeof(SEQ_SUFFIX) - 1);
		u += sizeof(SEQ_SUFFIX) - 1;
		continue;
	    }
	}
	if (u > t) {	// no CERTDATA without a field
	    *--u = 0;	// trailing comma
	    av_set(avc, AV_A_CERTDATA, t);
	}
    }
}
#endif

void mavis_ctx_lookup(struct context *ctx, void (*f)(struct context *), const char *const type)
{
    if (ctx->ended)
	return;
    tac_session session = {.ctx = ctx };
    mavis_ctx *mcx = NULL;
    if (ctx->mavis_data)
	mcx = ctx->mavis_data->mcx;
    else			// no mavis backend acl: a host lookup has no user data to evaluate
	for (tac_realm * r = ctx->realm; r && !mcx; r = r->parent)
	    mcx = r->mcx;

    if (!mcx) {
	f(ctx);
	return;
    }
    if (ctx->mavis_pending)
	return;

    report(&session, LOG_INFO_MAVIS, ~0, "looking for host %s in MAVIS backend", ctx->device_addr_ascii.txt);

    if (!ctx->mavis_data) {
	ctx->mavis_data = mem_alloc(ctx->mem, sizeof(struct mavis_data));
	ctx->mavis_data->mcx = mcx;
    }

    ctx->mavis_data->mavisfn = f;
    ctx->mavis_data->mavistype = type;
    ctx->mavis_data->start = io_now;

    av_ctx *avc = av_new((void *) mavis_ctx_callback, (void *) ctx);
    av_set(avc, AV_A_TYPE, AV_V_TYPE_TACPLUS);
    av_set(avc, AV_A_USER, ctx->device_addr_ascii.txt);
    av_set(avc, AV_A_TACTYPE, (char *) type);	// HOST or CRL
    av_set(avc, AV_A_REALM, ctx->realm->name.txt);

#if defined(WITH_SSL)
    if (ctx->tls && ctx->tls_data)
	set_tls_data(avc, ctx->tls_data);
#endif

    dump_av_pairs(&session, avc, ">>> sent host");
    // only an ACK of this HOST lookup permits: no answer refuses the device, also after a permit of an earlier lookup
    if (strcmp(type, AV_V_TACTYPE_CRL))	// a CRL answer does not change the device
	ctx->mavis_result = S_deny;
    int result = mavis_send_fitting(mcx, &avc, &session, "host", ctx->device_addr_ascii.txt);
    // MAVIS_IGNORE: no module sent the request, so no answer comes; the device is refused
    if (result == MAVIS_IGNORE) {
	ctx->mavis_result = S_deny;
	result = MAVIS_DOWN;
    }
    switch (result) {
    case MAVIS_DEFERRED:
	ctx->mavis_pending = 1;
	break;
    default:
	mavis_ctx_switch(ctx, avc, result);
    }
}

static void mavis_ctx_lookup_final(struct context *ctx, av_ctx *avc)
{
    char *t, *result = NULL;
    tac_session session = {.ctx = ctx };
    dump_av_pairs(&session, avc, "<<< received host");
    const char *type = ctx->mavis_data->mavistype;
    int valid = (t = av_get(avc, AV_A_TYPE)) && !strcmp(t, AV_V_TYPE_TACPLUS) &&		//
	(t = av_get(avc, AV_A_TACTYPE)) && !strcmp(t, type) &&				//
	(t = av_get(avc, AV_A_USER)) && !strcmp(t, ctx->device_addr_ascii.txt) &&	//
	(result = av_get(avc, AV_A_RESULT));
    // crl backend = mavis: only an OK answer to the CRL request approves the certificate; the answer does not change the device
    if (!strcmp(type, AV_V_TACTYPE_CRL)) {
	mavis_cert_check_answer(&ctx->cert_check, valid ? result : NULL);
	if (valid && !strcmp(result, AV_V_RESULT_ERROR))
	    mavis_backend_failed(&session, ctx->realm);
	ctx->mavis_latency = timediff(&ctx->mavis_data->start);
	report(&session, LOG_INFO_MAVIS, ~0, "certificate check for host %s: %s [%lu ms]", ctx->device_addr_ascii.txt, valid ? result : "no result",
	       ctx->mavis_latency);
	return;
    }
    if (valid && !strcmp(result, AV_V_RESULT_OK)) {

	char *profile = av_get(avc, AV_A_TACPROFILE);
	if (profile) {
	    tac_host *h = mem_alloc(ctx->mem, sizeof(tac_host));
	    h->mem = ctx->mem;
	    init_host(h, ctx->host, ctx->realm, 0);

	    struct sym sym = {.filename = ctx->device_addr_ascii.txt,.line = 1,.flag_prohibit_include = 1,.flag_prohibit_envvar = 1,
		.regex_budget = REGEX_POSIX_BUDGET };
	    sym.in = sym.tin = profile;
	    sym.len = sym.tlen = strlen(profile);
	    if (!parse_host_profile(&sym, ctx->realm, h)) {
		if (!h->name.txt)
		    h->name = ctx->host->name;
		complete_host(h);
		ctx->host = h;
		ctx->mavis_result = S_permit;
	    }
	} else
	    ctx->mavis_result = S_permit;
    }
    if (result) {
	ctx->mavis_latency = timediff(&ctx->mavis_data->start);
	report(&session, LOG_INFO_MAVIS, ~0, "result for host %s is %s [%lu ms]", ctx->device_addr_ascii.txt, result, ctx->mavis_latency);
    }
}

static void mavis_dacl_lookup_final(tac_session *, av_ctx *);

static void mavis_dacl_switch(tac_session *session, av_ctx *avc, int result)
{
    switch (result) {
    case MAVIS_FINAL:
	session->mavis_pending = 0;
	int malformed = mavis_lists_malformed(session, avc);
	if (malformed < 0) {
	    av_free(avc);
	    session->mavis_data->mavisfn(session);
	    break;
	}
	mavis_dacl_lookup_final(session, avc);
	av_free_private(avc);
	if (session->user && !malformed) {
	    if (session->user->avc)
		av_free(session->user->avc);
	    session->user->avc = avc;
	} else
	    av_free(avc);
	session->mavis_data->mavisfn(session);
	break;
    case MAVIS_TIMEOUT:
	report(session, LOG_INFO_MAVIS, ~0, "auth_mavis: giving up (%s)", session->username.txt);
	io_sched_pop(session->ctx->io, session);
	session->mavis_pending = 0;
	av_free(avc);
	session->mavis_data->mavisfn(session);
	break;
    case MAVIS_DEFERRED:
	session->mavis_pending = 1;
    case MAVIS_IGNORE:
	break;
    default:
	session->mavis_pending = 0;
	av_free(avc);
	session->mavis_data->mavisfn(session);
    }
}

// the modules call it as void (*)(void *)
static void mavis_dacl_callback(void *arg)
{
    tac_session *session = arg;
    av_ctx *avc = NULL;
    int rc = mavis_recv(session->mavis_data->mcx, &avc, session);
    mavis_dacl_switch(session, avc, rc);
}

void mavis_dacl_lookup(tac_session *session, void (*f)(tac_session *), const char *const type)
{
    if (session->ctx->ended)
	return;
    mavis_ctx *mcx = session_backend(session);

    if (!mcx) {
	f(session);
	return;
    }

    if (session->mavis_pending)
	return;

    if ((session->ctx->realm->mavis_userdb != TRISTATE_YES) && !session->user) {
	f(session);
	return;
    }

    if (session->username_rewrite_error) {
	report(session, LOG_ERR, ~0, "username '%s' not rewritten, no MAVIS request", session->username.txt);
	f(session);
	return;
    }

    report(session, LOG_INFO_MAVIS, ~0, "looking for dacl %s in MAVIS backend", session->username.txt);

    if (!session->mavis_data)
	session->mavis_data = mem_alloc(session->mem, sizeof(struct mavis_data));

    session->mavis_data->mcx = mcx;
    session->mavis_data->mavisfn = f;
    session->mavis_data->mavistype = type;
    session->mavis_data->start = io_now;

    av_ctx *avc = av_new((void *) mavis_dacl_callback, (void *) session);
    av_set(avc, AV_A_TYPE, AV_V_TYPE_TACPLUS);
    av_set(avc, AV_A_USER, session->username.txt);
    av_setf(avc, AV_A_TIMESTAMP, "%d", session->session_id);
    av_set(avc, AV_A_TACTYPE, (char *) type);
    if (session->ctx->realm->name.txt)
	av_set(avc, AV_A_REALM, session->ctx->realm->name.txt);

    dump_av_pairs(session, avc, ">>> sent dacl");
    int result = mavis_send(mcx, &avc);
    // MAVIS_IGNORE: no module sent the request, so no answer comes
    if (result == MAVIS_IGNORE)
	result = MAVIS_DOWN;

    switch (result) {
    case MAVIS_DEFERRED:
	session->mavis_pending = 1;
	break;
    default:
	mavis_dacl_switch(session, avc, result);
    }
}

static void mavis_dacl_lookup_final(tac_session *session, av_ctx *avc)
{
    tac_realm *r = session->ctx->realm;

    session->mavisauth_res = S_deny;

    dump_av_pairs(session, avc, "<<< received dacl");
    // mavis_dacl_lookup() sets the request type AV_V_TACTYPE_DACL
    char *result = mavis_answer_result(session, avc, session->username.txt);
    if (result && !strcmp(result, AV_V_RESULT_OK)) {

	// the answer belongs to the session realm and replaces only the dynamic dACL of its module there; a configured dACL there wins
	mavis_ctx *backend = session->mavis_data->mcx;
	struct rad_dacl *dacl = lookup_cached(r->dacls, &session->username, backend);
	if (dacl)
	    RB_search_and_delete(r->dacls, dacl);
	dacl = lookup_static(r->dacls, &session->username);

	struct sym sym = {.filename = session->username.txt,.line = 1,.flag_prohibit_include = 1,.flag_prohibit_envvar = 1 };
	char *profile = av_get(avc, AV_A_TACPROFILE);
	if (dacl || !profile || parse_dacl_fmt(&sym, session, r, profile, backend))
	    session->radius_data->dacl = NULL;
	else
	    session->mavisauth_res = S_permit;
    }
    if (result) {
	session->mavis_latency = timediff(&session->mavis_data->start);
	report(session, LOG_INFO_MAVIS, ~0, "result for dacl %s is %s [%lu ms]", session->username.txt, result, session->mavis_latency);
    }
}

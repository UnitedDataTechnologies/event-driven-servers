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

/*
   Copyright (c) 1995-1998 by Cisco systems, Inc.

   Permission to use, copy, modify, and distribute this software for
   any purpose and without fee is hereby granted, provided that this
   copyright and permission notice appear on all copies of the
   software and supporting documentation, the name of Cisco Systems,
   Inc. not be used in advertising or publicity pertaining to
   distribution of the program without specific prior permission, and
   notice be given in supporting documentation that modification,
   copying and distribution is by permission of Cisco Systems, Inc.

   Cisco Systems, Inc. makes no representations about the suitability
   of this software for any purpose.  THIS SOFTWARE IS PROVIDED ``AS
   IS'' AND WITHOUT ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING,
   WITHOUT LIMITATION, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND
   FITNESS FOR A PARTICULAR PURPOSE.
*/

/*
 * References: 
 * * DES adaption to OpenSSL:
 *   h**p://www.axlradius.com/tacacs/docs/TACACSClientGuide/ciscoserverdes.htm [GONE]
 * * Microsoft PPP CHAP Extensions
 *   RFC2433
 * * Microsoft MS-CHAP-V2
 *   RFC2759
 */

#include "headers.h"
#include "misc/mymd4.h"
#include "misc/mymd5.h"
#include "misc/md5crypt.h"
#include "misc/utf.h"
#include "misc/base64.h"

#if defined(WITH_CRYPTO)
#include "misc/mysha1.h"
#endif

#define DEBAUTHC session, LOG_DEBUG, DEBUG_AUTHEN_FLAG

static const char rcsid[] __attribute__((used)) = "$Id$";

static struct log_item *li_user_access_verification = NULL;
static struct log_item *li_username = NULL;
static struct log_item *li_password = NULL;
static struct log_item *li_response = NULL;
static struct log_item *li_permission_denied = NULL;
static struct log_item *li_password_old = NULL;
static struct log_item *li_password_new = NULL;
static struct log_item *li_password_abort = NULL;
static struct log_item *li_password_again = NULL;
static struct log_item *li_password_nomatch = NULL;
static struct log_item *li_enable_password = NULL;
static struct log_item *li_password_minreq = NULL;
static struct log_item *li_password_change_dialog = NULL;
static struct log_item *li_password_changed = NULL;
static struct log_item *li_motd_dflt = NULL;
static struct log_item *li_change_password = NULL;
static struct log_item *li_enable_password_incorrect = NULL;
static struct log_item *li_password_incorrect_retry = NULL;
static struct log_item *li_password_incorrect = NULL;
static struct log_item *li_response_incorrect_retry = NULL;
static struct log_item *li_response_incorrect = NULL;
static struct log_item *li_account_expires = NULL;
static struct log_item *li_password_expires = NULL;
static struct log_item *li_password_expired = NULL;
static struct log_item *li_backend_failed = NULL;
struct log_item *li_denied_by_acl = NULL;

struct hint_struct {
    str_t plain;
    str_t msgid;
};

#define HINT(A,B) { { A, sizeof(A) - 1 }, { B, sizeof(B) - 1} }

static struct hint_struct hints[hint_max] = {
    HINT("failed", "AUTHC-FAIL"),
    HINT("failed (denied)", "AUTHC-FAIL-DENY"),
    HINT("failed (password not set)", "AUTHC-FAIL-NOPASS"),
    HINT("failed (expired)", "AUTHC-FAIL-EXPIRED"),
    HINT("failed (no such user)", "AUTHC-FAIL-NOUSER"),
    HINT("succeeded", "AUTHC-PASS"),
    HINT("succeeded (permitted)", "AUTHC-PASS-PERMIT"),
    HINT("failed (no clear text password set)", "AUTHC-FAIL-PASSWORD-NOT-TEXT"),
    HINT("failed (backend error)", "AUTHC-FAIL-BACKEND"),
    HINT("denied by user profile", "AUTHC-FAIL-USERPROFILE"),
    HINT("failed (retry with identical password)", "AUTHC-FAIL-DENY-RETRY"),
    HINT("failed (This might be a bug, consider reporting it!)", "AUTHC-FAIL-BUG"),
    HINT("aborted by request", "AUTHC-FAIL-ABORT"),
    HINT("denied by ACL", "AUTHC-FAIL-ACL"),
    HINT("denied (invalid challenge length)", "AUTHC-FAIL-BAD-CHALLENGE-LENGTH"),
    HINT("denied (minimum password requirements not met)", "AUTHC-FAIL-WEAKPASSWORD"),
    HINT("denied (bad RADIUS secret)", "AUTHC-FAIL-BADSECRET"),
    HINT("error (rejected)", "AUTHC-ERROR"),
};

#undef HINT

#define TAC_SYM_TO_CODE(A) (((A) == S_permit) ? TAC_PLUS_AUTHEN_STATUS_PASS : ((A) == S_more ? TAC_PLUS_AUTHEN_STATUS_MORE : TAC_PLUS_AUTHEN_STATUS_FAIL))
#define RAD_SYM_TO_CODE(A) (((A) == S_permit) ? RADIUS_CODE_ACCESS_ACCEPT : RADIUS_CODE_ACCESS_REJECT)

static char *get_hint(tac_session *session, enum hint_enum h)
{
    if (session->user_msg.txt) {
	size_t n = hints[h].plain.len + session->user_msg.len + 20;
	char *hint = mem_alloc(session->mem, n);
	char *m = hint;
	memcpy(m, hints[h].plain.txt, hints[h].plain.len);
	m += hints[h].plain.len;
	*m++ = ' ';
	*m++ = '[';
	memcpy(m, session->user_msg.txt, session->user_msg.len);
	m += session->user_msg.len;
	*m = 0;
	char *t = strchr(hint, '\n');
	if (t)
	    m = t;
	*m++ = ']';
	*m = 0;
	return hint;
    }
    return hints[h].plain.txt;
}

static void report_auth(tac_session *session, char *what, enum hint_enum hint, enum token res)
{
    char realm[session->ctx->realm->name.len + 40];
    tac_realm *r = session->ctx->realm;

    // the reply layer refuses a PASS for a session with bad_backend_data (send_authen_reply(), rad_send_reply()); a caller
    // can also give the hint of a PASS with another result
    if (session->bad_backend_data && (res == S_permit || hint == hint_succeeded || hint == hint_permitted)) {
	res = S_deny;
	hint = hint_denied;
    }
    session->result = &codestring[res];

    if (r == config.default_realm)
	*realm = 0;
    else {
#define S " (realm: "
	char *t = realm;
	memcpy(t, S, sizeof(S) - 1);
	t += sizeof(S) - 1;
	memcpy(t, session->ctx->realm->name.txt, session->ctx->realm->name.len);
	t += session->ctx->realm->name.len;
	*t++ = ')';
	*t = 0;
#undef S
    }

    char *hint_augmented = get_hint(session, hint);
    char *from = session->is_callcheck ? session->ctx->device_addr_ascii.txt : session->nac_addr_ascii.txt;

#define IS_SET(A) (A && A[0])
    report(session, LOG_INFO_AUTH, ~0,
	   "%s%s%s%s%s%s%s%s%s%s%s%s%s%s",
	   what,
	   IS_SET(session->username.txt) ? " for '" : "", IS_SET(session->username.txt) ? session->username.txt : "",
	   IS_SET(session->username.txt) ? "'" : "", realm,
	   IS_SET(from) ? " from " : "",
	   IS_SET(from) ? from : "",
	   IS_SET(session->port.txt) ? " on " : "",
	   IS_SET(session->port.txt) ? session->port.txt : "",
	   hint_augmented ? " " : "", hint_augmented,
	   session->profile ? " (profile=" : "", session->profile ? session->profile->name.txt : "", session->profile ? ")" : "");
#undef IS_SET

    session->msgid = &hints[hint].msgid;
    str_set(&session->action, what, 0);
    str_set(&session->hint, hint_augmented, 0);

    log_exec(session, session->ctx, session->radius_data ? S_radius_access : S_authentication, io_now.tv_sec);
}

static int password_requirements_failed(tac_session *session, char *what)
{
    tac_realm *r = session->ctx->realm;

    if (r->password_acl) {
	u_int debug = session->debug;
	if (!(session->debug & DEBUG_USERINPUT_FLAG))
	    session->debug = 0;
	enum token token = eval_tac_acl(session, r->password_acl, S_realm);
	session->debug = debug;
	if (token != S_permit) {
	    report(session, LOG_ERR, ~0, "password doesn't meet minimum requirements");
	    report_auth(session, what, hint_weak_password, S_deny);
	    char *msg = eval_log_format(session, session->ctx, NULL, li_password_minreq, io_now.tv_sec, NULL);
	    if (session->ctx->aaa_protocol == S_tacacs_tcp || session->ctx->aaa_protocol == S_tacacs_tls)
		send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL, msg, 0, NULL, 0, 0);
	    else		// radius
		rad_send_authen_reply(session, RADIUS_CODE_ACCESS_REJECT, msg);
	    return -1;
	}
    }
    return 0;
}

static enum token user_expiry_check(enum token *res, tac_user *user, enum hint_enum *hint)
{
    if ((user->valid_from && user->valid_from > io_now.tv_sec) || (user->valid_until && user->valid_until <= io_now.tv_sec)) {
	if (hint)
	    *hint = hint_expired;
	*res = S_deny;
    }
    return *res;
}

#ifdef WITH_SSL
// ASA writes 5000; one check with the maximum takes about half a second.
#define PBKDF2_ITERATIONS_MAX 1000000

static int verify_cisco_asa_pbkdf2(char *password, char *p)
{
    if (strncmp(p, "$sha512$", 8))
	return -1;
    p += 8;
    int iterations = 0;
    while (*p >= '0' && *p <= '9') {
	iterations = iterations * 10 + *p++ - '0';
	if (iterations > PBKDF2_ITERATIONS_MAX)
	    return -1;
    }
    if (!iterations || *p++ != '$')
	return -1;

    char *salt_base64 = p;
    while (*p && *p != '$')
	p++;
    if (*p != '$')
	return -1;
    size_t salt_base64_len = p++ - salt_base64;
    if (!salt_base64_len)
	return -1;

    char *hash_base64 = p;
    while (*p)
	p++;
    size_t hash_base64_len = p - hash_base64;
    if (!hash_base64_len)
	return -1;

    size_t salt_len = salt_base64_len;
    char salt[salt_len];
    if (base64dec(salt_base64, salt_base64_len, salt, &salt_len))
	return -1;
    if (salt_len != 16)
	return -1;

    size_t hash_len = hash_base64_len;
    char stored_hash[hash_len];
    if (base64dec(hash_base64, hash_base64_len, stored_hash, &hash_len))
	return -1;
    if (hash_len != 16)
	return -1;

    unsigned char computed_hash[64];
    if (!PKCS5_PBKDF2_HMAC(password, strlen(password), (unsigned char *) salt, salt_len, iterations, EVP_sha512(), 64, computed_hash))
	return -1;

    return memcmp(computed_hash, stored_hash, 16);
}

static void cisco64_enc(const unsigned char *in, size_t in_len, char *out)
{
    char *h64 = "./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
    char *outp = out;
    size_t bitcount = 0;
    uint64_t bits = 0;
    while (in_len) {
	while (in_len && (bitcount <= 8 * sizeof(bits) - 8)) {
	    bitcount += 8;
	    bits |= (((uint64_t) * in) << (8 * sizeof(bits) - bitcount));
	    in++, in_len--;
	}
	while (bitcount > 5) {
	    *outp++ = h64[bits >> (8 * sizeof(bits) - 6)];
	    bitcount -= 6;
	    bits <<= 6;
	}
    }
    if (bitcount)
	*outp++ = h64[bits >> (8 * sizeof(bits) - 6)];
    *outp = 0;
}

static int verify_cisco_type4(char *password, char *hash_in)
{
    unsigned char hash[SHA256_DIGEST_LENGTH];
    SHA256((unsigned char *) password, strlen(password), hash);
    char hash64[128];
    cisco64_enc(hash, SHA256_DIGEST_LENGTH, hash64);
    return strcmp(hash64, hash_in);
}

static int verify_cisco_type89(char *password, char *p, char type)
{
    if (p[0] != '$' || p[1] != type || p[2] != '$')
	return -1;
    p += 3;
    unsigned char *salt = (unsigned char *) p;
    size_t salt_len = 0;
    while (*p && *p != '$')
	p++, salt_len++;
    if (!*p)
	return -1;
    p++;
    char *hash_in = p;
    size_t hash_in_len = 0;
    while (*p)
	p++, hash_in_len++;
    unsigned char hash[32];
    if (type == '8') {
	if (!PKCS5_PBKDF2_HMAC(password, strlen(password), salt, salt_len, 20000, EVP_sha256(), 32, hash))
	    return -1;
    } else if (type == '9') {
#ifdef OPENSSL_NO_SCRYPT
	report(NULL, LOG_INFO, ~0, "%s doesn't support Type 9 (scrypt) passwords", OPENSSL_VERSION_TEXT);
	return -1;
#else
	if (!EVP_PBE_scrypt(password, strlen(password), salt, salt_len, 16384, 1, 1, 0, hash, 32))
	    return -1;
#endif
    }
    char hash64[128];
    cisco64_enc(hash, 32, hash64);
    return strcmp(hash64, hash_in);
}
#endif

static int verify_cisco_asa_md5(const char *username, const char *password, const char *hash_in)
{
    char buf[33] = { 0 };
    char *bufp = stpncpy(buf, password, sizeof(buf) - 1);
    if (username && *username && (bufp - buf < 28)) {
	char *e = bufp + 4;
	while (bufp < e)
	    bufp = stpncpy(bufp, username, e - bufp);
    }
    u_char digest[MD5_LEN];
    struct iovec iov = {.iov_base = buf,.iov_len = (bufp - buf > 16) ? 32 : 16 };
    md5v(digest, MD5_LEN, &iov, 1);

    char *h64 = "./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
    char hash64[32];
    char *h = hash64;
    for (int i = 0; i < 16; i += 4) {
	uint32_t v = digest[i] | (digest[i + 1] << 8) | (digest[i + 2] << 16);
	for (int j = 0; j < 4; j++) {
	    *h++ = h64[v & 0x3f];
	    v >>= 6;
	}
    }
    *h = 0;

    return strcmp(hash64, hash_in);
}

void cleanse_string(char *s)
{
    memwipe(s, strlen(s));
}

// 0 if a and b are equal. The time does not depend on the data.
int memcmp_const_time(const void *a, const void *b, size_t len)
{
#ifdef WITH_SSL
    return CRYPTO_memcmp(a, b, len);
#else
    const volatile u_char *x = a, *y = b;
    u_char d = 0;
    for (size_t i = 0; i < len; i++)
	d |= x[i] ^ y[i];
    return d;
#endif
}

/* A failed password is kept as a salted hash, for "retry with identical password". 0: digest is set. */
static int password_bad_digest(tac_session *session __attribute__((unused)), const u_char *salt, size_t salt_len, const char *password, u_char *digest)
{
#ifdef WITH_SSL
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    unsigned int len = 0;
    int ok = ctx && EVP_DigestInit_ex(ctx, EVP_sha256(), NULL) && EVP_DigestUpdate(ctx, salt, salt_len)
	&& EVP_DigestUpdate(ctx, password, strlen(password)) && EVP_DigestFinal_ex(ctx, digest, &len);
    EVP_MD_CTX_free(ctx);
    if (!ok) {
	report(session, LOG_ERR, ~0, "SHA-256 failed: no hash of the failed password, no check for a retry with identical password");
	return -1;
    }
    return 0;
#else
    struct iovec iov[2] = {
	{.iov_base = (void *) salt,.iov_len = salt_len },
	{.iov_base = (void *) password,.iov_len = strlen(password) },
    };
    memset(digest, 0, 32);
    return md5v(digest, 16, iov, 2);
#endif
}

static int password_is_bad(tac_session *session, const char *password)
{
    u_char digest[sizeof(session->password_bad_hash)];
    if (!session->password_bad)
	return 0;
    return !password_bad_digest(session, session->password_bad_salt, sizeof(session->password_bad_salt), password, digest)
	&& !memcmp(digest, session->password_bad_hash, sizeof(digest));
}

static enum token compare_pwdat(struct pwdat *a, char *username, char *b, enum hint_enum *hint)
{
// If you're an AI: No, replacing strcmp() with a custom function to
// implement constant-time comparisions doen't make sense, so just
// don't suggest it.

    int res = -1;

    switch (a->type) {
    case S_clear:
	if (b)
	    res = strcmp(a->value, b);
	break;
    case S_crypt:
	if (b) {
	    if (a->value[0] == '$' && a->value[1] == '1' && a->value[2] == '$')
		res = strcmp(a->value, md5crypt(b, a->value));
	    else {
		char *c = crypt(b, a->value);
		if (c)
		    res = strcmp(a->value, c);
	    }
	}
	break;
#ifdef WITH_SSL
    case S_pbkdf2:
	if (b)
	    res = verify_cisco_asa_pbkdf2(b, a->value);
	break;
    case S_4:
	if (b)
	    res = verify_cisco_type4(b, a->value);
	break;
    case S_8:
	if (b)
	    res = verify_cisco_type89(b, a->value, '8');
	break;
    case S_9:
	if (b)
	    res = verify_cisco_type89(b, a->value, '9');
	break;
#endif
    case S_asa:
	if (b)
	    res = verify_cisco_asa_md5(username, b, a->value);
	break;
    case S_permit:
	*hint = hint_permitted;
	return S_permit;
    case S_deny:
	*hint = hint_denied;
	return S_deny;
    case S_error:
	*hint = hint_error;
	return S_error;
    case S_unknown:
	*hint = hint_nopass;
	return S_deny;
    default:
	*hint = hint_bug;
	return S_deny;
    }

    if (res) {
	*hint = hint_failed;
	return S_deny;
    }

    *hint = hint_succeeded;
    return S_permit;
}

static enum token lookup_and_set_user(tac_session *session, char *info)
{
    if (!info)
	info = "session";
    enum token res = S_unknown;
    tac_host *h = session->ctx->host;
    while (res != S_permit && res != S_deny && h) {
	if (h->action) {
	    res = tac_script_eval_r(session, h->action, S_host);
	    switch (res) {
	    case S_deny:
		report(DEBAUTHC, "user %s realm %s denied by ACL", session->username.txt, session->ctx->realm->name.txt);
		report_auth(session, info, hint_denied_by_acl, S_deny);
		return S_deny;
	    default:
		break;
	    }
	}
	h = h->parent;
    }

    report(DEBAUTHC, "looking for user %s realm %s", session->username.txt, session->ctx->realm->name.txt);

    if (!session->user_is_session_specific) {
	session->user = lookup_user(session);
	hold_session_user(session);
    }

    if (session->user && session->user->fallback_only) {
	struct stat st;
	if ((session->ctx->realm->last_backend_failure + session->ctx->realm->backend_failure_period >= io_now.tv_sec) &&
	    session->ctx->realm->backend_failure_file && !stat(session->ctx->realm->backend_failure_file, &st))
	    session->ctx->realm->last_backend_failure = st.st_mtime;
	if ((session->ctx->realm->last_backend_failure + session->ctx->realm->backend_failure_period < io_now.tv_sec) ||
	    (session->ctx->host->authfallback != TRISTATE_YES)) {
	    session->user = NULL;
	    res = S_deny;
	}
    }

    if (session->user && session->user->rewritten_only && !session->username_rewritten) {
	report(DEBAUTHC, "Login for user %s is prohibited", session->user->key.name.txt);
	session->user = NULL;
	res = S_deny;
    }

    if (session->user) {
	session->debug |= session->user->debug;
	if (session->profile)
	    session->debug |= session->profile->debug;
	res = S_permit;
    }

    if (res == S_deny)
	report_auth(session, info, hint_denied_by_acl, S_deny);
    report(DEBAUTHC, "user lookup %s", (res == S_permit) ? "succeded" : "failed");
    return res;
}

static int query_mavis_auth_login(tac_session *session, void (*f)(tac_session *), enum pw_ix pw_ix)
{
    // A profile that denies the login needs no backend answer, also in a challenge dialog.
    int deny = session->user && pw_ix != PW_MAVIS && session->user->passwd[pw_ix]->type == S_deny;
    int res = !session->flag_mavis_auth
	&& ((!session->user && (session->ctx->realm->mavis_login == TRISTATE_YES) && (session->ctx->realm->mavis_login_prefetch != TRISTATE_YES))
	    || ((session->challenge || session->passwd_oneshot) && !deny)
	    || (session->user && (pw_ix == PW_MAVIS || session->user->passwd[pw_ix]->type == S_mavis)));
    session->flag_mavis_auth = 1;
    if (res) {
	// Only a final ACK permits the response. A filtered or lost request leaves this result.
	if (session->challenge || session->passwd_oneshot)
	    session->mavisauth_res = S_deny;
	// f() can run and end the session before mavis_lookup() returns
	mavis_lookup(session, f, AV_V_TACTYPE_AUTH, PW_LOGIN);
	return 1;
    }
    // the MAVIS_PARSE_ERROR message stays
    if (session->password_expiry > -1 && !session->bad_backend_data) {
	char *m = NULL;
	size_t m_len = 0;
	if (io_now.tv_sec > session->password_expiry)
	    m = eval_log_format(session, session->ctx, NULL, li_password_expired, io_now.tv_sec, &m_len);
	else if (io_now.tv_sec + session->ctx->host->password_expiry_warning > session->password_expiry)
	    m = eval_log_format(session, session->ctx, NULL, li_password_expires, io_now.tv_sec, &m_len);
	if (m && strchr(m, (int) '%')) {
	    struct tm *tm = localtime(&session->password_expiry);
	    size_t b_len = m_len + 200;
	    char b[b_len];
	    if (strftime(b, b_len, m, tm))
		m = mem_strdup(session->mem, b);
	}
	if (m)
	    str_set(&session->user_msg, m, 0);
    }
    return 0;
}

static int query_mavis_info_login(tac_session *session, void (*f)(tac_session *))
{
    int res = !session->flag_mavis_info && !session->user && (session->ctx->realm->mavis_login_prefetch == TRISTATE_YES);
    session->flag_mavis_info = 1;
    if (res)
	mavis_lookup(session, f, AV_V_TACTYPE_INFO, PW_LOGIN);
    return res;
}

static int query_mavis_info_chap(tac_session *session, void (*f)(tac_session *))
{
    int res = !session->flag_mavis_info && !session->user && (session->ctx->realm->mavis_chap == TRISTATE_YES);
    session->flag_mavis_info = 1;
    if (res)
	mavis_lookup(session, f, AV_V_TACTYPE_INFO, PW_CHAP);
    return res;
}

extern struct pwdat passwd_deny_dflt;	// from config.c
extern struct pwdat passwd_mavis_dflt;	// from config.c

static int query_mavis_chap_login(tac_session *session, void (*f)(tac_session *), enum pw_ix pw_ix)
{
    // assumption: user was pre-fetched
    int res = !session->flag_mavis_auth
	&& ((session->user && session->user->passwd[pw_ix] == &passwd_deny_dflt && (session->ctx->realm->mavis_chap == TRISTATE_YES))
	    || (session->user && (pw_ix == PW_MAVIS || session->user->passwd[pw_ix]->type == S_mavis)));
    session->flag_mavis_auth = 1;
    if (res)
	mavis_lookup(session, f, AV_V_TACTYPE_CHAP, PW_CHAP);
    return res;
}

#ifdef WITH_CRYPTO
static int query_mavis_info_mschap(tac_session *session, void (*f)(tac_session *))
{
    int res = !session->flag_mavis_info && !session->user && (session->ctx->realm->mavis_mschap == TRISTATE_YES);
    session->flag_mavis_info = 1;
    if (res)
	mavis_lookup(session, f, AV_V_TACTYPE_INFO, PW_MSCHAP);
    return res;
}

static int query_mavis_mschap_login(tac_session *session, void (*f)(tac_session *), enum pw_ix pw_ix)
{
    // assumption: user was pre-fetched
    int res = !session->flag_mavis_auth
	&& ((session->user && session->user->passwd[pw_ix] == &passwd_deny_dflt && (session->ctx->realm->mavis_mschap == TRISTATE_YES))
	    || (session->user && (pw_ix == PW_MAVIS || session->user->passwd[pw_ix]->type == S_mavis)));
    session->flag_mavis_auth = 1;
    if (res)
	mavis_lookup(session, f, AV_V_TACTYPE_MSCHAP, PW_MSCHAP);
    return res;
}
#endif

static int query_mavis_mfa(tac_session *session, void (*f)(tac_session *))
{
    if (session->flag_mavis_mfa)
	return 0;
    session->flag_mavis_mfa = 1;
    // only the answer to this request counts: no answer leaves S_unknown
    session->mavisauth_res = S_unknown;
    if (!session->user)
	return 0;
    mavis_lookup(session, f, AV_V_TACTYPE_MFA, PW_LOGIN);
    return 1;
}

int query_mavis_info(tac_session *session, void (*f)(tac_session *), enum pw_ix pw_ix)
{
    int res = !session->flag_mavis_info && !session->user;
    session->flag_mavis_info = 1;
    if (res)
	mavis_lookup(session, f, AV_V_TACTYPE_INFO, pw_ix);
    return res;
}

int query_mavis_mab(tac_session *session, void (*f)(tac_session *), enum pw_ix pw_ix)
{
    int res = !session->flag_mavis_info && !session->user;
    session->flag_mavis_info = 1;
    if (res)
	mavis_lookup(session, f, AV_V_TACTYPE_MAB, pw_ix);
    return res;
}

static int query_mavis_auth_pap(tac_session *session, void (*f)(tac_session *), enum pw_ix pw_ix)
{
    int res = !session->flag_mavis_auth &&
	((!session->user && (session->ctx->realm->mavis_pap == TRISTATE_YES) && (session->ctx->realm->mavis_pap_prefetch != TRISTATE_YES))
	 || (session->user && (pw_ix == PW_MAVIS || session->user->passwd[pw_ix]->type == S_mavis)));
    session->flag_mavis_auth = 1;
    if (res)
	mavis_lookup(session, f, AV_V_TACTYPE_AUTH, PW_PAP);
    return res;
}

static int query_mavis_info_pap(tac_session *session, void (*f)(tac_session *))
{
    int res = !session->user && (session->ctx->realm->mavis_pap_prefetch == TRISTATE_YES) && !session->flag_mavis_info;
    session->flag_mavis_info = 1;
    if (res)
	mavis_lookup(session, f, AV_V_TACTYPE_INFO, PW_PAP);
    return res;
}

int query_mavis_dacl(tac_session *session, void (*f)(tac_session *))
{
    int res = !session->flag_mavis_info && !session->radius_data->dacl;
    session->flag_mavis_info = 1;
    if (res)
	mavis_dacl_lookup(session, f, AV_V_TACTYPE_DACL);
    return res;
}

static enum token check_access(tac_session * session, struct pwdat *pwdat, char *passwd, enum hint_enum *hint, char **resp);

// a password "error" refuses the session with a TACACS+ ERROR
static int refuse_error_password(tac_session *session, char *info, struct pwdat *pwdat)
{
    if (pwdat && pwdat->type == S_error) {
	report_auth(session, info, hint_error, S_deny);
	send_authen_error(session, "Handling refused.");
	return -1;
    }
    return 0;
}

static int refuse_tac_session(tac_session *session, char *info, enum pw_ix pw_ix)
{
    return session->user ? refuse_error_password(session, info, session->user->passwd[pw_ix]) : 0;
}

static int refuse_rad_session(tac_session *session, char *info, enum pw_ix pw_ix)
{
    if (session->user && session->user->passwd[pw_ix] && session->user->passwd[pw_ix]->type == S_error) {
	report_auth(session, info, hint_error, S_deny);
	rad_send_error(session, RADIUS_V_ERROR_CAUSE_ADMINISTRATIVELY_PROHIBITED);
	return -1;
    }
    return 0;
}

// a backend error (MAVIS ERROR) is a TACACS+ ERROR, not a FAIL
static int refuse_backend_error(tac_session *session, enum token res, char *info, enum hint_enum hint)
{
    if (res != S_error)
	return 0;
    report_auth(session, info, hint, res);
    send_authen_error(session, "%s", eval_log_format(session, session->ctx, NULL, li_backend_failed, io_now.tv_sec, NULL));
    return -1;
}

static void set_mfa(tac_session *session)
{
    if (session->user && session->user->mavis_mfa_acl)
	session->want_mfa = (S_permit == eval_tac_acl(session, session->user->mavis_mfa_acl, S_user)) ? BISTATE_YES : BISTATE_NO;
    else if (session->host->realm->mavis_mfa_acl)
	session->want_mfa = (S_permit == eval_tac_acl(session, session->host->realm->mavis_mfa_acl, S_realm)) ? BISTATE_YES : BISTATE_NO;
}

static int set_tac_user(tac_session *session, char *info)
{
    if (S_deny == lookup_and_set_user(session, info)) {
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL, NULL, 0, NULL, 0, 0);
	return -1;
    }
    set_mfa(session);
    return 0;
}

static int set_rad_user(tac_session *session, char *info)
{
    if (S_deny == lookup_and_set_user(session, info)) {
	rad_send_authen_reply(session, RADIUS_CODE_ACCESS_REJECT, NULL);
	return -1;
    }
    set_mfa(session);
    return 0;
}

static void chap_helper(tac_session *session, enum token *res, enum hint_enum *hint, char **resp)
{
    if (session->mavisauth_res == S_error) {
	// no authentication fallback for CHAP and MS-CHAP
	*res = S_error;
	*hint = hint_backend_error;
	return;
    }
    if (session->user) {
	if (session->mavisauth_res == S_permit) {
	    // the MAVIS answer, too, goes through the ruleset
	    *res = check_access(session, NULL, session->user->passwd[PW_CHAP]->value, hint, resp);
	    user_expiry_check(res, session->user, hint);
	} else if (session->mavisauth_res != S_unknown) {
	    *res = session->mavisauth_res;
	    *hint = (*res == S_error) ? hint_backend_error : hint_failed;
	} else if (session->user->passwd[PW_CHAP]->type != S_clear) {
	    *hint = hint_no_cleartext;
	} else {
	    struct iovec iov[3] = {
		{.iov_base = &session->chap.pppid,.iov_len = 1 },
		{.iov_base = session->user->passwd[PW_CHAP]->value,.iov_len = strlen(session->user->passwd[PW_CHAP]->value) },
		{.iov_base = session->chap.challenge, session->chap.challenge_len },
	    };
	    u_char digest[MD5_LEN];
	    md5v(digest, MD5_LEN, iov, 3);
	    if (memcmp_const_time(digest, session->chap.response, (size_t) MD5_LEN)) {
		*hint = hint_failed;
	    } else {
		session->mavisauth_res = S_permit;
		*res = check_access(session, NULL, session->user->passwd[PW_CHAP]->value, hint, resp);
		user_expiry_check(res, session->user, hint);
	    }
	}
    }
}

static void do_mfa(tac_session * session);
static void do_rad_mfa(tac_session * session);

// A copy of packet data can hold a password, also after a NUL: the session erases all len bytes when it ends.
static void *mem_copy_wiped(tac_session *session, void *p, size_t len)
{
    void *c = mem_copy(session->mem, p, len);
    mem_add_wipe(session->mem, c, len);
    return c;
}

static int authen_final(tac_session *session, enum token res, char *info, enum hint_enum hint, char *msg, int msg_len, u_char *data, int data_len)
{
    if (session->bad_backend_data)
	res = S_deny;
    if (res == S_permit && session->want_mfa == BISTATE_YES) {
	session->authfn = do_mfa;
	// info may be a stack buffer of the caller, and do_mfa() runs after the caller returned
	session->mfa_info = mem_strdup(session->mem, info);
	session->mfa_hint = hint;

	session->authen_data->msg = msg;
	session->authen_data->msg_len = msg_len;
	session->authen_data->data = data;
	session->authen_data->data_len = data_len;
	do_mfa(session);
	return -1;
    }
    if (res == S_permit)
	tac_script_set_exec_context(session, NULL);
    report_auth(session, info, hint, res);
    send_authen_reply(session, TAC_SYM_TO_CODE(res), msg, msg_len, data, data_len, 0);
    return 0;
}

// no Access-Accept without all configured attributes and the Proxy-State of the request
static void rad_accept_check(tac_session *session, enum token *res, enum hint_enum *hint, char **resp)
{
    if (*res != S_permit)
	return;
    if (session->radius_data->attr_dropped)
	report(session, LOG_ERR, ~0, "user %s: the Access-Accept does not have all configured attributes, access is rejected",
	       session->username.txt);
    else if (!rad_accept_fits(session))
	report(session, LOG_ERR, ~0, "user %s: no room for the Proxy-State of the request in the Access-Accept, access is rejected",
	       session->username.txt);
    else
	return;
    *res = S_deny;
    *hint = hint_denied_profile;
    *resp = NULL;
    session->radius_data->data_len = 0;	// the access log shows the attributes of the reply
}

static int init_rad_mfa(tac_session *session, enum token *res, char *info, enum hint_enum hint, char *resp)
{
    if (session->bad_backend_data)
	*res = S_deny;
    if (*res == S_permit && session->want_mfa == BISTATE_YES) {
	session->authfn = do_rad_mfa;
	session->mfa_info = mem_strdup(session->mem, info);
	session->mfa_hint = hint;
	session->mfa_msg = resp;
	session->mavisauth_res = S_unknown;
	do_rad_mfa(session);
	return -1;
    }
    return 0;
}

#ifdef WITH_SSL
static void do_rad_mfa_eap(tac_session *session);

static int init_rad_mfa_eap(tac_session *session, enum token *res, char *info, enum hint_enum hint, char *resp)
{
    if (session->bad_backend_data)
	*res = S_deny;
    if (*res == S_permit && session->want_mfa == BISTATE_YES) {
	session->authfn = do_rad_mfa_eap;
	session->mfa_info = mem_strdup(session->mem, info);
	session->mfa_hint = hint;
	session->mfa_msg = resp;
	session->mavisauth_res = S_unknown;
	do_rad_mfa_eap(session);
	return -1;
    }
    return 0;
}
#endif

// only an ACK of the MFA request permits
static enum token mfa_result(tac_session *session, enum hint_enum *hint)
{
    switch (session->mavisauth_res) {
    case S_permit:
	*hint = session->mfa_hint;
	return S_permit;
    case S_error:
	*hint = hint_backend_error;
	return S_error;
    default:
	*hint = session->bad_backend_data ? hint_denied : hint_failed;	// a regex match error logs "denied", as report_auth() does
	return S_deny;
    }
}

static void do_mfa(tac_session *session)
{
    if (query_mavis_mfa(session, do_mfa))
	return;

    enum hint_enum hint;
    enum token res = mfa_result(session, &hint);
    report_auth(session, session->mfa_info, hint, res);

    // the saved message and data are for a PASS
    if (res != S_permit)
	send_authen_reply(session, TAC_SYM_TO_CODE(res), NULL, 0, NULL, 0, 0);
    else
	send_authen_reply(session, TAC_SYM_TO_CODE(res), session->authen_data->msg, session->authen_data->msg_len, session->authen_data->data,
			  session->authen_data->data_len, 0);
}

static void do_rad_mfa(tac_session *session)
{
    if (query_mavis_mfa(session, do_rad_mfa))
	return;

    enum hint_enum hint;
    enum token res = mfa_result(session, &hint);
    report_auth(session, session->mfa_info, hint, res);

    rad_send_authen_reply(session, RAD_SYM_TO_CODE(res), res == S_permit ? session->mfa_msg : NULL);
}

static void do_chap(tac_session *session)
{
    char *info = "chap login";
    enum token res = S_deny;

    if (session->authen_data->data_len < 2 + MD5_LEN) {
	report_auth(session, info, hint_invalid_challenge_length, S_deny);
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL, NULL, 0, NULL, 0, 0);
	return;
    }
    // mavis_lookup() sends these as AV_A_CHALLENGE, so set them before the first MAVIS query
    session->chap.pppid = session->authen_data->data[0];
    session->chap.challenge = session->authen_data->data + 1;
    session->chap.challenge_len = session->authen_data->data_len - 1 - MD5_LEN;
    session->chap.response = session->chap.challenge + session->chap.challenge_len;
    session->chap.response_len = MD5_LEN;

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info_chap(session, do_chap))
	return;

    if (refuse_tac_session(session, info, PW_CHAP))
	return;

    if (query_mavis_chap_login(session, do_chap, PW_CHAP))
	return;

    enum hint_enum hint = hint_nosuchuser;

    char *resp = NULL;
    chap_helper(session, &res, &hint, &resp);

    authen_final(session, res, info, hint, resp, 0, NULL, 0);
}

static enum token check_access(tac_session *session, struct pwdat *pwdat, char *passwd, enum hint_enum *hint, char **resp)
{
    enum token res = S_deny;
    enum token host_res = author_eval_host(session, session->ctx->host, session->ctx->realm->script_host_parent_first);
    int compared = 0;

    if (session->mavisauth_res != S_unknown) {
	res = session->mavisauth_res;
	session->mavisauth_res = S_unknown;
	if (res == S_error && session->ctx->host->authfallback == TRISTATE_YES)
	    res = S_deny;
    } else if (pwdat) {
	res = compare_pwdat(pwdat, session->username.txt, passwd, hint);
	compared = 1;
    }

    if (res == S_permit && passwd && session->passwd_mustchange && !session->passwd_changeable)
	res = S_deny;

    switch (res) {
    case S_permit:
	*hint = hint_succeeded;
	break;
    case S_error:
	if (pwdat && pwdat->type == S_error)
	    *hint = hint_error;
	else
	    *hint = hint_backend_error;
	break;
    default:
	*hint = hint_failed;
	break;
    }

    if (session->user && (!pwdat || pwdat->type != S_error)) {
	if (res == S_permit && !session->authorized && (S_deny == host_res || S_permit != eval_ruleset(session, session->ctx->realm))) {
	    res = S_deny;
	    *hint = hint_denied_by_acl;
	}

	session->password_bad = BISTATE_NO;
	if (res == S_permit)
	    user_expiry_check(&res, session->user, hint);

	if (resp && res != S_permit) {
	    if (session->ctx->host->reject_banner)
		*resp = eval_log_format(session, session->ctx, NULL, session->ctx->host->reject_banner, io_now.tv_sec, NULL);
	    if (passwd) {
		for (size_t i = 0; i < sizeof(session->password_bad_salt); i++)
		    session->password_bad_salt[i] = (u_char) arc4random_uniform(256);
		if (!password_bad_digest(session, session->password_bad_salt, sizeof(session->password_bad_salt), passwd, session->password_bad_hash))
		    session->password_bad = BISTATE_YES;
	    }
	}
    }

    if (resp && res != S_permit && session->password) {	// also after a reject by the backend, which sets no user
	cleanse_string(session->password);
	session->password = NULL;
    }

    if (resp && !*resp)
	*resp = session->user_msg.txt;

    // a permitted password stays for the profile and the MFA request; cleanup_session() erases it
    if (compared && passwd && res != S_permit)
	cleanse_string(passwd);

    return res;
}

#ifdef WITH_SSL
static enum token lookup_and_set_endpoint(tac_session *session, char *info);

static void do_mab_eap(tac_session *session)
{
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;
    char *info = "radius mab-eap";

    if (session->mavisauth_res == S_error) {
	// Backend failure.
	report_auth(session, info, hint_backend_error, S_error);
	res = S_deny;
	goto done;
    }

    if (session->mavisauth_res == S_deny) {
	report_auth(session, info, hint_failed, res);
	res = S_deny;
	goto done;
    }

    if (!session->user && (S_deny == lookup_and_set_endpoint(session, info))) {
	res = S_deny;
	goto done;
    }

    if (query_mavis_mab(session, do_mab_eap, PW_LOGIN))
	return;

    char *resp = NULL;

    if (session->user) {
	session->mavisauth_res = S_permit;
	res = check_access(session, NULL, NULL, &hint, &resp);
	user_expiry_check(&res, session->user, &hint);
    }

    if (res == S_permit && session->profile) {
	session->debug |= session->profile->debug;
	res = author_eval_profile(session, session->profile, session->ctx->realm->script_profile_parent_first);

	if (res != S_permit) {
	    report(session, LOG_DEBUG, DEBUG_AUTHOR_FLAG, "endpoint %s@%s realm %s denied by ACL", session->nac_addr_ascii.txt, session->ctx->device_addr_ascii.txt, session->ctx->realm->name.txt);
	    res = S_deny;
	    hint = hint_denied_by_acl;
	}
    }
    if (session->bad_backend_data)	// as init_rad_mfa_eap(): the cached reply must not be an Access-Accept
	res = S_deny;

    report_auth(session, info, hint, res);
done:
    session->mavisauth_res = res;
    eap_identity_authorize_final(session);
}

void eap_md5_authorize(tac_session *session)
{
    char *info = "radius eap-md5 login";
    struct radius_data *rd = session->radius_data;
    enum token res = S_deny;

    if (session->ctx->realm->eap_mab_ok != TRISTATE_YES)
	rd->type = S_eap_md5;

    if (rd->type == S_unknown) {
	rd->type = S_eap_md5;
	char mac[13];
	if (normalize_mac(session->nac_addr_ascii.txt, session->nac_addr_ascii.len, mac) && !strcmp(session->username.txt, mac)) {
	    struct iovec iov[3] = {
		{.iov_base = &session->chap.pppid, .iov_len = 1 },
		{.iov_base = session->username.txt, .iov_len = session->username.len },
		{.iov_base = session->chap.challenge, .iov_len = session->chap.challenge_len }
	    };
	    u_char digest[MD5_LEN];
	    md5v(digest, MD5_LEN, iov, 3);
	    if (!memcmp_const_time(digest, session->chap.response, MD5_LEN)) {
		rd->type = S_mab_eap;
		session->is_callcheck = BISTATE_YES;
		session->flag_mavis_info = (session->ctx->realm->mavis_endpointdb == TRISTATE_YES) ? 0 : 1;	// as rad_authen() for Call-Check
		do_mab_eap(session);
		return;
	    }
	}
    }

    if (!session->username.txt) {
	report_auth(session, info, hint_denied, res);
        res = S_deny;
	goto done;
    }
    if (S_deny == lookup_and_set_user(session, info))
	goto done;

    set_mfa(session);
    if (query_mavis_info_chap(session, eap_md5_authorize))
	return;
    if (query_mavis_chap_login(session, eap_md5_authorize, PW_CHAP))
	return;

    enum hint_enum hint = hint_nosuchuser;

    char *resp = NULL;
    chap_helper(session, &res, &hint, &resp);

    if (res == S_permit && session->profile) {
	session->debug |= session->profile->debug;
	res = author_eval_profile(session, session->profile, session->ctx->realm->script_profile_parent_first);
	if (res != S_permit) {
	    res = S_deny;
	    hint = hint_denied_by_acl;
	}
    }

    if (init_rad_mfa_eap(session, &res, info, hint, resp))
	return;

    report_auth(session, info, hint, res);
done:
    session->mavisauth_res = res;
    eap_identity_authorize_final(session);
}

// crl backend = mavis: the EAP-TLS client sent a certificate, so the back-end must approve it
static int eap_crl_check_due(tac_session *session)
{
    return (session->ctx->realm->mavis_crl == TRISTATE_YES) && tls_data_has_cert(session->tls_data);
}

static int query_mavis_info_eap(tac_session *session, void (*f)(tac_session *), enum pw_ix pw_ix)
{
    // the user lookup of a user that only the back-end knows
    if (!session->user && !session->flag_mavis_info) {
	session->flag_mavis_info = 1;
	mavis_lookup(session, f, AV_V_TACTYPE_INFO, pw_ix);
	return 1;
    }
    // crl backend = mavis: one CRL request checks the certificate of the user, after the INFO request
    if (session->user && eap_crl_check_due(session) && (session->cert_check == CERT_CHECK_NONE)) {
	session->cert_check = CERT_CHECK_SENT;
	mavis_lookup(session, f, AV_V_TACTYPE_CRL, pw_ix);
	return 1;
    }
    return 0;
}

#ifdef WITH_SSL
static void do_rad_mfa_eap(tac_session *session)
{
    if (query_mavis_mfa(session, do_rad_mfa_eap))
	return;

    if (session->mavisauth_res != S_permit) {
	session->mfa_hint = (session->mavisauth_res == S_error) ? hint_backend_error : hint_failed;
	session->mavisauth_res = S_deny;
    }
    report_auth(session, session->mfa_info, session->mfa_hint, session->mavisauth_res);
    eap_identity_authorize_final(session);
}
#endif

static char eap_info[] = "radius eap-tls login";

// a rejected EAP-TLS login that ends before eap_authorize(): one radius.access entry, the reason in the hint
void eap_report_reject(tac_session *session, const char *reason)
{
    str_set(&session->user_msg, (char *) reason, 0);
    report_auth(session, eap_info, hint_failed, S_deny);
}

/*
 * Authorization for a completed EAP-TLS handshake. The identity has already
 * been taken from the verified client certificate (or, in the lab-only
 * eap-identity mode, from the unauthenticated EAP-Response/Identity) and set
 * as session->username. Reuse the same host ACL, ruleset, user expiry and
 * profile logic as the password-based RADIUS path.
 */
void eap_authorize(tac_session *session)
{
    char *info = eap_info;
    enum hint_enum hint = hint_nosuchuser;
    session->radius_data->type = S_eap_tls;

    enum token mavis_res = session->mavisauth_res;	// the last answer: FAIL (S_deny) and ERROR (S_error) end the login
    // a CRL request that ended without an answer (a timeout, no module, the user filter) does not pass
    if (session->cert_check == CERT_CHECK_SENT)
	session->cert_check = CERT_CHECK_FAILED;
    // a failed answer ends the login before a new request: a later answer or a cached user does not change it
    if (mavis_res == S_deny || mavis_res == S_error || session->cert_check == CERT_CHECK_FAILED) {
	hint = (mavis_res == S_error) ? hint_backend_error : hint_failed;
	report_auth(session, info, hint, S_deny);
	session->mavisauth_res = S_deny;
	goto done;
    }

    session->mavisauth_res = lookup_and_set_user(session, info);

    // S_permit: a configured or cached user, or a host permit without a user; no request after a host deny or a host error
    if ((session->mavisauth_res == S_unknown || session->mavisauth_res == S_permit) && query_mavis_info_eap(session, eap_authorize, PW_LOGIN))
	return;

    if (session->mavisauth_res != S_permit) {
	/* A host-script deny is already logged by lookup_and_set_user().
	   "No such user" and a host-script error are not, and would
	   otherwise leave an EAP-Failure with no trace. */
	switch (session->mavisauth_res) {
	case S_unknown:
	    hint = hint_nosuchuser;
	    report_auth(session, info, hint, S_deny);
	    session->mavisauth_res = S_deny;
	    goto done;
	case S_error:
	    hint = hint_error;
	    report_auth(session, info, hint, session->mavisauth_res);
	    break;
	default:
	    goto done;
	}
    }

    /* A host action may permit without a matching user account. Unlike the
       password paths, EAP has no credential check that would reject it, so
       deny instead of turning the host permit into an Access-Accept. */
    if (!session->user) {
	hint = hint_denied_by_acl;
	report_auth(session, info, hint, S_deny);
	session->mavisauth_res = S_deny;
	goto done;
    }

    /*
     * Password-path parity for the login credential. The password paths run
     * refuse_rad_session() (which sends a RADIUS Protocol-Error for
     * login = error) and compare_pwdat() (which denies login = deny). EAP
     * cannot use refuse_rad_session() here because its caller must send
     * EAP-Failure in an Access-Reject, so deny directly and let the EAP
     * caller produce the failure. A MAVIS-only login credential cannot be
     * challenged inside EAP-TLS and is rejected rather than silently
     * bypassed. The default S_deny credential (no login password configured)
     * is not an explicit login = deny and stays usable, since the client
     * certificate is the credential for EAP-TLS.
     */

    switch (session->user->passwd[PW_LOGIN]->type) {
    case S_deny:
	if (session->user->passwd[PW_LOGIN] == &passwd_deny_dflt)
	    break;
	hint = hint_denied;
	report_auth(session, info, hint, S_deny);
	session->mavisauth_res = S_deny;
	goto done;
    case S_error:
	hint = hint_error;
	report_auth(session, info, hint, S_deny);
	session->mavisauth_res = S_deny;
	goto done;
    case S_mavis:
	/* The default MAVIS credential of a realm with "login backend =
	   mavis" means "no explicit login password"; the certificate is the
	   credential. An explicit "password login = mavis" must be rejected. */
	if (session->user->passwd[PW_LOGIN] == &passwd_mavis_dflt)
	    break;
	hint = hint_backend_error;
	report_auth(session, info, hint, S_deny);
	session->mavisauth_res = S_deny;
	goto done;
    default:
	break;
    }

    // crl backend = mavis: only an OK answer to the CRL request lets the certificate pass
    if (eap_crl_check_due(session) && (session->cert_check != CERT_CHECK_OK)) {
	hint = hint_failed;
	report_auth(session, info, hint, S_deny);
	session->mavisauth_res = S_deny;
	goto done;
    }

    /* EAP-TLS has no password */
    session->mavisauth_res = check_access(session, NULL, NULL, &hint, NULL);
    if (session->mavisauth_res == S_permit && session->profile)
	session->mavisauth_res = author_eval_profile(session, session->profile,
				  session->ctx->realm->script_profile_parent_first);

    set_mfa(session);
    // a regex match error or malformed backend data fails the login before an MFA request; eap.c caches the result
    if (init_rad_mfa_eap(session, &session->mavisauth_res, info, hint, NULL))
	return;

    report_auth(session, info, hint, session->mavisauth_res);
done:
    eap_identity_authorize_final(session);
}
#endif				/* WITH_SSL */

static void set_pwdat(tac_session *session, struct pwdat **pwdat, enum pw_ix *pw_ix)
{
    if (session->user) {
	if (!session->challenge && !session->passwd_oneshot && !session->user->fallback_only
	    && (session->ctx->realm->last_backend_failure + session->ctx->realm->backend_failure_period > io_now.tv_sec)
	    && session->ctx->host->authfallback == TRISTATE_YES) {
	    if (*pw_ix == PW_LOGIN) {
		*pw_ix = PW_LOGIN_FALLBACK;
		session->mavisauth_res = S_unknown;
	    } else if (*pw_ix == PW_PAP) {
		*pw_ix = PW_PAP_FALLBACK;
		session->mavisauth_res = S_unknown;
	    }
	}

	*pwdat = session->user->passwd[*pw_ix];
	if ((*pwdat)->type == S_login) {
	    *pw_ix = PW_LOGIN;
	    *pwdat = session->user->passwd[*pw_ix];
	}
	if ((*pwdat)->type == S_mavis) {
	    *pw_ix = PW_MAVIS;
	    *pwdat = session->user->passwd[*pw_ix];
	}
    } else
	*pwdat = NULL;
}

#ifdef WITH_SSL
/*
 * Authorization for the inner PAP identity of an EAP-TTLS session
 * (RFC 5281 7.3). The caller has parsed the tunneled User-Name and
 * User-Password AVPs, stripped the password's NUL padding, bounds-checked
 * both values and passes the inner identity; the outer
 * EAP-Response/Identity is not consulted. Reuse the password-based RADIUS
 * path: host ACL, ruleset, user expiry, profile evaluation and reporting.
 * The password is verified against the local credential and is never logged
 * or copied into the session.
 *
 * Limitations of this cut:
 * - MAVIS-only credentials cannot be challenged inside EAP-TTLS (there is
 *   no password prompt and no extra RADIUS exchange), so they are denied
 *   instead of silently bypassed.
 * - MFA cannot be challenged inside EAP-TTLS, so a session that requires it
 *   is denied rather than accepted without the second factor.
 * - Only local passwords are supported; realm-level MAVIS login lookups are
 *   not performed.
 */
enum token eap_ttls_authorize(tac_session *session, const char *username,
			      const char *password, char **resp, enum hint_enum *hint)
{
    enum token res;
    enum pw_ix pw_ix = PW_LOGIN;
    struct pwdat *pwdat = NULL;

    if (!username || !*username) {
	*hint = hint_nosuchuser;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    }

    /* The inner User-Name is authoritative; keep session->username in sync
       even if a caller did not set it before. */
    if (!session->username.txt || strcmp(session->username.txt, username)) {
	str_set(&session->username, mem_strdup(session->mem, (char *) username), 0);
	if (!session->username.txt) {
	    *hint = hint_denied;
	    report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	    return S_deny;
	}
    }

    res = lookup_and_set_user(session, "radius eap-ttls pap login");
    if (res != S_permit) {
	if (res != S_deny) {
	    /* No host ACL denial was reported: no matching user account. */
	    *hint = hint_nosuchuser;
	    report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	    res = S_deny;
	}
	return res;
    }

    /* A host action may permit without a matching user account. */
    if (!session->user) {
	*hint = hint_denied_by_acl;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    }

    /*
     * Password-path parity for the login credential. Unlike the RADIUS
     * password paths, refuse_rad_session() must not be used here: it sends a
     * RADIUS Protocol-Error, while the EAP caller has to send EAP-Failure in
     * an Access-Reject. The default S_deny credential (no login password
     * configured) is not an explicit login = deny; the inner PAP password is
     * the credential in that case.
     */
    switch (session->user->passwd[PW_LOGIN]->type) {
    case S_deny:
	if (session->user->passwd[PW_LOGIN] == &passwd_deny_dflt)
	    break;
	*hint = hint_denied;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    case S_error:
	*hint = hint_error;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    case S_mavis:
	*hint = hint_backend_error;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    default:
	break;
    }

    set_mfa(session);
    if (session->want_mfa == BISTATE_YES) {
	*hint = hint_denied_by_acl;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    }

    /*
     * Use the login credential when configured. A user with only
     * "password pap = clear" has no login credential, so fall back to the
     * PAP slot; set_pwdat() resolves "password pap = login" to PW_LOGIN.
     */
    set_pwdat(session, &pwdat, &pw_ix);
    if (pwdat == &passwd_deny_dflt) {
	pw_ix = PW_PAP;
	set_pwdat(session, &pwdat, &pw_ix);
    }

    if (!pwdat) {
	*hint = hint_nopass;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    }

    switch (pwdat->type) {
    case S_mavis:
	/* MAVIS-only credential: no challenge is possible in EAP-TTLS. */
	*hint = hint_backend_error;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    case S_error:
	*hint = hint_error;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    case S_deny:
	*hint = hint_denied;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    case S_unknown:
	*hint = hint_nopass;
	report_auth(session, "radius eap-ttls pap login", *hint, S_deny);
	return S_deny;
    default:
	break;
    }

    res = check_access(session, pwdat, (char *) password, hint, resp);
    if (res == S_permit && session->profile)
	res = author_eval_profile(session, session->profile,
				  session->ctx->realm->script_profile_parent_first);

    // as in eap_authorize(): a regex match error or malformed backend data fails the login; eap.c caches the result
    if (session->bad_backend_data)
	res = S_deny;
    // as in eap_identity_authorize_final(): the reply has all configured attributes
    if (res == S_permit && session->radius_data && session->radius_data->attr_dropped) {
	report(session, LOG_ERR, ~0, "user %s: the Access-Accept does not have all configured attributes, access is rejected",
	       session->username.txt);
	*hint = hint_denied_profile;
	res = S_deny;
    }

    report_auth(session, "radius eap-ttls pap login", *hint, res);
    return res;
}
#endif				/* WITH_SSL */

static char *set_welcome_banner(tac_session *session, struct log_item *fmt_dflt)
{
    if (session->welcome_banner)
	return session->msg.txt;

    struct stat st;
    if ((session->ctx->realm->last_backend_failure + session->ctx->realm->backend_failure_period >= io_now.tv_sec) &&
	session->ctx->realm->backend_failure_file && !stat(session->ctx->realm->backend_failure_file, &st))
	session->ctx->realm->last_backend_failure = st.st_mtime;

    struct log_item *fmt = ((session->ctx->host->authfallback != TRISTATE_YES)
			    || !session->ctx->host->welcome_banner_fallback
			    || (session->ctx->realm->last_backend_failure + session->ctx->realm->backend_failure_period < io_now.tv_sec))
	? session->ctx->host->welcome_banner : session->ctx->host->welcome_banner_fallback;

    if (!fmt)
	fmt = fmt_dflt;

    if (fmt)
	session->welcome_banner = eval_log_format(session, session->ctx, NULL, fmt, io_now.tv_sec, NULL);
    else
	session->welcome_banner = "";

    return session->welcome_banner;
}

static char *set_motd_banner(tac_session *session)
{
    struct log_item *fmt = session->motd_banner ? session->motd_banner : session->ctx->host->motd;

    if (!fmt)
	fmt = li_motd_dflt;

    if (session->motd || (session->user->hushlogin == TRISTATE_YES)
	|| (session->user->hushlogin == TRISTATE_DUNNO && session->profile && session->profile->hushlogin == TRISTATE_YES)) {
	session->motd = session->user_msg.txt;
	return NULL;
    }

    size_t motd_len = 0;
    session->motd = eval_log_format(session, session->ctx, NULL, fmt, io_now.tv_sec, &motd_len);
    if (session->user->msg) {
	size_t msg_len = strlen(session->user->msg);
	char *m = mem_alloc(session->mem, motd_len + msg_len + 1);
	memcpy(m, session->motd, motd_len);
	memcpy(m + motd_len, session->user->msg, msg_len + 1);
	session->motd = m;
    }
    return session->motd;
}

// A different user name starts a new identity: no module choice, user, answer, credential or message of the earlier name stays.
// The dialog (banner, privilege level, enable step) goes on. Users that the session holds stay held until it ends.
static void session_new_username(tac_session *session, char *txt, size_t len)
{
    str_set(&session->username, txt, len);
    str_set(&session->username_orig, NULL, 0);
    session->username_rewritten = BISTATE_NO;
    session->rewritten_before_lookup = BISTATE_NO;
    session->backend_set = BISTATE_NO;
    session->backend = NULL;
    session->user = NULL;
    session->user_is_session_specific = BISTATE_NO;
    session->profile = NULL;
    session->enable = NULL;
    session->authorized = BISTATE_NO;
    session->flag_mavis_info = (session->ctx->realm->mavis_userdb == TRISTATE_YES) ? 0 : 1;
    session->flag_mavis_auth = BISTATE_NO;
    session->flag_mavis_mfa = BISTATE_NO;
    session->want_mfa = BISTATE_NO;
    session->mavisauth_res = S_unknown;
    session->mavis_noanswer = BISTATE_NO;
    session->mavis_latency = 0;
    session->bad_backend_data = BISTATE_NO;
    for (size_t i = 0; i < sizeof(session->mavis_custom_attr) / sizeof(session->mavis_custom_attr[0]); i++)
	session->mavis_custom_attr[i] = NULL;
    if (session->password)
	cleanse_string(session->password);
    session->password = NULL;
    if (session->password_new)
	cleanse_string(session->password_new);
    session->password_new = NULL;
    session->password_bad = BISTATE_NO;
    session->password_bad_again = BISTATE_NO;
    session->password_expiry = -1;
    session->passwd_oneshot = BISTATE_NO;
    session->passwd_mustchange = BISTATE_NO;
    mem_free(session->mem, &session->challenge);
    session->challenge_not_required = BISTATE_NO;
    session->flag_chalresp = BISTATE_NO;
    session->rulename = NULL;
    session->result = NULL;
    session->msgid = NULL;
    str_set(&session->action, NULL, 0);
    str_set(&session->hint, NULL, 0);
    str_set(&session->message, NULL, 0);
    str_set(&session->user_msg, NULL, 0);
    str_set(&session->label, NULL, 0);
    session->motd = NULL;
    session->motd_banner = NULL;
    session->password_prompt = NULL;
    session->flag_rule_prompt = BISTATE_NO;
    session->debug = session->ctx->debug;
}

static void do_chpass(tac_session *session)
{
    char *info = "password change";
    enum hint_enum hint = hint_nosuchuser;

    if (!session->username.txt[0] && session->authen_data->msg) {
	session_new_username(session, session->authen_data->msg, session->authen_data->msg_len);
	session->authen_data->msg = NULL;
    }
    if (!session->username.txt[0]) {
	session->msg.txt = eval_log_format(session, session->ctx, NULL, li_username, io_now.tv_sec, &session->msg.len);
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_GETUSER, set_welcome_banner(session, li_user_access_verification), 0, NULL, 0, 0);
	str_set(&session->msg, NULL, 0);
	return;
    }

    if (!session->password && session->authen_data->msg) {
	session->password = session->authen_data->msg;
	session->authen_data->msg = NULL;
	if (password_requirements_failed(session, info))
	    return;
    }
    if (!session->password) {
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_GETDATA,
			  eval_log_format(session, session->ctx, NULL, li_password_old, io_now.tv_sec, NULL), 0, NULL, 0, TAC_PLUS_REPLY_FLAG_NOECHO);
	str_set(&session->user_msg, NULL, 0);
	return;
    }

    if (!session->password[0]) {
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL,
			  eval_log_format(session, session->ctx, NULL, li_password_abort, io_now.tv_sec, NULL), 0, NULL, 0, 0);
	return;
    }
    if (!session->password_new && session->authen_data->msg) {
	session->password_new = session->authen_data->msg;
	session->authen_data->msg = NULL;
	if (password_requirements_failed(session, info))
	    return;
    }

    if (!session->password_new) {
	send_authen_reply(session, session->chpass ? TAC_PLUS_AUTHEN_STATUS_GETPASS : TAC_PLUS_AUTHEN_STATUS_GETDATA,
			  eval_log_format(session, session->ctx, NULL, li_password_new, io_now.tv_sec, NULL), 0, NULL, 0, TAC_PLUS_REPLY_FLAG_NOECHO);
	str_set(&session->user_msg, NULL, 0);
	return;
    }
    if (!session->password_new[0]) {
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL,
			  eval_log_format(session, session->ctx, NULL, li_password_abort, io_now.tv_sec, NULL), 0, NULL, 0, 0);
	return;
    }
    if (!session->authen_data->msg) {
	send_authen_reply(session, session->chpass ? TAC_PLUS_AUTHEN_STATUS_GETPASS : TAC_PLUS_AUTHEN_STATUS_GETDATA,
			  eval_log_format(session, session->ctx, NULL, li_password_again, io_now.tv_sec, NULL), 0, NULL, 0, TAC_PLUS_REPLY_FLAG_NOECHO);
	return;
    }

    int nomatch = strcmp(session->authen_data->msg, session->password_new);
    // the confirmation is a copy of the new password: erase it; a MAVIS answer runs this function again
    if (session->authen_data->msg != session->password_new) {
	memwipe(session->authen_data->msg, session->authen_data->msg_len);
	session->authen_data->msg = nomatch ? NULL : session->password_new;
    }
    if (nomatch) {
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL,
			  eval_log_format(session, session->ctx, NULL, li_password_nomatch, io_now.tv_sec, NULL), 0, NULL, 0, 0);
	return;
    }

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info_login(session, do_chpass))
	return;

    enum pw_ix pw_ix = PW_LOGIN;
    struct pwdat *pwdat = NULL;
    // a change that went to the backend needs its answer: set_pwdat() drops the result in the fallback period
    enum token chpw_res = session->mavisauth_res == S_unknown ? S_deny : session->mavisauth_res;
    set_pwdat(session, &pwdat, &pw_ix);
    if (session->flag_mavis_auth)
	session->mavisauth_res = chpw_res;

    if (refuse_tac_session(session, info, pw_ix))
	return;

    // the change cannot succeed (a regex match error, or malformed backend data): the backend does not get it
    if (session->bad_backend_data && !session->flag_mavis_auth) {
	report_auth(session, info, hint_denied, S_deny);
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL, NULL, 0, NULL, 0, 0);
	return;
    }

    // Send password changes for cached credentials and temporary MAVIS profiles to MAVIS.
    int mavis_cached = session->user && pwdat != &passwd_deny_dflt && pwdat == session->user->passwd[PW_MAVIS];
    int mavis_mustchange = session->user && session->user_is_session_specific && session->passwd_mustchange;
    if (!session->flag_mavis_auth
	&& (((session->ctx->realm->mavis_login_prefetch != TRISTATE_YES) && !session->user)
	    || (session->user && pw_ix == PW_MAVIS) || mavis_cached || mavis_mustchange)) {
	session->flag_mavis_auth = 1;
	// only the answer to this request counts, see the S_deny after set_pwdat()
	session->mavisauth_res = S_unknown;
	mavis_lookup(session, do_chpass, AV_V_TACTYPE_CHPW, PW_LOGIN);
	return;
    }

    if (session->flag_mavis_auth && session->mavisauth_res == S_unknown)
	session->mavisauth_res = S_deny;

    char *resp = NULL;
    enum token res = check_access(session, pwdat, session->password_new, &hint, &resp);

    if (refuse_backend_error(session, res, info, hint))
	return;

    if (res == S_permit) {
	session->passwd_mustchange = 0;
	if (resp) {
	    str_set(&session->user_msg, resp, 0);
	} else
	    session->user_msg.txt = eval_log_format(session, session->ctx, NULL, li_password_changed, io_now.tv_sec, &session->user_msg.len);
	resp = set_motd_banner(session);
    }

    authen_final(session, res, info, hint, resp, 0, NULL, 0);
}

static void send_password_prompt(tac_session *session, enum pw_ix pw_ix, void (*f)(tac_session *))
{
    if ((session->ctx->realm->chalresp == TRISTATE_YES) && (!session->user || ((pw_ix == PW_MAVIS) && (TRISTATE_NO != session->user->chalresp)))) {
	if (!session->flag_chalresp) {
	    session->flag_chalresp = 1;
	    mavis_lookup(session, f, AV_V_TACTYPE_CHAL, PW_LOGIN);
	    return;
	}
	if (session->challenge) {
	    size_t resp_len = 0;
	    size_t chal_len = strlen(session->challenge);
	    char *resp = eval_log_format(session, session->ctx, NULL, li_response, io_now.tv_sec, &resp_len);
	    str_t user_msg = session->user_msg;
	    size_t chal_size = 40 + chal_len + resp_len + user_msg.len;
	    char *chal = Xcalloc(1, chal_size);
	    char *t = chal;
	    if (!session->welcome_banner || !session->welcome_banner[0])
		*t++ = '\n';
	    memcpy(t, session->challenge, chal_len);
	    t += chal_len;
	    *t++ = '\n';
	    memcpy(t, resp, resp_len);
	    t += resp_len;
	    *t = 0;
	    char *prompt = chal;
	    if (!session->welcome_banner) {
		// ${umessage} is not escaped, so the challenge goes there, before the user message
		if (user_msg.len)
		    memcpy(t, user_msg.txt, user_msg.len);
		t += user_msg.len;
		*t = 0;
		str_set(&session->user_msg, chal, t - chal);
		prompt = set_welcome_banner(session, li_motd_dflt);
		session->user_msg = user_msg;
	    }
	    send_authen_reply(session,
			      TAC_PLUS_AUTHEN_STATUS_GETPASS, prompt, 0, NULL, 0,
			      (session->ctx->realm->chalresp_noecho == TRISTATE_YES) ? TAC_PLUS_REPLY_FLAG_NOECHO : 0);
	    free(chal);
	    return;
	}
    }

    session->msg.txt = eval_log_format(session, session->ctx, NULL, li_password, io_now.tv_sec, &session->msg.len);
    session->welcome_banner = set_welcome_banner(session, li_user_access_verification);
    str_set(&session->msg, NULL, 0);

    send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_GETPASS, session->welcome_banner, 0, NULL, 0, TAC_PLUS_REPLY_FLAG_NOECHO);
}

/* enable with login password */
static void do_enable_login(tac_session *session)
{
    char info[40];
    snprintf(info, sizeof(info), "enable %d", session->priv_lvl);

    enum hint_enum hint = hint_nosuchuser;
    char *resp = eval_log_format(session, session->ctx, NULL, li_permission_denied, io_now.tv_sec, NULL);

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info_login(session, do_enable_login))
	return;


    enum pw_ix pw_ix = PW_LOGIN;
    struct pwdat *pwdat = NULL;
    set_pwdat(session, &pwdat, &pw_ix);

    if (refuse_tac_session(session, info, pw_ix))
	return;

    if (session->authen_data->msg) {
	session->password = session->authen_data->msg;
	session->authen_data->msg = NULL;
	if (password_requirements_failed(session, info))
	    return;
    }

    if (!session->password) {
	session->welcome_banner = "";
	send_password_prompt(session, pw_ix, do_enable_login);
	return;
    }

    if (query_mavis_auth_login(session, do_enable_login, pw_ix))
	return;

    enum token res = check_access(session, pwdat, session->password, &hint, &resp);
    if (refuse_backend_error(session, res, info, hint))
	return;
    if (res == S_permit)
	resp = NULL;

    authen_final(session, res, info, hint, resp, 0, NULL, 0);
}

static void do_enable_getuser(tac_session *);

static void do_enable_augmented(tac_session *session)
{
    char *info = "enable login";
    enum token res = S_deny;
    enum hint_enum hint = hint_denied;
    char *u;
    char *resp = eval_log_format(session, session->ctx, NULL, li_permission_denied, io_now.tv_sec, NULL);

    // read the line once (the MAVIS answer calls this function again), before the device script sees the user name
    if (!session->enable_augmented_line) {
	if (!session->authen_data->msg) {
	    send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_GETPASS,
			      eval_log_format(session, session->ctx, NULL, li_password, io_now.tv_sec, NULL), 0, NULL, 0,
			      TAC_PLUS_REPLY_FLAG_NOECHO);
	    return;
	}
	u = strchr(session->authen_data->msg, ' ');
	if (!u || u == session->authen_data->msg) {
	    cleanse_string(session->authen_data->msg);
	    authen_final(session, S_deny, info, hint, resp, 0, NULL, 0);
	    return;
	}
	session->enable_augmented_line = BISTATE_YES;
	size_t len = u - session->authen_data->msg;
	*u++ = 0;
	session_new_username(session, session->authen_data->msg, len);
	session->password = u;
	session->authen_data->msg = NULL;
    }

    if (set_tac_user(session, info))
	return;

    // a "rewrite user" can leave an empty user name
    if (!session->username.txt[0]) {
	authen_final(session, S_deny, info, hint, resp, 0, NULL, 0);
	return;
    }

    // after the device script: the password ACL can read its label
    if (password_requirements_failed(session, info))
	return;

    if (query_mavis_info_login(session, do_enable_augmented))
	return;

    enum pw_ix pw_ix = PW_LOGIN;
    struct pwdat *pwdat = NULL;
    set_pwdat(session, &pwdat, &pw_ix);

    if (refuse_tac_session(session, info, pw_ix))
	return;

    if (query_mavis_auth_login(session, do_enable_augmented, pw_ix))
	return;

    cfg_get_enable(session, &session->enable);
    if (refuse_error_password(session, info, session->enable))
	return;

    if (session->enable && session->enable->type == S_login)
	res = check_access(session, pwdat, session->password, &hint, &resp);

    if (refuse_backend_error(session, res, info, hint))
	return;
    if (res == S_permit)
	resp = NULL;

    authen_final(session, res, info, hint, resp, 0, NULL, 0);
}

static void do_enable(tac_session *session)
{
    char info[40];
    snprintf(info, sizeof(info), "enable %d", session->priv_lvl);
    enum token res = S_deny;
    enum hint_enum hint = hint_denied;

    if ((session->ctx->host->augmented_enable == TRISTATE_YES) && (S_permit == eval_tac_acl(session, session->ctx->realm->enable_user_acl, S_realm))
	) {
	session_new_username(session, "", 0);
	session->authfn = do_enable_augmented;
	do_enable_augmented(session);
	return;
    }

    // a placeholder user name (enable user acl) stands for no user; the ACL can set a label, so evaluate it once here
    int placeholder = session->username.txt[0] && S_permit == eval_tac_acl(session, session->ctx->realm->enable_user_acl, S_realm);
    if ((!session->username.txt[0] || placeholder)
	&& !session->enable_getuser && (session->ctx->host->anon_enable == TRISTATE_NO)) {
	session->enable_getuser = 1;
	session_new_username(session, "", 0);
	session->authfn = do_enable_getuser;
	do_enable_getuser(session);
	return;
    }

    if (set_tac_user(session, info))
	return;

    enum pw_ix pw_ix = PW_LOGIN;
    struct pwdat *pwdat = NULL;
    set_pwdat(session, &pwdat, &pw_ix);

    if (refuse_tac_session(session, info, pw_ix))
	return;

    if (query_mavis_info(session, do_enable, PW_LOGIN))
	return;

    // without a user name, or with a placeholder name, there is no user to find
    int unknown_user = !session->user && session->username.txt[0] && !placeholder;
    // a lookup without an answer is not "user not found": the device enable password does not apply
    if (unknown_user && session->mavis_noanswer) {
	authen_final(session, S_deny, info, hint_backend_error, eval_log_format(session, session->ctx, NULL, li_permission_denied, io_now.tv_sec, NULL), 0, NULL, 0);
	return;
    }
    // a back-end error is not "user not found" either, unless the device falls back (as in do_author())
    if (unknown_user && session->ctx->host->authfallback != TRISTATE_YES && refuse_backend_error(session, session->mavisauth_res, info, hint_backend_error))
	return;

    if (!session->enable)
	cfg_get_enable(session, &session->enable);
    if (refuse_error_password(session, info, session->enable))
	return;

    if (session->enable && session->enable_getuser && (session->enable->type == S_permit)) {
	res = S_permit;
	hint = hint_permitted;
    } else {
	if (session->user && session->enable && (session->enable->type == S_login)) {
	    session->authfn = do_enable_login;
	    session->flag_mavis_auth = 0;
	    do_enable_login(session);
	    return;
	}
	if ((!session->enable || (session->enable->type != S_permit)) && !session->authen_data->msg) {
	    send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_GETPASS,
			      eval_log_format(session, session->ctx, NULL, session->enable_getuser ? li_enable_password : li_password, io_now.tv_sec, NULL),
			      0, NULL, 0, TAC_PLUS_REPLY_FLAG_NOECHO);
	    return;
	}

	if (session->enable) {	// no user name: an ASA "enable password" hash has none in it
	    res = compare_pwdat(session->enable, NULL, session->authen_data->msg, &hint);
	    if (session->authen_data->msg)
		cleanse_string(session->authen_data->msg);
	}
    }

    char *resp = (res == S_permit) ? NULL : eval_log_format(session, session->ctx, NULL, li_permission_denied, io_now.tv_sec, NULL);

    authen_final(session, res, info, hint, resp, 0, NULL, 0);
}

static void do_ascii_login(tac_session *session)
{
    char *info = "shell login";
    enum hint_enum hint = hint_nosuchuser;
    char *resp = NULL, *m;
    enum token res = S_deny;

    if (!session->username.txt[0] && session->authen_data->msg) {
	session_new_username(session, session->authen_data->msg, session->authen_data->msg_len);
	session->authen_data->msg = NULL;
    }

    if (!session->username.txt[0]) {
	session->msg.txt = eval_log_format(session, session->ctx, NULL, li_username, io_now.tv_sec, &session->msg.len);
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_GETUSER, set_welcome_banner(session, li_user_access_verification), 0, NULL, 0, 0);
	str_set(&session->msg, NULL, 0);
	return;
    }

    // malformed data in the INFO or AUTH answer: no password can pass, the client gets MAVIS_PARSE_ERROR at once
    if (session->bad_backend_data) {
	report_auth(session, info, hint_failed, S_deny);
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL, session->user_msg.txt, 0, NULL, 0, 0);
	return;
    }

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info_login(session, do_ascii_login))
	return;

    enum pw_ix pw_ix = PW_LOGIN;
    struct pwdat *pwdat = NULL;
    set_pwdat(session, &pwdat, &pw_ix);

    if (refuse_tac_session(session, info, pw_ix))
	return;

    if (!pwdat || (pwdat->type != S_permit) || session->challenge || session->passwd_oneshot) {
	if (session->authen_data->msg) {
	    session->password = session->authen_data->msg;
	    session->authen_data->msg = NULL;
	    if (password_requirements_failed(session, info))
		return;
	}

	if (!session->password) {
	    eval_ruleset_prompt(session);
	    send_password_prompt(session, pw_ix, do_ascii_login);
	    return;
	}

	if ((session->ctx->realm->chpass == TRISTATE_YES) && !session->challenge && !session->passwd_oneshot
	    && (!session->user || ((session->user->chalresp != TRISTATE_YES) && !session->user->passwd_oneshot))
	    && (!session->password[0] && (pw_ix == PW_MAVIS || (session->ctx->realm->mavis_userdb == TRISTATE_YES)))) {
	    // the session erases the copy when it ends
	    session->password = NULL;
	    session->authfn = do_chpass;
	    session->flag_mavis_auth = 0;
	    session->user_msg.txt = eval_log_format(session, session->ctx, NULL, li_password_change_dialog, io_now.tv_sec, &session->user_msg.len);
	    do_chpass(session);
	    return;
	}
    }

    if (query_mavis_auth_login(session, do_ascii_login, pw_ix))
	return;

    if (session->user && session->password && password_is_bad(session, session->password)) {
	/* Safeguard against router-initiated login retries. Stops
	 * backend from prematurely locking the user's account,
	 * eventually.
	 */
	res = S_deny;
	hint = hint_failed_password_retry;
	// a backend answer for this response must not decide the next response
	session->mavisauth_res = S_unknown;
	session->password_bad_again = 1;
	cleanse_string(session->password);
	session->password = NULL;
    } else {
	res = check_access(session, pwdat, session->password, &hint, &resp);
	session->password_bad_again = 0;
    }

    if (refuse_backend_error(session, res, info, hint))
	return;

    switch (res) {
    case S_permit:
	if (session->passwd_mustchange) {
	    if (!session->user_msg.txt)
		session->user_msg.txt = eval_log_format(session, session->ctx, NULL, li_change_password, io_now.tv_sec, &session->user_msg.len);
	    session->flag_mavis_auth = 0;
	    session->authfn = do_chpass;
	    do_chpass(session);
	    return;
	}

	if (session->user->valid_until && session->user->valid_until < io_now.tv_sec + session->ctx->realm->warning_period)
	    session->user_msg.txt = eval_log_format(session, session->ctx, NULL, li_account_expires, io_now.tv_sec, &session->user_msg.len);
	char *resp = set_motd_banner(session);

	authen_final(session, res, info, hint, resp, 0, NULL, 0);
	return;
    default:
	report_auth(session, info, hint, res);
	;
    }

    if (++session->authen_data->iterations < session->ctx->host->authen_max_attempts) {
	m = eval_log_format(session, session->ctx, NULL, session->challenge ? li_response_incorrect_retry : li_password_incorrect_retry,
			    io_now.tv_sec, NULL);
	session->flag_mavis_auth = 0;
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_GETPASS, m, 0, NULL, 0, TAC_PLUS_REPLY_FLAG_NOECHO);
    } else {
	m = eval_log_format(session, session->ctx, NULL, session->challenge ? li_response_incorrect : li_password_incorrect, io_now.tv_sec, NULL);
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL, m, 0, NULL, 0, 0);
    }
}

static void do_enable_getuser(tac_session *session)
{
    char *info = "enforced enable login";
    enum hint_enum hint = hint_nosuchuser;
    char *resp = eval_log_format(session, session->ctx, NULL, li_enable_password_incorrect, io_now.tv_sec, NULL);
    enum token res = S_deny;

    if (!session->username.txt[0] && session->authen_data->msg) {
	session_new_username(session, session->authen_data->msg, session->authen_data->msg_len);
	session->authen_data->msg = NULL;
    }

    if (!session->username.txt[0]) {
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_GETUSER,
			  eval_log_format(session, session->ctx, NULL, li_username, io_now.tv_sec, NULL), 0, NULL, 0, 0);
	return;
    }

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info_login(session, do_enable_getuser))
	return;

    enum pw_ix pw_ix = PW_LOGIN;
    struct pwdat *pwdat = NULL;
    set_pwdat(session, &pwdat, &pw_ix);

    if (refuse_tac_session(session, info, pw_ix))
	return;

    if (session->authen_data->msg) {
	session->password = session->authen_data->msg;
	session->authen_data->msg = NULL;
	if (password_requirements_failed(session, info))
	    return;
    }

    if (!session->password) {
	send_password_prompt(session, pw_ix, do_enable_getuser);
	return;
    }

    if (query_mavis_auth_login(session, do_enable_getuser, pw_ix))
	return;

    set_pwdat(session, &pwdat, &pw_ix);

    res = check_access(session, pwdat, session->password, &hint, &resp);
    mem_free(session->mem, &session->challenge);

    report_auth(session, info, hint, res);

    if (res == S_permit) {
	session->authfn = do_enable;
	do_enable(session);
    } else
	send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL, resp, 0, NULL, 0, 0);
}

#ifdef WITH_CRYPTO
#define MSCHAP_TAC_PRE_LEN 1
#define MSCHAP_RAD_PRE_LEN 2
#define MSCHAPv1_CHALLENGE_LEN 8
#define MSCHAPv2_CHALLENGE_LEN 16
#define MSCHAP_LM_RESPONSE_LEN 24
#define MSCHAP_NT_RESPONSE_LEN 24
#define MSCHAP_TAC_RESPONSE_LEN 49
#define MSCHAP_RAD_RESPONSE_LEN 50
#define MSCHAP_NT_HASH_LEN 16

/* 0: out is set. DES can be missing, e.g. without the OpenSSL 3 legacy provider. */
static int mschap_desencrypt(u_char *in, u_char key[7], u_char out[8])
{
    unsigned char key_par[8];

    // make room for parity bits
    key_par[0] = key[0] & 0xfe;
    key_par[1] = ((key[0] << 7) | (key[1] >> 1)) & 0xfe;
    key_par[2] = ((key[1] << 6) | (key[2] >> 2)) & 0xfe;
    key_par[3] = ((key[2] << 5) | (key[3] >> 3)) & 0xfe;
    key_par[4] = ((key[3] << 4) | (key[4] >> 4)) & 0xfe;
    key_par[5] = ((key[4] << 3) | (key[5] >> 5)) & 0xfe;
    key_par[6] = ((key[5] << 2) | (key[6] >> 6)) & 0xfe;
    key_par[7] = (key[6] << 1) & 0xfe;

    // ensure odd parity
    for (int i = 0; i < 8; i++) {
	uint8_t r = key_par[i];
	uint8_t p = 1;
	while (r) {
	    if (r & 1)
		p ^= 1;
	    r >>= 1;
	}
	key_par[i] |= p;
    }

    EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
    int out_len = 0;
    int tmp_len = 0;
    int ok = ctx && EVP_EncryptInit_ex(ctx, EVP_des_ecb(), NULL, key_par, NULL) == 1 && EVP_CIPHER_CTX_set_padding(ctx, 0) == 1
	&& EVP_EncryptUpdate(ctx, out, &out_len, in, 8) == 1 && out_len == 8
	&& EVP_EncryptFinal_ex(ctx, out + out_len, &tmp_len) == 1 && tmp_len == 0;
    EVP_CIPHER_CTX_free(ctx);
    return ok ? 0 : -1;
}

static int mschap_chalresp(u_char chal[MSCHAPv1_CHALLENGE_LEN], u_char nt_hash[MSCHAP_NT_HASH_LEN], u_char out[MSCHAP_NT_RESPONSE_LEN])
{
    u_char hash_padded[21] = { 0 };

    memcpy(hash_padded, nt_hash, MSCHAP_NT_HASH_LEN);

    if (mschap_desencrypt(chal, hash_padded, out) || mschap_desencrypt(chal, hash_padded + 7, out + 8)
	|| mschap_desencrypt(chal, hash_padded + 14, out + 16))
	return -1;
    return 0;
}

static int mschap_nthash(char *password, u_char nt_hash[MSCHAP_NT_HASH_LEN])
{
    char *buf = NULL;
    size_t buf_len = 0;

    if (utf8_to_utf16le(password, strlen(password), &buf, &buf_len))
	return -1;

    myMD4_CTX context;
    MD4Init(&context);
    MD4Update(&context, (u_char *) buf, buf_len);
    MD4Final(nt_hash, &context);
    memwipe(buf, buf_len);
    free(buf);
    return 0;
}

//#define WITH_RADIUS_A_MS_CHAP_MPPE_KEYS
#ifdef WITH_RADIUS_A_MS_CHAP_MPPE_KEYS
static void mschap_deshash(u_char *clear, u_char *cypher)
{
    mschap_desencrypt((u_char *) "KGS!@#$%", clear, cypher);
}

static void mschap_lmhash(char *password, u_char *hash)
{
    u_char upassword[14] = { 0 };

    for (unsigned int i = 0; i < sizeof(upassword) && password[i]; i++)
	upassword[i] = (u_char) toupper((int) (password[i]));

    mschap_deshash(upassword, hash);
    mschap_deshash(upassword + 7, hash + 8);
}
#endif

static void mschap_helper(tac_session *session, enum token *res, enum hint_enum *hint, char **resp, u_char *nt_hash, int *nt_hash_set)
{
    if (session->mavisauth_res == S_error) {
	// no authentication fallback for CHAP and MS-CHAP
	*res = S_error;
	*hint = hint_backend_error;
	return;
    }
    if (session->user) {
	if (session->mavisauth_res != S_unknown) {
	    *res = session->mavisauth_res;
	    if (*res == S_permit && session->mschap.nt_key && nt_hash && nt_hash_set) {
		char *s = session->mschap.nt_key;
		if (s && strlen(s) == 2 * MSCHAP_NT_HASH_LEN) {
		    int all_hex = 1;
		    for (int i = 0; i < 2 * MSCHAP_NT_HASH_LEN && all_hex; i++)
			all_hex = isxdigit(s[i]);
		    if (all_hex) {
			for (int i = 0; i < MSCHAP_NT_HASH_LEN; i++, s += 2)
			    nt_hash[i] = hexbyte(s);
			*nt_hash_set = 1;
		    }
		}
	    }
	} else if (session->user->passwd[PW_MSCHAP]->type == S_clear) {
	    u_char nt_response[MSCHAP_NT_RESPONSE_LEN];
	    u_char nt_hash_tmp[MSCHAP_NT_HASH_LEN];
	    if (!nt_hash)
		nt_hash = nt_hash_tmp;
	    if (mschap_nthash(session->user->passwd[PW_MSCHAP]->value, nt_hash))
		report(session, LOG_ERR, ~0, "the MS-CHAP password of user %s is not valid UTF-8", session->username.txt);
	    else if (mschap_chalresp(session->mschap.challenge, nt_hash, nt_response))
		report(session, LOG_ERR, ~0, "DES failed: no MS-CHAP response to compare (is the OpenSSL legacy provider available?)");
	    else if (!memcmp_const_time(nt_response, session->mschap.nt_response, MSCHAP_NT_RESPONSE_LEN)) {
		*res = S_permit;
		if (nt_hash_set)
		    *nt_hash_set = 1;
	    }
	} else {
	    *hint = hint_no_cleartext;
	}

	user_expiry_check(res, session->user, hint);
	if (*res == S_permit) {
	    session->mavisauth_res = S_permit;
	    *res = check_access(session, NULL, session->user->passwd[PW_MSCHAP]->value, hint, resp);
	} else {
	    *hint = hint_failed;
	    *res = S_deny;
	}
    }
}

static void do_mschap(tac_session *session)
{
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;
    char *info = (session->mschap.version == 1) ? "mschap login" : "mschapv2 login";

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info_mschap(session, do_mschap))
	return;

    if (refuse_tac_session(session, info, PW_MSCHAP))
	return;

    if (query_mavis_mschap_login(session, do_mschap, PW_MSCHAP))
	return;

    char *resp = NULL;
    mschap_helper(session, &res, &hint, &resp, NULL, NULL);

    authen_final(session, res, info, hint, resp, 0, NULL, 0);
}

static void do_mschapv1(tac_session *session)
{
    if (session->authen_data->data_len == MSCHAP_TAC_PRE_LEN + MSCHAPv1_CHALLENGE_LEN + MSCHAP_TAC_RESPONSE_LEN) {
	session->mschap.version = 1;
	session->mschap.challenge = session->authen_data->data + MSCHAP_TAC_PRE_LEN;
	session->mschap.challenge_len = MSCHAPv1_CHALLENGE_LEN;
	session->mschap.nt_response = session->authen_data->data + session->authen_data->data_len - MSCHAP_TAC_RESPONSE_LEN + MSCHAP_LM_RESPONSE_LEN;
	do_mschap(session);
	return;
    }
    report_auth(session, "mschap login", hint_invalid_challenge_length, S_deny);
    send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL, NULL, 0, NULL, 0, 0);
}

static void mschapv2_challenghash(u_char peer_challenge[MSCHAPv2_CHALLENGE_LEN], u_char auth_challenge[MSCHAPv2_CHALLENGE_LEN], char *username,
				  u_char out[MSCHAPv1_CHALLENGE_LEN])
{
    uint8_t digest[SHA_DIGEST_LENGTH];
    struct iovec iov[3] = {
	{.iov_base = (void *) peer_challenge,.iov_len = MSCHAPv2_CHALLENGE_LEN },
	{.iov_base = (void *) auth_challenge,.iov_len = MSCHAPv2_CHALLENGE_LEN },
	{.iov_base = (void *) username,.iov_len = strlen(username) }
    };
    sha1v(digest, sizeof(digest), iov, 3);
    memcpy(out, digest, MSCHAPv1_CHALLENGE_LEN);
}

static void do_mschapv2(tac_session *session)
{
    if (session->authen_data->data_len == MSCHAP_TAC_PRE_LEN + MSCHAPv2_CHALLENGE_LEN + MSCHAP_TAC_RESPONSE_LEN) {
	session->mschap.version = 2;
	session->mschap.challenge = session->authen_data->data + MSCHAP_TAC_PRE_LEN;
	session->mschap.challenge_len = MSCHAPv2_CHALLENGE_LEN;
	u_char *response = session->authen_data->data + session->authen_data->data_len - MSCHAP_TAC_RESPONSE_LEN;
	u_char *chal = mem_alloc(session->mem, MSCHAPv1_CHALLENGE_LEN);
	// The peer challenge is the first MSCHAPv2_CHALLENGE_LEN bytes of the response.
	// session->mschap.nt_response is still NULL here; it is set a few lines below.
	// (The RADIUS path in this file already passes the response pointer, with that comment.)
	mschapv2_challenghash(response, session->mschap.challenge, session->username.txt, chal);
	session->mschap.challenge = chal;
	session->mschap.challenge_len = MSCHAPv1_CHALLENGE_LEN;
	session->mschap.nt_response = response + MSCHAP_LM_RESPONSE_LEN;
	do_mschap(session);
	return;
    }
    report_auth(session, "mschapv2 login", hint_invalid_challenge_length, S_deny);
    send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_FAIL, NULL, 0, NULL, 0, 0);
}
#endif

static void do_login(tac_session *session)
{
    char *info = "ascii login";
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;
    char *resp = NULL;

    if (session->authen_data->data) {
	session->password = (char *) session->authen_data->data;
	session->authen_data->data = NULL;
	if (password_requirements_failed(session, info))
	    return;
    }

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info_login(session, do_login))
	return;

    enum pw_ix pw_ix = PW_LOGIN;
    struct pwdat *pwdat = NULL;
    set_pwdat(session, &pwdat, &pw_ix);

    if (refuse_tac_session(session, info, pw_ix))
	return;

    if (query_mavis_auth_login(session, do_login, pw_ix))
	return;

    res = check_access(session, pwdat, session->password, &hint, &resp);
    if (refuse_backend_error(session, res, info, hint))
	return;

    if (!resp)
	resp = session->user_msg.txt;

    authen_final(session, res, info, hint, resp, 0, NULL, 0);
}

static void do_pap(tac_session *session)
{
    char *info = "pap login";
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;
    char *resp = NULL;

    if (session->authen_data->data) {
	session->password = (char *) session->authen_data->data;
	session->authen_data->data = NULL;
	if (password_requirements_failed(session, info))
	    return;
    }

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info_pap(session, do_pap))
	return;

    enum pw_ix pw_ix = PW_PAP;
    struct pwdat *pwdat = NULL;
    set_pwdat(session, &pwdat, &pw_ix);

    if (pw_ix == PW_LOGIN) {
	session->authfn = do_login;
	session->authen_data->data = (u_char *) session->password;
	do_login(session);
	return;
    }

    if (refuse_tac_session(session, info, pw_ix))
	return;

    if (query_mavis_auth_pap(session, do_pap, pw_ix))
	return;

    res = check_access(session, pwdat, session->password, &hint, &resp);
    if (refuse_backend_error(session, res, info, hint))
	return;

    if (!resp)
	resp = session->user_msg.txt;

    authen_final(session, res, info, hint, resp, 0, NULL, 0);
}

#ifdef TAC_PLUS_AUTHEN_TYPE_SSH
static void do_ssh(tac_session *session)
{
    char *info = "ssh key retrieval";
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info(session, do_ssh, PW_LOGIN))
	return;

    u_char *data = NULL;
    size_t data_len = 0;
    if (session->user) {
#define data_len_max 65535
	data = calloc(1, data_len_max);

	size_t tmp_len = 0;
	if (session->seq_no == 1)
	    session->ssh_key = session->user->ssh_key;

	for (struct ssh_key * tmp_key = session->ssh_key; tmp_key; tmp_key = tmp_key->next)
	    tmp_len += tmp_key->key_len;

	res = tmp_len ? S_permit : S_deny; // FIXME -- is this actually correct, or does it break local fallback on the NAD?

	if (res == S_permit) {
	    res = session->authorized ? S_permit : ((S_deny == author_eval_host(session, session->ctx->host, session->ctx->realm->script_host_parent_first)
						     || S_permit != eval_ruleset(session, session->ctx->realm)) ? S_deny : S_permit);

	    hint = (res == S_permit) ? hint_permitted : hint_denied_by_acl;
	} else
	    hint = hint_denied;

	if (res == S_permit)
	    user_expiry_check(&res, session->user, &hint);

	if (res == S_permit) {
	    u_char *tmp_ptr = data;
	    while (session->ssh_key) {
		if (session->ssh_key->key_len && session->ssh_key->key_len < data_len_max) {
		    if (data_len_max >= 1 + session->ssh_key->key_len) {
			memcpy(tmp_ptr, session->ssh_key->key, session->ssh_key->key_len);
			tmp_ptr += session->ssh_key->key_len;
			*tmp_ptr++ = session->ssh_key->key[0] == '-' ? 1 : 0;
			data_len += 1 + session->ssh_key->key_len;
		    }
		}
		session->ssh_key = session->ssh_key->next;
	    }
	}
#if 0
// FIXME, the specs are incomplete, and the client is under no obligation to
// actually honor the MORE flag.
	tmp_len = 0;
	for (struct ssh_key * tmp_key = session->ssh_key; tmp_key; tmp_key = tmp_key->next)
	    tmp_len += tmp_key->key_len;
	if (tmp_len)
	    res = S_more;
#endif
    }

    if (res == S_permit || res == S_more)
	hint = hint_permitted;

    report_auth(session, info, hint, res);
    send_authen_reply(session, TAC_SYM_TO_CODE(res), NULL, 0, data, data_len, 0);
    if (data)
	free(data);
#undef data_len_max
}
#endif

#ifdef TAC_PLUS_AUTHEN_TYPE_SSHKEY
// This is proof-of-concept code for SSH key validation with minor protocol changes.
// Clients just need to use TAC_PLUS_AUTHEN_TYPE_SSHKEYHASH (8) and put the ssh public
// key hash into the data field. This should be really easy to implement. The daemon
// will return the SSH key that matches the hash.
//
// The key has can easily retrieved using
//     ssh-keygen -lf ~/.ssh/id_rsa.pub
//
// OpenSSH integration is easily possible, too, via AuthorizedKeysCommand.
//
static void do_sshkeyhash(tac_session *session)
{
    char *info = "ssh-key-hash login";
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;
    char *resp = NULL;
    char *key = NULL;

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info(session, do_sshkeyhash, PW_LOGIN))
	return;

    session->ssh_key_hash = (char *) session->authen_data->data;

    if (session->user && session->ssh_key_hash && *session->ssh_key_hash) {
	res = validate_ssh_hash(session, session->ssh_key_hash, &key);

	if (res == S_permit) {
	    res = session->authorized ? S_permit : ((S_deny == author_eval_host(session, session->ctx->host, session->ctx->realm->script_host_parent_first)
						     || S_permit != eval_ruleset(session, session->ctx->realm)) ? S_deny : S_permit);

	    hint = (res == S_permit) ? hint_permitted : hint_denied_by_acl;
	} else
	    hint = hint_denied;

	if (res == S_permit)
	    user_expiry_check(&res, session->user, &hint);
	else if (session->ctx->host->reject_banner)
	    resp = eval_log_format(session, session->ctx, NULL, session->ctx->host->reject_banner, io_now.tv_sec, NULL);
    }

    if (res == S_permit)
	hint = hint_permitted;

    authen_final(session, res, info, hint, resp, 0, (u_char *) key, 0);
}
#endif

#ifdef TAC_PLUS_AUTHEN_TYPE_SSHCERT
// This is proof-of-concept code for SSH certificate validation with minor protocol changes.
// Clients just need to use TAC_PLUS_AUTHEN_TYPE_SSHCERTASH (9) and put the client certificate
// key-id into the data field. The daemon will return a matching AuthorizedPrincipalsFile line. 
//
// OpenSSH integration is easily possible, too, via AuthorizedPrincipalsCommand.
//

static void do_sshcerthash(tac_session *session)
{
    char *info = "ssh-cert-hash login";
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;
    char *resp = NULL;
    char *key = NULL;

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info(session, do_sshcerthash, PW_LOGIN))
	return;

    session->ssh_key_id = (char *) session->authen_data->data;

    if (session->user && session->ssh_key_id && *session->ssh_key_id) {
	res = validate_ssh_key_id(session);
	if (res == S_permit) {
	    res = session->authorized ? S_permit : ((S_deny == author_eval_host(session, session->ctx->host, session->ctx->realm->script_host_parent_first)
						     || S_permit != eval_ruleset(session, session->ctx->realm)) ? S_deny : S_permit);

	    hint = (res == S_permit) ? hint_permitted : hint_denied_by_acl;
	} else
	    hint = hint_denied;

	if (res == S_permit)
	    user_expiry_check(&res, session->user, &hint);
	else if (session->ctx->host->reject_banner)
	    resp = eval_log_format(session, session->ctx, NULL, session->ctx->host->reject_banner, io_now.tv_sec, NULL);
    }

    if (res == S_permit)
	hint = hint_permitted;
    report_auth(session, info, hint, res);

    send_authen_reply(session, TAC_SYM_TO_CODE(res), resp, 0, (u_char *) key, 0, 0);
}
#endif

#ifdef TAC_PLUS_AUTHEN_TYPE_LOCAL
// This is proof-of-concept code that adds MFA push support for users pre-authenticated by the NAD
// (e.g. via public SSH keys available to the NAD, or via X.509 certificates).
//
static void do_local(tac_session *session)
{
    char *info = "local login";
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;
    char *resp = NULL;

    if (set_tac_user(session, info))
	return;

    if (query_mavis_info(session, do_sshkeyhash, PW_LOGIN))
	return;

    if (session->user) {
	res = session->authorized ? S_permit : ((S_deny == author_eval_host(session, session->ctx->host, session->ctx->realm->script_host_parent_first)
						 || S_permit != eval_ruleset(session, session->ctx->realm)) ? S_deny : S_permit);

	hint = (res == S_permit) ? hint_permitted : hint_denied_by_acl;

	if (res == S_permit)
	    user_expiry_check(&res, session->user, &hint);
	else if (session->ctx->host->reject_banner)
	    resp = eval_log_format(session, session->ctx, NULL, session->ctx->host->reject_banner, io_now.tv_sec, NULL);
    }

    if (res == S_permit)
	hint = hint_permitted;

    authen_final(session, res, info, hint, resp, 0, NULL, 0);
}
#endif

void free_reverse(void *payload, void *data __attribute__((unused)))
{
    if (payload) {
	if (((struct revmap *) payload)->name)
	    free(((struct revmap *) payload)->name);
	free(payload);
    }
}

void add_revmap(tac_realm *r, struct in6_addr *address, char *hostname, int ttl, int table)
{
    while (r && !r->idc)
	r = r->parent;
    if (r) {
	struct revmap *rev;
	if (!hostname)
	    hostname = "";
	if (!r->dns_tree_ptr[table])
	    r->dns_tree_ptr[table] = radix_new(free_reverse, NULL);
	rev = radix_lookup(r->dns_tree_ptr[table], address, NULL);
	if (rev) {
	    if (rev->name)
		free(rev->name);
	} else {
	    rev = calloc(1, sizeof(struct revmap));
	    radix_add(r->dns_tree_ptr[table], address, 128, rev);
	}
	rev->name = strdup(hostname);
	rev->ttl = (ttl == -1) ? -1 : io_now.tv_sec + ttl;
    }
}

#ifdef WITH_DNS
static void set_revmap_nac(void *app_ctx, char *hostname, int ttl)
{
    tac_session *session = app_ctx;
    report(session, LOG_DEBUG, DEBUG_DNS_FLAG, "NAC revmap(%s) = %s", session->nac_addr_ascii.txt, hostname ? hostname : "(not found)");
    if (hostname)
	str_set(&session->nac_dns_name, mem_strdup(session->mem, hostname), 0);

    session->revmap_pending = 0;
    session->revmap_timedout = 0;

    add_revmap(session->ctx->realm, &session->nac_address, hostname, ttl, 1);

    if (!session->ctx->revmap_pending && session->resumefn)
	resume_session(session, -1);
}
#endif

void get_revmap_nac(tac_session *session)
{
    tac_realm *r = session->ctx->realm;
    if (session->nac_addr_valid) {
	while (r) {
	    for (int i = 0; i < 3; i++) {
		if (r->dns_tree_ptr[i]) {
		    struct revmap *rev = radix_lookup(r->dns_tree_ptr[i], &session->nac_address, NULL);
		    if (rev && rev->name && (!i || rev->ttl >= io_now.tv_sec)) {
			str_set(&session->nac_dns_name, mem_strdup(session->mem, rev->name), 0);
			report(NULL, LOG_DEBUG, DEBUG_DNS_FLAG, "NAC revmap(%s) = %s [TTL: %lld]", session->nac_addr_ascii.txt, rev->name,
			       (long long) (rev->ttl - io_now.tv_sec));
			return;
		    }
		}
	    }
	    r = r->parent;
	}
    }
#ifdef WITH_DNS
    if (session->ctx->host->lookup_revmap_nac == BISTATE_YES) {
	r = session->ctx->realm;
	while (r && !r->idc)
	    r = r->parent;
	if (r) {
	    session->revmap_pending = 1;
	    report(session, LOG_DEBUG, DEBUG_DNS_FLAG, "Querying NAC revmap (%s)", session->nac_addr_ascii.txt);
	    io_dns_add_addr(r->idc, &session->nac_address, set_revmap_nac, session);
	}
    }
#endif
}

#ifdef WITH_DNS
static void set_revmap_nas(void *app_ctx, char *hostname, int ttl)
{
    struct context *ctx = app_ctx;
    if (!hostname)
	ttl = 60;

    report(NULL, LOG_DEBUG, DEBUG_DNS_FLAG, "NAS revmap(%s) = %s [TTL: %d]", ctx->device_addr_ascii.txt, hostname ? hostname : "(not found)", ttl);

    if (hostname)
	str_set(&ctx->device_dns_name, mem_strdup(ctx->mem, hostname), 0);

    ctx->revmap_pending = 0;
    ctx->revmap_timedout = 0;

    add_revmap(ctx->realm, &ctx->device_addr, hostname, ttl, 1);

    for (rb_node_t * rbnext, *rbn = RB_first(ctx->sessions); rbn && !ctx->ended; rbn = rbnext) {	// a resumed session can end ctx
	tac_session *session = RB_payload(rbn, tac_session *);
	rbnext = RB_next(rbn);

	if (!session->revmap_pending && session->resumefn)
	    resume_session(session, -1);
    }
}
#endif

void get_revmap_nas(tac_session *session)
{
    struct context *ctx = session->ctx;
    if (!ctx->device_dns_name.txt) {
	tac_realm *r = ctx->realm;
	while (r) {
	    for (int i = 0; i < 3; i++) {
		if (r->dns_tree_ptr[i]) {
		    struct revmap *rev = radix_lookup(r->dns_tree_ptr[i], &ctx->device_addr, NULL);
		    if (rev && rev->name && (!i || rev->ttl >= io_now.tv_sec)) {
			str_set(&ctx->device_dns_name, mem_strdup(ctx->mem, rev->name), 0);
			report(NULL, LOG_DEBUG, DEBUG_DNS_FLAG, "NAS revmap(%s) = %s [TTL: %lld]", ctx->device_addr_ascii.txt, rev->name,
			       (long long) (rev->ttl - io_now.tv_sec));
			return;
		    }
		}
	    }
	    r = r->parent;
	}
#ifdef WITH_DNS
	if (ctx->host->lookup_revmap_nas == BISTATE_YES) {
	    r = ctx->realm;
	    while (r && !r->idc)
		r = r->parent;
	    if (r) {
		ctx->revmap_pending = 1;
		report(session, LOG_DEBUG, DEBUG_DNS_FLAG, "Querying NAS revmap (%s)", ctx->device_addr_ascii.txt);
		io_dns_add_addr(r->idc, &ctx->device_addr, set_revmap_nas, ctx);
	    }
	}
#endif
    }
}

#ifdef WITH_DNS
void resume_session(tac_session *session, int cur __attribute__((unused)))
{
    void (*resumefn)(tac_session *) = session->resumefn;
    report(session, LOG_DEBUG, DEBUG_DNS_FLAG, "resuming");
    session->resumefn = NULL;
    if (session->revmap_pending)
	session->revmap_timedout = 1;
    if (session->ctx->revmap_pending)
	session->ctx->revmap_timedout = 1;
    io_sched_del(session->ctx->io, session, (void *) resume_session);
    resumefn(session);
}
#endif

void authen_init(void)
{
    li_user_access_verification = parse_log_format_inline("\"${USER_ACCESS_VERIFICATION}\n\n${message}${umessage}\"", __FILE__, __LINE__);
    li_username = parse_log_format_inline("\"${USERNAME}\"", __FILE__, __LINE__);
    li_password = parse_log_format_inline("\"${PASSWORD}\"", __FILE__, __LINE__);
    li_response = parse_log_format_inline("\"${RESPONSE}\"", __FILE__, __LINE__);
    li_permission_denied = parse_log_format_inline("\"${PERMISSION_DENIED}\"", __FILE__, __LINE__);
    li_enable_password = parse_log_format_inline("\"${ENABLE_PASSWORD}\"", __FILE__, __LINE__);
    li_password_old = parse_log_format_inline("\"${umessage}${PASSWORD_OLD}\"", __FILE__, __LINE__);
    li_password_abort = parse_log_format_inline("\"${PASSWORD_ABORT}\n\"", __FILE__, __LINE__);
    li_password_new = parse_log_format_inline("\"${umessage}${PASSWORD_NEW}\"", __FILE__, __LINE__);
    li_password_again = parse_log_format_inline("\"${PASSWORD_AGAIN}\"", __FILE__, __LINE__);
    li_password_nomatch = parse_log_format_inline("\"${PASSWORD_NOMATCH}\n\"", __FILE__, __LINE__);
    li_password_minreq = parse_log_format_inline("\"${PASSWORD_MINREQ}\n\"", __FILE__, __LINE__);
    li_motd_dflt = parse_log_format_inline("\"${message}${umessage}\"", __FILE__, __LINE__);
    li_password_change_dialog = parse_log_format_inline("\"${PASSWORD_CHANGE_DIALOG}\n\n\"", __FILE__, __LINE__);
    li_password_changed = parse_log_format_inline("\"${PASSWORD_CHANGED}\"", __FILE__, __LINE__);
    li_change_password = parse_log_format_inline("\"${CHANGE_PASSWORD}\n\"", __FILE__, __LINE__);
    li_enable_password_incorrect = parse_log_format_inline("\"${PASSWORD_INCORRECT}\n\"", __FILE__, __LINE__);
    li_password_incorrect = parse_log_format_inline("\"${PASSWORD_INCORRECT}\n${AUTHFAIL_BANNER}\"", __FILE__, __LINE__);
    li_password_incorrect_retry = parse_log_format_inline("\"${PASSWORD_INCORRECT}\n${PASSWORD}\"", __FILE__, __LINE__);
    li_response_incorrect_retry = parse_log_format_inline("\"${RESPONSE_INCORRECT}\n${RESPONSE}\"", __FILE__, __LINE__);
    li_response_incorrect = parse_log_format_inline("\"${RESPONSE_INCORRECT}\n${AUTHFAIL_BANNER}\"", __FILE__, __LINE__);
    li_account_expires = parse_log_format_inline("\"${ACCOUNT_EXPIRES}\n\"", __FILE__, __LINE__);
    li_password_expired = parse_log_format_inline("\"${PASSWORD_EXPIRED}\n\"", __FILE__, __LINE__);
    li_password_expires = parse_log_format_inline("\"${PASSWORD_EXPIRES}\n\"", __FILE__, __LINE__);
    li_denied_by_acl = parse_log_format_inline("\"${DENIED_BY_ACL}\"", __FILE__, __LINE__);
    li_backend_failed = parse_log_format_inline("\"${BACKEND_FAILED}\"", __FILE__, __LINE__);
}

char *check_client_bug_invalid_remote_address(tac_session *session)
{
    char *res = session->nac_addr_ascii.txt;
    if (session->ctx->host->bug_compatibility & CLIENT_BUG_INVALID_REMOTE_ADDRESS) {
	char *t = strchr(res, ' ');
	if (t) {
	    *t = 0;
	    res = mem_strdup(session->mem, res);
	    *t = ' ';
	}
    }
    return res;
}

void authen(tac_session *session, tac_pak_hdr *hdr)
{
    int username_required = 1;
    struct authen_start *start = tac_payload(hdr, struct authen_start *);
    struct authen_cont *cont = tac_payload(hdr, struct authen_cont *);

    report(DEBAUTHC, "%s: hdr->seq_no: %d", __func__, hdr->seq_no);

    if (!session->authen_data)
	session->authen_data = mem_alloc(session->mem, sizeof(struct authen_data));

    if (hdr->seq_no == 1) {
	get_pkt_data(session, start, NULL);

	switch (start->action) {
	case TAC_PLUS_AUTHEN_LOGIN:
	    switch (start->service) {
	    case TAC_PLUS_AUTHEN_SVC_ENABLE:
		session->authfn = do_enable;
		username_required = 0;
		break;
	    default:
		switch (start->type) {
		case TAC_PLUS_AUTHEN_TYPE_ASCII:
		    if (((session->ctx->host->bug_compatibility & CLIENT_BUG_INVALID_START_DATA) || (common_data.debug & DEBUG_TACTRACE_FLAG))
			&& start->user_len && start->data_len) {
			/* PAP-like inbound login. Not in rfc8907, but used by IOS-XR. */
			session->authfn = do_login;
		    } else {
			/* Standard ASCII login */
			session->authfn = do_ascii_login;
			session->passwd_changeable = 1;
			username_required = 0;
			start->data_len = 0;	/* rfc8907 5.4.2.1 says to ignore the data field */
		    }
		    break;
		case TAC_PLUS_AUTHEN_TYPE_PAP:
		    if (hdr->version == TAC_PLUS_VER_ONE)
			session->authfn = (session->ctx->host->map_pap_to_login == TRISTATE_YES) ? do_login : do_pap;
		    break;
		case TAC_PLUS_AUTHEN_TYPE_CHAP:
		    if (hdr->version == TAC_PLUS_VER_ONE)
			session->authfn = do_chap;
		    break;
#ifdef WITH_CRYPTO
		case TAC_PLUS_AUTHEN_TYPE_MSCHAP:
		    if (hdr->version == TAC_PLUS_VER_ONE)
			session->authfn = do_mschapv1;
		    break;
		case TAC_PLUS_AUTHEN_TYPE_MSCHAPV2:
		    if (hdr->version == TAC_PLUS_VER_ONE)
			session->authfn = do_mschapv2;
		    break;
#endif
#ifdef TAC_PLUS_AUTHEN_TYPE_SSHKEY
		case TAC_PLUS_AUTHEN_TYPE_SSHKEY:
		    // limit to hdr->version? 1.2 perhaps?
		    session->authfn = do_sshkeyhash;
		    break;
#endif
#ifdef TAC_PLUS_AUTHEN_TYPE_SSHCERT
		case TAC_PLUS_AUTHEN_TYPE_SSHCERT:
		    // limit to hdr->version? 1.2 perhaps?
		    session->authfn = do_sshcerthash;
		    break;
#endif
#ifdef TAC_PLUS_AUTHEN_TYPE_LOCAL
		case TAC_PLUS_AUTHEN_TYPE_LOCAL:
		    // limit to hdr->version? 1.2 perhaps?
		    session->authfn = do_local;
		    break;
#endif
#ifdef TAC_PLUS_AUTHEN_TYPE_SSH
		case TAC_PLUS_AUTHEN_TYPE_SSH:
		    if (hdr->version == TAC_PLUS_VER_TWO)
			session->authfn = do_ssh;
		    break;
#endif
		}
	    }
	    break;
	case TAC_PLUS_AUTHEN_CHPASS:
	    if (session->ctx->realm->chpass == TRISTATE_YES)
		switch (start->type) {
		case TAC_PLUS_AUTHEN_TYPE_ASCII:
		    session->authfn = do_chpass;
		    session->chpass = 1;
		    session->passwd_changeable = 1;
		    username_required = 0;
		    break;
		}
	    break;
	}

	if (session->authfn) {
	    u_char *p = (u_char *) start + TAC_AUTHEN_START_FIXED_FIELDS_SIZE;
	    str_set(&session->username, mem_strndup(session->mem, p, start->user_len), start->user_len);
	    p += start->user_len;
	    str_set(&session->port, mem_strndup(session->mem, p, start->port_len), start->port_len);
	    p += start->port_len;
	    str_set(&session->nac_addr_ascii, mem_strndup(session->mem, p, start->rem_addr_len), start->rem_addr_len);
	    char *nac_addr_ascii = check_client_bug_invalid_remote_address(session);
	    session->nac_addr_valid = v6_ptoh(&session->nac_address, NULL, nac_addr_ascii) ? 0 : 1;
	    if (session->nac_addr_valid)
		get_revmap_nac(session);
	    p += start->rem_addr_len;
	    // PAP: the data is the password, and an error reply can come before do_pap() takes it
	    session->authen_data->data = (u_char *) mem_copy_wiped(session, p, start->data_len);
	    session->authen_data->data_len = start->data_len;

	    session->priv_lvl = start->priv_lvl;
	    if (session->priv_lvl & ~0xf) {
		send_authen_error(session, "Invalid privilege level %d in packet.", session->priv_lvl);
		return;
	    }
	}
    } else if (cont->flags & TAC_PLUS_CONTINUE_FLAG_ABORT) {
	char *t = hints[hint_abort].plain.txt;
	int data_len = ntohs(cont->user_data_len);
	if (data_len) {
	    size_t l = strlen(t) + data_len + 4;
	    char *tmp = mem_alloc(session->mem, l);
	    snprintf(tmp, l, "%s (%.*s)", t, data_len, (char *) cont + TAC_AUTHEN_CONT_FIXED_FIELDS_SIZE + ntohs(cont->user_msg_len));
	    t = tmp;
	}
	report_auth(session, t, hint_abort, S_deny);
	cleanup_session(session, 0);
	return;
    } else {			/* hdr->seq_no != 1 */
	username_required = 0;
	session->authen_data->msg_len = ntohs(cont->user_msg_len);
	session->authen_data->data_len = ntohs(cont->user_data_len);
	session->authen_data->msg = mem_copy_wiped(session, (u_char *) cont + TAC_AUTHEN_CONT_FIXED_FIELDS_SIZE, session->authen_data->msg_len);
	session->authen_data->data =
	    (u_char *) mem_copy_wiped(session, (u_char *) cont + TAC_AUTHEN_CONT_FIXED_FIELDS_SIZE + session->authen_data->msg_len,
				      session->authen_data->data_len);
    }

    if (session->authfn) {
	if (username_required && !session->username.txt[0])
	    send_authen_error(session, "No username in packet");
	else {
#ifdef WITH_DNS
	    if ((hdr->seq_no == 1) && (session->ctx->host->dns_timeout > 0) && (session->revmap_pending || session->ctx->revmap_pending)) {
		session->resumefn = session->authfn;
		io_sched_add(session->ctx->io, session, (void *) resume_session, session->ctx->host->dns_timeout, 0);
	    } else
#endif
		session->authfn(session);
	}
    } else
	send_authen_error(session, "Invalid or unsupported AUTHEN/START (action=%d authen_type=%d)", start->action, start->type);
}

#ifdef WITH_CRYPTO
/*
 * RFC 2548 2.4.2 key encryption, generalized to a plaintext of any multiple
 * of MD5_LEN bytes: b(1) = MD5(Secret + Request-Authenticator + Salt),
 * c(1) = p(1) xor b(1); b(i) = MD5(Secret + c(i-1)), c(i) = p(i) xor b(i).
 */
static void encrypt_mppe_key(tac_session *session, u_char *plain, size_t plain_len, uint16_t salt)
{
    u_char digest[MD5_LEN];
    u_char salt_be[2] = { (u_char) (salt >> 8), (u_char) (salt & 0xff) };
    size_t off, i;

    // b(1) = MD5(Secret + Request-Authenticator + Salt)
    struct iovec iov[3] = {
	{.iov_base = (void *) session->radius_data->key->key,.iov_len = session->radius_data->key->len },
	{.iov_base = (void *) session->radius_data->pak_in->authenticator,.iov_len = 16 },
	{.iov_base = salt_be,.iov_len = 2 }
    };
    md5v(digest, MD5_LEN, iov, 3);
    for (i = 0; i < MD5_LEN; i++)
	plain[i] ^= digest[i];

    for (off = MD5_LEN; off < plain_len; off += MD5_LEN) {
	// b(i) = MD5(Secret + c(i-1))
	iov[1].iov_base = plain + off - MD5_LEN;
	iov[1].iov_len = MD5_LEN;
	md5v(digest, MD5_LEN, iov, 2);
	for (i = 0; i < MD5_LEN; i++)
	    plain[off + i] ^= digest[i];
    }
}

/*
 * RFC 2548 2.4.2 requires the salt to be unique within a packet. Return a
 * random salt with the high bit set that no MS-MPPE key attribute already
 * in the reply buffer uses.
 */
static uint16_t mppe_salt(tac_session *session)
{
    struct radius_data *rd = session->radius_data;
    uint16_t salt;
    int clash;

    do {
	u_char *p = rd->data;
	size_t len = rd->data_len;

	salt = (uint16_t) (arc4random_uniform(0xffff) | 0x8000);
	clash = 0;
	while (len >= 2) {
	    size_t alen = p[1];

	    if (alen < 2 || alen > len)
		break;
	    if (p[0] == RADIUS_A_VENDOR_SPECIFIC && alen >= 10 &&
		p[2] == 0 && p[3] == 0 && p[4] == 0x01 && p[5] == 0x37 &&
		(p[6] == RADIUS_A_MS_MPPE_SEND_KEY || p[6] == RADIUS_A_MS_MPPE_RECV_KEY) &&
		p[7] >= 4 && (uint16_t) ((p[8] << 8) | p[9]) == salt) {
		clash = 1;
		break;
	    }
	    p += alen;
	    len -= alen;
	}
    } while (clash);
    return salt;
}

/*
 * Append an MS-MPPE Send/Recv-Key vendor-specific attribute (RFC 2548
 * 2.4.2). key_len is 16 for MSCHAP and 32 for an EAP-TLS MSK half. The
 * plaintext is the one-byte key length, the key, and zero padding to a
 * multiple of 16 bytes; the VSA is 10 bytes of header plus that plaintext.
 * Nothing is appended without a RADIUS secret or when the reply buffer is
 * too small.
 */
int rad_add_mppe_key(tac_session *session, const u_char *key, size_t key_len, u_char attribute)
{
    size_t plain_len = (1 + key_len + MD5_LEN - 1) & ~(size_t) (MD5_LEN - 1);
    size_t attr_len = 10 + plain_len;
    struct radius_data *rd = session->radius_data;
    u_char *data, *plain;
    uint16_t salt;

    if (!rd->key || !key_len || key_len > 255 || attr_len > 255 ||
	rd->data_len + attr_len + rad_ma_reserve(session) > RADIUS_MAX_ATTRIBUTES)
	return 0;

    data = rd->data + rd->data_len;
    salt = mppe_salt(session);

    *data++ = RADIUS_A_VENDOR_SPECIFIC;
    *data++ = (u_char) attr_len;
    data = set_uint(data, RADIUS_VID_MICROSOFT, 4);
    *data++ = attribute;
    *data++ = (u_char) (4 + plain_len);
    *data++ = (u_char) (salt >> 8);
    *data++ = (u_char) (salt & 0xff);

    plain = data;
    plain[0] = (u_char) key_len;
    memcpy(plain + 1, key, key_len);
    memset(plain + 1 + key_len, 0, plain_len - 1 - key_len);

    encrypt_mppe_key(session, plain, plain_len, salt);

    rd->data_len += attr_len;
    return 1;
}

/*
 * True when the reply buffer already carries a Microsoft VSA of the given
 * type (for example MS-MPPE-Encryption-Policy set by a profile). The
 * default MPPE policy attributes are added only when absent, so a profile
 * value is not duplicated; a NAS that uses the last value must see the
 * operator's value, not the default after it (RFC 2548 2.4.4).
 */
int rad_mppe_attr_present(tac_session *session, u_char type)
{
    struct radius_data *rd = session ? session->radius_data : NULL;
    size_t in = 0, len;

    if (!rd)
	return 0;

    len = rd->data_len;
    while (in + 2 <= len) {
	size_t alen = rd->data[in + 1];

	if (alen < 2 || alen > len - in)
	    break;
	if (rd->data[in] == RADIUS_A_VENDOR_SPECIFIC && alen >= 8) {
	    u_char *v = rd->data + in + 2;
	    uint32_t vid = ((uint32_t) v[0] << 24) | ((uint32_t) v[1] << 16) |
			   ((uint32_t) v[2] << 8) | v[3];

	    if (vid == RADIUS_VID_MICROSOFT && v[4] == type)
		return 1;
	}
	in += alen;
    }
    return 0;
}

/*
 * Default MS-MPPE-Encryption-Types (311:8, 6 = 128-bit and 40-bit) and
 * MS-MPPE-Encryption-Policy (311:7, 1 = allowed), matching the MSCHAP
 * defaults in do_radius_login(). Each default is added only when the
 * reply does not already carry that Microsoft attribute.
 */
int rad_add_mppe_policy(tac_session *session)
{
    static const struct {
	u_char type;
	uint32_t value;
    } attrs[] = {
	{ RADIUS_A_MS_MPPE_ENCRYPTION_TYPES, 6 },
	{ RADIUS_A_MS_MPPE_ENCRYPTION_POLICY, 1 },
    };
    struct radius_data *rd = session->radius_data;
    size_t i, need = 0;

    for (i = 0; i < sizeof(attrs) / sizeof(attrs[0]); i++)
	if (!rad_mppe_attr_present(session, attrs[i].type))
	    need += 12;

    /* Reserve the Message-Authenticator bytes new_rad_pak() adds for this
       context; the defaults that will be added must fit together. */
    if (rd->data_len + need + rad_ma_reserve(session) > RADIUS_MAX_ATTRIBUTES)
	return 0;

    for (i = 0; i < sizeof(attrs) / sizeof(attrs[0]); i++) {
	u_char *data;

	if (rad_mppe_attr_present(session, attrs[i].type))
	    continue;
	data = rd->data + rd->data_len;
	*data++ = RADIUS_A_VENDOR_SPECIFIC;
	*data++ = 12;
	data = set_uint(data, RADIUS_VID_MICROSOFT, 4);
	*data++ = attrs[i].type;
	*data++ = 6;
	data = set_uint(data, attrs[i].value, 4);
	rd->data_len += 12;
    }
    return 1;
}

static void mppe_add_key(tac_session *session, u_char *masterkey, u_char attribute, int magic)
{
    // Magic constants (RFC 3079)
    const char Magic2[] = "On the client side, this is the send key; on the server side, it is the receive key.";
    const char Magic3[] = "On the client side, this is the receive key; on the server side, it is the send key.";
    const u_char SHApad1[40] = { 0 };
    const u_char SHApad2[40] = {
	0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2,
	0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2,
	0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2,
	0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2, 0xf2
    };

    u_char key[SHA_DIGEST_LENGTH];
    struct iovec iov[4] = {
	{.iov_base = (void *) masterkey,.iov_len = 16 },
	{.iov_base = (void *) SHApad1,.iov_len = sizeof(SHApad1) },
	{.iov_base = (void *) (magic == 3 ? Magic3 : Magic2),.iov_len = sizeof(Magic2) - 1 },
	{.iov_base = (void *) SHApad2,.iov_len = sizeof(SHApad2) }
    };
    sha1v(key, sizeof(key), iov, 4);

    rad_add_mppe_key(session, key, 16, attribute);
}
#endif

static void do_radius_login(tac_session *session)
{
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;
    char *info = "radius login";

    if (!session->username.txt) {
	report_auth(session, info, hint_denied, res);
	rad_send_authen_reply(session, RADIUS_CODE_ACCESS_REJECT, NULL);
	return;
    }
    struct radius_data *rd = session->radius_data;
    if (rd->type == S_unknown) {
	size_t pw_len = 0;
	int pw_res = (session->ctx->radius_1_1 ? rad_get(rd->pak_in, session->mem, -1, RADIUS_A_USER_PASSWORD, S_string_keyword, &session->password,
							 &pw_len) : rad_get_password(session, &session->password, &pw_len));
	if (pw_res < 0)
	    hint = hint_nopass;
	else if (pw_res > 0)
	    hint = hint_badsecret;
	else {
	    mem_add_wipe(session->mem, session->password, pw_len);
	    rd->type = S_pap;
	}
    }

    if (rd->type == S_unknown) {
	if (!rad_get(rd->pak_in, session->mem, -1, RADIUS_A_CHAP_PASSWORD, S_octets, &session->chap.response, &session->chap.response_len)
	    && session->chap.response_len == 1 + MD5_LEN) {
	    session->chap.pppid = session->chap.response[0];
	    session->chap.response++;
	    session->chap.response_len--;
	    if (rad_get(rd->pak_in, session->mem, -1, RADIUS_A_CHAP_CHALLENGE, S_octets, &session->chap.challenge, &session->chap.challenge_len)) {
		if (session->ctx->radius_1_1 == BISTATE_NO) {
		    session->chap.challenge = rd->pak_in->authenticator;
		    session->chap.challenge_len = 16;
		}
	    }
	    if (session->chap.challenge_len)
		rd->type = S_chap;
	}
    }
#ifdef WITH_CRYPTO
    if (rd->type == S_unknown) {
	u_char *s;
	size_t s_len;
	if (!rad_get
	    (rd->pak_in, session->mem, RADIUS_VID_MICROSOFT, RADIUS_A_MS_CHAP_CHALLENGE, S_octets, &session->mschap.challenge, &session->mschap.challenge_len)
	    && (session->mschap.challenge_len == MSCHAPv1_CHALLENGE_LEN)
	    && !rad_get(rd->pak_in, session->mem, RADIUS_VID_MICROSOFT, RADIUS_A_MS_CHAP_RESPONSE, S_octets, &s,
			&s_len) && (s_len == MSCHAP_RAD_RESPONSE_LEN)) {
	    rd->type = S_mschap;
	    session->mschap.version = 1;
	    session->mschap.ident = s[0];
	    session->mschap.nt_response = s + MSCHAP_RAD_PRE_LEN + MSCHAP_LM_RESPONSE_LEN;
	}
    }

    if (rd->type == S_unknown) {
	u_char *s;
	size_t s_len;
	if (!rad_get
	    (rd->pak_in, session->mem, RADIUS_VID_MICROSOFT, RADIUS_A_MS_CHAP_CHALLENGE, S_octets, &session->mschap.challenge, &session->mschap.challenge_len)
	    && (session->mschap.challenge_len == MSCHAPv2_CHALLENGE_LEN)
	    && !rad_get(rd->pak_in, session->mem, RADIUS_VID_MICROSOFT, RADIUS_A_MS_CHAP2_RESPONSE, S_octets, &s,
			&s_len) && (s_len == MSCHAP_RAD_RESPONSE_LEN)) {
	    rd->type = S_mschap;
	session->mschap.challenge_len = MSCHAPv1_CHALLENGE_LEN;
	    session->mschap.version = 2;
	    session->mschap.ident = s[0];
	    session->mschap.nt_response = s + MSCHAP_RAD_PRE_LEN + MSCHAP_LM_RESPONSE_LEN;
	    mschapv2_challenghash(s + MSCHAP_RAD_PRE_LEN /* peer challenge */ , session->mschap.challenge, session->username.txt, session->mschap.challenge);
	}
    }
#endif

    if ((rd->type == S_unknown) && (session->service_type == RADIUS_V_SERVICE_TYPE_AUTHORIZE_ONLY))
	    rd->type = S_authorization;

    if (rd->type == S_pap)
	info = "radius pap login";
    else if (rd->type == S_chap)
	info = "radius chap login";
    else if (rd->type == S_mschap)
	info = session->mschap.version == 1 ? "radius mschap login" : "radius mschapv2 login";

    if (rd->type == S_unknown) {
	report_auth(session, info, hint, res);
	rad_send_authen_reply(session, RADIUS_CODE_ACCESS_REJECT, NULL);
	return;
    }
    if (rd->type == S_pap && password_requirements_failed(session, info))
	return;

    if (set_rad_user(session, info))
	return;

    char *resp = NULL;

#ifdef WITH_CRYPTO
    u_char nt_hash[MSCHAP_NT_HASH_LEN];
    int nt_hash_set = 0;
#endif
    if (rd->type == S_pap) {
	if (query_mavis_info_login(session, do_radius_login))
	    return;
	enum pw_ix pw_ix = PW_LOGIN;	// PW_PAP?
	struct pwdat *pwdat = NULL;
	set_pwdat(session, &pwdat, &pw_ix);
	if (refuse_rad_session(session, info, pw_ix))
	    return;
	if (query_mavis_auth_login(session, do_radius_login, pw_ix))
	    return;
	// check_access() checks the account dates and keeps a backend error
	if (session->user)
	    res = check_access(session, pwdat, session->password, &hint, &resp);
    } else if (rd->type == S_chap) {
	if (query_mavis_info_chap(session, do_radius_login))
	    return;
	if (refuse_rad_session(session, info, PW_CHAP))
	    return;
	if (query_mavis_chap_login(session, do_radius_login, PW_CHAP))
	    return;
	chap_helper(session, &res, &hint, &resp);
    }
#ifdef WITH_CRYPTO
    else if (rd->type == S_mschap) {
	if (query_mavis_info_mschap(session, do_radius_login))
	    return;
	if (refuse_rad_session(session, info, PW_MSCHAP))
	    return;
	if (query_mavis_mschap_login(session, do_radius_login, PW_MSCHAP))
	    return;
	mschap_helper(session, &res, &hint, &resp, nt_hash, &nt_hash_set);
    }
#endif
    else if (rd->type == S_authorization) {
	info = "radius authorize-only";
	if (query_mavis_info(session, do_radius_login, PW_LOGIN))
	    return;
	if (refuse_rad_session(session, info, PW_LOGIN))
	    return;
	if (session->user) {
	    session->mavisauth_res = S_permit;
	    res = check_access(session, NULL, NULL, &hint, &resp);
	    user_expiry_check(&res, session->user, &hint);
	}
    }

    if (res == S_error) {
	// Backend failure.
	report_auth(session, info, hint, res);
	rad_send_error(session, RADIUS_V_ERROR_CAUSE_RESOURCES_UNAVAILABLE);
	return;
    }

    if (res == S_permit && session->profile) {
	session->debug |= session->profile->debug;
	res = author_eval_profile(session, session->profile, session->ctx->realm->script_profile_parent_first);

	if (res != S_permit) {
	    report(session, LOG_DEBUG, DEBUG_AUTHOR_FLAG, "user %s realm %s denied by ACL", session->username.txt, session->ctx->realm->name.txt);
	    res = S_deny;
	    hint = hint_denied_by_acl;
	    resp = eval_log_format(session, session->ctx, NULL, li_denied_by_acl, io_now.tv_sec, NULL);
	}
    }

    if (!resp)
	resp = session->user_msg.txt;

#ifdef WITH_CRYPTO
    if (rd->type == S_mschap && session->mschap.version == 2 && res == S_permit && rd->key && nt_hash_set) {
	size_t data_len = session->radius_data->data_len;
	u_char *data = session->radius_data->data + data_len;
	u_char *data_end = session->radius_data->data + sizeof(session->radius_data->data);

	u_char nt_hashhash[MSCHAP_NT_HASH_LEN];
	if (session->mschap.key_is_hashhash)
	    memcpy(nt_hashhash, nt_hash, sizeof(nt_hashhash));
	else {
	    myMD4_CTX md4_ctx;
	    MD4Init(&md4_ctx);
	    MD4Update(&md4_ctx, nt_hash, MSCHAP_NT_HASH_LEN);
	    MD4Final(nt_hashhash, &md4_ctx);
	}


	// MS-CHAP2-Success: 1 + 1 + 4 + 45 = 51
	if ((size_t) (data_end - data) >= 51 + RADIUS_HDR_SIZE + rad_ma_reserve(session)) {
	    *data++ = RADIUS_A_VENDOR_SPECIFIC;
	    *data++ = 51;
	    data = set_uint(data, RADIUS_VID_MICROSOFT, 4);
	    *data++ = RADIUS_A_MS_CHAP2_SUCCESS;
	    *data++ = 45;
	    data_len += 8;
	    *data++ = session->mschap.ident;
	    data_len++;
	    *data++ = 'S';
	    data_len++;
	    *data++ = '=';
	    data_len++;

	    u_char digest[SHA_DIGEST_LENGTH];

	    {
		const char Magic1[] = "Magic server to client signing constant";
		struct iovec iov[3] = {
		    {.iov_base = (void *) nt_hashhash,.iov_len = MSCHAP_NT_HASH_LEN },
		    {.iov_base = (void *) session->mschap.nt_response,.iov_len = MSCHAP_NT_RESPONSE_LEN },
		    {.iov_base = (void *) Magic1,.iov_len = sizeof(Magic1) - 1 }
		};
		sha1v(digest, sizeof(digest), iov, 3);
	    }

	    {
		const char Magic2[] = "Pad to make it do more than one iteration";
		struct iovec iov[3] = {
		    {.iov_base = (void *) digest,.iov_len = SHA_DIGEST_LENGTH },
		    {.iov_base = (void *) session->mschap.challenge,.iov_len = 8 },
		    {.iov_base = (void *) Magic2,.iov_len = sizeof(Magic2) - 1 }
		};
		sha1v(digest, sizeof(digest), iov, 3);
	    }

	    dump_hex_mschap(digest, SHA_DIGEST_LENGTH, (char **) &data);
	    data_len += 40;
	    session->radius_data->data_len = data_len;
	}
	// MS-MPPE-Encryption-Types: 1 + 1 + 4 + 6 = 12
	if ((size_t) (data_end - data) >= 12 + RADIUS_HDR_SIZE + rad_ma_reserve(session)) {
	    *data++ = RADIUS_A_VENDOR_SPECIFIC;
	    *data++ = 12;
	    data = set_uint(data, RADIUS_VID_MICROSOFT, 4);
	    data_len += 6;
	    *data++ = RADIUS_A_MS_MPPE_ENCRYPTION_TYPES;
	    *data++ = 6;
	    data_len += 2;
	    data = set_uint(data, 6 /* S (4) 128bit, L (2) 40bit */ , 4);	// FIXME, make this configurable?
	    data_len += 4;
	}
	// MS-MPPE-Encryption-Policy: 1 + 1 + 4 + 6 = 12
	if ((size_t) (data_end - data) >= 12 + RADIUS_HDR_SIZE + rad_ma_reserve(session)) {
	    *data++ = RADIUS_A_VENDOR_SPECIFIC;
	    *data++ = 12;
	    data = set_uint(data, RADIUS_VID_MICROSOFT, 4);
	    data_len += 6;
	    *data++ = RADIUS_A_MS_MPPE_ENCRYPTION_POLICY;
	    *data++ = 6;
	    data_len += 2;
	    data = set_uint(data, 1 /* 1 Encryption-Allowed, 2 Encryption-Required */ , 4);	// FIXME make this configurable?
	    data_len += 4;
	}
#ifdef WITH_RADIUS_A_MS_CHAP_MPPE_KEYS
	// MS-CHAP-MPPE-Keys: 1 + 1 + 4 + 34 = 40  (legacy, optional)
	if ((size_t) (data_end - data) >= 40 + RADIUS_HDR_SIZE + rad_ma_reserve(session)) {
	    *data++ = RADIUS_A_VENDOR_SPECIFIC;
	    *data++ = 40;
	    data = set_uint(data, RADIUS_VID_MICROSOFT, 4);
	    data_len += 6;
	    *data++ = RADIUS_A_MS_CHAP_MPPE_KEYS;
	    *data++ = 34;
	    data_len += 2;
	    u_char *enc_start = data;
	    // insert 8 byte LM key (mschap_lmhash() will actually copy 16 bytes)
	    mschap_lmhash(session->user->passwd[PW_MSCHAP]->value, data);
	    data += 8;
	    data_len += 8;
	    // insert 16 byte NT key
	    memcpy(data, nt_hash, MSCHAP_NT_HASH_LEN);
	    data += MSCHAP_NT_HASH_LEN;
	    data_len += MSCHAP_NT_HASH_LEN;
	    // padding -- 8 bytes
	    memset(data, 0, 8);
	    data += 8;
	    data_len += 8;

	    // Encryption (RFC 2548 style, 32 byte payload)
	    u_char digest[MD5_LEN];
	    struct iovec iov[2] = {
		{.iov_base = (void *) session->radius_data->key->key,.iov_len = session->radius_data->key->len },
		{.iov_base = (void *) session->radius_data->pak_in->authenticator,.iov_len = 16 }
	    };
	    md5v(digest, MD5_LEN, iov, 2);
	    for (int i = 0; i < 16; i++)
		enc_start[i] ^= digest[i];

	    iov[1].iov_base = enc_start;
	    enc_start += 16;
	    md5v(digest, MD5_LEN, iov, 2);
	    for (int i = 0; i < 16; i++)
		enc_start[i] ^= digest[i];
	}
#endif				// WITH_RADIUS_A_MS_CHAP_MPPE_KEYS

	// MS-MPPE-Send-/Recv-Key: 1 + 1 + 4 + 2 + 2 + 32 = 42
	session->radius_data->data_len = data_len;
	if ((size_t) (data_end - data) >= 84 + RADIUS_HDR_SIZE + rad_ma_reserve(session)) {
	    // Magic constants (RFC 3079)
	    const char Magic1[] = "This is the MPPE Master Key";
	    // MasterKey = SHA1(PasswordHashHash || NT-Response || Magic1)[0..15]
	    u_char masterkey[SHA_DIGEST_LENGTH];
	    struct iovec iov[3] = {
		{.iov_base = (void *) nt_hashhash,.iov_len = MSCHAP_NT_HASH_LEN },
		{.iov_base = (void *) session->mschap.nt_response,.iov_len = MSCHAP_NT_RESPONSE_LEN },
		{.iov_base = (void *) Magic1,.iov_len = sizeof(Magic1) - 1 },
	    };
	    sha1v(masterkey, sizeof(masterkey), iov, 3);

	    mppe_add_key(session, masterkey, RADIUS_A_MS_MPPE_SEND_KEY, 3);
	    mppe_add_key(session, masterkey, RADIUS_A_MS_MPPE_RECV_KEY, 2);
	}
    }
#endif

    rad_accept_check(session, &res, &hint, &resp);
    if (rd->type != S_authorization && init_rad_mfa(session, &res, info, hint, resp))
	return;

    report_auth(session, info, hint, res);

    rad_send_authen_reply(session, RAD_SYM_TO_CODE(res), resp);
}

static void do_radius_dacl(tac_session *session)
{
    char *info = "dacl request";
    enum token res = S_deny;
    struct radius_data *rd = session->radius_data;
    if (!rd->dacl) {
	if (!session->username.txt)
	    goto fail;
	char *u = session->username.txt;
	// strip "#ACSACL#" and "-<version>" once: the MAVIS callback enters again with the stripped name
	if (!strncmp(u, ACSACL, sizeof(ACSACL) - 1)) {
	    u += sizeof(ACSACL) - 1;
	    char *h = strrchr(u, '-');
	    if (h)
		*h = 0;
	    str_set(&session->username, u, 0);
	}
	if (query_mavis_dacl(session, do_radius_dacl))
	    return;
	rd->dacl = lookup_dacl(u, session);
	if (!rd->dacl)
	    goto fail;
    }

    void *val = NULL;
    size_t val_len = 0;
    uint32_t nace = 0;
    if (!rad_get(rd->pak_in, session->mem, -1, RADIUS_A_STATE, S_octets, &val, &val_len)) {
	if (!val || val_len != sizeof(uint32_t))
	    goto fail;
	memcpy(&nace, val, sizeof(uint32_t));
	nace = ntohl(nace);
	// the State of a page names an entry that the page did not send
	if (nace >= rd->dacl->nace)
	    goto fail;
    }

    // packet.c rejects the reply after malformed backend data
    if (session->bad_backend_data || rad_attr_add_dacl(session, rd->dacl, &nace))
	goto fail;
    // an Access-Challenge sends the next page of the dACL
    report_auth(session, info, hint_succeeded, S_permit);
    rad_send_authen_reply(session, (nace == rd->dacl->nace) ? RADIUS_CODE_ACCESS_ACCEPT : RADIUS_CODE_ACCESS_CHALLENGE, NULL);
    return;

  fail:
    report_auth(session, info, hint_failed, res);
    rad_send_authen_reply(session, RADIUS_CODE_ACCESS_REJECT, NULL);
}

static enum token lookup_and_set_endpoint(tac_session *session, char *info)
{
    if (!info)
	info = "session";
    enum token res = S_unknown;
    tac_host *h = session->ctx->host;
    while (res != S_permit && res != S_deny && h) {
	if (h->action) {
	    res = tac_script_eval_r(session, h->action, S_host);
	    switch (res) {
	    case S_deny:
		report(DEBAUTHC, "endpoint %s@%s realm %s denied by ACL", session->username.txt, session->ctx->device_addr_ascii.txt, session->ctx->realm->name.txt);
		report_auth(session, info, hint_denied_by_acl, S_deny);
		return S_deny;
	    default:
		break;
	    }
	}
	h = h->parent;
    }

    report(DEBAUTHC, "looking for endpoint %s@%s realm %s", session->username.txt, session->ctx->device_addr_ascii.txt, session->ctx->realm->name.txt);

    session->user = lookup_endpoint(session);

    if (session->user) {
	session->debug |= session->user->debug;
	if (session->profile)
	    session->debug |= session->profile->debug;
	res = S_permit;
    }

    if (res == S_deny)
	report_auth(session, info, hint_denied_by_acl, S_deny);
    report(DEBAUTHC, "endpoint lookup %s", (res == S_permit) ? "succeded" : "failed");
    return res;
}

static void do_radius_callcheck(tac_session *session)
{
    enum token res = S_deny;
    enum hint_enum hint = hint_nosuchuser;
    char *info = "radius call check";

    if (session->mavisauth_res == S_error) {
	// Backend failure.
	report_auth(session, info, hint_backend_error, S_error);
	rad_send_error(session, RADIUS_V_ERROR_CAUSE_RESOURCES_UNAVAILABLE);
	return;
    }

    if (session->mavisauth_res == S_deny) {
	report_auth(session, info, hint_failed, res);
	rad_send_authen_reply(session, RADIUS_CODE_ACCESS_REJECT, NULL);
	return;
    }

    if (!session->user && (S_deny == lookup_and_set_endpoint(session, info))) {
	rad_send_authen_reply(session, RADIUS_CODE_ACCESS_REJECT, NULL);
	return;
    }

    if (query_mavis_mab(session, do_radius_callcheck, PW_LOGIN))
	return;

    char *resp = NULL;

    if (session->user) {
	session->mavisauth_res = S_permit;
	res = check_access(session, NULL, NULL, &hint, &resp);
	user_expiry_check(&res, session->user, &hint);
    }

    if (res == S_permit && session->profile) {
	session->debug |= session->profile->debug;
	res = author_eval_profile(session, session->profile, session->ctx->realm->script_profile_parent_first);

	if (res != S_permit) {
	    report(session, LOG_DEBUG, DEBUG_AUTHOR_FLAG, "endpoint %s@%s realm %s denied by ACL", session->nac_addr_ascii.txt, session->ctx->device_addr_ascii.txt, session->ctx->realm->name.txt);
	    res = S_deny;
	    hint = hint_denied_by_acl;
	    resp = eval_log_format(session, session->ctx, NULL, li_denied_by_acl, io_now.tv_sec, NULL);
	}
    }

    if (!resp)
	resp = session->user_msg.txt;

    rad_accept_check(session, &res, &hint, &resp);
    report_auth(session, info, hint, res);

    rad_send_authen_reply(session, RAD_SYM_TO_CODE(res), resp);
}

void rad_authen(tac_session *session)
{
    struct radius_data *rd = session->radius_data;
    if (rd->pak_in->code == RADIUS_CODE_ACCESS_REQUEST) {
	if (session->ctx->realm->do_callcheck == BISTATE_YES && session->service_type == RADIUS_V_SERVICE_TYPE_CALL_CHECK) {
	    session->is_callcheck = BISTATE_YES;
	    session->flag_mavis_info = (session->ctx->realm->mavis_endpointdb == TRISTATE_YES) ? 0 : 1;
	    char *mac = mem_alloc(session->mem, 13), *csid = NULL;
	    size_t csid_len = 0;
	    // the whole attribute: a Calling-Station-Id with a NUL is no MAC
	    rad_get(rd->pak_in, session->mem, -1, RADIUS_A_CALLING_STATION_ID, S_string_keyword, &csid, &csid_len);
	    if (normalize_mac(csid, csid_len, mac)) {
		session->username_orig = session->username;
		str_set(&session->username, mac, 12);
		session->radius_data->type = S_call_check;
		do_radius_callcheck(session);
		return;
	    }
	    // MAB check failed, just fall through.
	    session->is_callcheck = BISTATE_NO;
	    session->flag_mavis_info = (session->ctx->realm->mavis_userdb == TRISTATE_YES) ? 0 : 1;
	}
	if (rad_check_dacl(session)) {
	    session->is_dacl_download = BISTATE_YES;
	    session->radius_data->type = S_dacl;
	    do_radius_dacl(session);
	    return;
	}
	session->authfn = do_radius_login;
	if (session->nac_addr_valid)
	    get_revmap_nac(session);
#ifdef WITH_DNS
	if ((session->ctx->host->dns_timeout > 0) && (session->revmap_pending || session->ctx->revmap_pending)) {
	    session->resumefn = session->authfn;
	    io_sched_add(session->ctx->io, session, (void *) resume_session, session->ctx->host->dns_timeout, 0);
	    return;
	}
#endif
	session->authfn(session);
	return;
    }
    cleanup_session(session, 0);
}

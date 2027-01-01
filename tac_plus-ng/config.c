/*
   Copyright (C) 1999-2023 Marc Huber (Marc.Huber@web.de)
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

#include "headers.h"
#include "misc/version.h"
#include "misc/strops.h"
#include "misc/mymd5.h"
#include "misc/base64.h"
#include <setjmp.h>
#include <pwd.h>
#include <grp.h>
#include <sys/utsname.h>

#include <glob.h>
#ifndef GLOB_NOMAGIC
#define GLOB_NOMAGIC 0
#endif
#ifndef GLOB_BRACE
#define GLOB_BRACE 0
#endif
#ifndef GLOB_NOESCAPE
#define GLOB_NOESCAPE 0
#endif

#ifdef WITH_PCRE2
#include "misc/mypcre2.h"
#endif

#include <regex.h>

#ifdef WITH_SSL
#include <openssl/ssl.h>
#include <openssl/err.h>
#include <openssl/x509.h>
#include <openssl/x509_vfy.h>
#include <openssl/bio.h>
#include <openssl/pem.h>
#if OPENSSL_VERSION_NUMBER >= 0x30000000
#include <openssl/ui.h>
#include <openssl/store.h>
#include <openssl/safestack.h>
#include <openssl/provider.h>
OSSL_PROVIDER *ossl_pkcs11 = NULL;
#endif
#include "type6.h"
#include "tacng_crypt.h"
#endif

static const char rcsid[] __attribute__((used)) = "$Id$";

struct in6_cidr {
    struct in6_addr addr;
    int mask;
};

struct tac_tag;
typedef struct tac_tag tac_tag;

static void parse_host(struct sym *, tac_realm *, tac_host *);
static void parse_net(struct sym *, tac_realm *, tac_user *, tac_net *, int);
static void parse_user(struct sym *, tac_realm *);
static void parse_endpoint(struct sym *, tac_realm *);
static void parse_group(struct sym *, tac_realm *, tac_group *);
static void parse_ruleset(struct sym *, tac_realm *);
static void parse_profile(struct sym *, tac_realm *, tac_profile *, tac_user *);
static void parse_profile_attr(struct sym *, tac_profile *, tac_realm *, tac_user *);
static void parse_user_attr(struct sym *, tac_user *);
static void parse_endpoint_attr(struct sym *, tac_user *);
static void parse_tac_acl(struct sym *, tac_realm *);
static void parse_tac_acl_named(struct sym *, tac_realm *);
static void tac_script_parse_value(struct sym *, struct mavis_action **, mem_t *, tac_realm *, tac_user *);
static void parse_rewrite(struct sym *, tac_realm *);
static void parse_member(struct sym *, tac_groups **, mem_t *, tac_realm *);
static void parse_dacl(struct sym *, tac_realm *);

static tac_group *lookup_group(char *, tac_realm *);	/* get id from tree */
static tac_group *tac_group_new(struct sym *, char *, tac_realm *);	/* add name to tree, return id (globally unique) */
static void backend_group_added(tac_realm *, tac_group *);
static int tac_group_add(tac_group *, tac_groups *, mem_t *, enum token);	/* add id to groups struct */
static int tac_group_check(tac_group *, tac_groups *, tac_group *);	/* check for id in groups struct */
static int tac_group_regex_check(tac_session *, struct mavis_cond *, tac_groups *, tac_group *);
static int tac_tag_list_check(tac_session *, tac_host *, tac_user *);

static void tac_tag_add(tac_tag *, rb_tree_t *);
static int tac_tag_check(tac_session *, tac_tag *, rb_tree_t *);
static int tac_tag_regex_check(tac_session *, struct mavis_cond *, rb_tree_t *);
static tac_tag *tac_tag_parse(struct sym *);

struct tac_name {
    TAC_NAME_ATTRIBUTES;
};

int compare_name(const void *a, const void *b)
{
    if (((struct tac_name *) a)->name.len < ((struct tac_name *) b)->name.len)
	return -1;
    if (((struct tac_name *) a)->name.len > ((struct tac_name *) b)->name.len)
	return +1;
    return strcmp(((struct tac_name *) a)->name.txt, ((struct tac_name *) b)->name.txt);
}

// the name as compare_name() does, then the module: the answers of two modules and a configured entry of one name coexist
int compare_cache_key(const void *a, const void *b)
{
    const struct tac_cache_key *ka = a, *kb = b;
    if (ka->name.len != kb->name.len)
	return ka->name.len < kb->name.len ? -1 : +1;
    int res = strcmp(ka->name.txt, kb->name.txt);
    if (res)
	return res;
    uintptr_t ba = (uintptr_t) ka->backend, bb = (uintptr_t) kb->backend;
    if (ba < bb)
	return -1;
    return ba > bb ? +1 : 0;
}

#ifdef WITH_SSL
int compare_fingerprint(const void *a, const void *b)
{
    struct fingerprint *fpa = (struct fingerprint *) a;
    struct fingerprint *fpb = (struct fingerprint *) b;
    if (fpa->type != fpb->type)
	return -1;
    if (fpa->type == S_tls_peer_cert_rpk) {
	if (fpa->rpk_len != fpb->rpk_len)
	    return -1;
	return memcmp(fpa->rpk, fpb->rpk, fpa->rpk_len);
    }
    int len = SHA_DIGEST_LENGTH;
    if (fpa->type == S_tls_peer_cert_sha256)
	len = SHA256_DIGEST_LENGTH;
    return memcmp(fpa->hash, fpb->hash, len);
}
#endif

static struct tac_acl *tac_acl_lookup(char *, tac_realm *);

struct tac_groups {
    u_int count;
    u_int allocated;		/* will be incremented on demand */
    tac_group **groups;		/* array will be reallocated on demand */
};

struct tac_group;
typedef struct tac_group tac_group;

struct tac_group {
    TAC_NAME_ATTRIBUTES;
    tac_group *parent;
    tac_groups *groups;
    u_int line;
    u_int visited:1;
};

struct tac_tag {
    TAC_NAME_ATTRIBUTES;
};

static rb_tree_t *tags_by_name = NULL;

#ifdef WITH_SSL
#ifndef OPENSSL_NO_PSK
#ifndef OPENSSL_IS_BORINGSSL
static int psk_find_session_cb(SSL * ssl, const unsigned char *identity, size_t identity_len, SSL_SESSION ** sess);
#endif
static unsigned int psk_server_cb(SSL * ssl, const char *identity, unsigned char *psk, unsigned int max_psk_len);
#endif
static SSL_CTX *ssl_init(struct realm *, int dtls, int use_tls_psk);
static void tls_setup_error(tac_realm *, char *, ...) __attribute__((format(printf, 2, 3)));
#endif

static char *confdir_strdup(char *in)
{
#define S "$CONFDIR/"
    if (strncmp(in, S, sizeof(S) - 1) || !common_data.conffile)
	return strdup(in);
    size_t in_len = strlen(in);
    size_t cd_len = strlen(common_data.conffile);
    char b[in_len + cd_len];
    memcpy(b, common_data.conffile, cd_len);
    b[cd_len] = 0;
    // r points to the last '/' of the configuration file path, the copy starts with the '/' of "$CONFDIR/"
    char *r = strrchr(b, '/');
    if (!r) {
	r = b;
	*r++ = '.';
    }
    size_t tail_len = in_len - (sizeof(S) - 2);
    memcpy(r, in + sizeof(S) - 2, tail_len);
    return strndup(b, r - b + tail_len);
#undef S
}

#ifdef WITH_SSL
enum decrypt_target { TYPE6_KEY, TYPE6_PASSWORD, TYPE6_PSK };

struct decrypt_value {
    struct decrypt_value *next;
    char *filename;
    u_int line;
    tac_host *host;		// the key of this host, or of one of its parents, applies
    enum decrypt_target kind;
    enum token scheme;		// S_6 or S_tacng, the keyword of the value
    void *target;
};

// values wait until the parse that read them ends, or for complete_realm(): their key can come later
static struct decrypt_value *decrypt_values = NULL;
static struct decrypt_value **decrypt_values_tail = &decrypt_values;

#ifndef OPENSSL_NO_PSK
#define PSK_MAX_TEXT_(n) #n
#define PSK_MAX_TEXT(n) PSK_MAX_TEXT_(n)
// NULL if a TLS PSK of len bytes can work; the TLS callbacks refuse a longer one
static char *psk_length_error(size_t len)
{
    if (len < 16)
	return "PSK is too short, a minimum of 128 bit is required";
    if (len > PSK_MAX_PSK_LEN)
	return "PSK is too long, a maximum of " PSK_MAX_TEXT(PSK_MAX_PSK_LEN) " bytes is supported";
    return NULL;
}
#endif

static char *decrypt_value(struct decrypt_value *t)
{
    char *value;
    switch (t->kind) {
    case TYPE6_KEY:
	value = ((struct tac_key *) t->target)->key;
	break;
    case TYPE6_PASSWORD:
	value = ((struct pwdat *) t->target)->value;
	break;
    default:
	value = ((struct tls_psk_key *) t->target)->key.txt;
    }

    // the keyword selects the decryption; a type 6 value has no "$"
    int has_prefix = !strncmp(value, TACNG_CRYPT_PREFIX, TACNG_CRYPT_PREFIX_LEN);
    char *master_key = NULL;
    char *dec;
    size_t len;
    if (t->scheme == S_tacng) {
	if (!has_prefix)
	    return "tacng-crypt value does not start with \"" TACNG_CRYPT_PREFIX "\"";
	for (tac_host * h = t->host; h && !master_key; h = h->parent)
	    master_key = h->tacngkey;
	if (!master_key)
	    return "tacng-crypt value without a tacng-key";
	dec = decrypt_tacng(value, master_key);
	if (!dec)
	    return "tacng-crypt value cannot be decrypted with the tacng-key";
    } else {
	if (has_prefix)
	    return "type 6 value has the form of a tacng-crypt value, use the keyword tacng";
	for (tac_host * h = t->host; h && !master_key; h = h->parent)
	    master_key = h->type6key;
	if (!master_key)
	    return "type 6 value without a type6-key";
	dec = (char *) decrypt_type6(value, master_key);
	if (!dec)
	    return "type 6 value cannot be decrypted with the type6-key";
    }
    len = strlen(dec);
#ifndef OPENSSL_NO_PSK
    char *psk_error = t->kind == TYPE6_PSK ? psk_length_error(len) : NULL;
    if (psk_error) {
	OPENSSL_cleanse(dec, len);
	free(dec);
	return psk_error;
    }
#endif
    memcpy(value, dec, len + 1);	// the clear text is shorter than its encrypted form
    OPENSSL_cleanse(dec, len);
    free(dec);

    switch (t->kind) {
    case TYPE6_KEY:
	((struct tac_key *) t->target)->len = len;
	break;
    case TYPE6_PASSWORD:
	((struct pwdat *) t->target)->type = S_clear;
	break;
    default:
	((struct tls_psk_key *) t->target)->key.len = len;
    }
    return NULL;
}

// sym holds the type 6 or tacng value, scheme is its keyword
static void decrypt_add(struct sym *sym, tac_host *host, enum decrypt_target kind, enum token scheme, void *target)
{
    struct decrypt_value *n = calloc(1, sizeof(struct decrypt_value));
    *n = (struct decrypt_value) {.filename = strdup(sym->filename),.line = sym->line,.host = host,.kind = kind,.scheme = scheme,.target = target };
    *decrypt_values_tail = n;
    decrypt_values_tail = &n->next;
}

static void decrypt_free_values(void)
{
    while (decrypt_values) {
	struct decrypt_value *t = decrypt_values;
	decrypt_values = t->next;
	free(t->filename);
	free(t);
    }
    decrypt_values_tail = &decrypt_values;
}

// returns -1 after it reports the first value that cannot be decrypted
static int get_decrypt_values(void)
{
    int res = 0;
    for (struct decrypt_value * t = decrypt_values; t && !res; t = t->next) {
	char *error = decrypt_value(t);
	if (error) {
	    report_cfg_error(LOG_ERR, ~0, "%s:%u: %s", t->filename, t->line, error);
	    res = -1;
	}
    }
    decrypt_free_values();
    tacng_crypt_forget();	// a MAVIS profile can bring a tacng-key of its own
    return res;
}
#else
static void decrypt_free_values(void)
{
}

static int get_decrypt_values(void)
{
    return 0;
}
#endif

void complete_realm(tac_realm *r)
{
    tac_realm *rp = r->parent;
    if (rp)			// "parent = <realm>" can name a realm that completes later
	complete_realm(rp);
    if (r->complete)		// a child of rp can have completed r
	return;

    r->complete = 1;
    if (rp) {
#define RS(A,B) if(r->A == B) r->A = rp->A
	RS(chalresp, TRISTATE_DUNNO);
	RS(chpass, TRISTATE_DUNNO);
	RS(mavis_userdb, TRISTATE_DUNNO);
	RS(mavis_endpointdb, TRISTATE_DUNNO);
	RS(mavis_noauthcache, TRISTATE_DUNNO);
	RS(mavis_pap, TRISTATE_DUNNO);
	RS(mavis_login, TRISTATE_DUNNO);
	RS(mavis_chap, TRISTATE_DUNNO);
	RS(mavis_mschap, TRISTATE_DUNNO);
	RS(mavis_pap_prefetch, TRISTATE_DUNNO);
	RS(mavis_login_prefetch, TRISTATE_DUNNO);
	RS(script_profile_parent_first, TRISTATE_DUNNO);
	RS(script_host_parent_first, TRISTATE_DUNNO);
	RS(script_realm_parent_first, TRISTATE_DUNNO);
	RS(mavis_user_acl, NULL);
	RS(enable_user_acl, NULL);
	RS(password_acl, NULL);
	RS(mavis_mfa_acl, NULL);
	RS(default_host->haproxy_autodetect, TRISTATE_DUNNO);
	RS(default_host->authfallback, TRISTATE_DUNNO);
	RS(allowed_protocol_radius_udp, TRISTATE_DUNNO);
	RS(allowed_protocol_radius_tcp, TRISTATE_DUNNO);
	RS(allowed_protocol_radius_dtls, TRISTATE_DUNNO);
	RS(allowed_protocol_radius_tls, TRISTATE_DUNNO);
	RS(allowed_protocol_tacacs_tcp, TRISTATE_DUNNO);
	RS(allowed_protocol_tacacs_tls, TRISTATE_DUNNO);
	RS(backend_failure_file, NULL);
	RS(aggregate_dev, NULL);
	RS(aggregate_net, NULL);
	RS(aggregate_endpoint, NULL);
	RS(do_callcheck, BISTATE_NO);
	if (!(r->default_host->bug_compatibility & CLIENT_BUG_NO_INHERIT))
	    r->default_host->bug_compatibility |= rp->default_host->bug_compatibility;
#ifdef WITH_SSL
	RS(tls_sni_required, TRISTATE_DUNNO);
	RS(tls_autodetect, TRISTATE_DUNNO);
	RS(alpn_vec, NULL);
	RS(alpn_vec_len, 0);
	RS(tls_accept_expired, TRISTATE_DUNNO);
	RS(default_host->tls_peer_cert_validation, S_unknown);
	RS(default_host->tls_peer_cert_cn_validation, TRISTATE_DUNNO);
	RS(default_host->tls_peer_cert_san_validation, TRISTATE_DUNNO);
	RS(default_host->tls_peer_cert_name_validation, TRISTATE_DUNNO);
	RS(tls_psk_hint, NULL);
	RS(tls_cipher_suites, NULL);
	RS(tls_psk_dhe_groups, NULL);
	RS(default_host->type6key, NULL);
	RS(default_host->tacngkey, NULL);
	RS(tls_psk_key_exchange, S_unknown);
	RS(mavis_crl, TRISTATE_DUNNO);
	RS(eap, TRISTATE_DUNNO);
	RS(eap_cert, NULL);
	RS(eap_key, NULL);
	RS(eap_cafile, NULL);
	RS(eap_pass, NULL);
	/* A realm with its own eap {} block must not inherit the lab-only
	   identity settings or the EAP-TTLS of its parent; apply the method
	   defaults instead. Scalar "eap = yes" takes the parent's settings
	   over here, after parsing knows whether there is an eap block. */
	if (!r->eap_config) {
	    RS(eap_inner_method, S_unknown);
	    RS(eap_identity_source, S_unknown);
	    RS(eap_verify_client, -1);
	}
	RS(eap_timeout, -1);
	RS(eap_max_message, -1);
	RS(eap_max_sessions, -1);

	if (r->eap_config && r->eap_ttls_ok == TRISTATE_DUNNO && rp->eap_ttls_ok == TRISTATE_YES) {
	    r->eap_ttls_ok = TRISTATE_NO;
	    r->eap_tls_ok = TRISTATE_YES;
	}
	RS(eap_ttls_ok, TRISTATE_DUNNO);
	RS(eap_tls_ok, TRISTATE_DUNNO);
	RS(eap_md5_ok, TRISTATE_DUNNO);
	RS(eap_mab_ok, TRISTATE_DUNNO);
	RS(eap_first_method, S_unknown);

	if (!r->crl_basedir.txt) {
	    r->crl_basedir.txt = rp->crl_basedir.txt;
	    r->crl_basedir.len = rp->crl_basedir.len;
	}

	if (!r->default_host->tls_client_cert_type_len) {
	    r->default_host->tls_client_cert_type[0] = r->parent->default_host->tls_client_cert_type[0];
	    r->default_host->tls_client_cert_type[1] = r->parent->default_host->tls_client_cert_type[1];
	    r->default_host->tls_client_cert_type_len = r->parent->default_host->tls_client_cert_type_len;
	}
	if (!r->default_host->tls_server_cert_type_len) {
	    r->default_host->tls_server_cert_type[0] = r->parent->default_host->tls_server_cert_type[0];
	    r->default_host->tls_server_cert_type[1] = r->parent->default_host->tls_server_cert_type[1];
	    r->default_host->tls_server_cert_type_len = r->parent->default_host->tls_server_cert_type_len;
	}
#endif
#undef RS
#define RS(A) if(r->A < 0) r->A = rp->A;
	RS(caching_period);
	RS(dns_caching_period);
	RS(warning_period);
	RS(default_host->tcp_timeout);
	RS(default_host->udp_timeout);
	RS(default_host->fragment_timeout);
	RS(default_host->session_timeout);
	RS(default_host->context_timeout);
	RS(default_host->dns_timeout);
	RS(default_host->max_rounds);
	RS(default_host->authen_max_attempts);
	RS(default_host->password_expiry_warning);
	RS(backend_failure_period);
#if defined(WITH_SSL)
	RS(tls_verify_depth);
	RS(tls_min_version);
#endif
#undef RS

#ifdef WITH_PCRE2
	if (!r->password_minimum_requirement)
	    r->password_minimum_requirement = rp->password_minimum_requirement;
#endif
	r->debug |= rp->debug;

	if (r->mavis_userdb != TRISTATE_YES)
	    r->mavis_pap_prefetch = TRISTATE_NO;
	if (r->dns_caching_period < 10)
	    r->dns_caching_period = 10;

	if (!r->default_host->user_messages)
	    r->default_host->user_messages = rp->default_host->user_messages;
	else
	    for (enum user_message_enum um = 0; um < UM_MAX; um++)
		if (!r->default_host->user_messages[um])
		    r->default_host->user_messages[um] = rp->default_host->user_messages[um];
    }
#ifdef WITH_SSL
    // ssl_init() reads the settings that the realm took from its parent above
    int has_key = r->tls_cert || r->tls_key;
    if (!has_key && r->tls_cert_chain) {	// without a key the realm takes the SSL_CTX of its parent
	tls_setup_error(r, "\"tls cert-chain\" needs \"tls cert-file\" in the same realm");
	r->tls_failed = BISTATE_YES;
    }
    // a "tls ca-file" of its own: contexts of its own, with the certificate of the parent
    int own_ca = !has_key && !r->tls_failed && r->tls_cafile && rp && rp->tls && rp->dtls;
    if ((has_key || own_ca) && !r->tls) {	// the DTLS context only after the TLS context, so an error is logged once
	r->tls = ssl_init(r, 0, 0);
	r->dtls = r->tls ? ssl_init(r, 1, 0) : NULL;
	if (!r->dtls) {
	    SSL_CTX_free(r->tls);
	    r->tls = NULL;
	    r->tls_failed = BISTATE_YES;
	}
    }
#ifndef OPENSSL_NO_PSK
    if (r->use_tls_psk && !r->tls_psk) {	// without the PSK contexts the realm refuses TLS-PSK
	r->tls_psk = ssl_init(r, 0, 1);
	r->dtls_psk = r->tls_psk ? ssl_init(r, 1, 1) : NULL;
	if (!r->dtls_psk) {
	    SSL_CTX_free(r->tls_psk);
	    r->tls_psk = NULL;
	} else {
#ifndef OPENSSL_IS_BORINGSSL
	    SSL_CTX_set_psk_find_session_callback(r->tls_psk, psk_find_session_cb);	// tls1.3
	    SSL_CTX_set_psk_find_session_callback(r->dtls_psk, psk_find_session_cb);	// dtls1.3, eventually
#endif
	    SSL_CTX_set_psk_server_callback(r->tls_psk, psk_server_cb);	// tls1.2 or BoringSSL
	    SSL_CTX_set_psk_server_callback(r->dtls_psk, psk_server_cb);	// dtls1.2 or BoringSSL
	}
    }
#endif
    if (r->tls_pass)	// after the certificate and the PSK contexts, which all use it
	OPENSSL_cleanse(r->tls_pass, strlen(r->tls_pass));
    if (rp) {
	if (!r->tls_failed) {	// a realm with a TLS setup error does not use the certificate of its parent
	    if (!r->tls)
		r->tls = rp->tls;
	    if (!r->dtls)
		r->dtls = rp->dtls;
	}
	if (!has_key)		// a child without a certificate of its own takes the TLS setup error of its parent
	    r->tls_failed |= rp->tls_failed;
    }
    // without eap-method in this realm or a parent, EAP means EAP-TLS
    if (r->eap == TRISTATE_YES && r->eap_tls_ok == TRISTATE_DUNNO && r->eap_md5_ok == TRISTATE_DUNNO && r->eap_ttls_ok == TRISTATE_DUNNO)
	r->eap_tls_ok = TRISTATE_YES;
    // "eap = no" keeps the methods for the child realms, but this realm does not set up EAP
    int eap_ttls = r->eap == TRISTATE_YES && r->eap_ttls_ok == TRISTATE_YES;
    // EAP-TTLS uses the TLS server setup of EAP-TLS; the parser does not accept both in one realm
    int eap_tls = eap_ttls || (r->eap == TRISTATE_YES && r->eap_tls_ok == TRISTATE_YES);
    if (eap_tls || (r->eap == TRISTATE_YES && r->eap_md5_ok == TRISTATE_YES)) {
	if (eap_ttls) {
	    if (r->eap_inner_method == S_unknown)
		r->eap_inner_method = S_pap;
	    if (r->eap_identity_source == S_unknown)
		r->eap_identity_source = S_inner_identity;
	    if (r->eap_identity_source != S_inner_identity) {
		report_cfg_error(LOG_ERR, ~0, "%s: realm %s: EAP-TTLS requires eap-identity-source = inner-identity", common_data.conffile, r->name.txt);
		exit(EX_CONFIG);
	    }
	} else {
	    if (r->eap_inner_method != S_unknown) {
		report_cfg_error(LOG_ERR, ~0, "%s: realm %s: eap-inner-method is only valid for EAP-TTLS", common_data.conffile, r->name.txt);
		exit(EX_CONFIG);
	    }
	    if (r->eap_identity_source == S_inner_identity) {
		report_cfg_error(LOG_ERR, ~0, "%s: realm %s: eap-identity-source = inner-identity is only valid for EAP-TTLS", common_data.conffile, r->name.txt);
		exit(EX_CONFIG);
	    }
	}
	if (r->eap_verify_client < 0)
	    r->eap_verify_client = eap_ttls ? 0 : 1;
	if (r->eap_identity_source == S_unknown)
	    r->eap_identity_source = S_cert_cn;
	if (r->eap_timeout < 0)
	    r->eap_timeout = EAP_DEFAULT_TIMEOUT;
	if (r->eap_max_message < 0)
	    r->eap_max_message = EAP_DEFAULT_MAX_MESSAGE;
	if (r->eap_max_sessions < 0)
	    r->eap_max_sessions = EAP_DEFAULT_MAX_SESSIONS;

	if (r->eap_timeout <= 0 || r->eap_max_message < 4 ||
	    r->eap_max_message > 65535 || r->eap_max_sessions <= 0) {
	    report_cfg_error(LOG_ERR, ~0,
		   "%s: realm %s: invalid EAP timeout/max-message/max-sessions",
		   common_data.conffile, r->name.txt);
	    exit(EX_CONFIG);
	}
    }
#ifndef WITH_CRYPTO
    if (eap_tls) {
	/* eap_add_mppe() is compiled out without crypto, so the success
	   path cannot attach MS-MPPE-Recv-Key/Send-Key. Accept the build,
	   but make the limitation visible at startup and with -P. */
	report_cfg_error(LOG_WARNING, ~0,
		   "%s: realm %s: EAP configured without crypto support; EAP-Success will not carry MS-MPPE keys (not recommended)",
		   common_data.conffile, r->name.txt);
    }
#endif
    if (eap_tls) {
	if (!r->eap_cert || !r->eap_key) {
	    report_cfg_error(LOG_ERR, ~0,
			   "%s: realm %s: EAP requires cert-file and key-file",
			   common_data.conffile, r->name.txt);
	    exit(EX_CONFIG);
	}
	if (r->eap_verify_client && !r->eap_cafile) {
	    report_cfg_error(LOG_ERR, ~0,
			   "%s: realm %s: EAP verify-client requires ca-file",
			   common_data.conffile, r->name.txt);
	    exit(EX_CONFIG);
	}
	if (!eap_ttls) {
	    if (r->eap_verify_client && r->eap_identity_source == S_eap_identity) {
		report_cfg_error(LOG_ERR, ~0,
		   "%s: realm %s: eap-identity-source = eap-identity requires verify-client = no (RFC 5216 2.2)",
		   common_data.conffile, r->name.txt);
		exit(EX_CONFIG);
	    }
	    if (!r->eap_verify_client &&
		r->eap_identity_source != S_eap_identity) {
		report_cfg_error(LOG_ERR, ~0,
		   "%s: realm %s: EAP verify-client = no requires eap-identity-source = eap-identity",
		   common_data.conffile, r->name.txt);
		exit(EX_CONFIG);
	    }
	    if (!r->eap_verify_client)
		report_cfg_error(LOG_WARNING, ~0,
		   "%s: realm %s: EAP identity is unauthenticated (lab use only)",
		   common_data.conffile, r->name.txt);
	}

	/* Realms are never freed in this daemon: the configuration is read
	   once at startup, and a reload restarts the daemon process, so the
	   OS reclaims eap_sessions/eap_tls. In-flight EAP state is lost
	   across a reload. */
	if (!r->eap_sessions)
	    r->eap_sessions = RB_tree_new(eap_session_cmp, eap_session_free);

	r->eap_tls = eap_ssl_init(r);
	if (!r->eap_tls) {
	    report_cfg_error(LOG_ERR, ~0,
			     "%s: realm %s: EAP TLS initialization failed",
			     common_data.conffile, r->name.txt);
	    exit(EX_CONFIG);
	}
    }
    if (r->eap == TRISTATE_YES && r->eap_tls_ok != TRISTATE_YES && r->eap_md5_ok != TRISTATE_YES && r->eap_ttls_ok != TRISTATE_YES) {
	report_cfg_error(LOG_WARNING, ~0, "%s: realm %s: EAP enabled without any EAP method", common_data.conffile, r->name.txt);
	r->eap = TRISTATE_NO;
    }
#endif
    if (r->realms) {
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    complete_realm(RB_payload(rbn, tac_realm *));
    }
    if (!rp && get_decrypt_values())	// all realms are complete now
	scm_fatal();		// spawnd exits too
}

tac_realm *lookup_realm(char *name, tac_realm *r)
{
    if (!strcmp(name, r->name.txt))
	return r;

    if (r->realms) {
	tac_realm *res;
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    if ((res = lookup_realm(name, RB_payload(rbn, tac_realm *))))
		return res;
    }
    return NULL;
}

void complete_profile(tac_profile *p)
{
    if (p && !p->complete) {
	p->complete = BISTATE_YES;
	if (p->parent) {
	    tac_profile *pp = p->parent;
	    complete_profile(pp);
	    if (p->enable) {
		if (pp->enable) {
		    for (int level = TAC_PLUS_PRIV_LVL_MIN; level < TAC_PLUS_PRIV_LVL_MAX + 1; level++)
			if (!p->enable[level])
			    p->enable[level] = pp->enable[level];
		}
	    } else
		p->enable = pp->enable;
#define PS(A,B) if(p->A == B) p->A = pp->A
	    PS(hushlogin, 0);
#undef PS
	    p->debug |= pp->debug;
	}
    }
}

radixtree_t *lookup_hosttree(tac_realm *r)
{
    for (; r; r = r->parent)
	if (r->hosttree)
	    return r->hosttree;
    return NULL;
}

static void parse_inline(tac_realm *r, char *format, char *file, int line)
{
    struct sym sym = { 0 };
    sym.filename = file;
    sym.line = line;
    sym.in = sym.tin = format;
    sym.len = sym.tlen = strlen(sym.in);
    sym_init(&sym);
    parse_tac_acl(&sym, r);
}

void init_host(tac_host *host, tac_host *parent, tac_realm *r, int top)
{
    host->parent = parent;
    host->realm = r;
    // short-hand syntax may help not to forget some variables
    host->authen_max_attempts = top ? 1 : -1;
    host->context_timeout = top ? 3600 : -1;
    host->dns_timeout = top ? 1 : -1;
    host->max_rounds = top ? 40 : -1;
    host->session_timeout = top ? 240 : -1;
    host->tcp_timeout = top ? 600 : -1;
    host->udp_timeout = top ? 30 : -1;
    host->fragment_timeout = top ? 3 : -1;
    if (top) {
	host->user_messages = calloc(UM_MAX, sizeof(char *));
	host->user_messages[UM_PASSWORD] = "Password: ";
	host->user_messages[UM_RESPONSE] = "Response: ";
	host->user_messages[UM_PASSWORD_OLD] = "Old password: ";
	host->user_messages[UM_PASSWORD_NEW] = "New password: ";
	host->user_messages[UM_PASSWORD_ABORT] = "Password change dialog aborted.";
	host->user_messages[UM_PASSWORD_AGAIN] = "Retype new password: ";
	host->user_messages[UM_PASSWORD_NOMATCH] = "Passwords do not match.";
	host->user_messages[UM_PASSWORD_MINREQ] = "Password doesn't meet minimum requirements.";
	host->user_messages[UM_PERMISSION_DENIED] = "Permission denied.";
	host->user_messages[UM_ENABLE_PASSWORD] = "Enable Password: ";
	host->user_messages[UM_PASSWORD_CHANGE_DIALOG] = "Entering password change dialog";
	host->user_messages[UM_PASSWORD_CHANGED] = "Password change succeeded.";
	host->user_messages[UM_BACKEND_FAILED] = "Authentication backend failure.";
	host->user_messages[UM_CHANGE_PASSWORD] = "Please change your password.";
	host->user_messages[UM_ACCOUNT_EXPIRES] = "This account will expire soon.";
	host->user_messages[UM_PASSWORD_EXPIRED] = "Password has expired.";
	host->user_messages[UM_PASSWORD_EXPIRES] = "Password will expire on %c.";
	host->user_messages[UM_PASSWORD_INCORRECT] = "Password incorrect.";
	host->user_messages[UM_RESPONSE_INCORRECT] = "Response incorrect.";
	host->user_messages[UM_USERNAME] = "Username: ";
	host->user_messages[UM_USER_ACCESS_VERIFICATION] = "User Access Verification";
	host->user_messages[UM_DENIED_BY_ACL] = "Denied by ACL";
	// the log keeps the first line
	host->user_messages[UM_MAVIS_PARSE_ERROR] = "\"\
An error occurred while parsing your user profile. Please ask your TACACS+\n\
administrator to have a look at the TACACS+ logs, providing the following\n\
information:\n\
\n\
        Device: ${device.address}\n\
        User:   ${user}\n\
        Date:   %Y-%m-%d %H:%M:%S %z\n\
\"";
#ifdef WITH_SSL
	host->tls_peer_cert_validation = S_any;
#endif
    }
}

static tac_host *new_host(struct sym *sym, char *name, tac_host *parent, tac_realm *r, int top)
{
    tac_host *host = calloc(1, sizeof(tac_host));
    if (sym) {
	host->line = sym->line;
	str_set(&host->name, strdup(sym->buf), 0);
	sym_get(sym);
    } else
	str_set(&host->name, name, 0);
    init_host(host, parent, r, top);
    return host;
}

static tac_realm *new_realm(char *name, tac_realm *parent)
{
    tac_realm *r = calloc(1, sizeof(tac_realm));
    str_set(&r->name, strdup(name), 0);

    r->default_host = new_host(NULL, "default", NULL, r, parent ? 0 : 1);

    r->debug = parent ? 0 : common_data.debug;
#if defined(WITH_SSL)
    r->tls_verify_depth = -1;
    r->tls_psk_key_exchange = S_unknown;
    r->tls_ciphers = // TLS1_2, OpenSSL names
	"ECDHE-ECDSA-AES256-GCM-SHA384" //
	":ECDHE-RSA-AES256-GCM-SHA384" //
	":ECDHE-ECDSA-AES256-SHA384" //
	":ECDHE-RSA-AES256-SHA384" //
	":ECDHE-ECDSA-CHACHA20-POLY1305" //
	":ECDHE-RSA-CHACHA20-POLY1305" //
	":ECDHE-ECDSA-AES128-GCM-SHA256" //
	":ECDHE-RSA-AES128-GCM-SHA256" //
	":ECDHE-ECDSA-AES128-SHA256" //
	":ECDHE-RSA-AES128-SHA256" //
	":ECDHE-PSK-CHACHA20-POLY1305"; // for TLS 1.2 PSK without a certificate
    r->tls_cipher_suites = // TLS1_3
	"TLS_AES_256_GCM_SHA384" //
	":TLS_CHACHA20_POLY1305_SHA256" //
	":TLS_AES_128_GCM_SHA256";
    r->tls_min_version = -1;	// by aaa.protocol of the listener, see tls_min_version() in main.c
    r->eap_verify_client = -1;
    r->eap_inner_method = S_unknown;
    r->eap_timeout = -1;
    r->eap_max_message = -1;
    r->eap_max_sessions = -1;
#endif

    if (parent) {
	r->parent = parent;
	r->debug = parent->debug;
	r->caching_period = -1;
	r->dns_caching_period = -1;
	r->warning_period = -1;
	r->backend_failure_period = -1;
    } else {
	r->debug = common_data.debug;
	r->caching_period = 120;
	r->dns_caching_period = 1800;
	r->warning_period = 14 * 86400;
	r->backend_failure_period = 60;
	r->allowed_protocol_radius_udp = TRISTATE_YES;
	r->allowed_protocol_radius_tcp = TRISTATE_YES;
	r->allowed_protocol_radius_tls = TRISTATE_YES;
	r->allowed_protocol_radius_dtls = TRISTATE_YES;
	r->allowed_protocol_tacacs_tcp = TRISTATE_YES;;
	r->allowed_protocol_tacacs_tls = TRISTATE_YES;
	config.default_realm = r;
	parse_inline(r, "acl __internal__username_acl__ { if (user =~ \"[]<>/()|=[*\\\"':$]+\") deny permit }\n", __FILE__, __LINE__);
	r->mavis_user_acl = tac_acl_lookup("__internal__username_acl__", r);
	parse_inline(r, "acl __internal__enable_user__ { if (user =~ \"^\\\\$enab..?\\\\$$\") permit deny }", __FILE__, __LINE__);
	r->enable_user_acl = tac_acl_lookup("__internal__enable_user__", r);
	parse_inline(r, "acl __internal__permit__ { permit }", __FILE__, __LINE__);
	parse_inline(r, "acl __internal__deny__ { deny }", __FILE__, __LINE__);
    }

    return r;
}

#ifdef WITH_SSL
static void setenv_not_decrypted_type6(struct mavis_setenv *e, int key_set)
{
    // clear text can have the form of a type 6 value too, so this is no error
    if (type6_form(e->raw))
	report(NULL, LOG_WARNING, ~0, "%s:%u: setenv %.*s: the value has the form of a type 6 value, but %s. The value is used as written.",
	       e->file, e->line, (int) (strchr(e->parsed, '=') - e->parsed), e->parsed,
	       key_set ? "it does not decrypt with the type6-key" : "no type6-key applies");
}

static void setenv_not_decrypted_tacng(struct mavis_setenv *e, int key_set)
{
    // clear text can have the form of a tacng value too, so this is no error
    if (!strncmp(e->raw, TACNG_CRYPT_PREFIX, TACNG_CRYPT_PREFIX_LEN))
	report(NULL, LOG_WARNING, ~0, "%s:%u: setenv %.*s: the value has the form of a tacng-crypt value, but %s. The value is used as written.",
	       e->file, e->line, (int) (strchr(e->parsed, '=') - e->parsed), e->parsed,
	       key_set ? "it does not decrypt with the tacng-key" : "no tacng-key applies");
}
#endif

void init_mcx(tac_realm *r)
{
    if (r->mcx) {
#ifdef WITH_SSL
	/* the setenv values of the modules use the final type6-key and tacng-key of this realm */
	mavis_set_type6(decrypt_type6, setenv_not_decrypted_type6, r->default_host->type6key);
	mavis_set_tacng(decrypt_tacng, setenv_not_decrypted_tacng, r->default_host->tacngkey);
#endif
	mavis_init(r->mcx, MAVIS_API_VERSION, MAVIS_TOKEN_VERSION);
    } else
	mavis_check_version(MAVIS_API_VERSION, MAVIS_TOKEN_VERSION);
    if (r->realms)
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    init_mcx(RB_payload(rbn, tac_realm *));
#ifdef WITH_SSL
    if (r == config.default_realm)	// after all realms: realms can share a setenv value
	tacng_crypt_forget();
#endif
}

void drop_mcx(tac_realm *r)
{
    if (r->mcx)
	mavis_drop(r->mcx);
    if (r->realms)
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    drop_mcx(RB_payload(rbn, tac_realm *));
}

void expire_dynamic_users(tac_realm *r)
{
    if (r->usertable) {
	for (rb_node_t * rbnext, *rbn = RB_first(r->usertable); rbn; rbn = rbnext) {
	    time_t v = RB_payload(rbn, tac_user *)->dynamic;
	    rbnext = RB_next(rbn);

	    if (v && v < io_now.tv_sec)
		RB_delete(r->usertable, rbn);
	}
    }
    if (r->realms)
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    expire_dynamic_users(RB_payload(rbn, tac_realm *));
}

void expire_dynamic_endpoints(tac_realm *r)
{
    if (r->endpointtable) {
	for (rb_node_t * rbnext, *rbn = RB_first(r->endpointtable); rbn; rbn = rbnext) {
	    time_t v = RB_payload(rbn, tac_user *)->dynamic;
	    rbnext = RB_next(rbn);

	    if (v && v < io_now.tv_sec)
		RB_delete(r->endpointtable, rbn);
	}
    }
    if (r->realms)
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    expire_dynamic_endpoints(RB_payload(rbn, tac_realm *));
}

void expire_dynamic_acls(tac_realm *r)
{
    if (r->dacls) {
	for (rb_node_t * rbnext, *rbn = RB_first(r->dacls); rbn; rbn = rbnext) {
	    time_t v = RB_payload(rbn, struct rad_dacl *)->dynamic;
	    rbnext = RB_next(rbn);

	    if (v && v < io_now.tv_sec)
		RB_delete(r->dacls, rbn);
	}
    }
    if (r->realms)
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    expire_dynamic_acls(RB_payload(rbn, tac_realm *));
}

// Lookups in the user, endpoint and dACL trees. A key without a module finds configured entries only.
void *lookup_static(rb_tree_t *t, const str_t *name)
{
    struct tac_cache_key key = {.name = *name };
    return t ? RB_lookup(t, &key) : NULL;
}

// the MAVIS answer of the module, NULL for no module
void *lookup_cached(rb_tree_t *t, const str_t *name, mavis_ctx *backend)
{
    struct tac_cache_key key = {.name = *name,.backend = backend };
    return (t && backend) ? RB_lookup(t, &key) : NULL;
}

static tac_user *lookup_cached_user(rb_tree_t *t, const str_t *name, mavis_ctx *backend)
{
    tac_user *res = lookup_cached(t, name, backend);
    if (res && res->dynamic < io_now.tv_sec) {
	RB_search_and_delete(t, res);
	res = NULL;
    }
    return res;
}

// A configured user or alias of the session realm or a parent realm wins. MAVIS answers of the module are cached in the session realm.
static tac_user *find_user(tac_session *session, mavis_ctx *backend)
{
    for (tac_realm * r = session->ctx->realm; r; r = r->parent) {
	tac_user *res = lookup_static(r->usertable, &session->username);
	if (!res && r->aliastable) {
	    tac_alias alias = {.name = session->username };
	    tac_alias *a = RB_lookup(r->aliastable, &alias);
	    if (a)
		res = a->user;
	}
	if (res)
	    return res;
    }
    return lookup_cached_user(session->ctx->realm->usertable, &session->username, backend);
}

static tac_user *lookup_configured_user(tac_session *session)
{
    return session->username.len ? find_user(session, NULL) : NULL;
}

tac_user *lookup_user(tac_session *session)
{
    if (!session->username.len)
	return NULL;
    // first: the backend ACL can rewrite the user name
    mavis_ctx *backend = session_backend(session);
    return find_user(session, backend);
}

static tac_profile *lookup_profile(char *name, tac_realm *r)
{
    tac_profile profile = {.name.txt = name,.name.len = strlen(name) };
    for (; r; r = r->parent)
	if (r->profiletable) {
	    tac_profile *res;
	    if ((res = RB_lookup(r->profiletable, &profile)))
		return res;
	}
    return NULL;
}

tac_rewrite *lookup_rewrite(char *name, tac_realm *r)
{
    tac_rewrite rewrite = {.name.txt = name,.name.len = strlen(name) };
    for (; r; r = r->parent)
	if (r->rewrite) {
	    tac_rewrite *res;
	    if ((res = RB_lookup(r->rewrite, &rewrite)))
		return res;
	}
    return NULL;
}

tac_host *lookup_host(char *name, tac_realm *r)
{
    tac_host host = {.name.txt = name,.name.len = strlen(name) };
    for (; r; r = r->parent)
	if (r->hosttable) {
	    tac_host *res;
	    if ((res = RB_lookup(r->hosttable, &host)))
		return res;
	}
    return NULL;
}

static tac_net *lookup_net(char *name, tac_realm *r, tac_user *user)
{
    tac_net net = {.name.txt = name,.name.len = strlen(name) };
    if (user && user->nettable) {
	tac_net *res;
	if ((res = RB_lookup(user->nettable, &net)))
	    return res;
    }
    for (; r; r = r->parent)
	if (r->nettable) {
	    tac_net *res;
	    if ((res = RB_lookup(r->nettable, &net)))
		return res;
	}
    return NULL;
}

// The module of the session without an ACL evaluation (scripts call lookup_dacl()): the choice, else the nearest module
// that no backend ACL guards, else NULL
static mavis_ctx *known_backend(tac_session *session)
{
    if (session->backend_set)
	return session->backend;
    for (tac_realm * r = session->ctx->realm; r; r = r->parent) {
	if (r->mavis_backend_acl)
	    return NULL;
	if (r->mcx)
	    return r->mcx;
    }
    return NULL;
}

static struct rad_dacl *lookup_cached_dacl(tac_realm *r, str_t *name, mavis_ctx *backend)
{
    struct rad_dacl *res = lookup_cached(r->dacls, name, backend);
    if (res && res->dynamic < io_now.tv_sec) {
	RB_search_and_delete(r->dacls, res);
	res = NULL;
    }
    return res;
}

// a configured dACL of the session realm, then the MAVIS answer of the module there, then a configured dACL of a parent realm
struct rad_dacl *lookup_dacl(char *name, tac_session *session)
{
    str_t n = {.txt = name,.len = strlen(name) };
    tac_realm *sr = session->ctx->realm;
    struct rad_dacl *res = lookup_static(sr->dacls, &n);
    if (!res)
	res = lookup_cached_dacl(sr, &n, known_backend(session));
    for (tac_realm * r = sr->parent; r && !res; r = r->parent)
	res = lookup_static(r->dacls, &n);
    return res;
}

static struct mavis_timespec *lookup_timespec(char *name, tac_realm *r, tac_user *user)
{
    if (user && user->timespectable) {
	struct mavis_timespec *res;
	if ((res = find_timespec(user->timespectable, name)))
	    return res;
    }
    for (; r; r = r->parent)
	if (r->timespectable) {
	    struct mavis_timespec *res;
	    if ((res = find_timespec(r->timespectable, name)))
		return res;
	}
    return NULL;
}

#ifdef WITH_SSL
struct fingerprint *lookup_fingerprint(struct context *ctx)
{
    for (tac_realm * r = ctx->realm; r; r = r->parent)
	if (r->fingerprints)
	    for (struct fingerprint * fp = ctx->tls_data->fingerprint; fp; fp = fp->next) {
		struct fingerprint *res = RB_lookup(r->fingerprints, fp);
		if (res)
		    return res;
	    }
    return NULL;
}
#endif

static struct sym *globerror_sym = NULL;
static int file_is_optional = -1;

static int globerror(const char *epath, int eerrno)
{
    if (!file_is_optional)
	parse_error(globerror_sym, "%s: %s", epath, strerror(eerrno));
    report_cfg_error(LOG_WARNING, ~0, "%s:%u: %s: %s", globerror_sym->filename, globerror_sym->line, epath, strerror(eerrno));
    return 0;
}

static void glob_helper(struct sym *sym, void (*fun)(struct sym *, char *, void *), void *data)
{
    parse_check_local_file(sym);
    parse(sym, S_file);
    int flag = 0;
    file_is_optional = 0;
    if (sym->code == S_optional || sym->code == S_mandatory) {
	file_is_optional = sym->code == S_optional;
	sym_get(sym);
	flag = 1;
    }
    if (sym->code != S_equal) {
	if (flag)
	    parse_error_expect(sym, S_equal, S_unknown);
	else
	    parse_error_expect(sym, S_equal, S_optional, S_mandatory, S_unknown);
    }
    sym_get(sym);

    char *uri = sym->buf;
#define FILE_URL_PREFIX "file://"
#define FILE_URL_PREFIX_LEN (sizeof(FILE_URL_PREFIX) - 1)
    // only file:///<path> is local; file://<host>/<path> goes to the URL reader
    if (!strncasecmp(uri, FILE_URL_PREFIX "/", FILE_URL_PREFIX_LEN + 1))
	uri += FILE_URL_PREFIX_LEN;
    else if (strstr(uri, "://")) {
	fun(sym, uri, data);
	sym_get(sym);
	return;
    }

    globerror_sym = sym;
    glob_t globbuf = { 0 };

    char *path = confdir_strdup(uri);

    if (!access(path, F_OK))
	fun(sym, path, data);
    else {
	switch(glob(path, GLOB_NOESCAPE | GLOB_NOMAGIC | GLOB_BRACE, globerror, &globbuf)) {
	case 0:
	    for (int i = 0; i < (int) globbuf.gl_pathc; i++)
		fun(sym, globbuf.gl_pathv[i], data);
	    break;
#ifdef GLOB_NOMATCH
	case GLOB_NOMATCH:
	    globerror(sym->buf, ENOENT);
	    break;
#endif
	case GLOB_NOSPACE:
	    globerror(sym->buf, ENOMEM);
	    break;
	default:
	    ; // error already logged by globerror()
	}
    }
    free(path);
    globfree(&globbuf);
    sym_get(sym);
}

static time_t parse_date(struct sym *sym, time_t offset);

static int c7decode(char *);

// A configuration secret stays until the process ends, in pages that core dumps leave out. A secret
// from back-end text (flag_prohibit_envvar) goes with mem, and mem_destroy() erases it.
static void *alloc_secret(struct sym *sym, mem_t *mem, size_t len)
{
    if (!sym->flag_prohibit_envvar)
	return mem_alloc_nodump(len);
    void *p = mem_alloc(mem, len);
    mem_add_wipe(mem, p, len);
    return p;
}

#ifdef WITH_SSL
static char *strdup_secret(struct sym *sym, mem_t *mem, char *s)
{
    size_t len = strlen(s) + 1;
    return memcpy(alloc_secret(sym, mem, len), s, len);
}

static int is_pkcs11_uri(const char *v)
{
    return v && !strncasecmp(v, PKCS11_PREFIX, PKCS11_PREFIX_LEN);	// a URI scheme is case-insensitive (RFC 3986 3.1)
}

// a "pkcs11:" URI can hold the PIN in a "pin-value" (RFC 7512)
static char *tls_location_strdup(struct sym *sym, tac_realm *r)
{
    return is_pkcs11_uri(sym->buf) ? strdup_secret(sym, r->default_host->mem, sym->buf) : confdir_strdup(sym->buf);
}
#endif

static void parse_key(struct sym *sym, tac_host *host)
{
    struct tac_key **tk;
    time_t warn = 0;

    if (sym->code == S_key)
	tk = &host->key;
    else			// S_radius_key
	tk = &host->radius_key;
    sym_get(sym);
    if (sym->code == S_warn) {
	sym_get(sym);
	if (sym->code == S_equal)
	    warn = io_now.tv_sec - 1;
	else {
	    sym_secret(sym);	// the key, if "=" is missing
	    warn = parse_date(sym, 0);
	}
    }

    while (*tk)
	tk = &(*tk)->next;

    parse_secret(sym, S_equal);

#ifdef WITH_SSL
    enum token scheme = S_unknown;
#endif

    if (sym->code == S_clear) {
	sym_get_secret(sym);
    } else if (sym->code == S_7) {
	sym_get_secret(sym);
	c7decode(sym->buf);
    }
#ifdef WITH_SSL
    else if (sym->code == S_6 || sym->code == S_tacng) {
	scheme = sym->code;
	sym->noescape = (scheme == S_6);
	sym_get_secret(sym);
    }
#endif

    size_t len = strlen(sym->buf);
    *tk = alloc_secret(sym, host->mem, sizeof(struct tac_key) + len + 1);
    (*tk)->warn = warn;
    (*tk)->line = sym->line;
    (*tk)->len = len;
    (*tk)->key = ((char *) (*tk)) + sizeof(struct tac_key);
    memcpy((*tk)->key, sym->buf, len);
#ifdef WITH_SSL
    if (scheme != S_unknown)
	decrypt_add(sym, host, TYPE6_KEY, scheme, *tk);
#endif
    sym->noescape = 0;

    sym_get(sym);
}

struct dns_forward_mapping {
    TAC_NAME_ATTRIBUTES;
    struct dns_forward_mapping *next;
    struct in6_addr a;
};

static void free_dns_tree_a(void *payload)
{
    if (((struct dns_forward_mapping *) payload)->name.txt)
	free(((struct dns_forward_mapping *) payload)->name.txt);
    free(payload);
}

static void dns_add_a(rb_tree_t **t, struct in6_addr *a, char *name)
{
    struct dns_forward_mapping *ds, *dn = calloc(1, sizeof(struct dns_forward_mapping));
    struct dns_forward_mapping **dsp = &ds;

    if (*t) {
	str_set(&dn->name, name, 0);
	ds = (struct dns_forward_mapping *) RB_lookup(*t, dn);
	if (ds) {
	    while (*dsp) {
		if (!memcmp(&(*dsp)->a, a, sizeof(struct in6_addr))) {
		    // entry exists
		    free(dn);
		    return;
		}
		dsp = &(*dsp)->next;
	    }
	    *dsp = dn;
	    str_set(&dn->name, NULL, 0);
	    dn->a = *a;
	    return;
	}
    } else
	*t = RB_tree_new(compare_name, free_dns_tree_a);

    dn->a = *a;
    str_set(&dn->name, strdup(name), 0);
    RB_insert(*t, dn);
}

static struct dns_forward_mapping *dns_lookup_a(tac_realm *r, char *name, int recurse)
{
    for (; r; r = r->parent) {
	if (r->dns_tree_a) {
	    struct dns_forward_mapping dn = {.name.txt = name,.name.len = strlen(name) };
	    struct dns_forward_mapping *res = (struct dns_forward_mapping *) RB_lookup(r->dns_tree_a, &dn);
	    if (res)
		return res;
	}
	if (!recurse)
	    return NULL;
    }
    return NULL;
}

struct parse_etc_hosts_data {
    tac_realm *realm;
};


static void parse_etc_hosts(struct sym *parentsym, char *url, void *d)
{
    struct parse_etc_hosts_data *data = (struct parse_etc_hosts_data *) d;
    struct sym sym = {.filename = url,.line = 1 };

    char *buf;
    int bufsize;

    if (cfg_open_and_read(url, &buf, &bufsize)) {
	if (file_is_optional) {
	    report_cfg_error(LOG_WARNING, ~0, "Couldn't open %s: %s", url, strerror(errno));
	    return;
	}
	parse_error(parentsym, "Couldn't open %s: %s", url, strerror(errno));
    }

    sym.tlen = sym.len = bufsize;
    sym.tin = sym.in = buf;

    sym_init(&sym);

    while (sym.code != S_eof) {
	struct in6_addr a;
	int cm;
	u_int line = sym.line;

	// Line:
	// ip hostname hostname1 hostname2 <EOL>

	// add first hostname to revmap:
	if (v6_ptoh(&a, &cm, sym.buf)) {
	    // IP invalid, skip line
	    while (line == sym.line && sym.code != S_eof)
		sym_get(&sym);
	} else {
	    sym_get(&sym);
	    if (sym.line != line)
		continue;
	}
	if (sym.code != S_eof) {
	    char *firstname = strdup(sym.buf);
	    add_revmap(data->realm, &a, firstname, cm, 0);

	    // add forward mapping for all hostnames:
	    do {
		dns_add_a(&data->realm->dns_tree_a, &a, firstname);
		sym_get(&sym);
	    }
	    while (sym.code != S_eof && sym.line == line);
	    free(firstname);
	}
    }

    cfg_close(url, buf, bufsize);
}

#define parse_tristate(A) (parse_bool(A) ? TRISTATE_YES : TRISTATE_NO);
#define parse_bistate(A) (parse_bool(A) ? BISTATE_YES : BISTATE_NO);

static void top_only(struct sym *sym, tac_realm *r)
{
    if (r != config.default_realm)
	parse_error(sym, "Directive not available at realm level.");
}

void parse_decls_real(struct sym *, tac_realm *);

static int loopcheck_group(tac_group *g)
{
    int res = 0;
    if (g->visited)
	return -1;
    g->visited = 1;
    if (g->groups) {
	for (u_int i = 0; i < g->groups->count && !res; i++)
	    res = loopcheck_group(g->groups->groups[i]);
    }
    if (!res && g->parent)
	res = loopcheck_group(g->parent);
    g->visited = 0;
    return res;
}

static int loopcheck_realm(tac_realm *r)
{
    int res = 0;
    if (r->visited)
	return -1;
    r->visited = 1;
    if (r->parent)
	res = loopcheck_realm(r->parent);
    r->visited = 0;
    return res;
}

// -1: the parents of the net loop back to it; -2: the net and its parents are more than NEST_DEPTH_MAX levels
static int loopcheck_net(tac_net *n)
{
    int levels = 1;
    for (tac_net * p = n->parent; p; p = p->parent) {
	if (p == n)
	    return -1;
	if (++levels > NEST_DEPTH_MAX)
	    return -2;
    }
    return 0;
}

static int loopcheck_host(tac_host *h)
{
    int res = 0;
    if (h->visited)
	return -1;
    h->visited = 1;
    if (h->parent)
	res = loopcheck_host(h->parent);
    h->visited = 0;
    return res;
}

static int loopcheck_profile(tac_profile *p)
{
    int res = 0;
    if (p->visited)
	return -1;
    p->visited = 1;
    if (p->parent)
	res = loopcheck_profile(p->parent);
    p->visited = 0;
    return res;
}

static tac_realm *parse_realm(struct sym *sym, char *name, tac_realm *parent, tac_realm *nrealm, int empty)
{
    if (!nrealm) {
	nrealm = new_realm(sym->buf, parent);
	nrealm->line = sym->line;
	str_set(&nrealm->name, name, 0);
    }

    if (!empty)
	parse_decls_real(sym, nrealm);

    for (rb_node_t * rbn = RB_first(nrealm->profiletable); rbn; rbn = RB_next(rbn))
	complete_profile(RB_payload(rbn, tac_profile *));

    return nrealm;
}

#if defined(WITH_SSL) && !defined(OPENSSL_NO_PSK)
static void psk_check_length(struct sym *sym, size_t len)
{
    char *error = psk_length_error(len);
    if (error)
	parse_error(sym, "%s", error);
}

static void parse_tls_psk_key(struct sym *sym, tac_host *host)
{
    // a new struct: a type 6 value of an earlier definition can still wait for get_decrypt_values()
    host->tls_psk_key = mem_alloc(host->mem, sizeof(struct tls_psk_key));
    switch (sym->code) {
    case S_clear:
	sym_get_secret(sym);
	str_set(&host->tls_psk_key->key, strdup_secret(sym, host->mem, sym->buf), 0);
	psk_check_length(sym, host->tls_psk_key->key.len);
	sym_get(sym);
	return;
    case S_7:
	sym_get_secret(sym);
	if (c7decode(sym->buf))
	    parse_error(sym, "type 7 psk is malformed");
	str_set(&host->tls_psk_key->key, strdup_secret(sym, host->mem, sym->buf), 0);
	psk_check_length(sym, host->tls_psk_key->key.len);
	sym_get(sym);
	return;
    case S_6:
	sym->noescape = 1;
	sym_get_secret(sym);
	str_set(&host->tls_psk_key->key, strdup_secret(sym, host->mem, sym->buf), 0);
	decrypt_add(sym, host, TYPE6_PSK, S_6, host->tls_psk_key);
	sym->noescape = 0;
	sym_get(sym);
	return;
    case S_tacng:
	sym_get_secret(sym);
	str_set(&host->tls_psk_key->key, strdup_secret(sym, host->mem, sym->buf), 0);
	decrypt_add(sym, host, TYPE6_PSK, S_tacng, host->tls_psk_key);
	sym_get(sym);
	return;
    case S_base64:{
	    sym_get_secret(sym);
	    size_t len = strlen(sym->buf);
	    size_t bufsize = len * 3 / 4 + 1, buflen = bufsize;
	    char buf[bufsize];
	    // parse_error() does not return: erase buf first
	    char *error = base64dec(sym->buf, len, buf, &buflen) ? "Base64 PSK is malformed" : psk_length_error(buflen);
	    if (!error) {
		host->tls_psk_key->key.txt = alloc_secret(sym, host->mem, buflen);
		host->tls_psk_key->key.len = buflen;
		memcpy(host->tls_psk_key->key.txt, buf, buflen);
	    }
	    memwipe(buf, bufsize);
	    if (error)
		parse_error(sym, "%s", error);
	    sym_get(sym);
	    return;
	}
    case S_hex:
	sym_get_secret(sym);
	break;
    case S_string:
	break;
    default:
	parse_error_expect(sym, S_clear,
#ifdef WITH_SSL
			   S_tacng, S_6,
#endif
			   S_7, S_base64, S_hex, S_unknown);
    }
    char k[2];
    char *t = sym->buf;
    size_t l = strlen(sym->buf);
    if (l & 1)
	parse_error(sym, "Illegal hex sequence (odd number of characters)");
    l >>= 1;
    psk_check_length(sym, l);
    host->tls_psk_key->key.txt = alloc_secret(sym, host->mem, l);
    host->tls_psk_key->key.len = l;
    for (size_t i = 0; i < l; i++) {
	if (!isxdigit(*t) || !isxdigit(*(t + 1)))
	    parse_error(sym, "Invalid hex sequence");
	k[0] = toupper(*t++);
	k[1] = toupper(*t++);
	host->tls_psk_key->key.txt[i] = hexbyte(k);
    }
    sym_get(sym);
}
#endif

static void parse_host_attr(struct sym *, tac_realm *, tac_host *);

#ifdef WITH_DNS
static void parse_host_dns(struct sym *sym, tac_host *host)
{
    switch (sym->code) {
    case S_timeout:
	sym_get(sym);
	parse(sym, S_equal);
	host->dns_timeout = parse_seconds(sym);
	return;
    case S_reverselookup:
	sym_get(sym);
	switch (sym->code) {
	case S_equal:
	    sym_get(sym);
	    host->lookup_revmap_nac = host->lookup_revmap_nas = parse_tristate(sym);
	    break;
	case S_nac:
	case S_client:
	    sym_get(sym);
	    parse(sym, S_equal);
	    host->lookup_revmap_nac = parse_tristate(sym);
	    break;
	case S_nas:
	case S_device:
	    sym_get(sym);
	    parse(sym, S_equal);
	    host->lookup_revmap_nas = parse_tristate(sym);
	    break;
	default:
	    parse_error_expect(sym, S_equal, S_client, S_nac, S_device, S_nas, S_unknown);
	}
	// Turning lookups on doesn't define DNS servers: lookups use the context of the nearest realm
	// that has one (the parent's "dns servers [vrf ...]"). Only if there is none, create the
	// default one in the top realm, where a later "dns servers" line still configures it.
	if (host->lookup_revmap_nas == TRISTATE_YES || host->lookup_revmap_nac == TRISTATE_YES) {
	    tac_realm *r = host->realm;
	    while (!r->idc && r->parent)
		r = r->parent;
	    if (!r->idc)
		r->idc = io_dns_init(common_data.io);
	}
	return;
    default:
	;
    }
}
#endif

void parse_host_pap_password(struct sym *sym, tac_host *host)
{
    sym_get(sym);
    if (sym->code == S_mapping)
	sym_get(sym);
    parse(sym, S_equal);
    switch (sym->code) {
    case S_pap:
	host->map_pap_to_login = TRISTATE_NO;
	break;
    case S_login:
	host->map_pap_to_login = TRISTATE_YES;
	break;
    default:
	parse_error_expect(sym, S_login, S_pap, S_unknown);
    }
    sym_get(sym);
}

static time_t to_seconds(struct sym *sym)
{
    time_t n = 0;
    for (char *b = sym->buf; *b; b++)
	switch (tolower((int) *b)) {
	case 's':
	    break;
	case 'm':
	    n *= 60;
	    break;
	case 'h':
	    n *= 60 * 60;
	    break;
	case 'd':
	    n *= 60 * 60 * 24;
	    break;
	case 'w':
	    n *= 60 * 60 * 24 * 7;
	    break;
	case '0':
	case '1':
	case '2':
	case '3':
	case '4':
	case '5':
	case '6':
	case '7':
	case '8':
	case '9':
	    n *= 10;
	    n += *b - '0';
	    break;
	default:
	    parse_error(sym, "Expected a number followed by a valid size unit (s, m, h, d, w)");
	}
    sym_get(sym);
    return n;
}

static int parse_script_order(struct sym *sym)
{
    sym_get(sym);
    parse(sym, S_equal);
    switch (sym->code) {
    case S_top_down:
	sym_get(sym);
	return TRISTATE_YES;
    case S_bottom_up:
	sym_get(sym);
	return TRISTATE_NO;
    default:
	parse_error_expect(sym, S_bottom_up, S_top_down, S_unknown);
    }
    return 0;
}

static void parse_enable(struct sym *, mem_t *, struct pwdat **, tac_host *);

#ifdef WITH_SSL
// NULL for an empty protocol name (also an empty list, or a comma at the start or end) or a name of more than 255 bytes
static u_char *str2protocollist(char *in, size_t *outlen)
{
    *outlen = strlen(in) + 1;
    u_char *out = calloc(1, *outlen);
    u_char *outp = out;

    for (;;) {
	char *inp = in;
	while (*inp && *inp != ',')
	    inp++;
	if (inp == in || inp - in > 255) {
	    free(out);
	    *outlen = 0;
	    return NULL;
	}
	*outp++ = (u_char) (inp - in);
	while (in != inp)
	    *outp++ = *in++;
	if (!*in)
	    break;
	in++;
    }
    return out;
}
#endif

#ifdef WITH_SSL
struct sni_list {
    struct sni_list *next;
    size_t name_len;
    char name[1];
};

tac_realm *lookup_sni(const char *name, size_t name_len, tac_realm *r, char **txt, size_t *len)
{
    for (struct sni_list * l = r->sni_list; l; l = l->next)
	if (name_len == l->name_len && !memcmp(name, l->name, name_len)) {
	    if (txt)
		*txt = l->name;
	    if (len)
		*len = l->name_len;
	    return r;
	}

    if (r->realms) {
	tac_realm *res;
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    if ((res = lookup_sni(name, name_len, RB_payload(rbn, tac_realm *), txt, len)))
		return res;
    }
    return NULL;
}

static void add_sni(struct sym *sym, tac_realm *r)
{
    size_t len = strlen(sym->buf);
    tac_realm *q = lookup_sni(sym->buf, len, r, NULL, NULL);
    if (q)
	parse_error(sym, "SNI %s already associated to realm %s", sym->buf, q->name.txt);
    struct sni_list *l = calloc(1, sizeof(struct sni_list) + len);
    l->next = r->sni_list;
    memcpy(l->name, sym->buf, len);
    l->name_len = len;
    r->sni_list = l;
    sym_get(sym);
}
#endif

static int password_is_printable(char *s)
{
    // FIXME. We don't really know the character set, so checking for US ASCII is the best option right now.
    for (char *t = s; *t; t++)
	if (*t < 0x20 || *t > 0x7e)
	    return 0;
    return 1;
}

int rad_get_password(tac_session *session, char **val, size_t *val_len)
{
    int res = -1;		// -1: not found, 0: ok, +1: found but bad key
    u_char *p = RADIUS_DATA(session->radius_data->pak_in);
    size_t len = RADIUS_DATA_LEN(session->radius_data->pak_in);
    u_char *e = p + len;
    while (p < e) {
	if (p[0] == RADIUS_A_USER_PASSWORD) {
	    res = 1;
	    struct tac_key *key = session->radius_data->key;
	    char *pass = mem_alloc(session->mem, p[1] - 1);
	    do {
		u_char digest[MD5_LEN];
		for (int i = 0; i < p[1] - 2; i++) {
		    if (!(i & 0xf)) {
			struct iovec iov[2] = {
			    {.iov_base = key->key,.iov_len = key->len },
			    {.iov_base = i ? (p + i + 2 - 16) : session->radius_data->pak_in->authenticator,.iov_len = 16 }
			};
			md5v(digest, sizeof(digest), iov, 2);
		    }
		    pass[i] = digest[i & 0xf] ^ p[i + 2];
		}
		if ((session->radius_data->key_fixed == BISTATE_YES) || password_is_printable(pass)) {
		    session->radius_data->key = key;	// the reply uses the key of the User-Password
		    *val = pass;
		    if (val_len)
			*val_len = p[1] - 2;	// all decoded bytes, also after a NUL
		    return 0;
		}
		memset(pass, 0, p[1] - 1);
		key = key->next;
	    } while (key && (session->radius_data->key_fixed == BISTATE_NO));
	    break;
	}
	p += p[1];
    }
    return res;
}

int rad_check_dacl(tac_session *session)
{
    if (session->radius_data) {
	u_char *p = RADIUS_DATA(session->radius_data->pak_in);
	size_t len = RADIUS_DATA_LEN(session->radius_data->pak_in);
	u_char *e = p + len;
	u_int found = 0;
	while (p < e) {
	    if (p[0] == RADIUS_A_MESSAGE_AUTHENTICATOR) {
		if (p[1] != 18)
		    return 0;
		found |= 1;
	    } else if (p[0] == RADIUS_A_VENDOR_SPECIFIC && p[2] == ((RADIUS_VID_CISCO >> 24) & 0xff)
		       && p[3] == ((RADIUS_VID_CISCO >> 16) & 0xff)
		       && p[4] == ((RADIUS_VID_CISCO >> 8) & 0xff)
		       && p[5] == (RADIUS_VID_CISCO & 0xff)) {
		u_char *ve = p + p[1];
		u_char *vp = p + 6;
		struct rad_dict *dict = rad_dict_lookup_by_id(RADIUS_VID_CISCO);
		u_int type;
		u_char *val;
		size_t val_len;
		while (!rad_vsa_next(dict, &vp, ve, &type, &val, &val_len)) {
#define A "aaa:event=acl-download"
		    if (type == RADIUS_A_CISCO_AVPAIR && val_len == sizeof(A) - 1 && !strncasecmp((char *) val, A, sizeof(A) - 1))
#undef A
			found |= 2;
		}
	    }
	    if (found == 3)
		return -1;
	    p += p[1];
	}
    }
    return 0;
}

struct tac_aggregate {
    struct in6_addr addr;
    struct in6_addr mask;
    tac_host *host;
    tac_net *net;
    struct tac_aggregate *next;
};

struct tac_aggregate_endpoint {
    u_char mac[6];
    u_char mask[6];
    struct tac_aggregate_endpoint *next;
};

static void mac_to_binary(char *in, u_char *out)
{
    for (int i = 0; i < 6; i++) {
	*out++ = hexbyte(in);
	in += 2;
    }
}

static void binary_to_mac(u_char *in, char *out)
{
    char hex[] = "0123456789abcdef";
    for (int i = 0; i < 6; i++) {
	*out++ = hex[in[i] >> 4];
	*out++ = hex[in[i] & 15];
    }
    *out = 0;
}

// aggregate device = <ip>/<mask>
// aggregate net = <ip>/<mask>
// aggregate endpoint = <mac>/<mask>

static int parse_mac_prefix(struct sym *sym, struct tac_aggregate_endpoint *e)
{
    char *p = sym->buf;
    size_t len = strlen(p);
    char b[len + 1];
    memcpy(b, p, len + 1);
    char *mask = strchr(b, '/');
    if (!mask)
	return 0;
    *mask++ = 0;
    char mac[13], macmask[13];
    if (!normalize_mac(b, strlen(b), mac) || !normalize_mac(mask, strlen(mask), macmask))
	return 0;
    mac_to_binary(mac, e->mac);
    mac_to_binary(macmask, e->mask);
    return -1;
}

static void parse_aggregate(struct sym *sym, tac_realm *r)
{
    struct tac_aggregate **a = NULL;
    switch (sym->code) {
    case S_net:
	a = &(r->aggregate_net);
	break;
    case S_device:
    case S_host:
	a = &(r->aggregate_dev);
	break;
    case S_endpoint: {
	struct tac_aggregate_endpoint **e = &(r->aggregate_endpoint);
	sym_get(sym);
	parse(sym, S_equal);
	while (*e)
	    e = &(*e)->next;
	*e = Xcalloc(1, sizeof(struct tac_aggregate_endpoint));
	if (!parse_mac_prefix(sym, *e))
	    parse_error(sym, "Expected a mac address prefix but got '%s'.", sym->buf);
	sym_get(sym);
	return;
	}
    default:
	parse_error_expect(sym, S_device, S_host, S_net, S_endpoint, S_unknown);
    }
    sym_get(sym);
    parse(sym, S_equal);
    while (*a)
	a = &(*a)->next;
    *a = Xcalloc(1, sizeof(struct tac_aggregate));
    if (v6_ptoh_ext(&((*a)->addr), &((*a)->mask), sym->buf))
	parse_error(sym, "Expected an IP address or network, but got '%s'.", sym->buf);
    sym_get(sym);
}

int check_aggregate(tac_realm *r, struct in6_addr *addr, enum token token)
{
    for (; r; r = r->parent) {
	struct tac_aggregate *agg = (token == S_net) ?  r->aggregate_net : r->aggregate_dev;
	for (; agg; agg = agg->next) {
	    uint32_t *aa = agg->addr.s6_addr32;
	    uint32_t *am = agg->mask.s6_addr32;
	    uint32_t *a = addr->s6_addr32;
	    int i = 0;
	    for (; i < 4 && (aa[i] & am[i]) == (a[i] & am[i]); i++);
	    if (i != 4)
		continue;
	    for (int j = 0; j < 4; j++)
		a[j] = aa[j];
	    return -1;
	}
    }
    return 0;
}

// in must be 12 hex digits: a device script can have rewritten the MAC to another name
int check_endpoint_aggregate(tac_realm *r, char *in, size_t in_len, char *out)
{
    char ascii_mac[13];
    if (in_len != 12 || !normalize_mac(in, in_len, ascii_mac))
	return 0;
    u_char mac[6];
    mac_to_binary(ascii_mac, mac);

    for (; r; r = r->parent) {
	struct tac_aggregate_endpoint *agg = r->aggregate_endpoint;
	for (; agg; agg = agg->next) {
	    u_char *aa = agg->mac;
	    u_char *am = agg->mask;
	    u_char *a = mac;
	    int i = 0;
	    for (; i < 6 && (aa[i] & am[i]) == (a[i] & am[i]); i++);
	    if (i != 6)
		continue;
	    if (out)
		binary_to_mac(aa, out);
	    return -1;
	}
    }
    return 0;
}

// "mavis cache timeout": below 11, the user is for the session only
static int parse_caching_period(struct sym *sym)
{
    int period = parse_seconds(sym);
    return period < 11 ? 0 : period;
}

void parse_decls_real(struct sym *sym, tac_realm *r)
{
    /* Top level of parser */
    while (sym->code != S_closebra)
	switch (sym->code) {
	case S_password:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_acl:
		sym_get(sym);
		parse(sym, S_equal);
		r->password_acl = tac_acl_lookup(sym->buf, r);
		if (!r->password_acl)
		    parse_error(sym, "ACL '%s' not found.", sym->buf);
		sym_get(sym);
		continue;
	    case S_maxattempts:
		sym_get(sym);
		parse(sym, S_equal);
		r->default_host->authen_max_attempts = parse_int(sym);
		continue;
	    case S_expiry:
		sym_get(sym);
		parse(sym, S_warning);
		parse(sym, S_equal);
		r->default_host->password_expiry_warning = to_seconds(sym);
		continue;
	    default:
		parse_error_expect(sym, S_acl, S_maxattempts, S_expiry, S_unknown);
	    }
	case S_pap:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_backend:
		sym_get(sym);
		parse(sym, S_equal);
		parse(sym, S_mavis);
		if (sym->code == S_prefetch) {
		    sym_get(sym);
		    r->mavis_pap_prefetch = TRISTATE_YES;
		}
		r->mavis_pap = TRISTATE_YES;
		r->mavis_userdb = TRISTATE_YES;
		break;
	    case S_password:
		parse_host_pap_password(sym, r->default_host);
		continue;
	    default:
		parse_error_expect(sym, S_backend, S_login, S_unknown);
	    }
	    continue;
	case S_chap:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_backend:
		sym_get(sym);
		parse(sym, S_equal);
		parse(sym, S_mavis);
		if (sym->code == S_prefetch)
		    sym_get(sym);	// just skip
		r->mavis_chap = TRISTATE_YES;
		r->mavis_userdb = TRISTATE_YES;
		break;
	    default:
		parse_error_expect(sym, S_backend, S_unknown);
	    }
	    continue;
	case S_mschap:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_backend:
		sym_get(sym);
		parse(sym, S_equal);
		parse(sym, S_mavis);
		if (sym->code == S_prefetch)
		    sym_get(sym);	// just skip
		r->mavis_mschap = TRISTATE_YES;
		r->mavis_userdb = TRISTATE_YES;
		break;
	    default:
		parse_error_expect(sym, S_backend, S_unknown);
	    }
	    continue;
	case S_login:
	    sym_get(sym);
	    parse(sym, S_backend);
	    parse(sym, S_equal);
	    parse(sym, S_mavis);
	    while (1) {
		switch (sym->code) {
		case S_prefetch:
		    sym_get(sym);
		    r->mavis_login_prefetch = TRISTATE_YES;
		    continue;
		case S_chalresp:
		    sym_get(sym);
		    r->chalresp = TRISTATE_YES;
		    if (sym->code == S_noecho) {
			sym_get(sym);
			r->chalresp_noecho = TRISTATE_YES;
		    }
		    continue;
		case S_chpass:
		    sym_get(sym);
		    r->chpass = TRISTATE_YES;
		    continue;
		default:;
		}
		break;
	    }
	    r->mavis_login = TRISTATE_YES;
	    r->mavis_userdb = TRISTATE_YES;
	    continue;
	case S_accounting:
	    sym_get(sym);
	    parse(sym, S_log);
	    parse(sym, S_equal);
	    log_add(sym, &r->acctlog, sym->buf, r);
	    sym_get(sym);
	    continue;
	case S_authentication:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_log:
		sym_get(sym);
		parse(sym, S_equal);
		log_add(sym, &r->accesslog, sym->buf, r);
		sym_get(sym);
		continue;
	    case S_fallback:
		sym_get(sym);
		switch (sym->code) {
		case S_equal:
		    sym_get(sym);
		    r->default_host->authfallback = parse_tristate(sym);
		    break;
		case S_period:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->backend_failure_period = parse_seconds(sym);
		    break;
		case S_file:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->backend_failure_file = strdup(sym->buf);
		    sym_get(sym);
		    break;
		default:
		    parse_error_expect(sym, S_equal, S_period, S_file, S_unknown);
		}
		continue;
	    default:
		parse_error_expect(sym, S_log, S_fallback, S_unknown);
	    }
	case S_access:
	    sym_get(sym);
	    parse(sym, S_log);
	    parse(sym, S_equal);
	    log_add(sym, &r->accesslog, sym->buf, r);
	    sym_get(sym);
	    continue;
	case S_authorization:
	    sym_get(sym);
	    parse(sym, S_log);
	    parse(sym, S_equal);
	    log_add(sym, &r->authorlog, sym->buf, r);
	    sym_get(sym);
	    continue;
	case S_radius_access:
	    sym_get(sym);
	    parse(sym, S_log);
	    parse(sym, S_equal);
	    log_add(sym, &r->rad_accesslog, sym->buf, r);
	    sym_get(sym);
	    continue;
	case S_radius_accounting:
	    sym_get(sym);
	    parse(sym, S_log);
	    parse(sym, S_equal);
	    log_add(sym, &r->rad_acctlog, sym->buf, r);
	    sym_get(sym);
	    continue;
	case S_warning:
	    sym_get(sym);
	    parse(sym, S_period);
	    parse(sym, S_equal);
	    r->warning_period = parse_seconds(sym);
	    // a negative value is no warning period, not "not set" (-1) for complete_realm()
	    if (r->warning_period < 0)
		r->warning_period = 0;
	    else if (r->warning_period < 60)
		r->warning_period *= 86400;
	    continue;
	case S_stateless:
	    sym_get(sym);
	    parse(sym, S_timeout);
	    parse(sym, S_equal);
	    r->default_host->udp_timeout = parse_seconds(sym);
	    break;
	case S_fragment:
	    sym_get(sym);
	    parse(sym, S_timeout);
	    parse(sym, S_equal);
	    r->default_host->fragment_timeout = parse_seconds(sym);
	    break;
	case S_connection:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_timeout:
		sym_get(sym);
		parse(sym, S_equal);
		r->default_host->tcp_timeout = parse_seconds(sym);
		break;
	    case S_log:
		sym_get(sym);
		parse(sym, S_equal);
		log_add(sym, &r->connlog, sym->buf, r);
		sym_get(sym);
		break;
	    default:
		parse_error_expect(sym, S_timeout, S_log, S_unknown);
	    }
	    continue;
	case S_dns:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_preload:
		sym_get(sym);
		switch (sym->code) {
		case S_file:
		    {
			struct parse_etc_hosts_data data = { .realm = r };
			glob_helper(sym, parse_etc_hosts, &data);
			continue;
		    }
		case S_address:
		    {
			// dns preload address $ip = $name
			struct in6_addr a;
			int cm = 128;

			parse(sym, S_address);

			if (v6_ptoh(&a, &cm, sym->buf))
			    parse_error(sym, "Expected an IP address or network in CIDR notation, but got '%s'.", sym->buf);
			sym_get(sym);
			parse(sym, S_equal);

			if (!r->dns_tree_ptr[0])
			    r->dns_tree_ptr[0] = radix_new(free_reverse, NULL);
			struct revmap *rev = calloc(1, sizeof(struct revmap));
			rev->name = strdup(sym->buf);
			rev->ttl = -1;
			radix_add(r->dns_tree_ptr[0], &a, cm, rev);

			sym_get(sym);
			continue;
		    }
		default:
		    parse_error_expect(sym, S_address, S_file, S_unknown);
		}
#ifdef WITH_DNS
	    case S_reverselookup:
	    case S_timeout:
		parse_host_dns(sym, r->default_host);
		continue;
	    case S_cache:
		sym_get(sym);
		parse(sym, S_period);
		parse(sym, S_equal);
		r->dns_caching_period = parse_int(sym);
		continue;
	    case S_servers:
		sym_get(sym);
		if (sym->code == S_vrf) {
		    sym_get(sym);
		    if (!r->idc)
			r->idc = io_dns_init(common_data.io);
		    io_dns_set_vrf(r->idc, sym->buf);
		    sym_get(sym);
		}
		parse(sym, S_equal);
		if (!r->idc)
		    r->idc = io_dns_init(common_data.io);
		io_dns_set_servers(r->idc, sym->buf);
		sym_get(sym);
		continue;
#endif
	    default:
		parse_error_expect(sym, S_preload,
#ifdef WITH_DNS
				   S_reverselookup, S_timeout, S_servers,
#endif
				   S_unknown);
	    }
	    continue;
	case S_cache:
	    sym_get(sym);
	    parse(sym, S_timeout);
	    parse(sym, S_equal);
	    r->caching_period = parse_caching_period(sym);
	    continue;
	case S_log:
	    sym_get(sym);
	    parse_log(sym, r);
	    continue;
	case S_umask:
	    top_only(sym, r);
	    parse_umask(sym, &config.mask);
	    continue;
	case S_dscp:
	    top_only(sym, r);
	    sym_get(sym);
	    parse(sym, S_equal);
	    config.dscp = parse_uint(sym);
	    config.dscp <<= 2;
	    continue;
	case S_aggregate:
	    sym_get(sym);
	    parse_aggregate(sym, r);
	    continue;
	case S_retire:
	    top_only(sym, r);
	    sym_get(sym);
	    switch (sym->code) {
	    case S_limit:
		sym_get(sym);
		parse(sym, S_equal);
		config.retire = parse_int(sym);
		continue;
	    case S_timeout:
		sym_get(sym);
		parse(sym, S_equal);
		config.suicide = parse_seconds(sym) + io_now.tv_sec;
		continue;
	    default:
		parse_error_expect(sym, S_limit, S_timeout, S_unknown);
	    }
	    continue;
	case S_last_recently_used:
	    top_only(sym, r);
	    sym_get(sym);
	    parse(sym, S_limit);
	    parse(sym, S_equal);
	    config.ctx_lru_threshold = parse_int(sym);
	    continue;
	case S_radius_dictionary:
	    top_only(sym, r);
	    parse_radius_dictionary(sym);
	    continue;
	case S_user:
	    parse_user(sym, r);
	    continue;
	case S_endpoint:
	    parse_endpoint(sym, r);
	    continue;
	case S_group:
	    parse_group(sym, r, 0);
	    continue;
	case S_profile:
	    parse_profile(sym, r, NULL, NULL);
	    continue;
	case S_acl:
	    parse_tac_acl(sym, r);
	    continue;
	case S_dacl:
	    parse_dacl(sym, r);
	    continue;
	case S_mavis:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_module:
#ifdef WITH_SSL
		{
		    /* the type6-key known now only selects how to read a value, mavis_init() decides the value */
		    char *key = NULL;
		    for (tac_realm * p = r; p && !key; p = p->parent)
			key = p->default_host->type6key;
		    mavis_set_type6(decrypt_type6, NULL, key);
		}
#endif
		if (parse_mavismodule(&r->mcx, common_data.io, sym))
		    scm_fatal();
		continue;
	    case S_path:
		parse_mavispath(sym);
		continue;
	    case S_cache:
		sym_get(sym);
		parse(sym, S_timeout);
		parse(sym, S_equal);
		r->caching_period = parse_caching_period(sym);
		continue;
	    case S_noauthcache:
		sym_get(sym);
		r->mavis_noauthcache = TRISTATE_YES;
		continue;
	    case S_authcache:
		sym_get(sym);
		r->mavis_noauthcache = TRISTATE_NO;
		continue;
	    case S_user:
		sym_get(sym);
		parse(sym, S_filter);
		parse(sym, S_equal);
		r->mavis_user_acl = tac_acl_lookup(sym->buf, r);
		if (!r->mavis_user_acl)
		    parse_error(sym, "ACL '%s' not found.", sym->buf);
		sym_get(sym);
		continue;
	    case S_mfa:
		sym_get(sym);
		switch (sym->code) {
		case S_acl:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->mavis_mfa_acl = tac_acl_lookup(sym->buf, r);
		    if (!r->mavis_mfa_acl)
			parse_error(sym, "ACL '%s' not found", sym->buf);
		    sym_get(sym);
		    break;
		case S_equal:
		    sym_get(sym);
		    r->mavis_mfa_acl = tac_acl_lookup(parse_bool(sym) ? "__internal__permit__" : "__internal__deny__", r);
		    break;
		default:
		    parse_error_expect(sym, S_acl, S_equal, S_unknown);
		}
		continue;
	    case S_format:
		sym_get(sym);
		switch (sym->code) {
		case S_custom_0:
		case S_custom_1:
		case S_custom_2:
		case S_custom_3:
		    break;
		default:
		    parse_error_expect(sym, S_custom_0, S_custom_1, S_custom_2, S_custom_3, S_unknown);
		}
		int i = sym->code - S_custom_0;
		sym_get(sym);
		parse(sym, S_equal);
		r->mavis_custom_attr[i] = parse_log_format(sym, NULL);
		continue;
	    case S_backend:
		sym_get(sym);
		parse(sym, S_acl);
		parse(sym, S_equal);
		r->mavis_backend_acl = tac_acl_lookup(sym->buf, r);
		if (!r->mavis_backend_acl)
		    parse_error(sym, "ACL '%s' not found", sym->buf);
		sym_get(sym);
		continue;
	    default:
		parse_error_expect(sym, S_module, S_path, S_cache, S_noauthcache, S_authcache, S_user, S_mfa, S_backend, S_format, S_unknown);
	    }
	case S_enable:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_user:
		sym_get(sym);
		parse(sym, S_acl);
		parse(sym, S_equal);
		r->enable_user_acl = tac_acl_lookup(sym->buf, r);
		if (!r->enable_user_acl)
		    parse_error(sym, "ACL '%s' not found.", sym->buf);
		sym_get(sym);
		break;
	    default:
		{
		    int dummy;
		    if (!r->default_host->enable)
			r->default_host->enable = calloc(TAC_PLUS_PRIV_LVL_MAX + 1, sizeof(struct pwdat *));
		    if (sym->code != S_equal && 1 != sscanf(sym->buf, "%d", &dummy)) {
			sym_secret(sym);	// can be the password, without "="
			parse_error(sym, "Expected '=', 'user' or a privilege level, but got '%s'", sym->buf);
		    }
		    parse_enable(sym, NULL, r->default_host->enable, r->default_host);
		}
	    }
	    continue;
	case S_net:
	    parse_net(sym, r, NULL, NULL, 1);
	    continue;
	case S_parent:
	    sym_get(sym);
	    parse(sym, S_equal);
	    r->parent = lookup_realm(sym->buf, config.default_realm);
	    if (!r->parent)
		parse_error(sym, "Realm '%s' not found.", sym->buf);
	    if (loopcheck_realm(r))
		parse_error(sym, "'%s': circular reference rejected", sym->buf);
	    sym_get(sym);
	    continue;
	case S_ruleset:
	    parse_ruleset(sym, r);
	    continue;
	case S_timespec:
	    sym->code = S_time;
	    if (!r->timespectable)
		r->timespectable = init_timespec();
	    parse_timespec(r->timespectable, sym);
	    continue;
	case S_time:{
		// time zone = <zone>, or a time range: time [=] <name> { ... }
		sym_get(sym);
		int zone = sym->code == S_zone;
		if (zone) {
		    sym_get(sym);
		    if (sym->code == S_equal) {
			sym_get(sym);
			setenv("TZ", sym->buf, 1);
			tzset();
			sym_get(sym);
			continue;
		    }
		}
		if (!r->timespectable)
		    r->timespectable = init_timespec();
		if (zone)
		    parse_timespec_named(r->timespectable, sym, "zone");
		else
		    parse_timespec_value(r->timespectable, sym);
		continue;
	    }
	case S_realm:
	    {
		tac_realm *newrealm, *rp;
		sym_get(sym);
		if ((rp = lookup_realm(sym->buf, config.default_realm)) && rp->parent != r)
		    parse_error(sym, "Realm '%s' already defined at line %u", sym->buf, rp->line);
		if (!r->realms)
		    r->realms = RB_tree_new(compare_name, NULL);
		char *name = strdup(sym->buf);
		sym_get(sym);
		if (sym->code == S_openbra) {
		    sym_get(sym);
		    newrealm = parse_realm(sym, name, r, rp, 0);
		    parse(sym, S_closebra);
		} else
		    newrealm = parse_realm(sym, name, r, rp, 1);
		if (rp)
		    free(name);
		else
		    RB_insert(r->realms, newrealm);
		continue;
	    }
	case S_trace:
	case S_debug:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_redirect:
		sym_get(sym);
		parse(sym, S_equal);
		if (freopen(sym->buf, "w+", stderr)) {
		    common_data.debug_redirected = 1;
		    common_data.font_blue = "";
		    common_data.font_red = "";
		    common_data.font_plain = "";
		    common_data.font_bold = "";
		    common_data.font_black = "";
		    common_data.font_green = "";
		    common_data.font_yellow = "";
		    common_data.font_magenta = "";
		    common_data.font_cyan = "";
		    common_data.font_white = "";
		    common_data.font_bold = "";
		}
		sym_get(sym);
		break;
	    case S_equal:
		parse(sym, S_equal);
		parse_debug(sym, &r->debug);
		break;
	    default:
		parse_error_expect(sym, S_redirect, S_equal, S_unknown);
	    }
	    continue;
#ifdef WITH_PCRE2
	case S_rewrite:
	    sym_get(sym);
	    parse_rewrite(sym, r);
	    continue;
#endif
	case S_skip:
	    sym_get(sym);
	    parse(sym, S_parent_script);
	    parse(sym, S_equal);
	    r->skip_parent_script = parse_bistate(sym);
	    r->default_host->skip_parent_script = r->skip_parent_script;
	    continue;
	case S_script:
	    // script { <script> }, script = <name>, script <name> { <script> }
	    sym_get(sym);
	    if (sym->code == S_openbra || sym->code == S_equal)
		tac_script_parse_value(sym, &r->default_host->action, r->default_host->mem, r, NULL);
	    else
		parse_tac_acl_named(sym, r);
	    continue;
	case S_anonenable:
	case S_key:
	case S_radius_key:
	case S_motd:
	case S_welcome:
	case S_reject:
	case S_permit:
	case S_bug:
	case S_augmented_enable:
	case S_singleconnection:
	case S_context:
	case S_message:
	case S_session:
	case S_maxrounds:
	case S_host:
	case S_device:
#if defined(WITH_SSL)
	case S_tls_peer_cert_validation:
	case S_tls_peer_cert_san_validation:
	case S_tls_peer_cert_cn_validation:
	case S_tls_peer_cert_name_validation:
#if OPENSSL_VERSION_NUMBER >= 0x30200000
	case S_tls_client_cert_type:
	case S_tls_server_cert_type:
#endif
#if defined(WITH_SSL)
	case S_tacngkey:
	case S_type6key:
#endif
#endif
	    parse_host_attr(sym, r, r->default_host);
	    continue;
	case S_haproxy:
	    sym_get(sym);
	    parse(sym, S_autodetect);
	    parse(sym, S_equal);
	    r->default_host->haproxy_autodetect = parse_tristate(sym);
	    continue;
#if defined(WITH_SSL)
	case S_eap:
	    sym_get(sym);
	    if (sym->code == S_equal) {
		sym_get(sym);
		r->eap = parse_bool(sym) ? TRISTATE_YES : TRISTATE_NO;
		continue;
	    }
	    parse(sym, S_openbra);
	    r->eap = TRISTATE_YES;
	    r->eap_config = 1;
	    while (sym->code != S_closebra) {
		switch (sym->code) {
		case S_eap_method:
		    sym_get(sym);
		    r->eap_tls_ok = TRISTATE_NO;
		    r->eap_first_method = S_unknown;
		    r->eap_md5_ok = TRISTATE_NO;
		    r->eap_ttls_ok = TRISTATE_NO;
		    parse(sym, S_equal);
		    do {
			switch (sym->code) {
			case S_tls:
			    if (r->eap_first_method == S_unknown)
				r->eap_first_method = S_tls;
			    r->eap_tls_ok = TRISTATE_YES;
			    sym_get(sym);
			    break;
			case S_md5:
			    if (r->eap_first_method == S_unknown)
				r->eap_first_method = S_md5;
			    r->eap_md5_ok = TRISTATE_YES;
			    sym_get(sym);
			    break;
			case S_ttls:
			    if (r->eap_first_method == S_unknown)
				r->eap_first_method = S_ttls;
			    r->eap_ttls_ok = TRISTATE_YES;
			    sym_get(sym);
			    break;
			case S_none:
			    r->eap_first_method = S_unknown;
			    r->eap_tls_ok = TRISTATE_NO;
			    r->eap_md5_ok = TRISTATE_NO;
			    r->eap_ttls_ok = TRISTATE_NO;
			    sym_get(sym);
			    break;
			case S_comma:
			    break;
			default:
			    parse_error_expect(sym, S_tls, S_ttls, S_md5, S_none, S_comma, S_unknown);
			}
		    } while (parse_comma(sym));
		    // EAP-TTLS has its own identity-source and verify-client settings
		    if (r->eap_ttls_ok == TRISTATE_YES && (r->eap_tls_ok == TRISTATE_YES || r->eap_md5_ok == TRISTATE_YES))
			parse_error(sym, "eap-method = ttls cannot be combined with another method");
		    break;
		case S_mab_eap:
		    // Note: this requires eap_md5_ok to be set to TRISTATE_YES and doesn't enable it on purpose.
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->eap_mab_ok = parse_bool(sym) ? TRISTATE_YES : TRISTATE_NO;
		    break;
		case S_cert_file:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->eap_cert = confdir_strdup(sym->buf);
		    if (!r->eap_key)
			r->eap_key = r->eap_cert;
		    sym_get(sym);
		    break;
		case S_key_file:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->eap_key = confdir_strdup(sym->buf);
		    sym_get(sym);
		    break;
		case S_cafile:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->eap_cafile = confdir_strdup(sym->buf);
		    sym_get(sym);
		    break;
		case S_passphrase:
		    sym_get(sym);
		    parse_secret(sym, S_equal);
		    r->eap_pass = strdup_secret(sym, r->default_host->mem, sym->buf);
		    sym_get(sym);
		    break;
		case S_verify_client:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->eap_verify_client = parse_bool(sym);
		    continue;
		case S_eap_inner_method:
		    sym_get(sym);
		    parse(sym, S_equal);
		    if (sym->code != S_pap)
			parse_error(sym, "Expected pap (the only supported EAP-TTLS inner method)");
		    r->eap_inner_method = S_pap;
		    sym_get(sym);
		    continue;
		case S_eap_identity_source:
		    sym_get(sym);
		    parse(sym, S_equal);
		    switch (sym->code) {
		    case S_cert_cn:
			r->eap_identity_source = S_cert_cn;
			break;
		    case S_cert_san:
			r->eap_identity_source = S_cert_san;
			break;
		    case S_eap_identity:
			r->eap_identity_source = S_eap_identity;
			break;
		    case S_inner_identity:
			r->eap_identity_source = S_inner_identity;
			break;
		    default:
			parse_error(sym, "Expected cert-cn, cert-san, eap-identity, or inner-identity");
		    }
		    sym_get(sym);
		    continue;
		case S_timeout:
		    sym_get(sym);
		    parse(sym, S_equal);
		    {
			unsigned int line = sym->line;
			int timeout = parse_seconds(sym);

			if (timeout < 1) {
			    sym->line = line;
			    parse_error(sym, "EAP timeout must be at least 1 second");
			}
			r->eap_timeout = timeout;
		    }
		    continue;
		case S_max_message:
		    sym_get(sym);
		    parse(sym, S_equal);
		    {
			unsigned int line = sym->line;
			int max_message = parse_int(sym);

			if (max_message < 4 || max_message > 65535) {
			    sym->line = line;
			    parse_error(sym, "EAP max-message must be between 4 and 65535");
			}
			r->eap_max_message = max_message;
		    }
		    continue;
		case S_max_sessions:
		    sym_get(sym);
		    parse(sym, S_equal);
		    {
			unsigned int line = sym->line;
			int max_sessions = parse_int(sym);

			if (max_sessions < 1) {
			    sym->line = line;
			    parse_error(sym, "EAP max-sessions must be positive");
			}
			r->eap_max_sessions = max_sessions;
		    }
		    continue;
		default:
		    parse_error_expect(sym, S_eap_method, S_eap_inner_method,
				       S_cert_file, S_key_file,
				       S_cafile, S_passphrase, S_verify_client,
				       S_eap_identity_source, S_timeout,
				       S_max_message, S_max_sessions, S_mab_eap,
				       S_unknown);
		}
	    }
	    sym_get(sym);	/* skip closebra */
	    continue;
	case S_crl:
	    sym_get(sym);
	    parse(sym, S_backend);
	    parse(sym, S_equal);
	    parse(sym, S_mavis);
	    r->mavis_crl = TRISTATE_YES;
	    continue;
	case S_tls:
	    sym_get(sym);
	    switch (sym->code) {
#if !defined(OPENSSL_NO_PSK)
	    case S_psk:
		sym_get(sym);
		switch (sym->code) {
		case S_hint:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->tls_psk_hint = strdup(sym->buf);
		    sym_get(sym);
		    break;
		case S_id:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->default_host->tls_psk_id = strdup(sym->buf);
		    sym_get(sym);
		    break;
		case S_key:
		    sym_get(sym);
		    parse_secret(sym, S_equal);
		    parse_tls_psk_key(sym, r->default_host);
		    break;
		case S_key_exchange:
		    sym_get(sym);
		    parse(sym, S_equal);
		    switch (sym->code) {
		    case S_auto:
		    case S_dhe:
		    case S_no_dhe:
			r->tls_psk_key_exchange = sym->code;
			sym_get(sym);
			break;
		    default:
			parse_error_expect(sym, S_auto, S_dhe, S_no_dhe, S_unknown);
		    }
		    break;
		case S_dhe_supported_groups:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->tls_psk_dhe_groups = strdup(sym->buf);
		    sym_get(sym);
		    break;
		case S_equal:
		    sym_get(sym);
		    r->use_tls_psk = parse_bool(sym) ? BISTATE_YES : BISTATE_NO;
		    break;
		default:
		    parse_error_expect(sym, S_id, S_key, S_key_exchange, S_dhe_supported_groups, S_equal, S_unknown);
		}
		continue;
#endif
	    case S_crldir:
		sym_get(sym);
		parse(sym, S_equal);
		str_set(&r->crl_basedir, confdir_strdup(sym->buf), 0);
		sym_get(sym);
		continue;
	    case S_cert_file:
		sym_get(sym);
		parse(sym, S_equal);
		r->tls_cert = tls_location_strdup(sym, r);
		if (!r->tls_key)
		    r->tls_key = r->tls_cert;
		sym_get(sym);
		continue;
	    case S_cert_chain:
		sym_get(sym);
		parse(sym, S_equal);
		r->tls_cert_chain = tls_location_strdup(sym, r);
		sym_get(sym);
		continue;
	    case S_key_file:
		sym_get(sym);
		parse(sym, S_equal);
		r->tls_key = tls_location_strdup(sym, r);
		sym_get(sym);
		continue;
	    case S_cafile:
		sym_get(sym);
		parse(sym, S_equal);
		r->tls_cafile = tls_location_strdup(sym, r);
		sym_get(sym);
		continue;
	    case S_passphrase:
		sym_get(sym);
		parse_secret(sym, S_equal);
		r->tls_pass = strdup_secret(sym, r->default_host->mem, sym->buf);
		sym_get(sym);
		continue;
	    case S_ciphers:
		sym_get(sym);
		parse(sym, S_equal);
		r->tls_ciphers = strdup(sym->buf);
		sym_get(sym);
		continue;
	    case S_cipher_suites:
		sym_get(sym);
		parse(sym, S_equal);
		r->tls_cipher_suites = strdup(sym->buf);
		sym_get(sym);
		continue;
	    case S_accept:
		sym_get(sym);
		parse(sym, S_expired);
		parse(sym, S_equal);
		r->tls_accept_expired = parse_tristate(sym);
		continue;
	    case S_verify_depth:
		sym_get(sym);
		parse(sym, S_equal);
		r->tls_verify_depth = parse_int(sym);
		continue;
	    case S_alpn:
		sym_get(sym);
		parse(sym, S_equal);
		r->alpn_vec = str2protocollist(sym->buf, &r->alpn_vec_len);
		if (!r->alpn_vec)
		    parse_error(sym, "TLS ALPN is malformed.");
		sym_get(sym);
		continue;
	    case S_sni:
		sym_get(sym);
		switch (sym->code) {
		case S_equal:
		    sym_get(sym);
		    add_sni(sym, r);
		    continue;
		case S_required:
		    sym_get(sym);
		    parse(sym, S_equal);
		    r->tls_sni_required = parse_tristate(sym);
		    continue;
		default:
		    parse_error_expect(sym, S_equal, S_required, S_unknown);
		}
	    case S_autodetect:
		sym_get(sym);
		parse(sym, S_equal);
		r->tls_autodetect = parse_tristate(sym);
		continue;
	    case S_min:
		sym_get(sym);
		parse(sym, S_version);
		parse(sym, S_equal);
		switch (sym->code) {
		case S_TLS1_2:
		    r->tls_min_version = TLS1_2_VERSION;
		    break;
		case S_TLS1_3:
		    r->tls_min_version = TLS1_3_VERSION;
		    break;
		default:
		    parse_error_expect(sym, S_TLS1_2, S_TLS1_3, S_unknown);
		}
		sym_get(sym);
		continue;
	    default:
		parse_error_expect(sym, S_cert_file, S_key_file, S_cafile, S_passphrase, S_ciphers, S_cipher_suites, S_peer, S_haproxy,
				   S_min, S_accept, S_verify_depth, S_alpn, S_autodetect,
#if !defined(OPENSSL_NO_PSK)
				   S_psk,
#endif
				   S_sni, S_unknown);
	    }
	    continue;
#endif
	case S_syslog:
	case S_proctitle:
	case S_coredump:
	case S_alias:
	case S_cleanup:
	    top_only(sym, r);
	    parse_common(sym);
	    break;
	case S_script_order:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_realm:
		r->script_realm_parent_first = parse_script_order(sym);
		break;
	    case S_host:
		r->script_host_parent_first = parse_script_order(sym);
		break;
	    case S_profile:
		r->script_profile_parent_first = parse_script_order(sym);
		break;
	    default:
		parse_error_expect(sym, S_host, S_realm, S_profile, S_unknown);
	    }
	    continue;
	case S_aaa_protocol_allowed:
	    sym_get(sym);
	    parse(sym, S_equal);
	    r->allowed_protocol_radius_udp = TRISTATE_NO;
	    r->allowed_protocol_radius_tcp = TRISTATE_NO;
	    r->allowed_protocol_radius_tls = TRISTATE_NO;
	    r->allowed_protocol_radius_dtls = TRISTATE_NO;
	    r->allowed_protocol_tacacs_tcp = TRISTATE_NO;
	    r->allowed_protocol_tacacs_tls = TRISTATE_NO;
	    do {
		switch (sym->code) {
		case S_radius:
		    r->allowed_protocol_radius_udp = TRISTATE_YES;
		    r->allowed_protocol_radius_tcp = TRISTATE_YES;
		    r->allowed_protocol_radius_tls = TRISTATE_YES;
		    r->allowed_protocol_radius_dtls = TRISTATE_YES;
		    break;
		case S_radius_udp:
		    r->allowed_protocol_radius_udp = TRISTATE_YES;
		    break;
		case S_radius_tcp:
		    r->allowed_protocol_radius_tcp = TRISTATE_YES;
		    break;
		case S_radius_tls:
		    r->allowed_protocol_radius_tls = TRISTATE_YES;
		    break;
		case S_radius_dtls:
		    r->allowed_protocol_radius_dtls = TRISTATE_YES;
		    break;
		case S_tacacs:
		    r->allowed_protocol_tacacs_tcp = TRISTATE_YES;
		    r->allowed_protocol_tacacs_tls = TRISTATE_YES;
		    break;
		case S_tacacs_tcp:
		    r->allowed_protocol_tacacs_tcp = TRISTATE_YES;
		    break;
		case S_tacacs_tls:
		    r->allowed_protocol_tacacs_tls = TRISTATE_YES;
		    break;
		default:
		    parse_error_expect(sym, S_radius, S_radius_udp, S_radius_tcp, S_radius_tls, S_radius_dtls, S_tacacs, S_tacacs_tcp, S_tacacs_tls,
				       S_unknown);
		}
		sym_get(sym);
	    } while (parse_comma(sym));

	    continue;
	default:
	    parse_error_expect(sym, S_password, S_pap, S_login, S_accounting, S_authentication, S_access, S_authorization, S_warning,
			       S_connection, S_dns, S_cache, S_log, S_umask, S_retire, S_user, S_group, S_profile, S_acl, S_mavis,
			       S_enable, S_net, S_parent, S_ruleset, S_time, S_realm, S_trace, S_debug, S_dacl,
			       S_anonenable, S_mschap, S_chap, S_endpoint,
			       S_key, S_motd, S_welcome, S_reject, S_permit, S_bug, S_augmented_enable, S_singleconnection, S_context,
			       S_script, S_message, S_session, S_maxrounds, S_host, S_device, S_syslog, S_proctitle, S_coredump, S_alias,
			       S_script_order, S_skip, S_aaa_protocol_allowed, S_dscp, S_aggregate,
#ifdef WITH_PCRE2
			       S_rewrite,
#endif
#if defined(WITH_SSL)
			       S_tls, S_radius_dictionary,
#endif
			       S_unknown);
	}
}

void parse_decls(struct sym *sym)
{
    config.default_realm = parse_realm(sym, "default", NULL, NULL, 0);
}

static time_t parse_date(struct sym *sym, time_t offset)
{
    int m, d, y;

    if (3 == sscanf(sym->buf, "%d-%d-%d", &y, &m, &d)) {
	struct tm tm = { 0 };

	tm.tm_year = y - 1900;
	tm.tm_mon = m - 1;
	tm.tm_mday = d;
	sym_get(sym);
	return mktime(&tm) + offset;
    }
    long long ll;
    if (1 == sscanf(sym->buf, "%lld", &ll)) {
	sym_get(sym);
	return (time_t) ll;
    }
    parse_error(sym, "Unrecognized date '%s' (expected format: YYYY-MM-DD)", sym->buf);

    return (time_t) 0;
}

void free_user(tac_user *user)
{
    while (user->alias) {
	tac_alias *next = user->alias->next;
	RB_search_and_delete(user->realm->aliastable, user->alias);
	user->alias = next;
    }
    // a session or a profile cache entry still points into it: the last release frees it
    if (user->holders) {
	user->dropped = 1;
	return;
    }
    if (user->avc)
	av_free(user->avc);
    mem_destroy(user->mem);
}

// the session keeps each MAVIS user it uses until it ends: session data (enable password, profile, MOTD format,
// SSH key) can point into it, also after the cache period of the user ended or another answer replaced it
void hold_session_user(tac_session *session)
{
    tac_user *u = session->user;
    if (!u || !u->mem || (session->held_users && session->held_users->user == u))
	return;
    struct held_user *h = mem_alloc(session->mem, sizeof(struct held_user));
    h->user = u;
    h->next = session->held_users;
    session->held_users = h;
    u->holders++;
}

void release_session_users(tac_session *session)
{
    for (struct held_user *h = session->held_users; h; h = h->next)
	if (!--h->user->holders && h->user->dropped)
	    free_user(h->user);
    session->held_users = NULL;
}

static void free_dacl(void *payload)
{
    mem_destroy(((struct rad_dacl *) payload)->mem);
}

static struct pwdat passwd_deny = {.type = S_deny };
static struct pwdat passwd_mavis = {.type = S_mavis };
static struct pwdat passwd_login = {.type = S_login };
struct pwdat passwd_deny_dflt = {.type = S_deny };
struct pwdat passwd_mavis_dflt = {.type = S_mavis };
static struct pwdat passwd_login_dflt = {.type = S_login };
static struct pwdat passwd_permit = {.type = S_permit };
static struct pwdat passwd_error = {.type = S_error };

tac_user *new_user(char *name, enum token type, tac_realm *r)
{
    mem_t *mem = NULL;
    tac_user *user;

    report(NULL, LOG_DEBUG, DEBUG_CONFIG_FLAG, "creating user %s in realm %s", name, r->name.txt);

    if (type == S_mavis)
	mem = mem_create(M_LIST);
    user = mem_alloc(mem, sizeof(tac_user));
    str_set(&user->key.name, mem_strdup(mem, name), 0);
    user->mem = mem;
    user->realm = r;
    user->dropped = 1;	// until a user table takes it

    for (int i = 0; i <= PW_MAVIS; i++)
	user->passwd[i] = &passwd_deny_dflt;
    if (r->mavis_login == TRISTATE_YES)
	user->passwd[PW_LOGIN] = &passwd_mavis_dflt;
    if (r->mavis_pap == TRISTATE_YES)
	user->passwd[PW_PAP] = &passwd_mavis_dflt;
    if (r->default_host->map_pap_to_login == TRISTATE_YES) {
	if (r->mavis_login == TRISTATE_YES)
	    user->passwd[PW_PAP] = &passwd_mavis_dflt;
	else
	    user->passwd[PW_PAP] = &passwd_login_dflt;
    }

    return user;
}

tac_profile *new_profile(mem_t *mem, char *name, tac_realm *r)
{
    tac_profile *profile;

    report(NULL, LOG_DEBUG, DEBUG_CONFIG_FLAG, "creating profile %s in realm %s", name, r->name.txt);

    profile = (tac_profile *) mem_alloc(mem, sizeof(tac_profile));
    profile->mem = mem;
    str_set(&profile->name, mem_strdup(mem, name), 0);
    profile->realm = r;
    return profile;
}

struct endpoint {
   u_char mac[6];
   tac_groups groups;
};

// as find_user(), merged with the MAC groups
static tac_user *find_endpoint(tac_session *session, mavis_ctx *backend)
{
    if (session->username.len != 12)
	return NULL;
    char ascii_mac[13];
    // a name that a device script rewrote can be in the endpoint table, but it is in no aggregate and no group list
    int is_mac = normalize_mac(session->username.txt, session->username.len, ascii_mac);
    if (!check_endpoint_aggregate(session->ctx->realm, session->username.txt, session->username.len, ascii_mac))
	memcpy(ascii_mac, session->username.txt, 13);
    tac_user *res = NULL;
    str_t name = {.txt = ascii_mac,.len = 12 };
    u_char mac[6];
    if (is_mac)
	mac_to_binary(ascii_mac, mac);
    for (tac_realm * r = session->ctx->realm; r && !res; r = r->parent) {
	res = lookup_static(r->endpointtable, &name);
	if (!res && r == session->ctx->realm)
	    res = lookup_cached_user(r->endpointtable, &name, backend);
	if (is_mac && r->mactable && (!res || (res->merged_with_mactable == BISTATE_NO))) {
	    struct endpoint *e = RB_lookup(r->mactable, mac);
	    if (e) {
		if (res) {
		    res->merged_with_mactable = BISTATE_YES;
		    if (!res->groups)
			res->groups = mem_alloc(res->mem, sizeof(tac_groups));
		    for (u_int i = 0; i < e->groups.count; i++)
			tac_group_add(e->groups.groups[i], res->groups, res->mem, S_endpoint);
		} else {
		    res = mem_alloc(session->mem, sizeof(tac_user));
		    res->key.name = session->username;
		    res->mem = session->mem;
		    res->realm = session->ctx->realm;
		    res->groups = &e->groups;
		    for (int i = 0; i <= PW_MAVIS; i++)
			res->passwd[i] = &passwd_deny_dflt;
		}
	    }
	}
    }
    return res;
}

tac_user *lookup_endpoint(tac_session *session)
{
    // first: the backend ACL can rewrite the user name
    mavis_ctx *backend = session_backend(session);
    return find_endpoint(session, backend);
}

int compare_mac(const void *a, const void *b)
{
    return memcmp(((struct endpoint *) a)->mac, ((struct endpoint *) b)->mac, 6);
}

static void add_mac(struct sym *sym, tac_group *g, tac_realm *r)
{
    char normalized_mac[13];
    if (!normalize_mac(sym->buf, strlen(sym->buf), normalized_mac))
	parse_error(sym, "Expected a mac address but got '%s'.", sym->buf);
    u_char mac[6];
    mac_to_binary(normalized_mac, mac);

    struct endpoint *e = NULL;

    if (r->mactable) {
	struct endpoint e_tmp = { 0  };
	memcpy(&e_tmp.mac, mac, 6);
	e = RB_lookup(r->mactable, &e_tmp);
    } else
	r->mactable = RB_tree_new(compare_mac, NULL);

    if (!e) {
	e = Xcalloc(1, sizeof(struct endpoint));
	memcpy(e->mac, mac, 6);
	RB_insert(r->mactable, e);
    }

    if (!tac_group_check(g, &e->groups, NULL))
	tac_group_add(g, &e->groups, NULL, S_endpoint);
    sym_get(sym);
}

struct add_mac_from_file_data {
    tac_group *g;
    tac_realm *r;
};

static void add_mac_from_file(struct sym *parent_sym, char *url, void *d)
{
    struct add_mac_from_file_data *data = (struct add_mac_from_file_data *) d;
    struct sym sym = { .filename = url, .line = 1 };

    char *buf;
    int bufsize;

    if (cfg_open_and_read(url, &buf, &bufsize)) {
	if (file_is_optional) {
	    report_cfg_error(LOG_WARNING, ~0, "Couldn't open %s: %s", url, strerror(errno));
	    return;
	}
	parse_error(parent_sym, "Couldn't open %s: %s", url, strerror(errno));
    }

    sym.tlen = sym.len = bufsize;
    sym.tin = sym.in = buf;

    sym_init(&sym);

    while (sym.code != S_eof)
	add_mac(&sym, data->g, data->r);

    cfg_close(url, buf, bufsize);
}

// group ... { endpoint = xxx,yyy,zzz endpoint file = filename }
static void parse_endpoint_group(struct sym *sym, tac_group *g, tac_realm *r)
{
    r->do_callcheck = BISTATE_YES;
    sym_get(sym);
    switch (sym->code) {
	case S_equal:
	    sym_get(sym);
	    do {
		add_mac(sym, g, r);
	    } while (parse_comma(sym));

	    break;
	case S_file: {
	    struct add_mac_from_file_data data = { .g = g, .r = r };
	    glob_helper(sym, add_mac_from_file, &data);
	    break;
	}
	default:
	    parse_error_expect(sym, S_file, S_equal, S_unknown);
    }
}

static void parse_group(struct sym *sym, tac_realm *r, tac_group *parent)
{
    sym_get(sym);

    if (sym->code == S_equal)
	sym_get(sym);

    tac_group *g = tac_group_new(sym, sym->buf, r);
    g->line = sym->line;

    sym_get(sym);
    g->parent = parent;

    if (sym->code == S_openbra) {
	sym_get(sym);

	while (sym->code != S_closebra)
	    switch (sym->code) {
	    case S_group:
		parse_group(sym, r, g);
		continue;
	    case S_parent:
		sym_get(sym);
		parse(sym, S_equal);
		tac_group *ng = lookup_group(sym->buf, r);
		if (!ng)
		    parse_error(sym, "Group '%s' not found.", sym->buf);
		g->parent = ng->parent;
		if (loopcheck_group(g))
		    parse_error(sym, "'%s': circular reference rejected", sym->buf);
		sym_get(sym);
		continue;
	    case S_member:
		parse_member(sym, &g->groups, NULL, r);
		continue;
	    case S_endpoint:
		parse_endpoint_group(sym, g, r);
		continue;
	    default:
		parse_error_expect(sym, S_group, S_parent, S_closebra, S_endpoint, S_unknown);
	    }
	sym_get(sym);
    }
}

static void parse_profile(struct sym *sym, tac_realm *r, tac_profile *parent, tac_user *user)
{
    if (!r->profiletable)
	r->profiletable = RB_tree_new(compare_name, NULL);

    sym_get(sym);
    if (sym->code == S_equal)
	sym_get(sym);

    tac_profile *profile = new_profile(NULL, sym->buf, r);
    tac_profile *n = (tac_profile *) RB_lookup(r->profiletable, (void *) profile);
    if (n)
	parse_error(sym, "Profile '%s' already defined at line %u", profile->name.txt, n->line);

    profile->parent = parent;
    profile->line = sym->line;
    sym_get(sym);
    parse_profile_attr(sym, profile, r, user);
    RB_insert(r->profiletable, profile);
}


static struct mavis_action *tac_script_parse_r(struct sym *, mem_t *, int, tac_realm *, tac_user *, int);

// sym is at the token after "script"
static void tac_script_parse_value(struct sym *sym, struct mavis_action **p, mem_t *mem, tac_realm *realm, tac_user *user)
{
    while (*p)
	p = &(*p)->n;

    switch (sym->code) {
    case S_openbra:
	sym_get(sym);
	*p = tac_script_parse_r(sym, mem, 1, realm, user, 0);
	parse(sym, S_closebra);
	break;
    case S_equal:
	sym->code = S_acl;
	struct mavis_action *m = mavis_action_new(sym, mem);
	m->b.v = (char *) tac_acl_lookup(sym->buf, realm);
	if (!m->b.v)
	    parse_error(sym, "ACL '%s' not found.", sym->buf);
	*p = m;
	sym_get(sym);
	break;
    default:
	parse_error_expect(sym, S_openbra, S_equal, S_unknown);
    }
}

void tac_script_parse(struct sym *sym, struct mavis_action **p, mem_t *mem, tac_realm *realm, tac_user *user)
{
    sym_get(sym);
    tac_script_parse_value(sym, p, mem, realm, user);
}

static void parse_ruleset(struct sym *sym, tac_realm *realm)
{
    struct tac_rule **r = &(realm->rules);
    while (*r)
	r = &(*r)->next;

    sym_get(sym);
    if (sym->code == S_equal)
	sym_get(sym);
    parse(sym, S_openbra);

    while (sym->code == S_rule) {
	char *rulename = NULL;
	char synthname[SCM_REALM_SIZE + 16];
	sym_get(sym);
	if (sym->code == S_openbra) {
	    rulename = synthname;
	    snprintf(synthname, sizeof(synthname), "%s#%d", realm->name.txt, realm->rulecount++);
	    // no rule name
	} else
	    rulename = sym->buf;

	*r = calloc(1, sizeof(struct tac_rule));
	str_set(&(*r)->acl.name, strdup(rulename), 0);
	(*r)->enabled = 1;	// enabled by default
	if (rulename == sym->buf)
	    sym_get(sym);

	parse(sym, S_openbra);

	while (sym->code != S_closebra) {
	    switch (sym->code) {
	    case S_enabled:
		sym_get(sym);
		parse(sym, S_equal);
		(*r)->enabled = parse_bool(sym);
		continue;
	    case S_script:
		tac_script_parse(sym, &(*r)->acl.action, NULL, realm, NULL);
		continue;
	    default:
		parse_error_expect(sym, S_enabled, S_script, S_closebra, S_unknown);
	    }
	}
	sym_get(sym);
	r = &(*r)->next;
    }
    if (sym->code != S_closebra)
	parse_error_expect(sym, S_closebra, S_rule, S_unknown);
    sym_get(sym);
}

static str_t *or_none(str_t *s)
{
    static str_t none = { 0 };
    return s ? s : &none;
}

// the key fields of a cache entry, each with its length first (0 for no value): the request values that a rule can
// test and that can differ on one connection, see cond_class(); NULL if the session does not use the cache
static char *user_profile_key(tac_session *session, size_t *key_len)
{
    if (!session->user || session->user_is_session_specific || session->bad_backend_data)
	return NULL;
    str_t priv_lvl = { .txt = (char *) &session->priv_lvl, .len = sizeof(session->priv_lvl) };
    str_t host = { .txt = (char *) &session->host, .len = sizeof(session->host) };
#ifdef WITH_SSL
    str_t no_tls = { 0 };
#endif
    // a rewrite in the ruleset changes the user name only if no device script did
    char rewritten = session->username_rewritten;
    str_t rewritten_s = { .txt = &rewritten, .len = 1 };
    str_t *f[] = { &session->user->key.name, &session->username, &session->username_orig, &session->nac_addr_ascii, &session->port,
	&rewritten_s, &session->nac_dns_name, &session->ctx->device_dns_name, &host, &priv_lvl, &session->service, &session->protocol,
	or_none(session->type), or_none(session->authen_action), or_none(session->authen_type), or_none(session->authen_service),
	or_none(session->authen_method)
#ifdef WITH_SSL
	, session->tls_data ? &session->tls_data->tls_peer_cert_issuer : &no_tls,
	session->tls_data ? &session->tls_data->tls_peer_serial : &no_tls
#endif
    };
    size_t n = 0;
    for (size_t i = 0; i < sizeof(f) / sizeof(f[0]); i++)
	n += sizeof(size_t) + (f[i]->txt ? f[i]->len : 0);
    char *key = mem_alloc(session->mem, n);
    char *p = key;
    for (size_t i = 0; i < sizeof(f) / sizeof(f[0]); i++) {
	size_t len = f[i]->txt ? f[i]->len + 1 : 0;
	memcpy(p, &len, sizeof(len));
	p += sizeof(len);
	if (f[i]->txt) {
	    memcpy(p, f[i]->txt, f[i]->len);
	    p += f[i]->len;
	}
    }
    *key_len = n;
    return key;
}

// each leaf shape (type, token) that tac_script_cond_eval() evaluates, and whether user_profile_key() has its value
enum cond_class { COND_NO_PATH = 0, COND_KEYED, COND_NOT_KEYED };

static enum cond_class cond_class(struct mavis_cond *m)
{
    switch (m->type) {
    case S_exclmark:
    case S_and:
    case S_or:
    case S_acl:
    case S_false:
    case S_member:
    case S_realm:
    case S_aaa_protocol:
    case S_devicetag:
    case S_usertag:
	return COND_KEYED;
    case S_time:
    case S_radius:
	return COND_NOT_KEYED;
    case S_host:
	return (m->s.token == S_nas || m->s.token == S_host) ? COND_KEYED : COND_NO_PATH;
    case S_net:
	switch (m->s.token) {
	case S_nas:
	case S_nac:
	case S_client:
	case S_clientname:
	    return COND_KEYED;
	default:
	    return COND_NO_PATH;
	}
    case S_address:
	switch (m->s.token) {
	case S_nas:
	case S_nac:
	case S_client:
	case S_clientaddress:
	    return COND_KEYED;
	default:
	    return COND_NO_PATH;
	}
    case S_equal:
    case S_regex:
    case S_slash:
	// a text comparison needs the text in s.rhs
	if (m->type == S_equal && (!m->s.rhs_txt || m->s.rhs != m->s.rhs_txt))
	    return COND_NO_PATH;
	switch (m->s.token) {
	case S_arg:
	case S_cmd:
	case S_context:
	case S_password:
	case S_radius:
	case S_string:
	    return COND_NOT_KEYED;
	    // "==" gives these a type of their own
	case S_aaa_protocol:
	case S_device:
	case S_deviceaddress:
	case S_devicename:
	case S_devicetag:
	case S_host:
	case S_member:
	case S_nac:
	case S_nas:
	case S_realm:
	case S_usertag:
	    return m->type == S_equal ? COND_NO_PATH : COND_KEYED;
	case S_authen_action:
	case S_authen_type:
	case S_authen_service:
	case S_authen_method:
	case S_privlvl:
	case S_vrf:
#if defined(WITH_SSL)
	case S_tls_conn_version:
	case S_tls_conn_cipher:
	case S_tls_peer_cert_issuer:
	case S_tls_peer_cert_subject:
	case S_tls_conn_cipher_strength:
	case S_tls_peer_cn:
	case S_tls_psk_identity:
	case S_tls_client_cn:
	case S_tls_client_cert_issuer:
	case S_tls_client_cert_subject:
#endif
	case S_conn_protocol:
	case S_conn_transport:
	case S_client:
	case S_clientaddress:
	case S_clientdns:
	case S_nacname:
	case S_devicedns:
	case S_nasname:
	case S_deviceport:
	case S_port:
	case S_type:
	case S_endpoint:
	case S_user:
	case S_user_original:
	case S_service:
	case S_protocol:
	case S_dn:
	case S_identity_source:
	case S_memberof:
	case S_server_name:
	case S_server_port:
	case S_server_address:
	    return COND_KEYED;
	default:
	    return COND_NO_PATH;
	}
    default:
	return COND_NO_PATH;
    }
}

// an action with an effect that the cache entry does not keep: a ruleset that runs it does not use the cache
static int action_not_cached(struct mavis_action *m)
{
    switch (m->code) {
    case S_context:
    case S_message:
    case S_label:
    case S_custom_0:
    case S_custom_1:
    case S_custom_2:
    case S_custom_3:
	return 1;
    default:
	return 0;
    }
}

static int same_key(struct user_profile_cache *e, char *key, size_t key_len)
{
    return e->key && e->key_len == key_len && !memcmp(e->key, key, key_len);
}

static void release_holder(tac_user **u)
{
    if (*u && !--(*u)->holders && (*u)->dropped)
	free_user(*u);
    *u = NULL;
}

static void release_holders(struct user_profile_cache *e)
{
    release_holder(&e->profile_owner);
    release_holder(&e->motd_owner);
}

static void release_cache_entry(struct user_profile_cache *e)
{
    release_holders(e);
    free(e->key);
    e->key = NULL;
    e->key_len = 0;
}

// the MAVIS user of the session whose memory has p
static tac_user *held_owner(tac_session *session, void *p)
{
    for (struct held_user *h = session->held_users; p && h; h = h->next)
	if (mem_contains(h->user->mem, p))
	    return h->user;
    return NULL;
}

// the entry holds the MAVIS users that its profile and MOTD format point into; they can be other users than the
// one of the entry (an INFO user that an AUTH answer replaced)
static void hold_cache_entry(struct user_profile_cache *e, tac_session *session)
{
    release_holders(e);
    if ((e->profile_owner = held_owner(session, e->profile)))
	e->profile_owner->holders++;
    if ((e->motd_owner = held_owner(session, e->motd_banner)))
	e->motd_owner->holders++;
}

void release_user_profile_cache(struct context *ctx)
{
    for (int i = 0; i < USER_PROFILE_CACHE_SIZE; i++)
	release_cache_entry(&ctx->user_profile_cache[i]);
}

static enum token lookup_user_profile(tac_session *session, char *key, size_t key_len)
{
    if (!key)
	return S_unknown;

    // an expired entry lets its users go, and it is gone: a clock set back must not make it valid again
    for (int i = 0; i < USER_PROFILE_CACHE_SIZE; i++)
	if (session->ctx->user_profile_cache[i].user && session->ctx->user_profile_cache[i].valid_until < io_now.tv_sec) {
	    release_cache_entry(&session->ctx->user_profile_cache[i]);
	    session->ctx->user_profile_cache[i] = (struct user_profile_cache) { 0 };
	}

    for (int i = 0; i < USER_PROFILE_CACHE_SIZE; i++) {
	if (session->ctx->user_profile_cache[i].user == session->user && same_key(&session->ctx->user_profile_cache[i], key, key_len) &&
	    session->ctx->user_profile_cache[i].serial == session->user->serial) {
	    if (session->ctx->user_profile_cache[i].valid_until >= io_now.tv_sec) {
		session->profile = session->ctx->user_profile_cache[i].profile;
		session->rulename = session->ctx->user_profile_cache[i].rulename;
		if (session->ctx->user_profile_cache[i].username_orig_set && !session->username_orig.txt)
		    session->username_orig = session->username;
		if (session->ctx->user_profile_cache[i].motd_banner)
		    session->motd_banner = session->ctx->user_profile_cache[i].motd_banner;
		// the session now points into the users of the entry, too
		tac_user *owners[] = { session->ctx->user_profile_cache[i].profile_owner, session->ctx->user_profile_cache[i].motd_owner };
		for (int k = 0; k < 2; k++)
		    if (owners[k]) {
			struct held_user *h = mem_alloc(session->mem, sizeof(struct held_user));
			h->user = owners[k];
			h->next = session->held_users;
			session->held_users = h;
			owners[k]->holders++;
		    }
		return session->ctx->user_profile_cache[i].res;
	    }
	    release_cache_entry(&session->ctx->user_profile_cache[i]);
	    session->ctx->user_profile_cache[i].user = NULL;
	    session->ctx->user_profile_cache[i].profile = NULL;
	    return S_unknown;
	}
    }
    return S_unknown;
}

// key: the key before the ruleset, which can rewrite the user name
static void cache_user_profile(tac_session *session, enum token res, char *key, size_t key_len)
{
    if (!key || !session->user || session->user_is_session_specific || session->not_cacheable || session->bad_backend_data)
	return;

    int j = 0;
    for (int i = 0; i < USER_PROFILE_CACHE_SIZE; i++) {
	if (session->ctx->user_profile_cache[i].user == session->user && same_key(&session->ctx->user_profile_cache[i], key, key_len)) {
	    j = i;
	    goto set;
	}
    }
    for (int i = 0; i < USER_PROFILE_CACHE_SIZE; i++) {
	if (session->ctx->user_profile_cache[j].valid_until > session->ctx->user_profile_cache[i].valid_until)
	    j = i;
	if (session->ctx->user_profile_cache[i].valid_until < io_now.tv_sec) {
	    j = i;
	    goto set;
	}
    }
  set:
    session->ctx->user_profile_cache[j].user = session->user;
    session->ctx->user_profile_cache[j].serial = session->user->serial;
    free(session->ctx->user_profile_cache[j].key);
    session->ctx->user_profile_cache[j].key = Xcalloc(1, key_len);
    memcpy(session->ctx->user_profile_cache[j].key, key, key_len);
    session->ctx->user_profile_cache[j].key_len = key_len;
    session->ctx->user_profile_cache[j].profile = session->profile;
    session->ctx->user_profile_cache[j].rulename = session->rulename;
    session->ctx->user_profile_cache[j].username_orig_set = session->username_orig.txt ? 1 : 0;
    session->ctx->user_profile_cache[j].motd_banner = session->motd_banner;
    hold_cache_entry(&session->ctx->user_profile_cache[j], session);
    session->ctx->user_profile_cache[j].res = res;
    session->ctx->user_profile_cache[j].valid_until = io_now.tv_sec + 120;
}

static enum token eval_ruleset_r(tac_session *session, tac_realm *realm, int parent_first, char *key, size_t key_len)
{
    enum token res = S_unknown;

    if (!realm)
	return res;

    if (session->user && session->user->profile) {
	session->profile = session->user->profile;
	return S_permit;
    }

    if (parent_first == TRISTATE_YES && realm->skip_parent_script != BISTATE_YES)
	res = eval_ruleset_r(session, realm->parent, parent_first, key, key_len);

    if (res == S_permit || res == S_deny)
	return res;

    for (struct tac_rule * rule = realm->rules; rule; rule = rule->next)
	if (rule->enabled) {
	    res = eval_tac_acl(session, &rule->acl, S_ruleset);
#define DEBACL session, LOG_DEBUG, DEBUG_ACL_FLAG
	    report(DEBACL | DEBUG_REGEX_FLAG,
		   "%s@%s: ACL %s: %s (profile: %s)", session->username.txt, session->is_callcheck ? session->ctx->device_addr_ascii.txt : (session->nac_addr_valid ? session->nac_addr_ascii.txt : "<unknown>"),
		   rule->acl.name.txt, codestring[res].txt, session->profile ? session->profile->name.txt : "n/a");
	    switch (res) {
	    case S_permit:
	    case S_deny:
		session->rulename = &rule->acl.name;
		cache_user_profile(session, res, key, key_len);
		return res;
	    default:;
	    }
	}

    if (parent_first != TRISTATE_YES && realm->skip_parent_script != BISTATE_YES)
	res = eval_ruleset_r(session, realm->parent, parent_first, key, key_len);
    return res;
}

enum token eval_profile_acl(tac_session *session, tac_profile *p, int parent_first)
{
    enum token res = S_unknown;
    if (!p)
	return res;
    if (parent_first == TRISTATE_YES && p->skip_parent_script != BISTATE_YES)
	res = eval_profile_acl(session, p->parent, parent_first);
    if (res != S_permit && res != S_deny && p->acl)
	res = tac_script_eval_r(session, p->acl, S_profile);
    if (parent_first != TRISTATE_YES && res != S_permit && res != S_deny && p->skip_parent_script != BISTATE_YES)
	res = eval_profile_acl(session, p->parent, parent_first);
    return res;
}

enum token eval_ruleset(tac_session *session, tac_realm *realm)
{
    size_t key_len = 0;
    char *key = user_profile_key(session, &key_len);
    enum token res = lookup_user_profile(session, key, key_len);
    if (res != S_unknown)
	report(DEBACL | DEBUG_REGEX_FLAG,
	       "%s@%s: cached: %s (profile: %s)", session->username.txt,
	       session->nac_addr_ascii.txt, codestring[res].txt, session->profile ? session->profile->name.txt : "n/a");
    else {
	session->not_cacheable = BISTATE_NO;
	// the cache entry keeps only a MOTD of the ruleset, not one of a device script
	struct log_item *motd = session->motd_banner;
	session->motd_banner = NULL;
	res = eval_ruleset_r(session, realm, session->ctx->realm->script_realm_parent_first, key, key_len);
	if (!session->motd_banner)
	    session->motd_banner = motd;
    }
    // the cache key does not hold all the fields the profile acl can test, so the acl runs for each request
    if (res == S_permit && session->profile && session->profile->acl)
	res = eval_profile_acl(session, session->profile, session->ctx->realm->script_realm_parent_first);
    if (res == S_permit)
	return res;
    return S_deny;
}

// Set if any script uses "message PASSWORD". Without it there's no need for a prompt pass.
static int script_password_prompt = 0;

static enum token eval_ruleset_prompt_r(tac_session *session, tac_realm *realm, int parent_first)
{
    enum token res = S_unknown;

    if (!realm || (session->user && session->user->profile))
	return res;

    if (parent_first == TRISTATE_YES && realm->skip_parent_script != BISTATE_YES)
	res = eval_ruleset_prompt_r(session, realm->parent, parent_first);

    for (struct tac_rule * rule = realm->rules; rule && res != S_permit && res != S_deny; rule = rule->next)
	if (rule->enabled) {
	    res = eval_tac_acl(session, &rule->acl, S_ruleset);
	    report(DEBACL | DEBUG_REGEX_FLAG,
		   "%s@%s: ACL %s: %s (prompt pass)", session->username.txt, session->is_callcheck ? session->ctx->device_addr_ascii.txt : (session->nac_addr_valid ? session->nac_addr_ascii.txt : "<unknown>"),
		   rule->acl.name.txt, codestring[res].txt);
	}

    if (parent_first != TRISTATE_YES && res != S_permit && res != S_deny && realm->skip_parent_script != BISTATE_YES)
	res = eval_ruleset_prompt_r(session, realm->parent, parent_first);
    return res;
}

/*
 * Runs the ruleset once before the ASCII login password prompt is sent, to
 * pick up "message PASSWORD". Only conditions, ACLs and permit/deny/return
 * are evaluated, other actions are skipped. The result is discarded: the
 * profile, rule name and profile cache are left to the full evaluation after
 * authentication, so this pass never denies.
 */
void eval_ruleset_prompt(tac_session *session)
{
    if (!script_password_prompt || session->flag_rule_prompt)
	return;
    session->flag_rule_prompt = BISTATE_YES;
    session->eval_prompt_only = BISTATE_YES;
    // the prompt pass selects a prompt only: a regex match error in it selects no prompt and does not decide about access
    int bad_backend_data = session->bad_backend_data;
    char *password_prompt = session->password_prompt;
    session->bad_backend_data = 0;
    eval_ruleset_prompt_r(session, session->ctx->realm, session->ctx->realm->script_realm_parent_first);
    if (session->bad_backend_data)
	session->password_prompt = password_prompt;
    session->bad_backend_data = bad_backend_data;
    session->eval_prompt_only = BISTATE_NO;
}

static void parse_user(struct sym *sym, tac_realm *r)
{
    enum token type = sym->code;

    if (!r->usertable)
	r->usertable = RB_tree_new(compare_cache_key, (void (*)(void *)) free_user);

    sym_get(sym);

    if (sym->code == S_backend) {
	parse(sym, S_backend);
	parse(sym, S_equal);
	switch (sym->code) {
	case S_mavis:
	    r->mavis_userdb = TRISTATE_YES;
	    break;
	case S_local:
	    r->mavis_userdb = TRISTATE_NO;
	    break;
	default:
	    parse_error_expect(sym, S_mavis, S_local, S_unknown);
	}
	sym_get(sym);
	return;
    }

    if (sym->code == S_equal)
	sym_get(sym);
    tac_user *user = new_user(sym->buf, type, r);
    user->line = sym->line;

    tac_user *n = (tac_user *) RB_lookup(r->usertable, (void *) user);
    if (n)
	parse_error(sym, "User '%s' already defined at line %u", user->key.name.txt, n->line);

    sym_get(sym);
    parse_user_attr(sym, user);
    RB_insert(r->usertable, user);
    //report(NULL, LOG_INFO, ~0, "user %s added to realm %s", user->name, r->name);
}

int normalize_mac(char *in, size_t in_len, char *out)
{
    if (!in)
	return 0;
    char *m = out;
    char *p = in;
    size_t i;
    for (i = 0; i < 12 && (size_t) (p - in) < in_len; p++) {
        if (isxdigit((unsigned char) *p)) {
            *m++ = tolower((unsigned char) *p);
	    i++;
	    continue;
	}
	if (*p == '.' || *p == ':' || *p == '-')
	    continue;
	return 0;
    }
    if ((i != 12) || (in + in_len != p))
        return 0;
    *m = 0;
    return -1;
}

static void parse_endpoint(struct sym *sym, tac_realm *r)
{
    r->do_callcheck = BISTATE_YES;

    if (!r->endpointtable)
	r->endpointtable = RB_tree_new(compare_cache_key, (void (*)(void *)) free_user);

    sym_get(sym);

    if (sym->code == S_backend) {
	parse(sym, S_backend);
	parse(sym, S_equal);
	switch (sym->code) {
	case S_mavis:
	    r->mavis_endpointdb = TRISTATE_YES;
	    break;
	case S_local:
	    r->mavis_endpointdb = TRISTATE_NO;
	    break;
	default:
	    parse_error_expect(sym, S_mavis, S_local, S_unknown);
	}
	sym_get(sym);
	return;
    }

    if (sym->code == S_equal)
	sym_get(sym);

    char mac[13];
    if (!normalize_mac(sym->buf, strlen(sym->buf), mac))
        parse_error(sym, "Endpoint '%s' is not a valid MAC address", sym->buf);

    tac_user *user = new_user(mac, S_host, r);
    user->line = sym->line;
    user->is_endpoint = BISTATE_YES;

    tac_user *n = (tac_user *) RB_lookup(r->endpointtable, (void *) user);
    if (n)
	parse_error(sym, "Endpoint '%s' already defined at line %u", user->key.name.txt, n->line);

    sym_get(sym);
    parse_endpoint_attr(sym, user);
    RB_insert(r->endpointtable, user);
    //report(NULL, LOG_INFO, ~0, "endpoint %s added to realm %s", user->name, r->name);
}

int parse_host_profile(struct sym *sym, tac_realm *r, tac_host *host)
{
    struct regex_scope scope = regex_scope_save();
    sym->env_valid = 1;
    if (setjmp(sym->env)) {
	sym_free_alias_cursors(sym);
	regex_scope_restore(&scope);
	decrypt_free_values();
	memwipe(sym->buf, sizeof(sym->buf));	// a profile can hold a device key, also in the last token
	return -1;
    }
    sym_init(sym);
    parse(sym, S_openbra);
    while (sym->code != S_closebra)
	parse_host_attr(sym, r, host);
    sym_get(sym);
    if (sym->code != S_eof)
	parse_error_expect(sym, S_eof, S_unknown);
    regex_scope_restore(&scope);
    memwipe(sym->buf, sizeof(sym->buf));
    return get_decrypt_values();
}

int parse_user_profile(struct sym *sym, tac_user *user)
{
    struct regex_scope scope = regex_scope_save();
    sym->env_valid = 1;
    if (setjmp(sym->env)) {
	sym_free_alias_cursors(sym);
	regex_scope_restore(&scope);
	decrypt_free_values();
	return -1;
    }
    sym_init(sym);

    if (user->is_endpoint)
	while (sym->code == S_openbra)
	    parse_endpoint_attr(sym, user);
    else
	while (sym->code == S_openbra)
	    parse_user_attr(sym, user);

    if (sym->code != S_eof)
	parse_error_expect(sym, S_openbra, S_eof, S_unknown);
    regex_scope_restore(&scope);
    return get_decrypt_values();
}

int parse_user_profile_fmt(struct sym *sym, tac_user *user, char *fmt, ...)
{
    va_list ap;

    va_start(ap, fmt);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (n < 0 || n == INT_MAX)
	return -1;

    int l = n + 1;
    char *s = Xcalloc(1, l);
    va_start(ap, fmt);
    vsnprintf(s, l, fmt, ap);
    va_end(ap);

    sym->in = sym->tin = s;
    sym->len = sym->tlen = n;	// without the terminating NUL: sym_getchar() refuses a NUL
    int res = parse_user_profile(sym, user);
    memwipe(s, (size_t) n);	// a profile can hold passwords, also in the last token in sym->buf
    free(s);
    memwipe(sym->buf, sizeof(sym->buf));
    return res;
}

static void free_validity_group(const void *payload)
{
    tac_group *group = (tac_group *) payload;
    free(group->name.txt);
    free(group);
}

static void free_validity_tag(const void *payload)
{
    tac_tag *tag = (tac_tag *) payload;
    free(tag->name.txt);
    free(tag);
}

int parse_user_profile_validity(struct sym *sym, tac_user *user, char *members, char *profile)
{
    tac_realm realm = *user->realm;
    realm.parent = user->realm;
    realm.groups_by_name = rbtree_create(compare_name, free_validity_group);
    rb_tree_t *saved_tags = tags_by_name;
    int saved_password_prompt = script_password_prompt;
    tags_by_name = rbtree_create(compare_name, free_validity_tag);
    unsigned long long regex_match_case = common_data.regex_match_case;
    int regex_posix_flags = common_data.regex_posix_flags;
#ifdef WITH_PCRE2
    int regex_pcre_flags = common_data.regex_pcre_flags;
#endif
    tac_user *parsed = new_user(sym->filename, S_mavis, &realm);
    parsed->dynamic = 1;
    int result = members ? parse_user_profile_list(sym, parsed, S_member, members, strlen(members)) : 0;
    if (!result)
	result = parse_user_profile_fmt(sym, parsed, "%s", profile);
    if (!result) {
	user->valid_from = parsed->valid_from;
	user->valid_until = parsed->valid_until;
    }
    sym_free_alias_cursors(sym);
    free_user(parsed);
    RB_tree_delete(realm.groups_by_name);
    RB_tree_delete(tags_by_name);
    tags_by_name = saved_tags;
    script_password_prompt = saved_password_prompt;
    common_data.regex_match_case = regex_match_case;
    common_data.regex_posix_flags = regex_posix_flags;
#ifdef WITH_PCRE2
    common_data.regex_pcre_flags = regex_pcre_flags;
#endif
    return result;
}

char hexbyte(char *s)
{
    char *h = "\0\01\02\03\04\05\06\07\010\011\0\0\0\0\0\0\0\012\013\014\015\016\017\0\0\0\0\0\0\0\0\0";
    return (h[(s[0] - '0') & 0x1F] << 4) | h[(s[1] - '0') & 0x1F];
}

static int c7decode(char *in)
{
    size_t len = strlen(in);
    if (len & 1 || len < 4)
	return -1;

    int seed = 10 * (in[0] - '0') + in[1] - '0';
    char *out = in;
    in += 2;
    len -= 2;

    static const char c7[53] = {
	0x64, 0x73, 0x66, 0x64, 0x3B, 0x6B, 0x66, 0x6F, 0x41, 0x2C, 0x2E, 0x69, 0x79, 0x65,
	0x77, 0x72, 0x6B, 0x6C, 0x64, 0x4A, 0x4B, 0x44, 0x48, 0x53, 0x55, 0x42, 0x73, 0x67,
	0x76, 0x63, 0x61, 0x36, 0x39, 0x38, 0x33, 0x34, 0x6E, 0x63, 0x78, 0x76, 0x39, 0x38,
	0x37, 0x33, 0x32, 0x35, 0x34, 0x6B, 0x3B, 0x66, 0x67, 0x38, 0x37
    };

    while (len) {
	*out = hexbyte(in) ^ c7[seed % sizeof(c7)];
	in += 2, seed++, len -= 2, out++;
    }
    *out = 0;

    return 0;
}

// the type6-key or tacng-key of decrypt_host, or of one of its parents, decrypts a type 6 or tacng password
static struct pwdat *parse_pw(struct sym *sym, mem_t *mem, int cry, tac_host *decrypt_host __attribute__((unused)))
{
    int c7 = 0;
    parse_secret(sym, S_equal);

    switch (sym->code) {
    case S_mavis:
	sym_get(sym);
	return &passwd_mavis;
    case S_permit:
	sym_get(sym);
	return &passwd_permit;
    case S_login:
	sym_get(sym);
	return &passwd_login;
    case S_deny:
	sym_get(sym);
	return &passwd_deny;
    case S_error:
	sym_get(sym);
	return &passwd_error;
    case S_5:
	sym->code = S_crypt;
    case S_asa:
    case S_crypt:
#ifdef WITH_SSL
    case S_pbkdf2:
    case S_4:
    case S_8:
    case S_9:
#endif
	if (cry)
	    break;
	// hashed passwords aren't possible for CHAP/MSCHAP
	sym_get_secret(sym);
	sym_get(sym);
	return &passwd_deny;
#ifdef WITH_SSL
    case S_6:
	sym->noescape = 1;
    case S_tacng:
#endif
    case S_clear:
	break;
    case S_7:
	sym->code = S_clear;
	c7++;
	break;
    default:
	parse_error_expect(sym, S_clear, S_permit, S_deny, S_login, S_asa, S_5, S_7,
#ifdef WITH_SSL
			   S_pbkdf2, S_4, S_8, S_9, S_6, S_tacng,
#endif
			   cry ? S_crypt : S_unknown, S_unknown);
    }

    enum token sc = sym->code;
    sym_get_secret(sym);
    sym->noescape = 0;

    if (c7 && c7decode(sym->buf))
	parse_error(sym, "type 7 password is malformed");

    size_t sb_len = strlen(sym->buf);
    struct pwdat *pp = alloc_secret(sym, mem, sizeof(struct pwdat) + sb_len);
    pp->type = sc;
    memcpy(pp->value, sym->buf, sb_len);
#ifdef WITH_SSL
    if (sc == S_6 || sc == S_tacng)
	decrypt_add(sym, decrypt_host, TYPE6_PASSWORD, sc, pp);
#endif
    sym_get(sym);
    return pp;
}

static void parse_password(struct sym *sym, tac_user *user)
{
    int one = 0;

    sym_get(sym);

    switch (sym->code) {
    case S_login:
    case S_pap:
    case S_chap:
    case S_mschap:
	one = 1;
    default:;
    }

    if (one || sym->code == S_openbra) {
	if (!one)
	    sym_get(sym);

	enum pw_ix pw_ix = 0;
	struct pwdat **pp;
	pp = user->passwd;

	while (sym->code != S_closebra) {
	    int cry = 0;
	    switch (sym->code) {
	    case S_login:
		pw_ix = PW_LOGIN, cry = 1;
		break;
	    case S_pap:
		pw_ix = PW_PAP, cry = 1;
		break;
	    case S_chap:
		pw_ix = PW_CHAP;
		break;
	    case S_mschap:
		pw_ix = PW_MSCHAP;
		break;
	    default:
		parse_error_expect(sym, S_login, S_pap, S_chap, S_mschap, one ? S_unknown : S_closebra, S_unknown);
	    }
	    sym_get(sym);
	    if (sym->code == S_fallback) {
		switch (pw_ix) {
		case PW_LOGIN:
		    pw_ix = PW_LOGIN_FALLBACK;
		    sym_get(sym);
		    break;
		case PW_PAP:
		    pw_ix = PW_PAP_FALLBACK;
		    sym_get(sym);
		    break;
		default:;
		}
	    }
	    pp[pw_ix] = parse_pw(sym, user->mem, cry, user->realm->default_host);
	    if (one)
		break;
	}
	if (!one)
	    sym_get(sym);
    } else
	parse_error_expect(sym, S_login, S_pap, S_chap, S_mschap, S_openbra, S_unknown);
}

static struct tac_acl *tac_acl_lookup(char *s, tac_realm *r)
{
    struct tac_acl a = {.name.txt = s,.name.len = strlen(s) };
    for (; r; r = r->parent)
	if (r->acltable) {
	    struct tac_acl *res = RB_lookup(r->acltable, &a);
	    if (res)
		return res;
	}
    return NULL;
}

static void parse_member_list(struct sym *sym, tac_groups **groups, mem_t *mem, tac_realm *r)
{
    if (!*groups)
	*groups = mem_alloc(mem, sizeof(tac_groups));

    do {
	tac_group *g = lookup_group(sym->buf, r);
	if (g)
	    tac_group_add(g, *groups, mem, S_user);
	else {
	    g = tac_group_new(sym, sym->buf, r);
	    backend_group_added(r, g);
	    parse_error_continue(sym, "Group '%s' not found.", sym->buf);
	}

	sym_get(sym);
    }
    while (parse_comma(sym));
}

static void parse_member(struct sym *sym, tac_groups **groups, mem_t *mem, tac_realm *r)
{
    sym_get(sym);
    parse(sym, S_equal);
    parse_member_list(sym, groups, mem, r);
}

static void parse_enable(struct sym *sym, mem_t *mem, struct pwdat **enable, tac_host *decrypt_host)
{
    int level = TAC_PLUS_PRIV_LVL_MAX;

    if (1 == sscanf(sym->buf, "%d", &level)) {
	sym_secret(sym);	// "%d" also reads the start of a password that has no "=" before it
	if (level < TAC_PLUS_PRIV_LVL_MIN)
	    level = TAC_PLUS_PRIV_LVL_MIN;
	else if (level > TAC_PLUS_PRIV_LVL_MAX)
	    level = TAC_PLUS_PRIV_LVL_MAX;
	sym_get(sym);
    }

    enable[level] = parse_pw(sym, mem, 1, decrypt_host);
}

static void parse_profile_attr(struct sym *sym, tac_profile *profile, tac_realm *r, tac_user *user)
{
    mem_t *mem = profile->mem;

    parse(sym, S_openbra);

    while (sym->code != S_closebra)
	switch (sym->code) {
	case S_script:
	    tac_script_parse(sym, &profile->action, profile->mem, r, user);
	    continue;
	case S_acl:
	    tac_script_parse(sym, &profile->acl, profile->mem, r, user);
	    continue;
	case S_debug:
	    sym_get(sym);
	    parse(sym, S_equal);
	    parse_debug(sym, &profile->debug);
	    continue;
	case S_hushlogin:
	    sym_get(sym);
	    parse(sym, S_equal);
	    profile->hushlogin = parse_tristate(sym);
	    continue;
	case S_enable:
	    sym_get(sym);
	    if (!profile->enable)
		profile->enable = mem_alloc(mem, sizeof(struct pwdat *) * (TAC_PLUS_PRIV_LVL_MAX + 1));
	    parse_enable(sym, mem, profile->enable, profile->realm->default_host);
	    continue;
	case S_profile:
	    if (profile->mem)
		parse_error(sym, "User profiles may not contain sub profiles");
	    parse_profile(sym, r, profile, user);
	    continue;
	case S_parent:
	    sym_get(sym);
	    parse(sym, S_equal);
	    profile->parent = NULL;
	    for (tac_realm * rp = r; rp && !profile->parent; rp = rp->parent)
		profile->parent = lookup_profile(sym->buf, r);
	    if (!profile->parent)
		parse_error(sym, "Profile '%s' not found.", sym->buf);
	    if (loopcheck_profile(profile))
		parse_error(sym, "'%s': circular reference rejected", sym->buf);
	    sym_get(sym);
	    continue;
	case S_skip:
	    sym_get(sym);
	    parse(sym, S_parent_script);
	    parse(sym, S_equal);
	    profile->skip_parent_script = parse_bistate(sym);
	    continue;
	default:
	    parse_error_expect(sym, S_script, S_acl, S_debug, S_hushlogin, S_enable, S_profile, S_skip, S_closebra, S_unknown);
	}
    sym_get(sym);
}

// FIXME
//
// MD5 hashing is what IOS currently uses internally. In the CLI config the
// hash gets represented as a sequence of hex bytes.
//
// As there's no standard representation for SSH hashes it might be advisable
// to run a normalizing compare function instead of just strcmp().
//
// Sample Perl normalization code (and probably reusable for PCRE) for MD5 hash normalization:
//
// if ($key =~ /(([\da-f]{2}:?){16})( |$)/i) {
//     my $raw = lc $1;
//     $raw =~ s/://g;
// }
//
// On the other hand, it might make sense to ignore what routers currently do and
// take the ssh-keygen fingerprint as a reference:
// MD5:00:01:02:03:04:...:0E:0F
// SHA256:<base64>
//
// Also, giving the router the option to send more than one fingerprint seems appropriate.
// The server then has the option to require one or more fingerprints to match, e.g.
// MD5 *and* SHA256.
//

enum token validate_ssh_hash(tac_session *session, char *hash, char **key)
{
    enum token res = S_deny;
    *key = NULL;
    if (hash) {
	// assumption: NAD sends a single hash
	struct ssh_key **ssh_key = &session->user->ssh_key;
	// Check hashes with key first:
	while (*ssh_key) {
	    if ((*ssh_key)->key && !strcmp((*ssh_key)->hash, hash)) {
		*key = (*ssh_key)->key;
		return S_permit;
	    }
	    ssh_key = &((*ssh_key)->next);
	}
	// Try hashes without key:
	ssh_key = &session->user->ssh_key;
	while (*ssh_key) {
	    if (!(*ssh_key)->key && !strcmp((*ssh_key)->hash, hash))
		return S_permit;
	    ssh_key = &((*ssh_key)->next);
	}
    }
    return res;
}

static void parse_sshkeyhash(struct sym *sym, tac_user *user)
{
    struct ssh_key **ssh_key = &user->ssh_key;
    while (*ssh_key)
	ssh_key = &((*ssh_key)->next);

    do {
	size_t len = strlen(sym->buf);
	*ssh_key = mem_alloc(user->mem, sizeof(struct ssh_key) + len);
	memcpy((*ssh_key)->hash, sym->buf, len + 1);
	sym_get(sym);
	ssh_key = &((*ssh_key)->next);
    }
    while (parse_comma(sym));
}

// Experimental SSH Cert validation code

struct ssh_key_id {
    struct ssh_key_id *next;
    char s[1];
};

enum token validate_ssh_key_id(tac_session *session)
{
    if (!session->user->ssh_key_id) {
	if (strcmp(session->username.txt, session->ssh_key_id))
	    return S_deny;
	return S_permit;
    }
    struct ssh_key_id **ssh_key_id = &session->user->ssh_key_id;
    while (*ssh_key_id) {
	size_t len = strlen((*ssh_key_id)->s) + 1;
	char buf[len];
	memcpy(buf, (*ssh_key_id)->s, len);
	char *v = buf;
	while (*v) {
	    char *e;
	    int quoted = 0;

	    quoted = (*v == '"');
	    if (quoted)
		v++;
	    for (e = v; *e && *e != ','; e++);
	    if (quoted && *(e - 1) != '"')
		break;
	    if (quoted)
		*(e - 1) = 0;
	    *e++ = 0;
	    if (!strcmp(session->ssh_key_id, v))
		return S_permit;
	    v = e;
	    if (!*v || *v != ',')
		break;
	    v++;
	}
	ssh_key_id = &((*ssh_key_id)->next);
    }
    return S_deny;
}

static void parse_sshkeyid(struct sym *sym, tac_user *user)
{
    struct ssh_key_id **ssh_key_id = &user->ssh_key_id;
    while (*ssh_key_id)
	ssh_key_id = &((*ssh_key_id)->next);

    do {
	size_t len;
	len = strlen(sym->buf);
	*ssh_key_id = mem_alloc(user->mem, sizeof(struct ssh_key_id) + len);
	memcpy((*ssh_key_id)->s, sym->buf, len + 1);
	sym_get(sym);
	ssh_key_id = &((*ssh_key_id)->next);
    }
    while (parse_comma(sym));
}

#ifdef WITH_CRYPTO
#include <openssl/evp.h>

static char *calc_ssh_key_hash(char *hashname, unsigned char *in, size_t in_len)
{
    static unsigned char out[512];
    unsigned char md[256];
    size_t md_len = sizeof(md);
    size_t hashname_len;
    unsigned char *o;
    if (!in_len)
	in_len = strlen((char *) in);
#if OPENSSL_VERSION_NUMBER < 0x30000000
    if (!strcmp(hashname, "MD5")) {
	struct iovec iov[1] = {
	    {.iov_base = in,.iov_len = in_len },
	};
	md_len = MD5_LEN;
	md5v(md, md_len, iov, 1);
    } else if (!strcmp(hashname, "SHA256")) {
	SHA256(in, in_len, md);
	md_len = SHA256_DIGEST_LENGTH;
    } else
	return NULL;
#else
    if (!EVP_Q_digest(NULL, hashname, NULL, in, in_len, md, &md_len))
	return NULL;
#endif

    if (!strcmp(hashname, "MD5")) {
	char hex[] = "0123456789abcdef";
	o = out;
	*o++ = 'M';
	*o++ = 'D';
	*o++ = '5';
	*o++ = ':';
	for (int i = 0; i < 16; i++) {
	    *o++ = hex[md[i] >> 4];
	    *o++ = hex[md[i] & 15];
	    *o++ = (i < 15) ? ':' : 0;
	}
	return (char *) out;
    }

    hashname_len = strlen(hashname);
    memcpy(out, hashname, hashname_len);
    o = out + hashname_len;
    *o++ = ':';
    if (EVP_EncodeBlock(o, md, md_len))
	return (char *) out;

    return NULL;
}

static void parse_sshkey(struct sym *sym, tac_user *user)
{
    struct ssh_key **ssh_key = &user->ssh_key;

    while (*ssh_key)
	ssh_key = &((*ssh_key)->next);

    do {
	size_t slen = strlen(sym->buf);
	if (!slen)
	    parse_error(sym, "Empty SSH key");
	unsigned char t[slen];
	char n[slen];		// the BASE64 text of a RFC 4716 key; p points here after the block below
	char *hash, *key;
	size_t hash_len;
	int len = -1;
	int pad = 0;
	char *p = sym->buf;
#define S "---- BEGIN SSH2 PUBLIC KEY ----"
	const char *begin_marker = S;
	const size_t begin_marker_len = sizeof(S) - 1;
#undef S
#define S "---- END SSH2 PUBLIC KEY ----"
	const char *end_marker = S;
	const size_t end_marker_len = sizeof(S) - 1;;
#undef S
	int is_rfc4716 = 0;

	if (!strncmp(p, begin_marker, begin_marker_len)) {
	    char *t = n;
	    char *h;
	    is_rfc4716 = 1;

	    p = strchr(p, '\n');	// skip header

	    // a key may end anywhere (it may come from a backend): p is NULL then

	    // skip contuinations
	    h = p ? strrchr(p, '\\') : NULL;
	    if (h) {
		p = strchr(h, '\n');
		if (p) {
		    p++;
		    p = strchr(p, '\n');
		    if (p)
			p++;
		}
	    }

	    // skip remaining header lines
	    h = p ? strrchr(p, ':') : NULL;
	    if (h) {
		p = strchr(h, '\n');
		if (p)
		    p++;
	    }

	    while (p && strncmp(p, end_marker, end_marker_len)) {
		char *e = strchr(p, '\n');
		if (e) {
		    size_t l = e - p;
		    memcpy(t, p, l);
		    t += l;
		    p = e + 1;
		} else
		    p = NULL;
	    }
	    *t = 0;
	    p = n;
	}

	while (p && *p) {
	    char *space = strchr(p, ' ');
	    if (space) {
		slen = space - p;
		while (*space == ' ')
		    space++;
	    } else
		slen = strlen(p);
	    len = EVP_DecodeBlock(t, (const unsigned char *) p, slen);
	    if (len < 40)
		p = space;
	    else
		break;
	}

	if (!p || len < 40)
	    parse_error(sym, "BASE64 decode of SSH key failed.");

	if (p[slen - 1] == '=')
	    pad++;
	if (p[slen - 2] == '=')
	    pad++;
	len = (slen * 3) / 4 - pad;

	hash = calc_ssh_key_hash("MD5", t, len);
	if (!hash)
	    parse_error(sym, "MD5 hashing failed.");
	hash_len = strlen(hash);
	*ssh_key = mem_alloc(user->mem, sizeof(struct ssh_key) + hash_len);
	if (is_rfc4716)
	    key = mem_strdup(user->mem, sym->buf);
	else {
	    // p isn't NUL-terminated at slen; split it into lines of 72 characters
	    char ck[slen + slen / 72 + 200];
	    char *t = ck;
	    memcpy(t, begin_marker, begin_marker_len);
	    t += begin_marker_len;
	    *t++ = '\n';
	    for (size_t l = 0; l < slen; l += 72) {
		size_t n = (slen - l < 72) ? slen - l : 72;
		memcpy(t, p + l, n);
		t += n;
		*t++ = '\n';
	    }
	    memcpy(t, end_marker, end_marker_len);
	    t += end_marker_len;
	    *t++ = '\n';
	    *t = 0;
	    key = mem_strdup(user->mem, ck);
	}
	(*ssh_key)->key = key;
	memcpy((*ssh_key)->hash, hash, hash_len + 1);
	ssh_key = &((*ssh_key)->next);

	hash = calc_ssh_key_hash("SHA256", t, len);
	if (!hash)
	    parse_error(sym, "SHA256 hashing failed.");
	hash_len = strlen(hash);
	while (hash[hash_len - 1] == '=') {
	    hash_len--;
	    hash[hash_len] = 0;
	}
	*ssh_key = mem_alloc(user->mem, sizeof(struct ssh_key) + hash_len);
	memcpy((*ssh_key)->hash, hash, hash_len + 1);
	(*ssh_key)->key = key;
	(*ssh_key)->key_len = len;

	sym_get(sym);
	ssh_key = &((*ssh_key)->next);

    }
    while (parse_comma(sym));
}
#endif				// WITH_SSL

void free_config_tree(void *payload)
{
    RB_tree_delete(payload);
}

int compare_tags(const void *a, const void *b)
{
    uintptr_t x = (uintptr_t) a, y = (uintptr_t) b;
    return (x > y) - (x < y);
}

static void init_tags(mem_t *mem, struct rb_tree_t **rb_tree )
{
    *rb_tree = rbtree_create(compare_tags, NULL);
    mem_add_free(mem, free_config_tree, *rb_tree);
}

static void parse_user_attr(struct sym *sym, tac_user *user)
{
    tac_realm *r = user->realm;

    parse(sym, S_openbra);

    while (sym->code != S_closebra) {
	switch (sym->code) {
	case S_member:
	    parse_member(sym, &user->groups, user->mem, r);
	    continue;
	case S_valid:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_until:
		sym_get(sym);
		parse(sym, S_equal);
		user->valid_until = parse_date(sym, 86400);
		break;
	    case S_from:
		sym_get(sym);
	    default:
		parse(sym, S_equal);
		user->valid_from = parse_date(sym, 0);
		break;
	    }
	    continue;
	case S_debug:
	    sym_get(sym);
	    parse(sym, S_equal);
	    parse_debug(sym, &user->debug);
	    continue;
	case S_message:
	    sym_get(sym);
	    parse(sym, S_equal);
	    user->msg = mem_strdup(user->mem, sym->buf);
	    sym_get(sym);
	    continue;
	case S_password:
	    parse_password(sym, user);
	    continue;
	case S_mavis:
	    sym_get(sym);
	case S_mfa:
	    parse(sym, S_mfa);
	    switch (sym->code) {
	    case S_acl:
		sym_get(sym);
		parse(sym, S_equal);
		user->mavis_mfa_acl = tac_acl_lookup(sym->buf, r);
		if (!user->mavis_mfa_acl)
		    parse_error(sym, "ACL '%s' not found", sym->buf);
		sym_get(sym);
		break;
	    case S_equal:
		sym_get(sym);
		user->mavis_mfa_acl = tac_acl_lookup(parse_bool(sym) ? "__internal__permit__" : "__internal__deny__", r);
		break;
	    default:
		parse_error_expect(sym, S_acl, S_equal, S_unknown);
	    }
	    continue;
	case S_enable:
	    sym_get(sym);
	    if (!user->enable)
		user->enable = mem_alloc(user->mem, sizeof(struct pwdat *) * (TAC_PLUS_PRIV_LVL_MAX + 1));
	    parse_enable(sym, user->mem, user->enable, user->realm->default_host);
	    continue;
	case S_fallback_only:
	    sym_get(sym);
	    user->fallback_only = 1;
	    continue;
	case S_alias:
	    if (user->dynamic)
		parse_error(sym, "Aliases aren't available for dynamic users.");
	    else {
		tac_alias *a;
		sym_get(sym);
		parse(sym, S_equal);
		if (r->aliastable) {
		    tac_alias ta = {.name.txt = sym->buf,.name.len = strlen(sym->buf) };
		    a = RB_lookup(r->aliastable, &ta);
		    if (a)
			parse_error(sym, "Alias '%s' already assigned to user '%s'.", sym->buf, a->name.txt);
		} else
		    r->aliastable = RB_tree_new(compare_name, NULL);
		a = mem_alloc(user->mem, sizeof(tac_alias));
		str_set(&a->name, mem_strdup(user->mem, sym->buf), 0);
		a->user = user;
		a->line = sym->line;
		a->next = user->alias;
		user->alias = a;
		RB_insert(r->aliastable, a);
		sym_get(sym);
		continue;
	    }
	case S_tag:
	case S_usertag:
	    {
		if (!tags_by_name)
		    tags_by_name = RB_tree_new(compare_name, NULL);
		if (!user->tags)
		    init_tags(user->mem, &user->tags);
		sym_get(sym);
		parse(sym, S_equal);
		do
		    tac_tag_add(tac_tag_parse(sym), user->tags);
		while (parse_comma(sym));
		continue;
	    }
#ifdef WITH_PCRE2
	case S_rewritten_only:
	    sym_get(sym);
	    user->rewritten_only = 1;
	    continue;
#endif
	case S_hushlogin:
	    sym_get(sym);
	    parse(sym, S_equal);
	    user->hushlogin = parse_tristate(sym);
	    continue;
	case S_ssh_key_hash:
	    sym_get(sym);
	    parse(sym, S_equal);
	    parse_sshkeyhash(sym, user);
	    continue;
#ifdef WITH_CRYPTO
	case S_ssh_key:
	    sym_get(sym);
	    parse(sym, S_equal);
	    parse_sshkey(sym, user);
	    continue;
#endif
	case S_ssh_key_id:
	    sym_get(sym);
	    parse(sym, S_equal);
	    parse_sshkeyid(sym, user);
	    continue;
	case S_profile:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_openbra:
		if (!user->profile) {
		    user->profile = new_profile(user->mem, user->key.name.txt, r);
		    user->profile->dynamic = 1;
		}
		if (!user->profile->dynamic)
		    parse_error(sym, "Profile is already set to '%s'", user->profile->name.txt);
		parse_profile_attr(sym, user->profile, user->realm, user);
		break;
	    case S_equal:
		if (user->profile)
		    parse_error(sym, "Profile is already set to '%s'", user->profile->name.txt);
		sym_get(sym);
		user->profile = lookup_profile(sym->buf, r);
		if (!user->profile)
		    parse_error(sym, "Profile '%s' not found.", sym->buf);
		sym_get(sym);
		continue;
	    default:
		parse_error_expect(sym, S_openbra, S_equal, S_unknown);
	    }
	    continue;
	case S_net:
	    parse_net(sym, r, user, NULL, 1);
	    continue;
	case S_timespec:
	    sym->code = S_time;
	case S_time:
	    if (!user->timespectable) {
		user->timespectable = init_timespec();
		mem_add_free(user->mem, free_config_tree, user->timespectable);
	    }
	    parse_timespec(user->timespectable, sym);
	    continue;
	default:
	    parse_error_expect(sym, S_member, S_valid, S_debug, S_message, S_password, S_enable, S_fallback_only, S_hushlogin, S_ssh_key_id,
#ifdef WITH_PCRE2
			       S_rewritten_only,
#endif
#ifdef WITH_CRYPTO
			       S_ssh_key,
#endif
			       S_alias, S_usertag, S_tag, S_profile, S_net, S_time, S_unknown);
	}
    }
    sym_get(sym);
}

static void parse_endpoint_attr(struct sym *sym, tac_user *user)
{
    tac_realm *r = user->realm;

    parse(sym, S_openbra);

    while (sym->code != S_closebra) {
	switch (sym->code) {
	case S_member:
	    parse_member(sym, &user->groups, user->mem, r);
	    continue;
	case S_valid:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_until:
		sym_get(sym);
		parse(sym, S_equal);
		user->valid_until = parse_date(sym, 86400);
		break;
	    case S_from:
		sym_get(sym);
	    default:
		parse(sym, S_equal);
		user->valid_from = parse_date(sym, 0);
		break;
	    }
	    continue;
	case S_debug:
	    sym_get(sym);
	    parse(sym, S_equal);
	    parse_debug(sym, &user->debug);
	    continue;
	case S_tag:
	    {
		if (!tags_by_name)
		    tags_by_name = RB_tree_new(compare_name, NULL);
		if (!user->tags)
		    init_tags(user->mem, &user->tags);
		sym_get(sym);
		parse(sym, S_equal);
		do
		    tac_tag_add(tac_tag_parse(sym), user->tags);
		while (parse_comma(sym));
		continue;
	    }
	case S_profile:
	    sym_get(sym);
	    switch (sym->code) {
	    case S_openbra:
		if (!user->profile) {
		    user->profile = new_profile(user->mem, user->key.name.txt, r);
		    user->profile->dynamic = 1;
		}
		if (!user->profile->dynamic)
		    parse_error(sym, "Profile is already set to '%s'", user->profile->name.txt);
		parse_profile_attr(sym, user->profile, user->realm, user);
		break;
	    case S_equal:
		if (user->profile)
		    parse_error(sym, "Profile is already set to '%s'", user->profile->name.txt);
		sym_get(sym);
		user->profile = lookup_profile(sym->buf, r);
		if (!user->profile)
		    parse_error(sym, "Profile '%s' not found.", sym->buf);
		sym_get(sym);
		continue;
	    default:
		parse_error_expect(sym, S_openbra, S_equal, S_unknown);
	    }
	    continue;
	case S_net:
	    parse_net(sym, r, user, NULL, 1);
	    continue;
	case S_timespec:
	    sym->code = S_time;
	case S_time:
	    if (!user->timespectable) {
		user->timespectable = init_timespec();
		mem_add_free(user->mem, free_config_tree, user->timespectable);
	    }
	    parse_timespec(user->timespectable, sym);
	    continue;
	default:
	    parse_error_expect(sym, S_member, S_valid, S_debug, S_tag, S_profile, S_net, S_time, S_unknown);
	}
    }
    sym_get(sym);
}

// 0: a well-formed list whose values fit the parse buffer; -1: else
int parse_user_profile_list_check(char *list)
{
    if (av_list_check(list, 0))
	return -1;
    char *check = Xstrdup(list), *rest = check, *v;
    int res = 0;
    while (!res && av_list_next(&rest, &v, NULL) > 0)
	if (strlen(v) >= sizeof(((struct sym *) 0)->buf))
	    res = -1;
    free(check);
    return res;
}

// A list attribute of a backend: av_list_next() gives the values, one at a time, to the attribute parser
int parse_user_profile_list(struct sym *sym, tac_user *user, enum token attribute, char *list, size_t len)
{
    char *s = Xcalloc(1, len + 1);
    memcpy(s, list, len);
    // the parser reads only the end of s: its tokenizer never sees the value
    sym->in = sym->tin = s + len;
    sym->len = sym->tlen = 0;
    sym->env_valid = 1;
    if (setjmp(sym->env)) {
	free(s);
	return -1;
    }
    sym_init(sym);
    // the whole list first: a list that fails must not leave a new group behind
    if (parse_user_profile_list_check(s))
	parse_error(sym, "Malformed list or value too long");
    // the SSH parsers append at the end of a list of the user: each one gets an empty list, and the end is kept
    // here, so that a value does not walk all values before it
    struct ssh_key *keys = user->ssh_key, **keys_end = &keys;
    struct ssh_key_id *ids = user->ssh_key_id, **ids_end = &ids;
    while (*keys_end)
	keys_end = &(*keys_end)->next;
    while (*ids_end)
	ids_end = &(*ids_end)->next;
    char *rest = s, *v;
    while (av_list_next(&rest, &v, NULL) > 0) {
	size_t vlen = strlen(v);
	memcpy(sym->buf, v, vlen + 1);
	sym->code = S_string;
	user->ssh_key = NULL;
	user->ssh_key_id = NULL;
	switch (attribute) {
	case S_member:
	    parse_member_list(sym, &user->groups, user->mem, user->realm);
	    break;
#ifdef WITH_CRYPTO
	case S_ssh_key:
	    parse_sshkey(sym, user);
	    break;
#endif
	case S_ssh_key_hash:
	    parse_sshkeyhash(sym, user);
	    break;
	case S_ssh_key_id:
	    parse_sshkeyid(sym, user);
	    break;
	default:
	    parse_error(sym, "'%s' is not available here", codestring[attribute].txt);
	}
	for (*keys_end = user->ssh_key; *keys_end; keys_end = &(*keys_end)->next);
	for (*ids_end = user->ssh_key_id; *ids_end; ids_end = &(*ids_end)->next);
    }
    user->ssh_key = keys;
    user->ssh_key_id = ids;
    free(s);
    return 0;
}

static void add_host(struct sym *sym, radixtree_t *ht, tac_host *host)
{
    struct in6_addr a;
    int cm;
    if (v6_ptoh(&a, &cm, sym->buf))
	parse_error(sym, "Expected an IP address or network in CIDR notation, but got '%s'.", sym->buf);

    tac_host *h;
    if (ht && (h = radix_add(ht, &a, cm, host)))
	parse_error(sym, "Address '%s' already assigned to host '%s'.", sym->buf, h->name.txt);
    if (ht)
	host->has_address = BISTATE_YES;
}

static void add_net(struct sym *sym, radixtree_t *ht, tac_net *net)
{
    struct in6_addr a;
    int cm;
    if (v6_ptoh(&a, &cm, sym->buf))
	parse_error(sym, "Expected an IP address or network in CIDR notation, but got '%s'.", sym->buf);

    radix_add(ht, &a, cm, net);
}

struct parse_file_data {
    radixtree_t *ht;
    tac_host *host;
    tac_net *net;
};

static void parse_file(struct sym *parentsym, char *url, void *d)
{
    struct parse_file_data *data = (struct parse_file_data *) d;
    struct sym sym = {.filename = url,.line = 1 };

    char *buf;
    int bufsize;

    if (cfg_open_and_read(url, &buf, &bufsize)) {
	if (file_is_optional) {
	    report_cfg_error(LOG_WARNING, ~0, "Couldn't open %s: %s", url, strerror(errno));
	    return;
	}
	parse_error(parentsym, "Couldn't open %s: %s", url, strerror(errno));
    }

    sym.tlen = sym.len = bufsize;
    sym.tin = sym.in = buf;

    sym_init(&sym);

    while (sym.code != S_eof) {
	if (data->host)
	    add_host(&sym, data->ht, data->host);
	if (data->net)
	    add_net(&sym, data->ht, data->net);
	sym_get(&sym);
    }

    cfg_close(url, buf, bufsize);
}

static void parse_rewrite(struct sym *sym, tac_realm *r)
{
    tac_rewrite_expr **e;
    tac_rewrite *rewrite = alloca(sizeof(tac_rewrite));

    if (!r->rewrite)
	r->rewrite = RB_tree_new(compare_name, NULL);

    str_set(&rewrite->name, sym->buf, 0);
    rewrite = RB_lookup(r->rewrite, rewrite);
    if (!rewrite) {
	rewrite = (tac_rewrite *) calloc(1, sizeof(tac_rewrite));
	str_set(&rewrite->name, strdup(sym->buf), 0);
	RB_insert(r->rewrite, rewrite);
    }

    sym_get(sym);
    if (sym->code == S_equal)
	sym_get(sym);

    e = &rewrite->expr;
    while (*e)
	e = &(*e)->next;

    parse(sym, S_openbra);
    while (sym->code == S_rewrite) {
#ifdef WITH_PCRE2
	int errcode = 0;
	*e = (tac_rewrite_expr *) calloc(1, sizeof(tac_rewrite_expr));
	sym->flag_parse_pcre = 1;
	sym_get(sym);
	if (sym->code == S_slash) {
	    PCRE2_SIZE erroffset;
	    (*e)->code =
		mypcre2_compile((PCRE2_SPTR8) sym->buf, PCRE2_ZERO_TERMINATED, PCRE2_DOLLAR_ENDONLY | common_data.regex_pcre_flags, &errcode, &erroffset, NULL);
	    if (!(*e)->code) {
		PCRE2_UCHAR buffer[256];
		pcre2_get_error_message(errcode, buffer, sizeof(buffer));
		parse_error(sym, "In PCRE2 expression /%s/ at offset %zu: %s", sym->buf, erroffset, buffer);
	    }
	    (*e)->name = strdup(sym->buf);
	    sym_get(sym);
	    (*e)->replacement = (PCRE2_SPTR) strdup(sym->buf);
	    e = &(*e)->next;
	    sym_get(sym);
	}
#else
	parse_error(sym, "You're using a PCREv2-only feature, but this binary wasn't compiled with PCREv2 support.");
#endif
    }
    sym->flag_parse_pcre = 0;
    parse(sym, S_closebra);
}

// "${message}${umessage}" at the end of each banner: one static list, so no host or user memory owns it
static struct log_item banner_umessage = {.token = S_umessage };
static struct log_item banner_end = {.token = S_message,.next = &banner_umessage };

static void fixup_banner(struct log_item **li)
{
    while (*li)
	li = &(*li)->next;
    *li = &banner_end;
}

static void parse_host_attr(struct sym *sym, tac_realm *r, tac_host *host)
{
    mem_t *mem = host->mem;
    if (mem)
	switch (sym->code) {
	case S_name:
	    // dynamic hosts support the "name = <device name>" attribute.
	    sym_get(sym);
	    parse(sym, S_equal);
	    str_set(&host->name, mem_strdup(host->mem, sym->buf), 0);
	    sym_get(sym);
	    return;
	case S_parent:
	case S_authentication:
	case S_permit:
	case S_bug:
	case S_pap:
	case S_chap:
	case S_mschap:
	case S_key:
	case S_radius_key:
	case S_anonenable:
	case S_augmented_enable:
	case S_singleconnection:
	case S_debug:
	case S_connection:
	case S_password:
	case S_context:
	case S_session:
	case S_target_realm:
	case S_maxrounds:
	case S_skip:
	case S_welcome:
	case S_reject:
	case S_failed:
	case S_enable:
	case S_motd:
	case S_script:
	case S_message:
	case S_mavis:
	case S_haproxy:
#ifdef WITH_DNS
	case S_dns:
#endif
	case S_tag:
	case S_devicetag:
#if defined(WITH_SSL) && !defined(OPENSSL_NO_PSK)
	case S_tls:
#endif
#if defined(WITH_SSL)
	case S_tls_peer_cert_sha1:
	case S_tls_peer_cert_sha256:
	case S_tls_peer_cert_validation:
	case S_tls_peer_cert_rpk:
	case S_tacngkey:
	case S_type6key:
#if OPENSSL_VERSION_NUMBER >= 0x30200000
	case S_tls_client_cert_type:
	case S_tls_server_cert_type:
#endif
#endif
	    break;
	default:
	    parse_error_expect(sym,
			       S_parent, S_authentication, S_permit, S_bug, S_pap, S_key, S_anonenable, S_augmented_enable,
			       S_singleconnection, S_debug, S_connection, S_password, S_context, S_session, S_target_realm,
			       S_maxrounds, S_skip, S_tag, S_devicetag, S_name, S_welcome, S_reject, S_failed, S_enable, S_motd,
			       S_script, S_message, S_mavis, S_radius_key, S_haproxy,
#ifdef WITH_DNS
			       S_dns,
#endif
#if defined(WITH_SSL) && !defined(OPENSSL_NO_PSK)
			       S_tls,
#endif
#if defined(WITH_SSL)
			       S_tls_peer_cert_sha1, S_tls_peer_cert_sha256, S_tls_peer_cert_rpk, S_tls_client_cert_type, S_tls_server_cert_type, S_type6key,
			       S_tacngkey,
#endif
			       S_unknown);
	}

    switch (sym->code) {
    case S_mavis:
	sym_get(sym);
	parse(sym, S_backend);
	parse(sym, S_equal);
	host->try_mavis = parse_tristate(sym);
	return;
    case S_host:
    case S_device:
	parse_host(sym, r, host);
	return;
    case S_parent:
	sym_get(sym);
	parse(sym, S_equal);
	host->parent = lookup_host(sym->buf, r);
	if (!host->parent)
	    parse_error(sym, "Host '%s' not found.", sym->buf);
	if (loopcheck_host(host))
	    parse_error(sym, "'%s': circular reference rejected", sym->buf);
	sym_get(sym);
	return;
    case S_authentication:
	sym_get(sym);
	switch (sym->code) {
	case S_fallback:
	    sym_get(sym);
	    parse(sym, S_equal);
	    host->authfallback = parse_tristate(sym);
	    break;
	default:
	    parse_error_expect(sym, S_fallback, S_unknown);
	}
	return;
    case S_permit:
	sym_get(sym);
	parse(sym, S_ifauthenticated);
	switch(sym->code) {
	case S_equal:
	    sym_get(sym);
	    host->authz_if_authc = parse_tristate(sym);
	    break;
	case S_profile:
	    sym_get(sym);
	    parse(sym, S_equal);
	    host->authz_if_authc_profile = lookup_profile(sym->buf, r);
	    if (!host->authz_if_authc_profile)
		parse_error(sym, "Profile '%s' not found.", sym->buf);
	    host->authz_if_authc = TRISTATE_YES;
	    sym_get(sym);
	    break;
	default:
	    parse_error_expect(sym, S_equal, S_profile, S_unknown);
	}
	return;
    case S_bug:
	sym_get(sym);
	parse(sym, S_compatibility);
	parse(sym, S_equal);
	if (sym->code == S_none) {
	    host->bug_compatibility = CLIENT_BUG_NO_INHERIT;
	    sym_get(sym);
	} else {
	    host->bug_compatibility = parse_int(sym);
	    host->bug_compatibility &= ~CLIENT_BUG_NO_INHERIT;
	}
	return;
    case S_pap:
	sym_get(sym);
	switch (sym->code) {
	case S_password:
	    parse_host_pap_password(sym, host);
	    break;
	default:
	    parse_error_expect(sym, S_password, S_unknown);
	}
	return;
    case S_address:
	sym_get(sym);
	if (sym->code == S_file) {
	    struct parse_file_data data = { .ht = r->hosttree, .host = host };
	    glob_helper(sym, parse_file, &data);
	} else {
	    parse(sym, S_equal);
	    do {
		add_host(sym, r->hosttree, host);
		sym_get(sym);
	    }
	    while (parse_comma(sym));
	}
	return;
    case S_key:
    case S_radius_key:
	parse_key(sym, host);
	return;
    case S_motd:
	sym_get(sym);
	parse(sym, S_banner);
	parse(sym, S_equal);
	host->motd = parse_log_format(sym, mem);
	fixup_banner(&host->motd);
	return;
    case S_welcome:
	sym_get(sym);
	parse(sym, S_banner);
	if (sym->code == S_fallback) {
	    sym_get(sym);
	    parse(sym, S_equal);
	    host->welcome_banner_fallback = parse_log_format(sym, mem);
	    fixup_banner(&host->welcome_banner_fallback);
	} else {
	    parse(sym, S_equal);
	    host->welcome_banner = parse_log_format(sym, mem);
	    fixup_banner(&host->welcome_banner);
	}
	return;
    case S_reject:
	sym_get(sym);
	parse(sym, S_banner);
	parse(sym, S_equal);
	host->reject_banner = parse_log_format(sym, mem);
	fixup_banner(&host->reject_banner);
	return;
    case S_failed:
	sym_get(sym);
	parse(sym, S_authentication);
	parse(sym, S_banner);
	parse(sym, S_equal);
	host->authfail_banner = parse_log_format(sym, mem);
	fixup_banner(&host->authfail_banner);
	return;
    case S_enable:
	sym_get(sym);
	if (!host->enable)
	    host->enable = mem_alloc(host->mem, sizeof(struct pwdat *) * (TAC_PLUS_PRIV_LVL_MAX + 1));
	parse_enable(sym, host->mem, host->enable, host);
	return;
    case S_anonenable:
	sym_get(sym);
	parse(sym, S_equal);
	host->anon_enable = parse_tristate(sym);
	return;
    case S_augmented_enable:
	sym_get(sym);
	parse(sym, S_equal);
	host->augmented_enable = parse_tristate(sym);
	return;
    case S_singleconnection:
	sym_get(sym);
	switch (sym->code) {
	case S_mayclose:
	    sym_get(sym);
	    parse(sym, S_equal);
	    host->cleanup_when_idle = parse_tristate(sym);
	    break;
	case S_equal:
	    sym_get(sym);
	    host->single_connection = parse_tristate(sym);
	    break;
	default:
	    parse_error_expect(sym, S_mayclose, S_equal, S_unknown);
	}
	return;
    case S_debug:
	sym_get(sym);
	parse(sym, S_equal);
	parse_debug(sym, &host->debug);
	return;
    case S_stateless:
	sym_get(sym);
	parse(sym, S_timeout);
	parse(sym, S_equal);
	host->udp_timeout = parse_seconds(sym);
	break;
    case S_fragment:
	sym_get(sym);
	parse(sym, S_timeout);
	parse(sym, S_equal);
	host->fragment_timeout = parse_seconds(sym);
	break;
    case S_connection:
	sym_get(sym);
	parse(sym, S_timeout);
	parse(sym, S_equal);
	host->tcp_timeout = parse_seconds(sym);
	return;
    case S_password:
	sym_get(sym);
	switch (sym->code) {
	case S_maxattempts:
	    sym_get(sym);
	    parse(sym, S_equal);
	    host->authen_max_attempts = parse_int(sym);
	    return;
	case S_expiry:
	    sym_get(sym);
	    parse(sym, S_warning);
	    parse(sym, S_equal);
	    host->password_expiry_warning = to_seconds(sym);
	    return;
	default:
	    parse_error_expect(sym, S_maxattempts, S_expiry, S_unknown);
	}
    case S_context:
	sym_get(sym);
	parse(sym, S_timeout);
	parse(sym, S_equal);
	host->context_timeout = parse_seconds(sym);
	return;
    case S_session:
	sym_get(sym);
	parse(sym, S_timeout);
	parse(sym, S_equal);
	host->session_timeout = parse_seconds(sym);
	return;
    case S_target_realm:
	sym_get(sym);
	parse(sym, S_equal);
	host->target_realm = lookup_realm(sym->buf, r);
	if (!host->target_realm)
	    parse_error(sym, "Realm '%s' not found.", sym->buf);
	sym_get(sym);
	return;
    case S_script:
	tac_script_parse(sym, &host->action, host->mem, r, NULL);
	return;
    case S_maxrounds:
	sym_get(sym);
	parse(sym, S_equal);
	host->max_rounds = parse_int(sym);
	if (host->max_rounds < 1 || host->max_rounds > 127)
	    parse_error(sym, "Illegal number of rounds (valid range: 1 ... 127)");
	return;
    case S_skip:
	sym_get(sym);
	parse(sym, S_parent_script);
	parse(sym, S_equal);
	host->skip_parent_script = parse_bistate(sym);
	return;
#ifdef WITH_DNS
    case S_dns:
	sym_get(sym);
	switch (sym->code) {
	case S_timeout:
	case S_reverselookup:
	    parse_host_dns(sym, host);
	    return;
	default:
	    parse_error_expect(sym, S_timeout, S_reverselookup, S_unknown);
	}

#endif
    case S_message:
	{
	    enum user_message_enum um = UM_MAX;
	    sym_get(sym);
	    switch (sym->code) {
	    case S_PASSWORD:
		um = UM_PASSWORD;
		break;
	    case S_RESPONSE:
		um = UM_RESPONSE;
		break;
	    case S_PASSWORD_OLD:
		um = UM_PASSWORD_OLD;
		break;
	    case S_PASSWORD_NEW:
		um = UM_PASSWORD_NEW;
		break;
	    case S_PASSWORD_ABORT:
		um = UM_PASSWORD_ABORT;
		break;
	    case S_PASSWORD_AGAIN:
		um = UM_PASSWORD_AGAIN;
		break;
	    case S_PASSWORD_NOMATCH:
		um = UM_PASSWORD_NOMATCH;
		break;
	    case S_PASSWORD_MINREQ:
		um = UM_PASSWORD_MINREQ;
		break;
	    case S_PERMISSION_DENIED:
		um = UM_PERMISSION_DENIED;
		break;
	    case S_ENABLE_PASSWORD:
		um = UM_ENABLE_PASSWORD;
		break;
	    case S_PASSWORD_CHANGE_DIALOG:
		um = UM_PASSWORD_CHANGE_DIALOG;
		break;
	    case S_PASSWORD_CHANGED:
		um = UM_PASSWORD_CHANGED;
		break;
	    case S_BACKEND_FAILED:
		um = UM_BACKEND_FAILED;
		break;
	    case S_CHANGE_PASSWORD:
		um = UM_CHANGE_PASSWORD;
		break;
	    case S_ACCOUNT_EXPIRES:
		um = UM_ACCOUNT_EXPIRES;
		break;
	    case S_PASSWORD_EXPIRED:
		um = UM_PASSWORD_EXPIRED;
		break;
	    case S_PASSWORD_EXPIRES:
		um = UM_PASSWORD_EXPIRES;
		break;
	    case S_PASSWORD_INCORRECT:
		um = UM_PASSWORD_INCORRECT;
		break;
	    case S_RESPONSE_INCORRECT:
		um = UM_RESPONSE_INCORRECT;
		break;
	    case S_USERNAME:
		um = UM_USERNAME;
		break;
	    case S_USER_ACCESS_VERIFICATION:
		um = UM_USER_ACCESS_VERIFICATION;
		break;
	    case S_DENIED_BY_ACL:
		um = UM_DENIED_BY_ACL;
		break;
	    default:
		parse_error_expect(sym, S_PASSWORD, S_RESPONSE, S_PASSWORD_OLD,
				   S_PASSWORD_NEW, S_PASSWORD_ABORT,
				   S_PASSWORD_AGAIN, S_PASSWORD_NOMATCH,
				   S_PASSWORD_MINREQ, S_PERMISSION_DENIED,
				   S_ENABLE_PASSWORD, S_PASSWORD_CHANGE_DIALOG, S_PASSWORD_CHANGED,
				   S_BACKEND_FAILED, S_CHANGE_PASSWORD,
				   S_ACCOUNT_EXPIRES, S_PASSWORD_EXPIRED, S_PASSWORD_EXPIRES, S_PASSWORD_INCORRECT,
				   S_RESPONSE_INCORRECT, S_USERNAME, S_USER_ACCESS_VERIFICATION, S_DENIED_BY_ACL, S_unknown);
	    }
	    sym_get(sym);
	    parse(sym, S_equal);
	    if (!host->user_messages)
		host->user_messages = mem_alloc(mem, UM_MAX * sizeof(char *));
	    host->user_messages[um] = mem_strdup(mem, sym->buf);
	    sym_get(sym);
	    return;
	}
    case S_tag:
    case S_devicetag:
	{
	    if (!tags_by_name)
		tags_by_name = RB_tree_new(compare_name, NULL);
	    if (!host->tags)
		init_tags(host->mem, &host->tags);
	    sym_get(sym);
	    parse(sym, S_equal);
	    do
		tac_tag_add(tac_tag_parse(sym), host->tags);
	    while (parse_comma(sym));
	    return;
	}
#if defined(WITH_SSL) && !defined(OPENSSL_NO_PSK)
    case S_tls:
	sym_get(sym);
	parse(sym, S_psk);
	switch (sym->code) {
	case S_id:
	    sym_get(sym);
	    parse(sym, S_equal);
	    host->tls_psk_id = mem_strdup(host->mem, sym->buf);
	    sym_get(sym);
	    break;
	case S_key:
	    sym_get(sym);
	    parse_secret(sym, S_equal);
	    parse_tls_psk_key(sym, host);
	    break;
	default:
	    parse_error_expect(sym, S_id, S_key, S_unknown);
	}
	break;
#endif
#ifdef WITH_SSL
    case S_tls_peer_cert_validation:
	sym_get(sym);
	parse(sym, S_equal);
	switch (sym->code) {
	case S_any:
	case S_none:
	case S_cert:
	case S_hash:
	    host->tls_peer_cert_validation = sym->code;
	    sym_get(sym);
	    break;
	default:
	    parse_error_expect(sym, S_any, S_none, S_cert, S_hash, S_unknown);
	}
	break;
    case S_tls_peer_cert_san_validation:
	sym_get(sym);
	parse(sym, S_equal);
	host->tls_peer_cert_san_validation = parse_tristate(sym);
	break;
    case S_tls_peer_cert_cn_validation:
	sym_get(sym);
	parse(sym, S_equal);
	host->tls_peer_cert_cn_validation = parse_tristate(sym);
	break;
    case S_tls_peer_cert_name_validation:
	sym_get(sym);
	parse(sym, S_equal);
	host->tls_peer_cert_name_validation = parse_tristate(sym);
	break;
    case S_tls_peer_cert_sha1:
    case S_tls_peer_cert_sha256:
    case S_tls_peer_cert_rpk:{
	    struct fingerprint *fp = mem_alloc(host->mem, sizeof(struct fingerprint));
	    fp->type = sym->code;
	    sym_get(sym);

	    u_char *data = fp->hash;
	    int len = SHA256_DIGEST_LENGTH;
	    if (fp->type == S_tls_peer_cert_sha1)
		len = SHA_DIGEST_LENGTH;
	    else if (fp->type == S_tls_peer_cert_rpk) {
		EVP_PKEY *pubkey = NULL;
		if (sym->code == S_file) {
		    parse_check_local_file(sym);
		    sym_get(sym);
		    parse(sym, S_equal);
		    char *path = confdir_strdup(sym->buf);
		    FILE *f = fopen(path, "r");
		    free(path);
		    if (!f)
			parse_error(sym, "%s: %s [%d]", sym->buf, strerror(errno), __LINE__);
		    pubkey = PEM_read_PUBKEY(f, NULL, NULL, NULL);
		    fclose(f);
		} else {
		    parse(sym, S_equal);
		    BIO *bio = BIO_new_mem_buf(sym->buf, strlen(sym->buf));
		    if (!bio)
			parse_error(sym, "%s: [%d]", sym->buf, __LINE__);
		    pubkey = PEM_read_bio_PUBKEY(bio, NULL, NULL, NULL);
		    BIO_free(bio);
		}
		if (!pubkey)
		    parse_error(sym, "%s [%d]: public key is undefined", sym->buf, __LINE__);
		if (1 != EVP_PKEY_get_raw_public_key(pubkey, NULL, &fp->rpk_len)) {
		    fp->rpk_len = (size_t) i2d_PUBKEY(pubkey, NULL);
		    if ((int) fp->rpk_len < 1)
			parse_error(sym, "%s [%d] i2d_PUBKEY() failed", sym->buf, __LINE__);
		    fp->rpk = mem_alloc(host->mem, fp->rpk_len);
		    if (i2d_PUBKEY(pubkey, &fp->rpk) < 1)
			parse_error(sym, "%s [%d] i2d_PUBKEY() failed", sym->buf, __LINE__);
		}
		if (!fp->rpk) {
		    fp->rpk = mem_alloc(host->mem, fp->rpk_len);
		    if (1 != EVP_PKEY_get_raw_public_key(pubkey, fp->rpk, &fp->rpk_len)) {
			EVP_PKEY_free(pubkey);
			parse_error(sym, "%s [%d] EVP_PKEY_get_raw_public_key failed", sym->buf, __LINE__);
		    }
		}
		if (pubkey)
		    EVP_PKEY_free(pubkey);
	    }

	    if (fp->type == S_tls_peer_cert_sha1 || fp->type == S_tls_peer_cert_sha256) {
		// "=" as documented; configurations written without it keep working
		if (sym->code == S_equal)
		    sym_get(sym);
		char *t = sym->buf;
		for (int i = 0; i < len;) {
		    char k[2];
		    if (!*t || !isxdigit(*t) || !isxdigit(*(t + 1)))
			parse_error(sym, "Expected a %d byte cert fingerprint in hex format but got '%s'", len, sym->buf);
		    k[0] = toupper(*t++);
		    k[1] = toupper(*t++);
		    data[i] = hexbyte(k);
		    i++;
		    if ((i == len) && *t)
			parse_error(sym, "Cert fingerprint '%s' is longer than %d bytes", sym->buf, len);
		    if (*t == ':')
			t++;
		}
	    }

	    if (mem) {		// dynamic
		fp->next = host->fingerprint;
		host->fingerprint = fp;
	    } else {		// static
		fp->host = host;
		if (!r->fingerprints)
		    r->fingerprints = RB_tree_new(compare_fingerprint, NULL);
		tac_host *fp_exists = RB_lookup(r->fingerprints, (void *) fp);
		if (fp_exists)
		    parse_error(sym, "Duplicate cert fingerprint detected");
		RB_insert(r->fingerprints, fp);
	    }

	    sym_get(sym);
	    break;
	}
#if OPENSSL_VERSION_NUMBER >= 0x30200000
    case S_tls_client_cert_type:
	sym_get(sym);
	parse(sym, S_equal);
	do {
	    u_char cert_type = 0;
	    if (sym->code == S_x509)
		cert_type = TLSEXT_cert_type_x509;
	    else if (sym->code == S_rpk)
		cert_type = TLSEXT_cert_type_rpk;
	    else
		parse_error_expect(sym, S_x509, S_rpk, S_unknown);
	    sym_get(sym);
	    host->tls_client_cert_type[1] = host->tls_client_cert_type[0];
	    host->tls_client_cert_type[0] = cert_type;
	    if (host->tls_client_cert_type_len < 2)
		host->tls_client_cert_type_len++;
	} while (parse_comma(sym));
	break;
    case S_tls_server_cert_type:
	sym_get(sym);
	parse(sym, S_equal);
	do {
	    u_char cert_type = 0;
	    if (sym->code == S_x509)
		cert_type = TLSEXT_cert_type_x509;
	    else if (sym->code == S_rpk)
		cert_type = TLSEXT_cert_type_rpk;
	    else
		parse_error_expect(sym, S_x509, S_rpk, S_unknown);
	    sym_get(sym);
	    host->tls_server_cert_type[1] = host->tls_server_cert_type[0];
	    host->tls_server_cert_type[0] = cert_type;
	    if (host->tls_server_cert_type_len < 2)
		host->tls_server_cert_type_len++;
	} while (parse_comma(sym));
	break;
#endif
    case S_type6key:
	sym_get(sym);
	parse_secret(sym, S_equal);
	host->type6key = strdup_secret(sym, host->mem, sym->buf);
	sym_get(sym);
	break;
    case S_tacngkey:
	sym_get(sym);
	parse_secret(sym, S_equal);
	host->tacngkey = strdup_secret(sym, host->mem, sym->buf);
	sym_get(sym);
	break;
#endif
    case S_haproxy:
	sym_get(sym);
	parse(sym, S_autodetect);
	parse(sym, S_equal);
	host->haproxy_autodetect = parse_tristate(sym);
	break;
    default:
	parse_error_expect(sym, S_host, S_device, S_parent, S_authentication, S_permit,
			   S_bug, S_pap, S_address, S_key, S_motd, S_welcome, S_skip,
			   S_reject, S_enable, S_anonenable, S_augmented_enable, S_haproxy,
			   S_singleconnection, S_debug, S_connection, S_context, S_script, S_target_realm,
#if defined(WITH_SSL) && !defined(OPENSSL_NO_PSK)
			   S_tls,
#if OPENSSL_VERSION_NUMBER >= 0x30200000
			   S_tls_client_cert_type, S_tls_server_cert_type,
#endif
#endif
#if defined(WITH_SSL)
			   S_tls_peer_cert_sha1, S_tls_peer_cert_sha256,
#endif
			   S_mavis, S_unknown);
    }
}

static void parse_host(struct sym *sym, tac_realm *r, tac_host *parent)
{
    tac_host *host, *hp;
    radixtree_t *ht;
    struct dns_forward_mapping *d;

    if (!r->hosttable) {
	r->hosttable = RB_tree_new(compare_name, NULL);
	r->hosttree = radix_new(NULL, NULL);
    }

    sym_get(sym);

    ht = r->hosttree;

    if (sym->code == S_equal)
	sym_get(sym);

    host = new_host(sym, NULL, parent, r, 0);
    if (strchr(host->name.txt, '=')) {	// likely a certificate subject. Normalize.
	for (size_t i = 0; i < host->name.len; i++)
	    host->name.txt[i] = tolower(host->name.txt[i]);
    }
    if ((hp = RB_lookup(r->hosttable, (void *) host)))
	parse_error(sym, "Host '%s' already defined at line %u", host->name.txt, hp->line);

    d = dns_lookup_a(r, host->name.txt, 1);
    while (d) {
	tac_host *exists;
	if (ht && (exists = radix_add(ht, &d->a, 128, host)))
	    parse_error(sym, "Address of '%s' already assigned to host '%s'", host->name.txt, exists->name.txt);
	host->has_address = BISTATE_YES;
	d = d->next;
    }

    parse(sym, S_openbra);

    while (sym->code != S_closebra)
	parse_host_attr(sym, r, host);
    sym_get(sym);
    RB_insert(r->hosttable, host);
}


/*
dacl test {
	prefix = "ip:inacl"
	data = "
	permit tcp host 1.2.3.4 host 1.2.4.5 eq 80
	! Comment
	deny ip any any
"
*/

// mem owns the new DACL; the caller puts it in r->dacls or gives it an owner. A configured DACL has no module.
static struct rad_dacl *add_dacl(char *name, size_t name_len, struct sym *sym, tac_realm *r, mem_t *mem, mavis_ctx *backend)
{
    str_t key;
    str_set(&key, name, name_len);
    char *prefix = "ip:inacl";
    char *data = NULL;
    uint32_t version = 0;

    if (!r->dacls)
	r->dacls = RB_tree_new(compare_cache_key, free_dacl);

    struct rad_dacl *n = backend ? lookup_cached(r->dacls, &key, backend) : lookup_static(r->dacls, &key);
    if (n)
	parse_error(sym, "DACL '%s' already defined at line %u", key.txt, n->line);

    // Collect everything first: prefix, version and data may come in any order.
    parse(sym, S_openbra);
    while (sym->code != S_closebra) {
	switch (sym->code) {
	case S_prefix:
	    sym_get(sym);
	    parse(sym, S_equal);
	    prefix = mem_strdup(mem, sym->buf);
	    sym_get(sym);
	    break;
	case S_data:
	    sym_get(sym);
	    if (data)
		parse_error(sym, "data portion already defined");
	    parse(sym, S_equal);
	    data = mem_strdup(mem, sym->buf);
	    sym_get(sym);
	    break;
	case S_version:
	    sym_get(sym);
	    parse(sym, S_equal);
	    version = parse_uint(sym);
	    break;
	default:
	    parse_error_expect(sym, S_prefix, S_data, S_closebra, S_unknown);
	}
    }

    if (!data)
	parse_error(sym, "dacl data portion not defined");

    int count = 0;
    for (char *s = data; *s; s++)
	if (*s == '\n' || *s == '\r')
	    count++;
    struct rad_dacl *dacl = mem_alloc(mem, sizeof(struct rad_dacl) + count * sizeof(struct iovec));
    dacl->mem = mem;
    str_set(&dacl->key.name, mem_strdup(mem, name), name_len);
    dacl->key.backend = backend;
    dacl->data = data;
    str_set(&dacl->prefix, prefix, 0);
    dacl->version = version;
    dacl->realm = r;

    char *s = dacl->data;
    while (*s) {
	char *e = s;
	while (*e && *e != '\n' && *e != '\r')
	    e++;
	while (*s && isspace(*s))
	    s++;
	if (*s == '!') {
	    s = e;
	    if (*e)
		s++;
	    continue;
	}
	char *t = s;
	while (t < e && *t != '!')
	    t++;
	while (t > s && isspace(*(t - 1)))
	    t--;
	if (s != t) {
	    // rad_attr_add_dacl() sends each entry as one Cisco AV pair "<prefix>#<n>=<entry>"
	    char num[16];
	    int num_len = snprintf(num, sizeof(num), "#%u=", dacl->nace + 1);
	    size_t len = dacl->prefix.len + num_len + (t - s);
	    if (len > RADIUS_CISCO_AVPAIR_MAX)
		parse_error(sym, "DACL '%s': entry %u is too long: \"%s%s\" and the entry have %zu bytes, the limit is %d",
			    dacl->key.name.txt, dacl->nace + 1, dacl->prefix.txt, num, len, RADIUS_CISCO_AVPAIR_MAX);
	    dacl->ace[dacl->nace].iov_base = s;
	    dacl->ace[dacl->nace].iov_len = t - s;
	    dacl->nace++;
	}
	s = e;
	if (*e)
	    s++;
    }

    if (!dacl->version) {
	u_char digest[16];
	md5v(digest, 16, dacl->ace, dacl->nace);
	memcpy(&dacl->version, digest, sizeof(dacl->version));
    }

    sym_get(sym);
    return dacl;
}

// a MAVIS answer: the cache keeps it for the module that sent it
int parse_dacl_fmt(struct sym *sym, tac_session *session, tac_realm *r, char *s, mavis_ctx *backend)
{
    mem_t *mem = mem_create(M_LIST);
    struct regex_scope scope = regex_scope_save();
    sym->env_valid = 1;
    if (setjmp(sym->env)) {
	sym_free_alias_cursors(sym);
	regex_scope_restore(&scope);
	mem_destroy(mem);
	return -1;
    }
    sym->in = sym->tin = s;
    sym->len = sym->tlen = strlen(s);
    sym_init(sym);
    struct rad_dacl *dacl = add_dacl(session->username.txt, session->username.len, sym, r, mem, backend);
    // the tokens of an alias after the closing brace stay unread
    sym_free_alias_cursors(sym);
    regex_scope_restore(&scope);
    if (r->caching_period && backend) {
	dacl->dynamic = io_now.tv_sec + r->caching_period;
	RB_insert(r->dacls, dacl);
    } else
	mem_add_free(session->mem, free_dacl, dacl);
    session->radius_data->dacl = dacl;
    return 0;
}

static void parse_dacl(struct sym *sym, tac_realm *r)
{
    if (!r->dacls)
	r->dacls = RB_tree_new(compare_cache_key, free_dacl);

    sym_get(sym);

    size_t name_len = strlen(sym->buf);
    char name[name_len + 1];
    memcpy(name, sym->buf, name_len + 1);
    sym_get(sym);
    RB_insert(r->dacls, add_dacl(name, name_len, sym, r, mem_create(M_LIST), NULL));
}

static void radix_drop1(void *payload)
{
    radixtree_t *t = payload;
    radix_drop(&t, NULL);
}

static void radix_copy_func(struct in6_addr *addr, int mask, void *payload, void *data)
{
    radix_add((radixtree_t *) data, addr, mask, payload);
}

static void parse_net(struct sym *sym, tac_realm *r, tac_user *user, tac_net *parent, int depth)
{
    if (depth > NEST_DEPTH_MAX)
	parse_error(sym, "Nets nested too deeply.");
    mem_t *mem = NULL;
    rb_tree_t **nettable = &r->nettable;
    if (user) {
	mem = user->mem;
	nettable = &user->nettable;
    }
    tac_net *net = mem_alloc(mem, sizeof(tac_net)), *np;

    if (!*nettable) {
	*nettable = RB_tree_new(compare_name, NULL);
	mem_add_free(mem, free_config_tree, *nettable);
    }

    net->line = sym->line;

    sym_get(sym);

    str_set(&net->name, mem_strdup(mem, sym->buf), 0);
    net->nettree = radix_new(NULL, NULL);
    mem_add_free(mem, radix_drop1, net->nettree);
    if ((np = RB_lookup(*nettable, (void *) net)))
	parse_error(sym, "Net '%s' already defined at line %u", sym->buf, np->line);
    net->line = sym->line;
    net->parent = parent;
    net->res = S_permit;
    net->user_local = user ? BISTATE_YES : BISTATE_NO;

    for (struct dns_forward_mapping * d = dns_lookup_a(r, sym->buf, 1); d; d = d->next)
	radix_add(net->nettree, &d->a, 128, net);

    sym_get(sym);
    parse(sym, S_openbra);

    while (sym->code != S_closebra)
	switch (sym->code) {
	case S_permit:
	case S_deny:
	    net->res = sym->code;
	    sym_get(sym);
	    continue;
	case S_address:
	    sym_get(sym);
	    if (sym->code == S_file) {
		struct parse_file_data data = { .ht = net->nettree, .net = net };
		glob_helper(sym, parse_file, &data);
	    } else {
		parse(sym, S_equal);
		do {
		    add_net(sym, net->nettree, net);
		    sym_get(sym);
		}
		while (parse_comma(sym));
	    }
	    continue;
	case S_net:
	    parse_net(sym, r, user, net, depth + 1);
	    break;
	case S_parent:
	    sym_get(sym);
	    parse(sym, S_equal);
	    net->parent = lookup_net(sym->buf, r, user);
	    if (!net->parent)
		parse_error(sym, "Net '%s' not found.", sym->buf);
	    int loop = loopcheck_net(net);
	    if (loop == -1)
		parse_error(sym, "'%s': circular reference rejected", sym->buf);
	    if (loop == -2)
		parse_error(sym, "Nets nested too deeply.");
	    if (net->user_local != net->parent->user_local)
		parse_error(sym, "'%s': reference to realm parent rejected", sym->buf);
	    sym_get(sym);
	    continue;
	default:
	    parse_error_expect(sym, S_permit, S_deny, S_address, S_net, S_unknown);
	}
    sym_get(sym);
    RB_insert(*nettable, net);
    // only propagate addresses to parent if defined in same scope (realm vs. user)
    if (net->parent && (net->user_local == net->parent->user_local))
	radix_walk(net->nettree, radix_copy_func, net->parent->nettree);
}

enum token eval_tac_acl(tac_session *session, struct tac_acl *acl, enum token level)
{
    if (acl) {
	if (acl->visited == BISTATE_YES)
	    return S_unknown;
	acl->visited = BISTATE_YES;
	char *hint = "";
	struct mavis_action *action = acl->action;
	report(DEBACL, "evaluating ACL %s", acl->name.txt);
	enum token res = tac_script_eval_r(session, action, level);
	acl->visited = BISTATE_NO;
	switch (res) {
	case S_permit:
	case S_deny:
	    report(DEBACL | DEBUG_REGEX_FLAG, "ACL %s: %smatch%s", acl->name.txt, res == S_permit ? "" : "no ", hint);
	    return res;
	default:
	    break;
	}

	report(DEBACL | DEBUG_REGEX_FLAG, "ACL %s: %smatch%s", acl->name.txt, res == S_permit ? "" : "no ", hint);
    }
    return S_unknown;
}

// acl = <name> [(permit|deny)] { ... }
static void parse_tac_acl(struct sym *sym, tac_realm *realm)
{
    sym_get(sym);
    if (sym->code == S_equal)
	sym_get(sym);
    parse_tac_acl_named(sym, realm);
}

// sym is at the name of the ACL
static void parse_tac_acl_named(struct sym *sym, tac_realm *realm)
{
    struct tac_acl *a;

    if (!realm->acltable)
	realm->acltable = RB_tree_new(compare_name, NULL);

    a = tac_acl_lookup(sym->buf, realm);
    if (!a) {
	a = calloc(1, sizeof(struct tac_acl));
	str_set(&a->name, strdup(sym->buf), 0);
	RB_insert(realm->acltable, a);
    }
    sym_get(sym);

    parse(sym, S_openbra);

    struct mavis_action **p = &a->action;

    while (*p)
	p = &(*p)->n;

    *p = tac_script_parse_r(sym, NULL, 1, realm, NULL, 0);

    parse(sym, S_closebra);
}

struct autonumber {
    int i;
    size_t attr_len;
    struct autonumber *next;
    char attr[1];
};

static char *autonumber_attr(tac_session *session, char *av, size_t av_len)
{
    char *sep = av, *end = av + av_len;
    while (sep < end && *sep != '=' && *sep != '*')
	sep++;
    if (sep < end && (sep - av > 2)) {
	char *pd = sep - 2;
	if (*pd == '%' && (*(pd + 1) == 'd' || *(pd + 1) == 'n')) {
	    size_t attr_len = sep - av;
	    struct autonumber **p = &session->autonumber;
	    while (*p && ((*p)->attr_len != attr_len || memcmp((*p)->attr, av, attr_len)))
		p = &(*p)->next;
	    if (!*p) {
		*p = mem_alloc(session->mem, sizeof(struct autonumber) + attr_len);
		memcpy((*p)->attr, av, attr_len);
		(*p)->attr[attr_len] = 0;
		(*p)->attr_len = attr_len;
		if (av[attr_len - 1] == 'd')
		    (*p)->i = 1;
	    }
	    size_t res_len = av_len + 20;
	    char *res = mem_alloc(session->mem, res_len);
	    snprintf(res, res_len, "%.*s%d%.*s", (int) attr_len - 2, av, (*p)->i++, (int) (end - sep), sep);
	    return res;
	}
    }
    return NULL;
}

static void attr_add_single(tac_session *session, char ***v, int *i, char *attr, size_t attr_len)
{
    if (!*v) {
	*v = mem_alloc(session->mem, 0x100 * sizeof(char *));
	*i = 0;
    } else if (!(*i % 0x100))	// no limit here: author_args_fit() fails a reply with too many arguments
	*v = mem_realloc(session->mem, *v, (*i + 0x100) * sizeof(char *));
    char *a = autonumber_attr(session, attr, attr_len);
    (*v)[(*i)++] = a ? a : mem_strndup(session->mem, (u_char *) attr, attr_len);
}

static void attr_add_multi(tac_session *session, char ***v, int *i, char *attr, size_t attr_len)
{
    char a[attr_len];
    size_t a_len;

    for (a_len = 0; a_len < attr_len && attr[a_len] != '*' && attr[a_len] != '='; a_len++);
    if (a_len == attr_len)
	return;
    a_len++;

    memcpy(a, attr, a_len);

    attr += a_len;
    attr_len -= a_len;

    while (attr_len) {
	size_t j;
	for (j = 0; j < attr_len && attr[j] != '\n'; j++);
	memcpy(a + a_len, attr, j);
	attr_add_single(session, v, i, a, a_len + j);
	attr_len -= j;
	attr += j;
	if (attr_len) {
	    attr_len--;
	    attr++;
	}
    }
}

void attr_add(tac_session *session, char ***v, int *i, char *attr, size_t attr_len)
{
    if (attr && attr_len) {
	size_t j;
	for (j = 0; j < attr_len && attr[j] != '\n'; j++);
	if (j == attr_len)
	    attr_add_single(session, v, i, attr, attr_len);
	else
	    attr_add_multi(session, v, i, attr, attr_len);
    }
}

void cfg_init(void)
{
    config.mask = 0644;

    struct utsname utsname = { 0 };
    if (uname(&utsname) || !*(utsname.nodename))
	str_set(&config.hostname, "amnesiac", 0);
    else
	str_set(&config.hostname, strdup(utsname.nodename), 0);
}

int cfg_get_enable(tac_session *session, struct pwdat **p)
{
    int m = 0;
    struct pwdat **d[3];

    if (!session->profile && (S_permit != eval_ruleset(session, session->ctx->realm)))
	return -1;

    if (session->user && session->user->enable)
	d[m++] = session->user->enable;
    if (session->profile && session->profile->enable)
	d[m++] = session->profile->enable;
    if (session->host->enable)
	d[m++] = session->host->enable;

    for (int level = session->priv_lvl; level < TAC_PLUS_PRIV_LVL_MAX + 1; level++) {
	for (int i = 0; i < m; i++)
	    if (d[i][level]) {
		*p = d[i][level];
		return 0;
	    }
    }
    return -1;
}

// free functions of mem_add_free(), which calls them as void (*)(void *)
#ifdef WITH_PCRE2
static void free_pcre2_code(void *p)
{
    pcre2_code_free(p);
}
#endif

static void free_regex(void *p)
{
    regfree(p);
}

static struct mavis_cond *tac_script_cond_parse_r(struct sym *sym, mem_t *mem, tac_realm *realm, tac_user *user, int depth)
{
    struct mavis_cond *m, *p = NULL;

    if (depth > COND_DEPTH_MAX)
	parse_error(sym, "Condition nested too deeply.");
    switch (sym->code) {
    case S_leftbra:{
	    sym_get(sym);
	    u_int line = sym->line;
	    m = tac_script_cond_parse_r(sym, mem, realm, user, depth + 1);
	    // one condition in brackets is that condition: no list
	    if (sym->code == S_and || sym->code == S_or) {
		m = mavis_cond_add(mavis_cond_new(sym, mem, sym->code), mem, m);
		m->line = line;
	    }
	    while (sym->code == S_and || sym->code == S_or) {
		sym_get(sym);
		m = mavis_cond_add(m, mem, tac_script_cond_parse_r(sym, mem, realm, user, depth + 1));
	    }
	    parse(sym, S_rightbra);
	    return m;
	}
    case S_exclmark:
	sym_get(sym);
	m = mavis_cond_add(mavis_cond_new(sym, mem, S_exclmark), mem, tac_script_cond_parse_r(sym, mem, realm, user, depth + 1));
	return m;
    case S_acl:
	m = mavis_cond_new(sym, mem, S_acl);

	sym_get(sym);
	switch (sym->code) {
	case S_exclmark:
	    p = mavis_cond_add(mavis_cond_new(sym, mem, S_exclmark), mem, m);
	case S_equal:
	    break;
	default:
	    parse_error_expect(sym, S_exclmark, S_equal, S_unknown);
	}
	sym_get(sym);
	parse(sym, S_equal);

	m->s.rhs = tac_acl_lookup(sym->buf, realm);

	if (!m->s.rhs)
	    parse_error(sym, "ACL '%s' not found", sym->buf);
	sym_get(sym);
	return p ? p : m;
    case S_time:
	m = mavis_cond_new(sym, mem, S_time);

	sym_get(sym);
	switch (sym->code) {
	case S_exclmark:
	    p = mavis_cond_add(mavis_cond_new(sym, mem, S_exclmark), mem, m);
	case S_equal:
	    break;
	default:
	    parse_error_expect(sym, S_exclmark, S_equal, S_unknown);
	}
	sym_get(sym);
	parse(sym, S_equal);

	m->s.rhs = lookup_timespec(sym->buf, realm, user);
	if (!m->s.rhs)
	    parse_error(sym, "Timespec '%s' not found", sym->buf);
	sym_get(sym);
	return p ? p : m;
    case S_aaa_protocol:
    case S_arg:
    case S_cmd:
    case S_conn_protocol:
    case S_conn_transport:
    case S_context:
    case S_client:
    case S_clientaddress:
    case S_clientname:
    case S_clientdns:
    case S_nac:
    case S_nas:
    case S_host:
    case S_device:
    case S_deviceaddress:
    case S_devicename:
    case S_devicedns:
    case S_devicetag:
    case S_nasname:
    case S_nacname:
    case S_deviceport:
    case S_port:
    case S_type:
    case S_user:
    case S_user_original:
    case S_usertag:
    case S_member:
    case S_group:
    case S_dn:
    case S_memberof:
    case S_password:
    case S_service:
    case S_protocol:
    case S_authen_action:
    case S_authen_type:
    case S_authen_service:
    case S_authen_method:
    case S_privlvl:
    case S_realm:
    case S_vrf:
    case S_string:
    case S_identity_source:
    case S_server_name:
    case S_server_port:
    case S_server_address:
    case S_radius:
    case S_endpoint:
#if defined(WITH_SSL)
    case S_tls_conn_version:
    case S_tls_conn_cipher:
    case S_tls_peer_cn:
    case S_tls_peer_cert_issuer:
    case S_tls_peer_cert_subject:
    case S_tls_client_cn:
    case S_tls_client_cert_issuer:
    case S_tls_client_cert_subject:
    case S_tls_conn_cipher_strength:
    case S_tls_psk_identity:
#endif
	m = mavis_cond_new(sym, mem, S_equal);
	m->s.token = sym->code;

	if (m->s.token == S_radius) {
	    sym_get(sym);
	    parse(sym, S_leftsquarebra);
	    m->type = m->s.token;
	    struct rad_dict_attr *attr = rad_dict_attr_lookup(sym);
	    if (attr->type == S_octets || attr->type == S_vsa)
		parse_error(sym, "Conditions aren't supported for RADIUS attribute '%s' (type %s)", attr->name.txt, codestring[attr->type].txt);
	    m->s.lhs = attr;
	    m->s.lhs_txt = mem_strdup(mem, sym->buf);
	    sym_get(sym);
	    parse(sym, S_rightsquarebra);
	} else if (m->s.token == S_arg) {
	    sym_get(sym);
	    parse(sym, S_leftsquarebra);
	    m->s.lhs = mem_strdup(mem, sym->buf);
	    sym_get(sym);
	    parse(sym, S_rightsquarebra);
	} else if (m->s.token == S_string) {
	    if (!sym->quoted)
		parse_error(sym, "token %s is not known, please put it in double-quotes if you really want to use it", sym->buf);
	    m->s.lhs_txt = mem_strdup(mem, sym->buf);
	    m->s.lhs = parse_log_format(sym, mem);
	} else
	    sym_get(sym);

	switch (sym->code) {
	case S_exclmark:
	    p = mavis_cond_add(mavis_cond_new(sym, mem, S_exclmark), mem, m);
	case S_equal:
	    break;
	default:
	    parse_error_expect(sym, S_exclmark, S_equal, S_unknown);
	}
	sym_get(sym);
	switch (sym->code) {
	case S_equal:
	    m->type = S_equal;
	    sym_get(sym);
	    if (m->s.token == S_group)
		m->s.token = S_member;
	    if (m->s.token == S_member) {
		tac_group *g = lookup_group(sym->buf, realm);
		if (!g)
		    parse_error(sym, "Group '%s' not found.", sym->buf);
		m->s.rhs_txt = mem_strdup(mem, sym->buf);
		sym_get(sym);
		m->type = S_member;
		m->s.rhs = g;
		return p ? p : m;
	    }
	    if (m->s.token == S_aaa_protocol) {
		m->type = S_aaa_protocol;
		switch (sym->code) {
		case S_radius:
		case S_radius_udp:
		case S_radius_tcp:
		case S_radius_tls:
		case S_radius_dtls:
		case S_tacacs:
		case S_tacacs_tcp:
		case S_tacacs_tls:
		    break;
		default:
		    parse_error_expect(sym, S_radius, S_radius_udp, S_radius_tcp, S_radius_dtls, S_radius_tls, S_tacacs, S_tacacs_tcp, S_tacacs_tls,
				       S_unknown);
		}
		m->s.rhs = codestring[sym->code].txt;
		m->s.rhs_txt = codestring[sym->code].txt;
		sym_get(sym);
		return p ? p : m;
	    }
	    if (m->s.token == S_endpoint) {
		char mac[13];
		if (normalize_mac(sym->buf, strlen(sym->buf), mac))
		    m->s.rhs = mem_strdup(mem, mac);
		else
		    m->s.rhs = mem_strdup(mem, sym->buf);
		m->s.rhs_txt = m->s.rhs;
		sym_get(sym);
		return p ? p : m;
	    }
	    if (m->s.token == S_device || m->s.token == S_devicename || m->s.token == S_deviceaddress) {
		tac_host *hp = NULL;
		tac_net *np = NULL;
		if (m->s.token == S_device || m->s.token == S_devicename) {
		    hp = lookup_host(sym->buf, realm);
		    if (!hp)
			np = lookup_net(sym->buf, realm, user);
		}
		if (hp) {
		    m->type = S_host;
		    m->s.rhs = hp;
		    m->s.rhs_txt = hp->name.txt;
		} else if (np) {
		    m->type = S_net;
		    m->s.rhs = np;
		    m->s.rhs_txt = np->name.txt;
		} else if (m->s.token == S_device || m->s.token == S_deviceaddress) {
		    struct in6_cidr *c = mem_alloc(mem, sizeof(struct in6_cidr));
		    m->s.rhs = c;
		    if (v6_ptoh(&c->addr, &c->mask, sym->buf))
			parse_error(sym, "Expected a %san IP address/network in CIDR notation, but got '%s'.",
				    (m->s.token == S_device || m->s.token == S_devicename) ? "host or net name or " : "", sym->buf);
		    m->type = S_address;
		    m->s.rhs_txt = mem_strdup(mem, sym->buf);
		} else
		    parse_error(sym, "Expected a host or net name, but got '%s'.", sym->buf);
		m->s.token = S_nas;
		sym_get(sym);
		return p ? p : m;
	    }
	    if (m->s.token == S_client || m->s.token == S_clientname || m->s.token == S_clientaddress) {
		tac_net *np = NULL;
		if (m->s.token == S_client || m->s.token == S_clientname)
		    np = lookup_net(sym->buf, realm, user);
		m->s.rhs_txt = np ? np->name.txt : mem_strdup(mem, sym->buf);
		if (np) {
		    m->type = S_net;
		    m->s.rhs = np;
		} else if (m->s.token == S_clientname) {
		    parse_error_continue(sym, "Net '%s' not found. No client is in it.", sym->buf);
		    m->type = S_false;
		} else {
		    struct in6_cidr c;
		    if (v6_ptoh(&c.addr, &c.mask, sym->buf))
			m->s.rhs = m->s.rhs_txt;	// text, compared with the client address text
		    else {
			m->type = S_address;
			m->s.rhs = mem_copy(mem, &c, sizeof(c));
		    }
		}
		sym_get(sym);
		return p ? p : m;
	    }
	    if (m->s.token == S_nac || m->s.token == S_nas || m->s.token == S_host) {
		tac_host *hp;
		tac_net *np;
		if (m->s.token == S_host) {
		    hp = lookup_host(sym->buf, realm);
		    if (!hp)
			parse_error(sym, "host %s is not known", sym->buf);
		    m->type = S_host;
		    m->s.rhs = hp;
		    m->s.rhs_txt = hp->name.txt;
		} else if (m->s.token == S_nas && (hp = lookup_host(sym->buf, realm))) {
		    m->type = S_host;
		    m->s.rhs = hp;
		    m->s.rhs_txt = hp->name.txt;
		} else if (m->s.token == S_nas && (np = lookup_net(sym->buf, realm, user))) {
		    m->type = S_net;
		    m->s.rhs = np;
		    m->s.rhs_txt = np->name.txt;
		} else if (m->s.token == S_nac && (np = lookup_net(sym->buf, realm, user))) {
		    m->type = S_net;
		    m->s.rhs = np;
		    m->s.rhs_txt = np->name.txt;
		} else {
		    struct in6_cidr *c = mem_alloc(mem, sizeof(struct in6_cidr));
		    m->s.rhs = c;
		    if (v6_ptoh(&c->addr, &c->mask, sym->buf))
			parse_error(sym,
				    "Expected a net%s name or an IP address/network in CIDR notation, but got '%s'.",
				    (m->s.token == S_nas) ? " or host" : "", sym->buf);
		    m->type = S_address;
		    m->s.rhs_txt = mem_strdup(mem, sym->buf);
		}
		sym_get(sym);
		return p ? p : m;
	    }
	    if (m->s.token == S_realm) {
		tac_realm *r = lookup_realm(sym->buf, config.default_realm);
		if (!r)
		    parse_error(sym, "Realm '%s' not found", sym->buf);
		m->s.rhs = r;
		m->s.rhs_txt = r->name.txt;
		m->type = S_realm;
		sym_get(sym);
		return p ? p : m;
	    }
	    if (m->s.token == S_devicetag || m->s.token == S_usertag) {
		m->type = m->s.token;
		if (sym->code == S_devicetag || sym->code == S_usertag) {
		    m->s.rhs_token = sym->code;
		    m->s.rhs_txt = codestring[sym->code].txt;
		    sym_get(sym);
		} else {
		    tac_tag *tag = tac_tag_parse(sym);
		    m->s.rhs = tag;
		    m->s.rhs_txt = tag->name.txt;
		    m->s.rhs_token = S_string;
		}
		return p ? p : m;
	    }
	    if (m->s.token == S_radius) {
		struct rad_dict_attr *attr = (struct rad_dict_attr *) m->s.lhs;
		if (attr->type == S_integer || attr->type == S_time || attr->type == S_enum) {
		    m->type = m->s.token;
		    if (isdigit((int) sym->buf[0])) {
			m->s.rhs_txt = mem_strdup(mem, sym->buf);
			m->s.rhs = (void *) (uintptr_t) parse_uint(sym);
		    } else {	// non-numeric
			struct rad_dict_val *val = rad_dict_val_lookup_by_name(attr, sym->buf);
			if (!attr->val)
			    parse_error(sym, "RADIUS attribute '%s' has no named values, expected a number but got '%s'", attr->name.txt, sym->buf);
			if (attr->val && !val)
			    parse_error(sym, "RADIUS value '%s' not found (attribute: %s)", sym->buf, attr->name.txt);
			sym_get(sym);
			m->s.rhs_txt = val->name.txt;
			m->s.rhs = (void *) (uintptr_t) val->id;
		    }
		    return p ? p : m;
		}
	    }
	    m->s.rhs = mem_strdup(mem, sym->buf);
	    m->s.rhs_txt = m->s.rhs;
	    sym_get(sym);
	    return p ? p : m;
	case S_tilde:
	    {			//S_tilde
		int errcode = 0;

		if (m->s.token == S_radius) {
		    struct rad_dict_attr *attr = (struct rad_dict_attr *) m->s.lhs;
		    if (attr->type == S_integer || attr->type == S_time || attr->type == S_enum)
			parse_error(sym, "REGEX matching isn't supported for numeric RADIUS attribute '%s'", attr->name.txt);
		}

		if (m->s.token == S_group)
		    m->s.token = S_member;

		m->type = S_regex;
		if (cond_class(m) == COND_NO_PATH)
		    parse_error(sym, "REGEX matching isn't supported for '%s'", codestring[m->s.token].txt);
		sym->flag_parse_pcre = 1;
		sym_get(sym);
		m->s.rhs_txt = mem_strdup(mem, sym->buf);
		if (sym->code == S_slash) {
#ifdef WITH_PCRE2
		    PCRE2_SIZE erroffset;
		    m->type = S_slash;
		    m->s.rhs =
			mypcre2_compile((PCRE2_SPTR8) sym->buf,
				      PCRE2_ZERO_TERMINATED, PCRE2_DOLLAR_ENDONLY | common_data.regex_pcre_flags, &errcode, &erroffset, NULL);
		    if (!m->s.rhs) {
			PCRE2_UCHAR buffer[256];
			pcre2_get_error_message(errcode, buffer, sizeof(buffer));
			parse_error(sym, "In PCRE2 expression /%s/ at offset %zu: %s", sym->buf, erroffset, buffer);
		    }
		    mem_add_free(mem, free_pcre2_code, m->s.rhs);
		    sym->flag_parse_pcre = 0;
		    sym_get(sym);
		    return p ? p : m;
#else
		    parse_error(sym, "You're using PCRE2 syntax, but this binary wasn't compiled with PCRE2 support.");
#endif
		}
		m->s.rhs = mem_alloc(mem, sizeof(regex_t));
		parse_regcomp(sym, (regex_t *) m->s.rhs, REG_EXTENDED | REG_NOSUB | common_data.regex_posix_flags);
		mem_add_free(mem, free_regex, m->s.rhs);
		sym_get(sym);
		return p ? p : m;
	    }
	default:
	    parse_error_expect(sym, S_equal, S_tilde, S_unknown);
	}

    default:
	parse_error_expect(sym, S_leftbra, S_exclmark, S_acl, S_time, S_arg,
			   S_cmd, S_context, S_conn_protocol, S_conn_transport, S_nac, S_device, S_nas, S_nasname,
			   S_nacname, S_host, S_port, S_user, S_user_original, S_group, S_member, S_memberof,
			   S_devicename, S_deviceaddress, S_devicedns, S_devicetag, S_deviceport,
			   S_client, S_clientname, S_clientdns, S_clientaddress, S_endpoint,
			   S_password, S_service, S_protocol, S_authen_action,
			   S_authen_type, S_authen_service, S_authen_method, S_privlvl, S_vrf, S_dn, S_type, S_identity_source,
			   S_server_name, S_server_address, S_server_port, S_usertag, S_aaa_protocol,
#if defined(WITH_SSL)
			   S_tls_conn_version, S_tls_conn_cipher,
			   S_tls_peer_cert_issuer, S_tls_peer_cert_subject, S_tls_conn_cipher_strength, S_tls_peer_cn, S_tls_psk_identity, S_radius,
			   S_tls_client_cert_issuer, S_tls_client_cert_subject, S_tls_client_cn,
#endif
			   S_unknown);
    }
    return NULL;
}

// a leaf that the parser builds, but that tac_script_cond_eval() cannot evaluate, is a defect of the daemon
static void cond_check(struct sym *sym, struct mavis_cond *m)
{
    if (!m)
	return;
    switch (m->type) {
    case S_exclmark:
    case S_and:
    case S_or:
	for (int i = 0; i < m->m.n; i++)
	    cond_check(sym, m->m.e[i]);
	break;
    default:
	if (cond_class(m) == COND_NO_PATH)
	    parse_error(sym, "Condition [%s] %s '%s' has no evaluation.", codestring[m->s.token].txt, codestring[m->type].txt,
			m->s.rhs_txt ? m->s.rhs_txt : "");
    }
}

static struct mavis_cond *tac_script_cond_parse(struct sym *sym, mem_t *mem, tac_realm *realm, tac_user *user)
{
    struct sym *cond_sym = NULL;
    struct mavis_cond *m;
    if (sym_normalize_cond_start(sym, &cond_sym)) {
	m = tac_script_cond_parse_r(cond_sym, mem, realm, user, 0);
	report(NULL, LOG_DEBUG, DEBUG_PARSE_FLAG, "normalized condition: %s", cond_sym->in);
	cond_check(cond_sym, m);
	sym_child_free(cond_sym);
    } else {
	m = tac_script_cond_parse_r(sym, mem, realm, user, 0);
	cond_check(sym, m);
    }
    return m;
}

static int tac_script_cond_eval_res(tac_session *session, struct mavis_cond *m, int res)
{
    char *r = res ? "true" : "false";
    switch (m->type) {
    case S_exclmark:
    case S_and:
    case S_or:
	report(DEBACL, " line %u: [%s] => %s", m->line, codestring[m->type].txt, r);
	break;
    default:
	report(DEBACL,
	       " line %u: [%s] %s%s%s '%s' => %s", m->line,
	       codestring[m->s.token].txt, m->s.lhs_txt ? m->s.lhs_txt : "",
	       m->s.lhs_txt ? " " : "", codestring[m->type].txt, m->s.rhs_txt ? m->s.rhs_txt : "", r);
    }

    return res;
}

// a regex that stops with an error cannot decide: the "if" denies, and an access decision fails
static void tac_mavis_cond_match_error(tac_session *session, struct mavis_cond *m, char *error)
{
    report(session, LOG_ERR, ~0, "line %u: regex '%s': %s", m->line, m->s.rhs_txt, error);
    session->bad_backend_data = 1;
}

static int tac_mavis_cond_compare(tac_session *session, struct mavis_cond *m, char *name, size_t name_len)
{
    char mac[13];
    if ((m->s.token == S_endpoint) && normalize_mac(name, name_len, mac)) {
	    name = mac;
	    name_len = 12;
    }
    char *hint = "regex";
    int res = 0;
    if (m->type == S_equal) {
	res = !strcmp((char *) m->s.rhs, name);
	hint = "cmp";
    } else if (m->type == S_slash) {
#ifdef WITH_PCRE2
	pcre2_match_data *match_data = pcre2_match_data_create_from_pattern((pcre2_code *) m->s.rhs, NULL);
	res = mypcre2_match((pcre2_code *) m->s.rhs, (PCRE2_SPTR) name, (PCRE2_SIZE) name_len, 0, 0, match_data, NULL);
	pcre2_match_data_free(match_data);
	hint = "pcre2";
	if (res < 0 && res != PCRE2_ERROR_NOMATCH) {
	    PCRE2_UCHAR buffer[256];
	    pcre2_get_error_message(res, buffer, sizeof(buffer));
	    tac_mavis_cond_match_error(session, m, (char *) buffer);
	}
#endif
	res = -1 < res;
    } else {
	int rc = regexec((regex_t *) m->s.rhs, name, 0, NULL, 0);
	if (rc && rc != REG_NOMATCH) {
	    char buffer[256];
	    regerror(rc, (regex_t *) m->s.rhs, buffer, sizeof(buffer));
	    tac_mavis_cond_match_error(session, m, buffer);
	}
	res = !rc;
    }
    if (m->s.token == S_password && !(session->debug & DEBUG_USERINPUT_FLAG))
	name = "<hidden>";
    report(session, LOG_DEBUG, DEBUG_REGEX_FLAG, " %s: '%s' <=> '%s' = %d", hint, m->s.rhs_txt, name, res);
    return res;
}

// cond_class() has the leaf, but tac_script_cond_eval() has no case for it: a defect of the daemon
static int cond_no_path(tac_session *session, struct mavis_cond *m)
{
    report(session, LOG_ERR, ~0, "line %u: condition [%s] %s has no evaluation", m->line, codestring[m->s.token].txt, codestring[m->type].txt);
    session->not_cacheable = BISTATE_YES;
    return tac_script_cond_eval_res(session, m, 0);
}

static int tac_script_cond_eval(tac_session *session, struct mavis_cond *m, enum token level)
{
    int res = 0;
    str_t v_tmp = { 0 };
    str_t *v = &v_tmp;

    if (!m)
	return 0;
    enum cond_class class = cond_class(m);
    if (class == COND_NO_PATH)
	return cond_no_path(session, m);
    if (class == COND_NOT_KEYED)
	session->not_cacheable = BISTATE_YES;
    switch (m->type) {
    case S_exclmark:
	res = !tac_script_cond_eval(session, m->m.e[0], level);
	return tac_script_cond_eval_res(session, m, res);
    case S_and:
	res = -1;
	for (int i = 0; res && i < m->m.n; i++)
	    res = tac_script_cond_eval(session, m->m.e[i], level);
	return tac_script_cond_eval_res(session, m, res);
    case S_or:
	for (int i = 0; !res && i < m->m.n; i++)
	    res = tac_script_cond_eval(session, m->m.e[i], level);
	return tac_script_cond_eval_res(session, m, res);
    case S_aaa_protocol:
	res = ((char *) m->s.rhs == codestring[session->ctx->aaa_protocol].txt);
	if (!res) {
	    size_t len = strlen((char *) m->s.rhs);
	    res = !strncmp((char *) m->s.rhs, codestring[session->ctx->aaa_protocol].txt, len) && codestring[session->ctx->aaa_protocol].txt[len] == '.';
	}
	return tac_script_cond_eval_res(session, m, res);
    case S_address:
	switch (m->s.token) {
	case S_nac:
	case S_client:
	case S_clientaddress:
	    if (session->nac_addr_valid)
		res = v6_contains(&((struct in6_cidr *) (m->s.rhs))->addr, ((struct in6_cidr *) (m->s.rhs))->mask, &session->nac_address);
	    break;
	case S_nas:
	    res = v6_contains(&((struct in6_cidr *) (m->s.rhs))->addr, ((struct in6_cidr *) (m->s.rhs))->mask, &session->ctx->device_addr);
	    break;
	default:
	    return cond_no_path(session, m);
	}
	return tac_script_cond_eval_res(session, m, res);
    case S_host:
	for (tac_host * h = session->host; !res && h; h = h->parent)
	    res = (h == (tac_host *) (m->s.rhs));
	return tac_script_cond_eval_res(session, m, res);
    case S_net:
	if (m->s.token == S_nas) {
	    tac_net *net = (tac_net *) (m->s.rhs);
	    struct in6_addr addr = session->ctx->device_addr;
	    check_aggregate(session->ctx->realm, &addr, S_net);
	    res = radix_lookup(net->nettree, &addr, NULL) ? -1 : 0;
	} else if (m->s.token != S_nac && m->s.token != S_client && m->s.token != S_clientname)
	    return cond_no_path(session, m);
	else if (session->nac_addr_valid) {
	    tac_net *net = (tac_net *) (m->s.rhs);
	    struct in6_addr addr = session->nac_address;
	    check_aggregate(session->ctx->realm, &addr, S_net);
	    res = radix_lookup(net->nettree, &addr, NULL) ? -1 : 0;
	}
	return tac_script_cond_eval_res(session, m, res);
    case S_time:
	res = eval_timespec((struct mavis_timespec *) m->s.rhs, NULL);
	return tac_script_cond_eval_res(session, m, res);
    case S_false:
	return tac_script_cond_eval_res(session, m, 0);
    case S_member:
	if (session->user)
	    res = tac_group_check(m->s.rhs, session->user->groups, NULL);
	return tac_script_cond_eval_res(session, m, res);
    case S_devicetag:
	if (m->s.rhs_token == S_string)
	    for (tac_host * h = session->host; !res && h; h = h->parent)
		res = tac_tag_check(session, m->s.rhs, h->tags);
	else if (m->s.rhs_token == S_devicetag)
	    res = -1;
	else if (m->s.rhs_token == S_usertag && session && session->user)
	    res = tac_tag_list_check(session, session->host, session->user);
	return tac_script_cond_eval_res(session, m, res);
    case S_usertag:
	if (session && session->user) {
	    if (m->s.rhs_token == S_string)
		res = tac_tag_check(session, m->s.rhs, session->user->tags);
	    else if (m->s.rhs_token == S_usertag)
		res = -1;
	    else if (m->s.rhs_token == S_devicetag)
		res = tac_tag_list_check(session, session->host, session->user);
	}
	return tac_script_cond_eval_res(session, m, res);
    case S_acl:
	res = S_permit == eval_tac_acl(session, (struct tac_acl *) m->s.rhs, level);
	return tac_script_cond_eval_res(session, m, res);
    case S_realm:
	for (tac_realm * r = session->ctx->realm; !res && r; r = r->parent)
	    res = (r == (tac_realm *) m->s.rhs);
	return tac_script_cond_eval_res(session, m, res);
    case S_radius:
	{
	    // numeric attributes only, the others are S_equal or a regex
	    struct rad_dict_attr *attr = (struct rad_dict_attr *) m->s.lhs;
	    u_int i;
	    u_int id = (u_int) (uintptr_t) m->s.rhs;
	    if (session->radius_data)
		res = !rad_get(session->radius_data->pak_in, session->mem, attr->dict->id, attr->id, attr->type, &i, NULL) && (i == id);
	    return tac_script_cond_eval_res(session, m, res);
	}
    case S_equal:
    case S_regex:
    case S_slash:
	switch (m->s.token) {
	case S_authen_action:
	    if (session->authen_action)
		v = session->authen_action;
	    break;
	case S_authen_type:
	    if (session->radius_data && session->radius_data && session->radius_data->type)
		v = &codestring[session->radius_data->type];
	    else if (session->authen_type)
		v = session->authen_type;
	    break;
	case S_authen_service:
	    if (session->authen_service)
		v = session->authen_service;
	    break;
	case S_authen_method:
	    if (session->authen_method)
		v = session->authen_method;
	    break;
	case S_privlvl:
	    v = eval_log_format_privlvl(session, NULL, NULL);
	    break;
	case S_vrf:
	    v = &session->ctx->vrf;
	    break;
#if defined(WITH_SSL)
	case S_tls_conn_version:	// connection fields: from the context, also in an EAP session
	    if (session->ctx->tls_data)
		v = &session->ctx->tls_data->tls_conn_version;
	    break;
	case S_tls_conn_cipher:
	    if (session->ctx->tls_data)
		v = &session->ctx->tls_data->tls_conn_cipher;
	    break;
	case S_tls_peer_cert_issuer:
	    if (session->ctx->tls_data)
		v = &session->ctx->tls_data->tls_peer_cert_issuer;
	    break;
	case S_tls_peer_cert_subject:
	    if (session->ctx->tls_data)
		v = &session->ctx->tls_data->tls_peer_cert_subject;
	    break;
	case S_tls_client_cert_issuer:
	    if (session->tls_data)
		v = &session->tls_data->tls_peer_cert_issuer;
	    break;
	case S_tls_client_cert_subject:
	    if (session->tls_data)
		v = &session->tls_data->tls_peer_cert_subject;
	    break;
	case S_tls_conn_cipher_strength:
	    if (session->ctx->tls_data)
		v = &session->ctx->tls_data->tls_conn_cipher_strength;
	    break;
	case S_tls_peer_cn:
	    if (session->ctx->tls_data)
		v = &session->ctx->tls_data->tls_peer_cn;
	    break;
	case S_tls_client_cn:
	    if (session->tls_data)
		v = &session->tls_data->tls_peer_cn;
	    break;
	case S_tls_psk_identity:
	    if (session->ctx->tls_data)
		v = &session->ctx->tls_data->tls_psk_identity;
	    break;
#endif
	case S_conn_protocol:
	    v = &codestring[session->ctx->udp ? S_udp : S_tcp];
	    break;
	case S_conn_transport:
	    if (session->ctx->udp) {
#ifdef WITH_SSL
		if (session->ctx->tls)
		    v = &codestring[S_dtls];
		else
#endif
		    v = &codestring[S_udp];
	    } else {
#ifdef WITH_SSL
		if (session->ctx->tls)
		    v = &codestring[S_tls];
		else
#endif
		    v = &codestring[S_tcp];
	    }
	    break;
	case S_context:
	    v->txt = tac_script_get_exec_context(session);
	    break;
	case S_cmd:
	    v = &session->cmdline;
	    break;
	case S_nac:
	case S_client:
	case S_clientaddress:
	    v = &session->nac_addr_ascii;
	    break;
	case S_nas:
	case S_device:
	case S_deviceaddress:
	    v = &session->ctx->device_addr_ascii;
	    break;
	case S_aaa_protocol:
	    v = &codestring[session->ctx->aaa_protocol];
	    break;
	case S_clientdns:
	case S_nacname:
	    if (session->nac_dns_name.txt && *session->nac_dns_name.txt)
		v = &session->nac_dns_name;
	    break;
	case S_devicedns:
	case S_nasname:
	    if (session->ctx->device_dns_name.txt && *session->ctx->device_dns_name.txt)
		v = &session->ctx->device_dns_name;
	    break;
	case S_deviceport:
	case S_port:
	    v = &session->port;
	    break;
	case S_type:
	    v = session->type;
	    break;
	case S_endpoint:
	    if (session->is_callcheck)
		v = &session->username;
	    break;
	case S_user:
	    v = &session->username;
	    break;
	case S_user_original:
	    v = &session->username_orig;
	    break;
	case S_password:
	    v->txt = session->password_new ? session->password_new : session->password;
	    break;
	case S_service:
	    v = &session->service;
	    break;
	case S_protocol:
	    v = &session->protocol;
	    break;
	case S_dn:
	    if (session->user && session->user->avc && session->user->avc->arr[AV_A_DN])
		v->txt = session->user->avc->arr[AV_A_DN];
	    break;
	case S_identity_source:
	    if (session->user && session->user->avc && session->user->avc->arr[AV_A_IDENTITY_SOURCE])
		v->txt = session->user->avc->arr[AV_A_IDENTITY_SOURCE];
	    break;
	case S_server_name:
	    v = &config.hostname;
	    break;
	case S_server_port:
	    v = &session->ctx->server_port_ascii;
	    break;
	case S_server_address:
	    v = &session->ctx->server_addr_ascii;
	    break;
	case S_string:
	    session->eval_log_full = 1;
	    v->txt = eval_log_format(session, session->ctx, NULL, (struct log_item *) m->s.lhs, io_now.tv_sec, &v->len);
	    session->eval_log_full = 0;
	    break;
	case S_member:
	    if (session->user)
		res = tac_group_regex_check(session, m, session->user->groups, NULL);
	    return tac_script_cond_eval_res(session, m, res);
	case S_devicetag:
	    for (tac_host * h = session->host; !res && h; h = h->parent)
		res = tac_tag_regex_check(session, m, h->tags);
	    return tac_script_cond_eval_res(session, m, res);
	case S_usertag:
	    if (session->user)
		res = tac_tag_regex_check(session, m, session->user->tags);
	    return tac_script_cond_eval_res(session, m, res);
	case S_devicename:
	case S_host:
	    for (tac_host * h = session->host; !res && h; h = h->parent)
		res = tac_mavis_cond_compare(session, m, h->name.txt, h->name.len);
	    return tac_script_cond_eval_res(session, m, res);
	case S_realm:
	    for (tac_realm * r = session->ctx->realm; !res && r; r = r->parent)
		res = tac_mavis_cond_compare(session, m, r->name.txt, r->name.len);
	    return tac_script_cond_eval_res(session, m, res);
	case S_memberof:
	    if (session->user && session->user->avc && session->user->avc->arr[AV_A_MEMBEROF]) {
		// mavis.c refuses a malformed list; this one place must not take a part of one as "no match"
		if (av_list_check(session->user->avc->arr[AV_A_MEMBEROF], 1)) {
		    report(DEBACL, " memberof attribute '%s' is malformed", session->user->avc->arr[AV_A_MEMBEROF]);
		    session->bad_backend_data = 1;
		    return tac_script_cond_eval_res(session, m, 0);
		}
		char *buf = Xstrdup(session->user->avc->arr[AV_A_MEMBEROF]), *list = buf, *v;
		while (!res && av_list_next(&list, &v, NULL) > 0)
		    res = tac_mavis_cond_compare(session, m, v, strlen(v));
		free(buf);
		return tac_script_cond_eval_res(session, m, res);
	    }
	    return 0;
	case S_radius:
	    if (session->radius_data) {
		struct rad_dict_attr *attr = (struct rad_dict_attr *) m->s.lhs;
		if (attr->type == S_ipv4addr || attr->type == S_ipaddr || attr->type == S_address) {
		    char buf[256];
		    sockaddr_union from = { 0 };
		    from.sin.sin_family = AF_INET;
		    if (!rad_get(session->radius_data->pak_in, session->mem, attr->dict->id, attr->id, attr->type, &from.sin.sin_addr, NULL)
			&& su_ntoa(&from, buf, sizeof(buf)))
			v->txt = mem_strdup(session->mem, buf);
		} else if (attr->type == S_ipv6addr) {
		    char buf[256];
		    sockaddr_union from = { 0 };
		    from.sin.sin_family = AF_INET6;
		    if (!rad_get(session->radius_data->pak_in, session->mem, attr->dict->id, attr->id, S_ipv6addr, &from.sin6.sin6_addr, NULL)
			&& su_ntoa(&from, buf, sizeof(buf)))
			v->txt = mem_strdup(session->mem, buf);
		} else if (attr->type == S_string_keyword && !rad_get(session->radius_data->pak_in, session->mem, attr->dict->id, attr->id,
								    S_string_keyword, &v->txt, &v->len)
			 && !str_set(v, v->txt, v->len)->len)	// the text before a NUL, as for TACACS+ values; empty is missing
		    v->txt = NULL;
	    }
	    break;
	case S_arg:
	    if (session->argp) {
		u_char *arg_len = session->arg_len;
		u_char *argp = session->argp;
		for (u_char arg_cnt = session->arg_cnt; arg_cnt; arg_cnt--, arg_len++) {
		    size_t len = strlen(m->s.lhs);
		    size_t l;
		    char *s = (char *) argp;
		    l = (size_t) *arg_len;
		    if ((l > len) && !strncmp(s, m->s.lhs, len)
			&& (*(argp + len) == '=' || *(argp + len) == '*')) {
			v->txt = mem_strndup(session->mem, argp + len + 1, l - len - 1);
			break;
		    }
		    argp += (size_t) *arg_len;
		}
	    }
	    break;
	default:
	    return cond_no_path(session, m);
	}
	if (!v || !v->txt)
	    return 0;
	if (!v->len)
	    v->len = strlen(v->txt);
	res = tac_mavis_cond_compare(session, m, v->txt, v->len);
	return tac_script_cond_eval_res(session, m, res);
    default:
	return cond_no_path(session, m);
    }
}

#ifdef WITH_PCRE2
int tac_rewrite_user(tac_session *, tac_rewrite *);
#endif

struct rad_dict_attr;

union rad_action_union {
    u_int u;
    u_char ipv4[4];
    u_char ipv6[16];
    char *s;
};

struct rad_action {
    struct rad_dict_attr *attr;
    union rad_action_union u;
    struct log_item *li;	// overrides u if set
    unsigned int tag;
    struct tac_action *next;
};

#ifdef WITH_SSL
/*
 * True when this authorization runs for an EAP reply. Profile attributes
 * that an EAP reply strips must not consume the room that EAP-Message,
 * State and Proxy-State need; an authorization attribute that still does
 * not fit must fail the authorization instead of producing an
 * Access-Accept without it.
 */
static int rad_eap_request(tac_session *session)
{
    return session->ctx && session->ctx->realm &&
	   session->ctx->realm->eap == TRISTATE_YES &&
	   session->radius_data && session->radius_data->pak_in &&
	   eap_has_message(session->radius_data->pak_in);
}
#endif

// a set clause that the reply does not use; the caller checks it before autonumber_attr()
static int rad_attr_ignored(tac_session *session, struct rad_action *a)
{
    if (!session->radius_data || !a->attr->dict || a->attr->dict->id != -1)
	return 0;
    // a reply has only the Proxy-State of the request (RFC 2865 5.33)
    if (a->attr->id == RADIUS_A_PROXY_STATE)
	return 1;
#ifdef WITH_SSL
    /* These attributes are removed by rad_strip_eap_reply() (or replaced
       by the EAP reply writer), so adding them only wastes room and can
       crowd out an authorization attribute that follows. */
    if (rad_eap_request(session) &&
	(a->attr->id == RADIUS_A_REPLY_MESSAGE ||
	 a->attr->id == RADIUS_A_EAP_MESSAGE ||
	 a->attr->id == RADIUS_A_STATE ||
	 a->attr->id == RADIUS_A_MESSAGE_AUTHENTICATOR))
	return 1;
#endif
    return 0;
}

static void rad_attr_add(tac_session *session, struct rad_action *a, union rad_action_union *u, char *code, unsigned int line)
{
    if (!session->radius_data)
	return;

    size_t data_len = session->radius_data->data_len;
    size_t data_len_orig = data_len;
    u_char *data = session->radius_data->data + data_len;
    u_char *data_orig = data;
    /* Reserve the 20-byte RADIUS header and the Message-Authenticator bytes
       new_rad_pak() adds for this context (none for RADIUS/1.1), so the
       final packet stays within the 4096-byte RADIUS limit. data_end is one
       past the last attribute byte, so an attribute ending exactly there
       still fits. */
    u_char *data_end = session->radius_data->data + sizeof(session->radius_data->data) - RADIUS_HDR_SIZE - rad_ma_reserve(session);

    size_t tag_len = 0;
    u_int tag_val;
    void *val = NULL;
    size_t val_len = 0;
    switch (a->attr->type) {
    case S_string_keyword:
	val = u->s;
	val_len = strlen(u->s);
	if (a->tag)
	    tag_len = 1;
	break;
    case S_time:
	val = &u->u;
	val_len = 4;
	break;
    case S_enum:
    case S_integer:
	val_len = 4;
	if (a->tag) {
	    tag_val = ntohl(u->u);
	    tag_val &= 0xffffff;
	    tag_val |= (((u_int) a->tag) << 24);
	    tag_val = ntohl(tag_val);
	    val = &tag_val;
	} else
	    val = &u->u;
	break;
    case S_address:
    case S_ipaddr:
    case S_ipv4addr:
	val = &u->ipv4;
	val_len = 4;
	break;
    case S_ipv6addr:
	val = &u->ipv6;
	val_len = 16;
	break;
    default:			// octets or vsa: a profile value is text
	report(session, LOG_ERR, ~0, "user %s: RADIUS attribute %s has type %s, which a profile cannot set", session->username.txt,
	       a->attr->name.txt, codestring[a->attr->type].txt);
	session->radius_data->attr_dropped = 1;
	return;
    }
    struct rad_dict *dict = a->attr->dict;
    int len = dict->type_width + dict->length_width + val_len + tag_len;
    if (a->attr->dict->id > -1)
	len += 6;
    if (data + len > data_end || len > 255) {
	// rad_send_authen_reply() then sends an Access-Reject
	report(session, LOG_ERR, ~0, "user %s: RADIUS attribute %s%s%s (%d bytes) does not fit the reply", session->username.txt,
	       dict->id > -1 ? dict->name.txt : "", dict->id > -1 ? ":" : "", a->attr->name.txt, len);
	session->radius_data->attr_dropped = 1;
	return;
    }

    if (dict->id > -1) {
	*data++ = RADIUS_A_VENDOR_SPECIFIC;
	*data++ = len;
	data = set_uint(data, a->attr->dict->id, 4);
	data_len += 6;
    }

    data = set_uint(data, a->attr->id, dict->type_width);
    data = set_uint(data, dict->type_width + dict->length_width + val_len + tag_len, dict->length_width);
    if (tag_len)
	*data++ = a->tag;
    data_len += dict->type_width + dict->length_width + tag_len;
    memcpy(data, val, val_len);
    data += val_len;
    data_len += val_len;
    session->radius_data->data_len = data_len;

    char *buf = NULL;
    size_t buf_len = 0;
    rad_attr_val_dump(session->mem, data_orig, data_len - data_len_orig, &buf, &buf_len, NULL, NULL, 0);
    report_escaped(DEBACL, " line %u: [%s] set '%s'", line, code, buf ? buf : "<empty>");	// rad_attr_val_dump() escapes the values
}

int rad_attr_add_dacl(tac_session *session, struct rad_dacl *dacl, uint32_t *i)
{
    size_t proxy_len;
    if (!dacl || !session->radius_data || !rad_echo_proxy_state_len(session, RADIUS_CODE_ACCESS_CHALLENGE, &proxy_len))
	return -1;

    // the header, the Message-Authenticator and the Proxy-State that rad_send_authen_reply() echoes
    size_t reserve = RADIUS_HDR_SIZE + rad_ma_reserve(session) + proxy_len;
    u_char *data = session->radius_data->data + session->radius_data->data_len;
    size_t room = 0;
    if (session->radius_data->data_len + reserve <= sizeof(session->radius_data->data))
	room = sizeof(session->radius_data->data) - session->radius_data->data_len - reserve;
    uint32_t first = *i;

    // add_dacl() refuses an entry that does not fit in one AV pair
    while (*i < dacl->nace) {
	char dbuf[32];
	int dlen = snprintf(dbuf, sizeof(dbuf), "#%u=", (*i) + 1);
	size_t need = 8 + dacl->prefix.len + dlen + dacl->ace[*i].iov_len;
	if (need + (*i + 1 < dacl->nace ? 6 /* State */ : 0) > room)
	    break;
	room -= need;
	*data++ = RADIUS_A_VENDOR_SPECIFIC;
	u_char *len = data++;
	*data++ = (RADIUS_VID_CISCO >> 24);
	*data++ = (RADIUS_VID_CISCO >> 16) & 0xff;
	*data++ = (RADIUS_VID_CISCO >> 8) & 0xff;
	*data++ = (RADIUS_VID_CISCO) & 0xff;
	*len = 6;
	*data++ = RADIUS_A_CISCO_AVPAIR;
	*data = 2 + dacl->prefix.len + dlen + dacl->ace[*i].iov_len;
	*len += *data;
	data++;
	memcpy(data, dacl->prefix.txt, dacl->prefix.len);
	data += dacl->prefix.len;
	memcpy(data, dbuf, dlen);
	data += dlen;
	memcpy(data, dacl->ace[*i].iov_base, dacl->ace[*i].iov_len);
	data += dacl->ace[*i].iov_len;
	(*i)++;
    }
    if (*i == first && *i < dacl->nace) {
	report(session, LOG_ERR, ~0, "dacl %s: entry %u does not fit the reply", dacl->key.name.txt, *i + 1);
	return -1;
    }
    if (*i < dacl->nace) {
	uint32_t u = htonl(*i);
	*data++ = RADIUS_A_STATE;
	*data++ = 6;
	memcpy(data, &u, sizeof(uint32_t));
	data += 4;
    }
    session->radius_data->data_len = data - session->radius_data->data;
    return 0;
}


enum token tac_script_eval_r(tac_session *session, struct mavis_action *m, enum token level)
{
    // possible level values: S_host, S_user, S_profile, S_ruleset, S_realm

    if (!session)
	return S_unknown;
    // a loop over the list, not a recursion: the list can be long
  next:
    if (!m)
	return S_unknown;
    if (session->eval_prompt_only)
	switch (m->code) {
	case S_return:
	case S_permit:
	case S_deny:
	case S_if:
	case S_acl:
	case S_PASSWORD:
	    break;
	default:
	    m = m->n;
	    goto next;
	}
    enum token r;
    if (level == S_ruleset && action_not_cached(m))
	session->not_cacheable = BISTATE_YES;
    switch (m->code) {
    case S_return:
    case S_permit:
    case S_deny:
	report(DEBACL, " line %u: [%s]", m->line, codestring[m->code].txt);
	return m->code;
    case S_context:
	tac_script_set_exec_context(session, m->b.v);
	report(DEBACL, " line %u: [%s] '%s'", m->line, codestring[m->code].txt, m->b.v);
	break;
    case S_PASSWORD:
	// Only the prompt pass applies this, after authentication it's too late anyway.
	if (session->eval_prompt_only) {
	    session->password_prompt = m->b.v;
	    report(DEBACL, " line %u: [%s] '%s'", m->line, codestring[m->code].txt, m->b.v);
	}
	break;
    case S_message:
	str_set(&session->message, eval_log_format(session, session->ctx, NULL, (struct log_item *) m->b.v, io_now.tv_sec, &session->message.len), 0);
	report(DEBACL, " line %u: [%s] '%s'", m->line, codestring[m->code].txt, session->message.txt ? session->message.txt : "");
	break;
    case S_motd:
	session->motd_banner = (struct log_item *) m->b.v;
	report(DEBACL, " line %u: [%s]", m->line, codestring[m->code].txt);
	break;
#ifdef WITH_PCRE2
    case S_rewrite:{
	    str_t username = session->username;
	    int rewritten = session->username_rewritten;
	    if (tac_rewrite_user(session, (tac_rewrite *) m->b.v)) {
		report(DEBACL, " line %u: [%s] failed, deny", m->line, codestring[m->code].txt);
		return S_deny;
	    }
	    // a hit sets user.original again (username_orig_set), but not a new user name or the rewrite flag
	    if (level == S_ruleset && (rewritten != session->username_rewritten || username.len != session->username.len
				       || memcmp(username.txt, session->username.txt, username.len)))
		session->not_cacheable = BISTATE_YES;
	    report(DEBACL, " line %u: [%s]", m->line, codestring[m->code].txt);
	    break;
	}
#endif
    case S_label:
	str_set(&session->label, eval_log_format(session, session->ctx, NULL, (struct log_item *) m->b.v, io_now.tv_sec, &session->label.len), 0);
	report(DEBACL, " line %u: [%s] '%s'", m->line, codestring[m->code].txt, session->label.txt ? session->label.txt : "");
	break;
    case S_custom_0:
    case S_custom_1:
    case S_custom_2:
    case S_custom_3:
	session->mavis_custom_attr[m->code - S_custom_0] = m->b.v;
	report(DEBACL, " line %u: [%s] '%s'", m->line, codestring[m->code].txt, m->b.v ? m->b.v : "");
	break;
    case S_profile:
	if (level != S_ruleset)
	    report(DEBACL, " line %u: '%s' will be ignored here.", m->line, codestring[m->code].txt);
	else
	    session->profile = (tac_profile *) (m->b.v);
	report(DEBACL, " line %u: [%s] '%s'",
	       m->line, codestring[m->code].txt, (session->profile && session->profile->name.txt) ? session->profile->name.txt : "");
	break;
    case S_attr:
	if (level != S_profile && level != S_user)
	    report(DEBACL, " line %u: '%s' will be ignored here.", m->line, codestring[m->code].txt);
	else
	    session->attr_dflt = (enum token) (long) (m->b.v);
	report(DEBACL, " line %u: [%s] '%s'", m->line, codestring[m->code].txt, codestring[session->attr_dflt].txt);
	break;
    case S_radius:
	if (level != S_profile && level != S_user)
	    report(DEBACL, " line %u: '%s' will be ignored here.", m->line, codestring[m->code].txt);
	else if (!rad_attr_ignored(session, (struct rad_action *) m->b.v)) {
	    struct rad_action *a = (struct rad_action *) m->b.v;
	    union rad_action_union u;
	    memcpy(&u, &a->u, sizeof(u));
	    if (a->li) {
		char *s = eval_log_format(session, session->ctx, NULL, a->li, io_now.tv_sec, NULL);
		switch (a->attr->type) {
		case S_time:
		case S_integer:
		case S_enum:
		    u.u = 0;
		    sscanf(s, "%u", &u.u);
		    u.u = htonl(u.u);
		    break;
		case S_address:
		case S_ipaddr:
		case S_ipv4addr:
		    inet_pton(AF_INET, s, &u.ipv4);
		    break;
		case S_ipv6addr:
		    inet_pton(AF_INET6, s, &u.ipv6);
		    break;
		case S_string_keyword:
		    u.s = autonumber_attr(session, s, strlen(s));
		    if (!u.s)
			u.s = s;
		    break;
		default:	// unsupported type
		    break;
		}
	    }
	    rad_attr_add(session, a, &u, codestring[m->code].txt, m->line);
	    break;
	}
    case S_add:
    case S_set:
    case S_optional:
	if (level != S_profile && level != S_user)
	    report(DEBACL, " line %u: '%s' will be ignored here.", m->line, codestring[m->code].txt);
	else if (session->author_data) {
	    session->eval_log_raw = 1;
	    size_t v_len = 0;
	    char *v = eval_log_format(session, session->ctx, NULL, (struct log_item *) m->b.v, io_now.tv_sec, &v_len);
	    session->eval_log_raw = 0;
	    if (m->code == S_set)
		attr_add(session, &session->author_data->attrs_m, &session->author_data->cnt_m, v, v_len);
	    else if (m->code == S_add)
		attr_add(session, &session->author_data->attrs_a, &session->author_data->cnt_a, v, v_len);
	    else		// S_optional
		attr_add(session, &session->author_data->attrs_o, &session->author_data->cnt_o, v, v_len);
	    report(DEBACL, " line %u: [%s] '%s'", m->line, codestring[m->code].txt, v);
	    break;
	}
    case S_mfa:
	if (level != S_profile && level != S_user)
	    report(DEBACL, " line %u: '%s' will be ignored here.", m->line, codestring[m->code].txt);
	else if (session->author_data) {
	    session->want_mfa = (S_permit == eval_tac_acl(session, (struct tac_acl *) m->b.v, level)) ? BISTATE_YES : BISTATE_NO;
	    report(DEBACL, " line %u: [%s] '%d'", m->line, codestring[m->code].txt, session->want_mfa);
	}
	break;
    case S_if:
	if (tac_script_cond_eval(session, m->a.c, level) && !session->bad_backend_data) {
	    r = tac_script_eval_r(session, m->b.a, level);
	    if (r != S_unknown)
		return r;
	} else if (session->bad_backend_data) {
	    report(DEBACL, " line %u: the condition failed, deny", m->line);
	    return S_deny;
	} else if (m->c.a) {
	    report(DEBACL, " line %u: [%s]", m->line, codestring[S_else].txt);
	    r = tac_script_eval_r(session, m->c.a, level);
	    if (r != S_unknown)
		return r;
	}
	break;
    case S_acl:
	r = eval_tac_acl(session, (struct tac_acl *) (m->b.v), level);
	if (r != S_unknown)
	    return r;
	break;
    default:
	return S_unknown;
    }
    m = m->n;
    goto next;
}

struct rad_action *new_rad_action(mem_t *mem, struct rad_dict_attr *attr, u_char tag, union rad_action_union *u, struct log_item *li)
{
    struct rad_action *a = mem_alloc(mem, sizeof(struct rad_action));
    a->attr = attr;
    a->li = li;
    a->tag = tag;
    memcpy(&a->u, u, sizeof(a->u));
    return a;
}

// one statement; a block in braces gives a list, maybe empty
static struct mavis_action *tac_script_statement_parse(struct sym *sym, mem_t *mem, tac_realm *realm, tac_user *user, int depth)
{
    struct mavis_action *m = NULL;
    char *sep = "=";

    switch (sym->code) {
    case S_closebra:
	return m;
    case S_openbra:
	sym_get(sym);
	m = tac_script_parse_r(sym, mem, 1, realm, user, depth + 1);
	parse(sym, S_closebra);
	return m;
    case S_return:
    case S_permit:
    case S_deny:
	m = mavis_action_new(sym, mem);
	break;
    case S_profile:
	m = mavis_action_new(sym, mem);
	parse(sym, S_equal);
	m->b.v = (char *) lookup_profile(sym->buf, realm);
	if (!m->b.v)
	    parse_error(sym, "Profile '%s' not found.", sym->buf);
	sym_get(sym);
	break;
    case S_context:
	m = mavis_action_new(sym, mem);
	parse(sym, S_equal);
	m->b.v = mem_strdup(mem, sym->buf);
	sym_get(sym);
	break;
    case S_message:
	m = mavis_action_new(sym, mem);
	if (sym->code == S_PASSWORD) {
	    m->code = S_PASSWORD;
	    sym_get(sym);
	    parse(sym, S_equal);
	    m->b.v = mem_strdup(mem, sym->buf);
	    sym_get(sym);
	    script_password_prompt = 1;
	    break;
	}
	parse(sym, S_equal);
	m->b.v = (char *) parse_log_format(sym, mem);
	break;
    case S_motd:
	m = mavis_action_new(sym, mem);
	parse(sym, S_banner);
	parse(sym, S_equal);
	m->b.v = (char *) parse_log_format(sym, mem);
	fixup_banner((struct log_item **) &m->b.v);
	break;
#ifdef WITH_PCRE2
    case S_rewrite:
	m = mavis_action_new(sym, mem);
	parse(sym, S_user);
	parse(sym, S_equal);
	m->b.v = (char *) lookup_rewrite(sym->buf, realm);
	if (!m->b.v)
	    parse_error(sym, "Rewrite '%s' not found.", sym->buf);
	sym_get(sym);
	break;
#endif
    case S_label:
	m = mavis_action_new(sym, mem);
	parse(sym, S_equal);
	m->b.v = (char *) parse_log_format(sym, mem);
	break;
    case S_attr:
	m = mavis_action_new(sym, mem);
	parse(sym, S_default);
	parse(sym, S_equal);
	m->b.v = (char *) (long) (parse_bool(sym) ? S_permit : S_deny);
	break;
    case S_if:
	m = mavis_action_new(sym, mem);
	m->a.c = tac_script_cond_parse(sym, mem, realm, user);
	m->b.a = tac_script_parse_r(sym, mem, 0, realm, user, depth + 1);
	if (sym->code == S_else) {
	    sym_get(sym);
	    m->c.a = tac_script_parse_r(sym, mem, 0, realm, user, depth + 1);
	}
	break;
    case S_acl:
	m = mavis_action_new(sym, mem);
	m->b.v = (char *) tac_acl_lookup(sym->buf, realm);
	if (!m->b.v)
	    parse_error(sym, "ACL '%s' not found.", sym->buf);
	sym_get(sym);
	break;
    case S_custom_0:
    case S_custom_1:
    case S_custom_2:
    case S_custom_3:
	m = mavis_action_new(sym, mem);
	parse(sym, S_equal);
	m->b.v = mem_strdup(mem, sym->buf);
	sym_get(sym);
	break;
    case S_mavis:
	sym_get(sym);
    case S_mfa:
	m = mavis_action_new(sym, mem);
	switch (sym->code) {
	case S_acl:
	    sym_get(sym);
	    m->b.v = (char *) tac_acl_lookup(sym->buf, realm);
	    if (!m->b.v)
		parse_error(sym, "ACL '%s' not found", sym->buf);
	    sym_get(sym);
	    break;
	case S_equal:
	    sym_get(sym);
	    m->b.v = (char *) tac_acl_lookup(parse_bool(sym) ? "__internal__permit__" : "__internal__deny__", realm);
	    break;
	default:
	    parse_error_expect(sym, S_acl, S_equal, S_unknown);
	}
	break;
    case S_add:
    case S_optional:
	sep = "*";
    case S_set:
	m = mavis_action_new(sym, mem);
	if (sym->code == S_radius) {
	    m->code = sym->code;
	    sym_get(sym);
	    parse(sym, S_leftsquarebra);
	    char *tag_tmp = strrchr(sym->buf, ':');
	    if (tag_tmp) {
		char *t = tag_tmp + 1;
		while (*t && isdigit(*t))
		    t++;
		if (*t)
		    tag_tmp = NULL;
		else
		    *tag_tmp = 0;
	    }
	    struct rad_dict_attr *attr = rad_dict_attr_lookup(sym);
	    u_char tag = 0;
	    if (tag_tmp) {
		int i = atoi(tag_tmp + 1);
		if (i > 0 && i < 32)
		    tag = (u_char) i;
		else
		    parse_error(sym, "RADIUS TAG %s out of range", tag_tmp + 1);
		*tag_tmp = ':';
	    }
	    if (!attr)
		parse_error(sym, "RADIUS attribute %s not recognized", sym->buf);
	    // RFC 2868 has tags for string and integer attributes only
	    if (tag && attr->type != S_string_keyword && attr->type != S_integer && attr->type != S_enum)
		parse_error(sym, "RADIUS attribute %s cannot have a tag", attr->name.txt);
	    sym_get(sym);
	    parse(sym, S_rightsquarebra);
	    parse(sym, S_equal);
	    union rad_action_union u;
	    if (attr->type == S_integer || attr->type == S_time || attr->type == S_enum) {
		u_int v;
		if (attr->val && !isdigit(*sym->buf)) {
		    struct rad_dict_val *val = rad_dict_val_lookup_by_name(attr, sym->buf);
		    if (!val)
			parse_error(sym, "RADIUS value '%s' not found (attribute: %s)", sym->buf, attr->name.txt);
		    v = val->id;
		    sym_get(sym);
		} else
		    v = parse_uint(sym);
		// the tag is the high byte of a tagged integer
		if (tag && v > 0xffffff)
		    parse_error(sym, "RADIUS value %u too large for tagged attribute %s (maximum 16777215)", v, attr->name.txt);
		u.u = htonl(v);
		m->b.v = (void *) new_rad_action(mem, attr, tag, &u, NULL);
	    } else if (attr->type == S_ipv4addr || attr->type == S_ipaddr || attr->type == S_address) {
		if (1 == inet_pton(AF_INET, sym->buf, &u.ipv4)) {
		    m->b.v = (void *) new_rad_action(mem, attr, tag, &u, NULL);
		    sym_get(sym);
		}
	    } else if (attr->type == S_ipv6addr) {
		if (1 == inet_pton(AF_INET6, sym->buf, &u.ipv6)) {
		    m->b.v = (void *) new_rad_action(mem, attr, tag, &u, NULL);
		    sym_get(sym);
		}
	    }
	    if (!m->b.v)
		m->b.v = (void *) new_rad_action(mem, attr, tag, &u, parse_log_format(sym, mem));
	} else {
	    // no new parser for the name: it would replace ${VAR} in text from a backend
	    if (strlen(sym->buf) + strlen(sep) >= sizeof(sym->buf))
		parse_error(sym, "attribute name too long");
	    strcat(sym->buf, sep);
	    struct log_item *li = parse_log_format(sym, mem);
	    m->b.v = (char *) li;
	    parse(sym, S_equal);
	    while (li->next)
		li = li->next;
	    li->next = parse_log_format(sym, mem);
	}
	break;
    default:
	parse_error_expect(sym, S_openbra, S_closebra, S_return, S_permit, S_deny, S_context, S_message, S_motd, S_if,
			   S_profile, S_rewrite, S_add, S_set, S_optional, S_unknown);
    }
    return m;
}

// a section is a list of statements, else one statement; a loop, not a recursion: the list can be long
static struct mavis_action *tac_script_parse_r(struct sym *sym, mem_t *mem, int section, tac_realm *realm, tac_user *user, int depth)
{
    struct mavis_action *m = NULL, **tail = &m;

    if (depth > NEST_DEPTH_MAX)
	parse_error(sym, "Script blocks nested too deeply.");
    do {
	*tail = tac_script_statement_parse(sym, mem, realm, user, depth);
	while (*tail)
	    tail = &(*tail)->n;
    }
    while (section && sym->code != S_closebra && sym->code != S_eof);
    return m;
}

// The user that the backend ACL tests (member, ...) is a configured entry, never a MAVIS answer. A dACL download has none.
static tac_user *backend_acl_user(tac_session *session)
{
    if (session->is_dacl_download)
	return NULL;
    return session->is_callcheck ? find_endpoint(session, NULL) : lookup_configured_user(session);
}

#ifdef WITH_PCRE2
// -1: a rewrite expression stopped with an error, and the request fails
int tac_rewrite_user(tac_session *session, tac_rewrite *rewrite)
{
    if (!session->username.txt)	// a RADIUS request without User-Name
	return 0;
    if (!session->username_orig.txt)
	session->username_orig = session->username;
    if (session->username_rewrite_error)
	return -1;

    if (!session->username_rewritten) {
	tac_rewrite_expr *e = rewrite->expr;

	for (int rc = -1; e && rc < 1; e = e->next) {
	    PCRE2_SPTR replacement = e->replacement;
	    PCRE2_UCHAR outbuf[1024];
	    PCRE2_SIZE outlen = sizeof(outbuf);
	    rc = mypcre2_substitute(e->code, (PCRE2_SPTR) session->username.txt, session->username.len, PCRE2_SUBSTITUTE_EXTENDED, replacement, outbuf, &outlen);
	    report(session, LOG_DEBUG, DEBUG_REGEX_FLAG, "pcre2: '%s' <=> '%s' = %d", e->name, session->username.txt, rc);
	    if (rc < 0) {	// the profile cannot map the name: no backend request and no permit for the session
		PCRE2_UCHAR buffer[256];
		pcre2_get_error_message(rc, buffer, sizeof(buffer));
		report(session, LOG_ERR, ~0, "rewrite '%s': %s, the user name is not rewritten", e->name, (char *) buffer);
		session->bad_backend_data = 1;
		session->username_rewrite_error = 1;
		return -1;
	    }
	    if (rc > 0) {
		str_set(&session->username, mem_strndup(session->mem, outbuf, outlen), outlen);
		session->username_rewritten = strcmp(session->username_orig.txt, session->username.txt) ? 1 : 0;
		if (session->backend_eval)
		    session->user = backend_acl_user(session);
		report(session, LOG_DEBUG, DEBUG_REGEX_FLAG, "pcre2: setting username to '%s'", session->username.txt);
	    }
	}
    }
    return 0;
}
#endif

static tac_group *lookup_group(char *name, tac_realm *r)
{
    tac_group g = {.name.txt = name,.name.len = strlen(name) };

    tac_group *res = NULL;
    for (; r && !res; r = r->parent)
	if (r->groups_by_name)
	    res = RB_lookup(r->groups_by_name, &g);
    return res;
}

static mavis_ctx *lookup_mcx(tac_session *session)
{
    enum token verdict = S_unknown;
    tac_realm *r = session->ctx->realm;
    for (; r; r = r->parent) {
	if (verdict != S_permit && r->mavis_backend_acl)
	    verdict = eval_tac_acl(session, r->mavis_backend_acl, S_realm);
	if (verdict == S_deny)
	    return NULL;
	if (r->mcx && (verdict == S_permit || !r->mavis_backend_acl))
	    return r->mcx;
    }
    return NULL;
}

// The module choice of the session, also "no module": the first call makes it, before the first cache lookup.
mavis_ctx *session_backend(tac_session *session)
{
    if (session->backend_set)
	return session->backend;
    // a call from the backend ACL (${dacl:...}) has no choice yet
    if (session->backend_eval)
	return NULL;
    session->backend_eval = BISTATE_YES;
    tac_user *user = session->user;
    session->user = backend_acl_user(session);
    session->backend = lookup_mcx(session);
    session->user = user;
    session->backend_eval = BISTATE_NO;
    session->backend_set = BISTATE_YES;
    return session->backend;
}

/* add name to tree, return id (globally unique) */
static tac_group *tac_group_new(struct sym *sym, char *name, tac_realm *r)
{
    if (!r->groups_by_name)
	r->groups_by_name = RB_tree_new(compare_name, NULL);

    tac_group *gp, g = {.name.txt = name,.name.len = strlen(name) };
    rb_node_t *rbn = RB_search(r->groups_by_name, &g);
    if (rbn) {
	gp = RB_payload(rbn, tac_group *);
	parse_error(sym, "Group %s already defined at line %u", sym->buf, gp->line);
    }
    gp = calloc(1, sizeof(tac_group));
    str_set(&gp->name, strdup(name), 0);
    RB_insert(r->groups_by_name, gp);

    return gp;
}

// the groups that parse_member_list() added to a realm for unknown names while a back-end answer was parsed
struct backend_group {
    tac_realm *realm;
    tac_group *group;
    struct backend_group *next;
};
static struct backend_group *backend_groups;
static int backend_groups_on;

static void backend_group_added(tac_realm *r, tac_group *g)
{
    if (!backend_groups_on)
	return;
    struct backend_group *b = calloc(1, sizeof(struct backend_group));
    b->realm = r;
    b->group = g;
    b->next = backend_groups;
    backend_groups = b;
}

void backend_groups_begin(void)
{
    backend_groups_on = 1;
}

// keep = 0: remove the groups again, an answer that the daemon refuses must not change the groups of a realm
void backend_groups_end(int keep)
{
    while (backend_groups) {
	struct backend_group *b = backend_groups;
	backend_groups = b->next;
	if (!keep) {
	    RB_delete(b->realm->groups_by_name, RB_search(b->realm->groups_by_name, b->group));
	    free(b->group->name.txt);
	    free(b->group);
	}
	free(b);
    }
    backend_groups_on = 0;
}

/* add id to groups struct */
static int tac_group_add(tac_group *add, tac_groups *g, mem_t *mem, enum token token)
{
    if (g->count == g->allocated) {
	g->allocated += (token == S_endpoint) ? 1 : 16;
	g->groups = (tac_group **) mem_realloc(mem, g->groups, g->allocated * sizeof(tac_group));
    }
    g->groups[g->count] = add;
    g->count++;
    return 0;
}

static int tac_group_check(tac_group *g, tac_groups *gids, tac_group *parent)
{
    if (gids) {
	for (u_int i = 0; i < gids->count; i++) {
	    tac_group *a = gids->groups[i];
	    if ((g == a)
		|| tac_group_check(g, a->groups, a->parent)
		|| (a->parent && (g == a->parent)))
		return -1;
	}
    }
    if (parent)
	return (g == parent) || tac_group_check(g, parent->groups, parent->parent);
    return 0;
}

static int tac_group_regex_check(tac_session *session, struct mavis_cond *m, tac_groups *gids, tac_group *parent)
{
    if (gids) {
	for (u_int i = 0; i < gids->count; i++) {
	    tac_group *a = gids->groups[i];
	    if (tac_mavis_cond_compare(session, m, a->name.txt, a->name.len)
		|| tac_group_regex_check(session, m, a->groups, a->parent)
		|| (a->parent && tac_mavis_cond_compare(session, m, a->parent->name.txt, a->parent->name.len)))
		return -1;
	}
    }
    if (parent)
	return tac_mavis_cond_compare(session, m, parent->name.txt, parent->name.len)
	    || tac_group_regex_check(session, m, parent->groups, parent->parent);
    return 0;
}

/* add id to tags struct */
static void tac_tag_add(tac_tag *add, rb_tree_t *tags)
{
    RB_insert(tags, add);
}

static tac_tag *tac_tag_parse(struct sym *sym)
{
    tac_tag t = {.name.txt = sym->buf,.name.len = strlen(sym->buf) };
    if (!tags_by_name)
	tags_by_name = RB_tree_new(compare_name, NULL);
    tac_tag *tag = RB_lookup(tags_by_name, &t);
    if (!tag) {
	tag = calloc(1, sizeof(tac_tag));
	str_set(&tag->name, strdup(sym->buf), 0);
	RB_insert(tags_by_name, tag);
    }
    sym_get(sym);
    return tag;
}

static int tac_tag_check(tac_session *session, tac_tag *tag, rb_tree_t *tags)
{
    if (!tags)
	return 0;
    if (RB_search(tags, tag)) {
	report(DEBACL, " tag %s matched", tag->name.txt);
	return -1;
    }
    return 0;
}

static int tac_tag_list_check(tac_session *session, tac_host *h, tac_user *u)
{
    if (!u->tags)
	return 0;
    for (; h; h = h->parent) {
	if (!h->tags)
	    continue;
	rb_node_t *rh = RB_first(h->tags);
	rb_node_t *ru = RB_first(u->tags);
	while (rh && ru) {
	    tac_tag *ph = RB_payload(rh, tac_tag *);
	    tac_tag *pu = RB_payload(ru, tac_tag *);
	    if (ph == pu) {
		report(DEBACL, " tag %s matched", ph->name.txt);
		return -1;
	    }
	    if ((uintptr_t) ph < (uintptr_t) pu)
		rh = RB_next(rh);
	    else
		ru = RB_next(ru);
	}
    }
    return 0;
}

static int tac_tag_regex_check(tac_session *session, struct mavis_cond *m, rb_tree_t *tags)
{
    if (!tags)
	return 0;
    for (rb_node_t *rb = RB_first(tags); rb; rb = RB_next(rb)) {
	tac_tag *tag = RB_payload(rb, tac_tag *);
	if (tac_mavis_cond_compare(session, m, tag->name.txt, tag->name.len)) {
	    report(DEBACL, " tag %s matched", tag->name.txt);
	    return -1;
	}
    }
    return 0;
}

#ifdef WITH_SSL
#ifndef OPENSSL_NO_PSK
static str_t *cfg_get_tls_psk(struct context *ctx, char *identity)
{
    char *t = identity;
    // host may have key set:
    if (ctx->host->tls_psk_id && !strcmp(identity, ctx->host->tls_psk_id)
	&& ctx->host->tls_psk_key && ctx->host->tls_psk_key->key.len)
	return &ctx->host->tls_psk_key->key;

    // no key set for host, possibly because host is a parent and/or the NAC has
    // a dynamic IP. Try to map identity to hostname
    while (t) {
	tac_host *h = lookup_host(t, ctx->realm);
	if (h) {
	    complete_host(h);
	    // h == ctx->host: selected by address, or by a first call of a handshake with a HelloRetryRequest
	    if (h->tls_psk_key && h->tls_psk_key->key.len && (h == ctx->host || name_selects_host(ctx, h, ctx->tls_name_check))) {
		ctx->host = h;
		return &h->tls_psk_key->key;
	    }
	}
	t = strchr(t, '.');
	if (t)
	    t++;
    }
    return NULL;
}

#ifndef OPENSSL_IS_BORINGSSL
static int psk_find_session_cb(SSL *ssl, const unsigned char *identity, size_t identity_len, SSL_SESSION **sess)
{
    struct context *ctx = SSL_get_app_data(ssl);
    if (!ctx) {
	report(NULL, LOG_ERR, ~0, "%s:%d SSL_get_app_data: %s", __FILE__, __LINE__, ERR_error_string(ERR_get_error(), NULL));
	return 0;
    }
    if (!identity || !identity_len) {
	report(NULL, LOG_ERR, ~0, "%s:%d identity unset", __FILE__, __LINE__);
	return 0;
    }
    char id[identity_len + 1];
    memcpy(id, identity, identity_len);
    id[identity_len] = 0;

    if (strlen(id) != identity_len) {
	report(NULL, LOG_ERR, ~0, "%s:%d identity length mismatch (got=%lu expected=%lu)", __FILE__, __LINE__, strlen(id), identity_len);
	return 0;
    }

    str_t *key = cfg_get_tls_psk(ctx, id);
    if (!key) {
	char *t = id;
	for (; *t && isprint(*t); t++);
	report(NULL, LOG_ERR, ~0, "%s:%d psk for identity '%s' not found", __FILE__, __LINE__, *t ? "invalid" : id);
	return 0;
    }

    // FIXME Use PSK session file?

    const SSL_CIPHER *cipher = SSL_get_pending_cipher(ssl);	// from the ClientHello and "tls cipher-suites"

    if (!cipher) {
	report(NULL, LOG_ERR, ~0, "%s:%d TLS 1.3 PSK cipher suite selection failed", __FILE__, __LINE__);
	return 0;
    }

    SSL_SESSION *nsession = SSL_SESSION_new();
    if (!nsession) {
	report(NULL, LOG_ERR, ~0, "%s:%d SSL_SESSION_new() failed: %s", __FILE__, __LINE__, ERR_error_string(ERR_get_error(), NULL));
	return 0;
    }

    if (!SSL_SESSION_set1_master_key(nsession, (u_char *) key->txt, key->len)) {
	report(NULL, LOG_ERR, ~0, "%s:%d SSL_SESSION_set1_master_key() failed: %s", __FILE__, __LINE__, ERR_error_string(ERR_get_error(), NULL));
	SSL_SESSION_free(nsession);
	return 0;
    }

    if (!SSL_SESSION_set_cipher(nsession, cipher)) {
	report(NULL, LOG_ERR, ~0, "%s:%d SSL_SESSION_set_cipher() failed: %s", __FILE__, __LINE__, ERR_error_string(ERR_get_error(), NULL));
	SSL_SESSION_free(nsession);
	return 0;
    }

    if (!SSL_SESSION_set_protocol_version(nsession,
#ifdef DTLS1_3_VERSION
					  ctx->udp ? DTLS1_3_VERSION :
#endif
					  TLS1_3_VERSION)) {
	report(NULL, LOG_ERR, ~0, "%s:%d SSL_SESSION_set_protocol_version() failed: %s", __FILE__, __LINE__, ERR_error_string(ERR_get_error(), NULL));
	SSL_SESSION_free(nsession);
	return 0;
    }

    *sess = nsession;

    str_set(&ctx->tls_data->tls_psk_identity, mem_strdup(ctx->mem, id), 0);

    return 1;
}
#endif

static unsigned int psk_server_cb(SSL *ssl, const char *identity, unsigned char *psk, unsigned int max_psk_len)
{
    struct context *ctx = SSL_get_app_data(ssl);
    if (!ctx) {
	report(NULL, LOG_ERR, ~0, "%s:%d io_get_ctx()", __FILE__, __LINE__);
	return 0;
    }

    str_t *key = cfg_get_tls_psk(ctx, (char *) identity);
    if (!key) {
	report(NULL, LOG_ERR, ~0, "%s:%d psk not found", __FILE__, __LINE__);
	return 0;
    }

    if (key->len > max_psk_len) {
	report(NULL, LOG_ERR, ~0, "%s:%d psk key length exceeds maximum", __FILE__, __LINE__);
	return 0;
    }

    memcpy(psk, key->txt, key->len);

    str_set(&ctx->tls_data->tls_psk_identity, mem_strdup(ctx->mem, (char *) identity), 0);

    return key->len;
}
#endif

int ssl_pem_phrase_cb(char *buf, int size, int rwflag __attribute__((unused)), void *userdata)
{
    int i = (int) strlen((char *) userdata);

    if (i >= size) {
	report(NULL, LOG_ERR, ~0, "ssl_pem_phrase_cb");
	return 0;
    }
    memcpy(buf, (char *) userdata, i + 1);
    return i;
}

static int SSLKEYLOGFILE = -1;
static void keylog_cb(const SSL *ssl __attribute__((unused)), const char *line)
{
    if (SSLKEYLOGFILE > -1) {
	struct flock flock = {.l_type = F_WRLCK,.l_whence = SEEK_SET };
	fcntl(SSLKEYLOGFILE, F_SETLK, &flock);

	lseek(SSLKEYLOGFILE, 0, SEEK_END);
	UNUSED_RESULT(Write(SSLKEYLOGFILE, line, strlen(line)));
	UNUSED_RESULT(Write(SSLKEYLOGFILE, "\n", 1));

	struct flock funlock = {.l_type = F_UNLCK,.l_whence = SEEK_SET };
	fcntl(SSLKEYLOGFILE, F_SETLK, &funlock);
    }
}

#define ALPN_RADIUS_1_0 "\012radius/1.0"

static int alpn_has(const u_char *list, size_t list_len, const char *proto, size_t proto_len)
{
    unsigned char *o, ol;
    return SSL_select_next_proto(&o, &ol, (const u_char *) proto, proto_len, list, list_len) == OPENSSL_NPN_NEGOTIATED;
}

// OpenSSL calls it after the version negotiation, also for a resumed session.
static int alpn_cb(SSL *ssl, const unsigned char **out, unsigned char *outlen, const unsigned char *in, unsigned int inlen, void *arg __attribute__((unused)))
{
    struct context *ctx = SSL_get_app_data(ssl);
    ctx->alpn_offered = BISTATE_YES;
    int version = SSL_version(ssl);
    // RFC 9765 3.4: RADIUS/1.1 needs (D)TLS 1.3
    int radius_1_1_ok = (version == TLS1_3_VERSION)
#ifdef DTLS1_3_VERSION
	|| (version == DTLS1_3_VERSION)
#endif
	;
    // RADIUS needs a dictionary, and a listener without "aaa.protocol" or with the RADIUS protocol of this transport
    int radius = rad_dict_initialized() && (ctx->aaa_protocol == S_unknown || ctx->aaa_protocol == (ctx->udp ? S_radius_dtls : S_radius_tls));
    // TACACS+ over TLS (no ALPN protocol; other names of "tls alpn" are for it): TCP without "aaa.protocol" or with tacacs.tls
    int tacacs = !ctx->udp && (ctx->aaa_protocol == S_unknown || ctx->aaa_protocol == S_tacacs_tls);
    int realm_list = ctx->realm->alpn_vec != NULL;
    const u_char *server = realm_list ? ctx->realm->alpn_vec : (const u_char *) ALPN_RADIUS_1_1 ALPN_RADIUS_1_0;
    size_t server_len = realm_list ? ctx->realm->alpn_vec_len : (radius ? sizeof(ALPN_RADIUS_1_1 ALPN_RADIUS_1_0) - 1 : 0);

    // the first protocol of the server list that the client offers
    for (size_t i = 0; i < server_len && i + 1 + server[i] <= server_len; i += 1 + server[i]) {
	int is_1_1 = alpn_has(server + i, 1 + server[i], ALPN_RADIUS_1_1, sizeof(ALPN_RADIUS_1_1) - 1);
	int is_1_0 = alpn_has(server + i, 1 + server[i], ALPN_RADIUS_1_0, sizeof(ALPN_RADIUS_1_0) - 1);
	if (((is_1_1 || is_1_0) ? !radius : !tacacs) || (is_1_1 && !radius_1_1_ok)
	    || SSL_select_next_proto((unsigned char **) out, outlen, server + i, 1 + server[i], in, inlen) != OPENSSL_NPN_NEGOTIATED)
	    continue;
	// RFC 9765 3.3: the highest common RADIUS version
	if (is_1_0 && radius_1_1_ok && alpn_has(server, server_len, ALPN_RADIUS_1_1, sizeof(ALPN_RADIUS_1_1) - 1)
	    && alpn_has(in, inlen, ALPN_RADIUS_1_1, sizeof(ALPN_RADIUS_1_1) - 1)) {
	    *out = (const u_char *) ALPN_RADIUS_1_1 + 1;
	    *outlen = sizeof(ALPN_RADIUS_1_1) - 2;
	}
	ctx->alpn_passed = TRISTATE_YES;
	return SSL_TLSEXT_ERR_OK;
    }

    // RFC 9765 3.3: no common protocol: alert no_application_protocol (120)
    if (realm_list)
	ctx->hint = "ALPN verification";
    else if (radius && alpn_has(in, inlen, ALPN_RADIUS_1_1, sizeof(ALPN_RADIUS_1_1) - 1))
	ctx->hint = "ALPN radius/1.1 needs TLS 1.3";
    else if (tacacs)
	return SSL_TLSEXT_ERR_NOACK;
    else
	ctx->hint = "ALPN without a protocol of the listener";
    ctx->alpn_passed = TRISTATE_NO;
    return SSL_TLSEXT_ERR_ALERT_FATAL;
}

// A TLS setup error ends "-P". A running daemon logs it, and the caller turns off TLS for the realm.
static void tls_setup_error(tac_realm *r, char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    int len = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    char *msg = alloca(len > 0 ? len + 1 : 1);	// a long value, e.g. of "tls ciphers", must not cut off the OpenSSL reason
    va_start(ap, fmt);
    vsnprintf(msg, len > 0 ? len + 1 : 1, fmt, ap);
    va_end(ap);
    report(NULL, LOG_ERR, ~0, "realm %s: %s", r->name.txt, msg);
    if (common_data.parse_only)
	tac_exit(EX_CONFIG);
}

static char *tls_error(void)
{
    char *e = ERR_error_string(ERR_get_error(), NULL);
    ERR_clear_error();		// the other errors of this failure must not show up in the next message
    return e;
}

// The text of a TLS value for a message, on every build.
static const char *tls_location(const char *v)
{
    return text_has_pkcs11_uri(v) ? PKCS11_PREFIX "..." : v;
}

#if OPENSSL_VERSION_NUMBER >= 0x30000000
static int ui_read_pin(UI *ui, UI_STRING *uis) {
    if (UI_get_string_type(uis) == UIT_PROMPT) {
	struct realm *r = (struct realm *) UI_get0_user_data(ui);
	if (r && r->tls_pass) {
	    UI_set_result(ui, uis, r->tls_pass);
	    return 1;
	}
    }
    return 0;
}

#if 0
X509 *load_cert_from_token(const char *pkcs11_uri, UI_METHOD *ui_method, struct realm *r)
{
    OSSL_STORE_CTX *store_ctx = OSSL_STORE_open(pkcs11_uri, ui_method, r, NULL, NULL);
    if (!store_ctx) {
	report(NULL, LOG_ERR, ~0, "%s %d: OSSL_STORE_open(): uri=%s", __func__, __LINE__, pkcs11_uri);
	tac_exit(EX_CONFIG);
    }

    X509 *cert = NULL;
    while (!OSSL_STORE_eof(store_ctx)) {
	OSSL_STORE_INFO *info = OSSL_STORE_load(store_ctx);
	if (!info)
	    continue;

        if (OSSL_STORE_INFO_get_type(info) == OSSL_STORE_INFO_CERT) {
	    cert = OSSL_STORE_INFO_get1_CERT(info);
	    OSSL_STORE_INFO_free(info);
	    break;
        }
	OSSL_STORE_INFO_free(info);
    }

    OSSL_STORE_close(store_ctx);
    if (!cert) {
	report(NULL, LOG_ERR, ~0, "%s %d: Certificate not found", __func__, __LINE__);
	tac_exit(EX_CONFIG);
    }
    return cert;
}
#endif

static STACK_OF(X509) *load_chain_from_token(const char *uri, const char *directive, UI_METHOD *ui_method, struct realm *r)
{
    STACK_OF(X509) *certs = sk_X509_new_null();
    if (!certs) {
	return NULL;
    }

    OSSL_STORE_CTX *store = OSSL_STORE_open(uri, ui_method, r, NULL, NULL);
    if (!store) {		// the message has no URI: it can hold a "pin-value" (RFC 7512)
	report(NULL, LOG_ERR, ~0, "realm %s: %s: OSSL_STORE_open() of the URI: %s", r->name.txt, directive, tls_error());
	sk_X509_free(certs);
	return NULL;
    }

    int logged = 0;
    while (!OSSL_STORE_eof(store)) {
	ERR_clear_error();
	OSSL_STORE_INFO *info = OSSL_STORE_load(store);
	if (!info) {
	    // as in load_key_from_token(): an object that does not load, the next one can be a certificate
	    if (OSSL_STORE_error(store) && !logged) {
		report(NULL, LOG_ERR, ~0, "realm %s: %s: OSSL_STORE_load(): %s", r->name.txt, directive, tls_error());
		logged = 1;
	    }
	    continue;
	}

	if (OSSL_STORE_INFO_get_type(info) == OSSL_STORE_INFO_CERT) {
	    X509 *cert = OSSL_STORE_INFO_get1_CERT(info);
	    if (cert) {
		if (sk_X509_push(certs, cert) <= 0) {
		    X509_free(cert);
		    OSSL_STORE_INFO_free(info);
		    sk_X509_pop_free(certs, X509_free);
		    OSSL_STORE_close(store);
		    return NULL;
		}
	    }
	}

	OSSL_STORE_INFO_free(info);
    }

    OSSL_STORE_close(store);
    ERR_clear_error();		// the errors of the objects after the first one that did not load
    return certs;
}

static EVP_PKEY *load_key_from_token(const char *pkcs11_uri, const char *directive, UI_METHOD *ui_method, struct realm *r) {
    OSSL_STORE_CTX *store_ctx = OSSL_STORE_open(pkcs11_uri, ui_method, r, NULL, NULL);
    if (!store_ctx) {		// the message has no URI: it can hold a "pin-value" (RFC 7512)
	tls_setup_error(r, "%s: OSSL_STORE_open() of the URI: %s", directive, tls_error());
	return NULL;
    }

    EVP_PKEY *pkey = NULL;
    int logged = 0;
    while (!OSSL_STORE_eof(store_ctx)) {
	ERR_clear_error();
	OSSL_STORE_INFO *info = OSSL_STORE_load(store_ctx);
	if (!info) {
	    // e.g. a wrong PIN, or an object that does not decode; the next one can be the key
	    if (OSSL_STORE_error(store_ctx) && !logged) {
		report(NULL, LOG_ERR, ~0, "realm %s: %s: OSSL_STORE_load(): %s", r->name.txt, directive, tls_error());
		logged = 1;
	    }
	    continue;
	}

	if (OSSL_STORE_INFO_get_type(info) == OSSL_STORE_INFO_PKEY) {
	    pkey = OSSL_STORE_INFO_get1_PKEY(info);
	    OSSL_STORE_INFO_free(info);
	    break;
	}
	OSSL_STORE_INFO_free(info);
    }
    OSSL_STORE_close(store_ctx);

    if (!pkey)
	tls_setup_error(r, "%s: key not found", directive);
    return pkey;
}
#endif

// 0, or -1 after a TLS setup error
static int ssl_apply_options(SSL_CTX *ctx, struct realm *r, int use_tls_psk)
{
    if (r->tls_cipher_suites) {
#ifdef TLS1_3_VERSION
	if (!SSL_CTX_set_ciphersuites(ctx, r->tls_cipher_suites)) {
	    tls_setup_error(r, "tls cipher-suites \"%s\": SSL_CTX_set_ciphersuites: %s", tls_location(r->tls_cipher_suites), tls_error());
	    return -1;
	}
#else
	tls_setup_error(r, "tls cipher-suites: TLS 1.3 cipher suites are not supported by this OpenSSL build");
	return -1;
#endif
    }

    if (use_tls_psk && r->tls_psk_dhe_groups && r->tls_psk_key_exchange != S_no_dhe) {
#ifdef SSL_CTRL_SET_GROUPS_LIST
	if (!SSL_CTX_ctrl(ctx, SSL_CTRL_SET_GROUPS_LIST, 0, r->tls_psk_dhe_groups)) {
	    tls_setup_error(r, "tls psk dhe-supported-groups \"%s\": SSL_CTX_set1_groups_list: %s", tls_location(r->tls_psk_dhe_groups),
			    tls_error());
	    return -1;
	}
#else
	tls_setup_error(r, "tls psk dhe-supported-groups: TLS supported groups are not configurable with this OpenSSL build");
	return -1;
#endif
    }

    if (use_tls_psk)
	switch (r->tls_psk_key_exchange) {
	case S_auto:
#ifdef SSL_OP_ALLOW_NO_DHE_KEX
	    SSL_CTX_set_options(ctx, SSL_OP_ALLOW_NO_DHE_KEX);
#endif
	    break;
	case S_unknown:		// the default: psk_dhe_ke only, so a TLS 1.3 PSK session always has forward secrecy
	case S_dhe:
	    break;
	case S_no_dhe:
#if defined(SSL_OP_ALLOW_NO_DHE_KEX) && defined(SSL_OP_PREFER_NO_DHE_KEX)
	    SSL_CTX_set_options(ctx, SSL_OP_ALLOW_NO_DHE_KEX | SSL_OP_PREFER_NO_DHE_KEX);
#else
	    tls_setup_error(r, "tls psk key-exchange: TLS 1.3 PSK without DHE is not supported by this OpenSSL build");
	    return -1;
#endif
	    break;
	default:
	    tls_setup_error(r, "tls psk key-exchange: unsupported mode");
	    return -1;
	}
    return 0;
}

int set_cert_time_check(X509_VERIFY_PARAM *param, const tac_realm *realm)
{
    if (realm->tls_accept_expired == TRISTATE_YES)
	return X509_VERIFY_PARAM_set_flags(param, X509_V_FLAG_NO_CHECK_TIME);
    return X509_VERIFY_PARAM_clear_flags(param, X509_V_FLAG_NO_CHECK_TIME);
}

// RFC 9765 3.3.2 Table 2: a server with version "1.1" only closes for a client without ALPN ("Close-S")
int alpn_radius_1_1_only(tac_realm *r)
{
    if (!r->alpn_vec)
	return 0;
    for (size_t i = 0; i < r->alpn_vec_len && i + 1 + r->alpn_vec[i] <= r->alpn_vec_len; i += 1 + r->alpn_vec[i])
	if (!alpn_has(r->alpn_vec + i, 1 + r->alpn_vec[i], ALPN_RADIUS_1_1, sizeof(ALPN_RADIUS_1_1) - 1))
	    return 0;
    return 1;
}

#ifdef SSL_CLIENT_HELLO_SUCCESS
static int alpn_missing(struct context *ctx, int *al)
{
    if (ctx->alpn_offered == BISTATE_YES || !alpn_radius_1_1_only(ctx->realm))
	return 0;
    ctx->hint = "ALPN radius/1.1 required";
    *al = SSL_AD_NO_APPLICATION_PROTOCOL;
    return -1;
}

#endif

static int sni_cb(SSL *ssl, int *al, void *arg __attribute__((unused)))
{
    struct context *ctx = SSL_get_app_data(ssl);
    const char *servername = SSL_get_servername(ssl, TLSEXT_NAMETYPE_host_name);
    tac_realm *r = servername ? lookup_sni(servername, strlen(servername), ctx->realm, &ctx->tls_data->tls_sni.txt, &ctx->tls_data->tls_sni.len) : NULL;

    if (!r)
	goto fatal;

    ctx->realm = r;		// client_hello_cb() can have set it already
    if (!ctx->udp && SSL_version(ssl) < tls_min_version(ctx, r)) {	// for builds without client_hello_cb()
	ctx->hint = "TLS version";
	*al = SSL_AD_PROTOCOL_VERSION;
	return SSL_TLSEXT_ERR_ALERT_FATAL;
    }
    while (r && !r->tls && !r->tls_failed)	// a realm with a TLS setup error refuses TLS
	r = r->parent;
    SSL_CTX *sni_ctx = r ? (ctx->udp ? r->dtls : r->tls) : NULL;	// the DTLS SSL_CTX has the cookie callbacks
    if (!sni_ctx || !SSL_set_SSL_CTX(ssl, sni_ctx))
	goto fatal;

    // The selected realm can share its listener's SSL_CTX.
    if (!set_cert_time_check(SSL_get0_param(ssl), ctx->realm)) {
	ctx->hint = "TLS certificate time check";
	*al = SSL_AD_INTERNAL_ERROR;
	return SSL_TLSEXT_ERR_ALERT_FATAL;
    }
    ctx->sni_passed = BISTATE_YES;

#ifdef SSL_CLIENT_HELLO_SUCCESS
    if (alpn_missing(ctx, al))
	return SSL_TLSEXT_ERR_ALERT_FATAL;
#endif
    return SSL_TLSEXT_ERR_OK;

  fatal:
    ctx->hint = "SNI verification";
    *al = SSL_AD_UNRECOGNIZED_NAME;
    return SSL_TLSEXT_ERR_ALERT_FATAL;
}

#if !defined(OPENSSL_IS_BORINGSSL) && !defined(LIBRESSL_VERSION_NUMBER)
// OpenSSL selects the version before sni_cb(), so select the SNI realm and apply its minimum here.
static int client_hello_cb(SSL *ssl, int *al, void *arg)
{
    struct context *ctx = SSL_get_app_data(ssl);
    const unsigned char *ext;
    size_t ext_len;

    ctx->alpn_offered =
	SSL_client_hello_get0_ext(ssl, TLSEXT_TYPE_application_layer_protocol_negotiation, &ext, &ext_len) ? BISTATE_YES : BISTATE_NO;
    if (!arg)
	return alpn_missing(ctx, al) ? SSL_CLIENT_HELLO_ERROR : SSL_CLIENT_HELLO_SUCCESS;
    if (ctx->udp || !SSL_client_hello_get0_ext(ssl, TLSEXT_TYPE_server_name, &ext, &ext_len))
	return SSL_CLIENT_HELLO_SUCCESS;
    // RFC 6066 section 3: one host_name entry, as OpenSSL accepts it. sni_cb() refuses the others.
    if (ext_len < 5 || ((size_t) ext[0] << 8 | ext[1]) != ext_len - 2 || ext[2] != TLSEXT_NAMETYPE_host_name
	|| ((size_t) ext[3] << 8 | ext[4]) != ext_len - 5)
	return SSL_CLIENT_HELLO_SUCCESS;
    tac_realm *r = lookup_sni((const char *) ext + 5, ext_len - 5, ctx->realm, &ctx->tls_data->tls_sni.txt, &ctx->tls_data->tls_sni.len);
    if (!r)
	return SSL_CLIENT_HELLO_SUCCESS;
    ctx->realm = r;		// a refused version is logged in this realm
    if (!SSL_set_min_proto_version(ssl, tls_lowest_version(ctx, r))) {
	*al = SSL_AD_INTERNAL_ERROR;
	return SSL_CLIENT_HELLO_ERROR;
    }
    return SSL_CLIENT_HELLO_SUCCESS;
}
#endif

static int add_intermediates_from_pem(SSL_CTX *ctx, const char *pem_path) {
    BIO *bio = BIO_new_file(pem_path, "r");
    if (!bio)
	return -1;

    int count = 0;
    X509 *cert = NULL;

    while ((cert = PEM_read_bio_X509(bio, NULL, NULL, NULL)) != NULL) {
	if (SSL_CTX_add1_chain_cert(ctx, cert) != 1) {
	    X509_free(cert);
	    BIO_free(bio);
	    return -1;
	}
	X509_free(cert);
	count++;
    }
    BIO_free(bio);
    unsigned long e = ERR_peek_last_error();
    if (count > 0 && ERR_GET_LIB(e) == ERR_LIB_PEM && ERR_GET_REASON(e) == PEM_R_NO_START_LINE) {	// the end of the file
	ERR_clear_error();
	return 0;
    }
    return -1;
}

#if !defined(LIBRESSL_VERSION_NUMBER) && !defined(OPENSSL_IS_BORINGSSL) && OPENSSL_VERSION_NUMBER >= 0x10101000L
static int enable_server_record_size_limit(SSL_CTX *);
#endif

// the certificate, the key and the chain of src, for a realm without a certificate of its own
static int use_certificate_of(SSL_CTX *ctx, SSL_CTX *src)
{
    X509 *cert = SSL_CTX_get0_certificate(src);
    EVP_PKEY *key = SSL_CTX_get0_privatekey(src);
    STACK_OF(X509) *chain = NULL;
    if (!cert || !key || SSL_CTX_use_certificate(ctx, cert) != 1 || SSL_CTX_use_PrivateKey(ctx, key) != 1
	|| !SSL_CTX_get0_chain_certs(src, &chain) || (chain && !SSL_CTX_set1_chain(ctx, chain)))
	return 0;
#ifdef SSL_CTX_set1_chain_cert_store
    // without a chain, OpenSSL builds it at the handshake from the store of src, not from the CAs of this realm
    return SSL_CTX_set1_chain_cert_store(ctx, SSL_CTX_get_cert_store(src));
#else
    return 1;
#endif
}

static SSL_CTX *ssl_init(struct realm *r, int dtls, int use_tls_psk)
{
#define TLS_FAIL(...) do { tls_setup_error(r, __VA_ARGS__); goto fail; } while (0)
#if OPENSSL_VERSION_NUMBER >= 0x30000000
    UI_METHOD *ui_method = NULL;
    EVP_PKEY *pkey = NULL;
    STACK_OF(X509) *certs = NULL;
#endif
    u_int debug_old = common_data.debug;
    if (common_data.parse_only)
	common_data.debug |= DEBUG_PARSE_FLAG;

    ERR_clear_error();		// older errors, e.g. of OSSL_PROVIDER_load() of the "legacy" provider in main()
    SSL_CTX *ctx = SSL_CTX_new(dtls ? DTLS_server_method() : TLS_server_method());
    if (!ctx) {
	report(NULL, LOG_ERR, ~0, "%s %d: SSL_CTX_new: %s", __func__, __LINE__, ERR_error_string(ERR_get_error(), NULL));
	tac_exit(EX_OSERR);
    }
#ifdef SSL_OP_CLEANSE_PLAINTEXT
    SSL_CTX_set_options(ctx, SSL_OP_CLEANSE_PLAINTEXT);	// OpenSSL erases the plaintext of each record after the read
#endif
    SSL_CTX_set_security_level(ctx, 2); // disables SHA-1; before the cipher list, which can set "@SECLEVEL"
    if (r->tls_ciphers && !SSL_CTX_set_cipher_list(ctx, r->tls_ciphers))
	TLS_FAIL("tls ciphers \"%s\": SSL_CTX_set_cipher_list: %s", tls_location(r->tls_ciphers), tls_error());
    if (ssl_apply_options(ctx, r, use_tls_psk))
	goto fail;

#if OPENSSL_VERSION_NUMBER >= 0x30000000
    int have_pkcs11_cert = is_pkcs11_uri(r->tls_cert);
    int have_pkcs11_cert_chain = is_pkcs11_uri(r->tls_cert_chain);
    int have_pkcs11_key = is_pkcs11_uri(r->tls_key);
    int have_pkcs11_ca = is_pkcs11_uri(r->tls_cafile);
    int have_pkcs11 = !use_tls_psk && (have_pkcs11_cert || have_pkcs11_cert_chain || have_pkcs11_key || have_pkcs11_ca);	// a PSK context loads no certificate
    if (have_pkcs11 && !ossl_pkcs11) {
        ossl_pkcs11 = OSSL_PROVIDER_load(NULL, "pkcs11");
        if (!ossl_pkcs11)
	    TLS_FAIL("OSSL_PROVIDER_load() failed to load pkcs11: %s", tls_error());
    }
    if (have_pkcs11 && !r->tls_pass)
	TLS_FAIL("a \"pkcs11:\" URI needs the PIN in \"tls passphrase\"");
    if (have_pkcs11) {
	ui_method = UI_create_method("pkcs#11"); // name has no relevance
	UI_method_set_reader(ui_method, ui_read_pin);
    }
#endif
    if (r->tls_pass) {	// for PEM files, also next to a "pkcs11:" URI
	SSL_CTX_set_default_passwd_cb(ctx, ssl_pem_phrase_cb);
	SSL_CTX_set_default_passwd_cb_userdata(ctx, r->tls_pass);
    }
#ifndef OPENSSL_NO_PSK
    if (use_tls_psk) {
	if (r->tls_psk_hint && !SSL_CTX_use_psk_identity_hint(ctx, r->tls_psk_hint))
	    TLS_FAIL("tls psk hint: SSL_CTX_use_psk_identity_hint: %s", tls_error());
    } else
#endif
    {
	// CA
#if OPENSSL_VERSION_NUMBER >= 0x30000000
	if (have_pkcs11_ca) {
	    certs = load_chain_from_token(r->tls_cafile, "tls ca-file", ui_method, r);
	    int num_certs = 0;
	    if (certs)
		num_certs = sk_X509_num(certs);
	    if (!num_certs)
		TLS_FAIL("tls ca-file: no CA certificate from the URI");
	    X509_STORE *store = SSL_CTX_get_cert_store(ctx);
	    for (int i = 0; i < num_certs; i++) {
		X509 *ca = sk_X509_value(certs, i);
		if (ca) {
		    if (X509_STORE_add_cert(store, ca) != 1)	// a duplicate returns 1
			TLS_FAIL("tls ca-file: X509_STORE_add_cert: %s", tls_error());
		    SSL_CTX_add_client_CA(ctx, ca);
		}
	    }
	    sk_X509_pop_free(certs, X509_free);
	    certs = NULL;
	} else
#endif
	if (r->tls_cafile && !SSL_CTX_load_verify_locations(ctx, r->tls_cafile, NULL))
	    TLS_FAIL("tls ca-file \"%s\": SSL_CTX_load_verify_locations: %s", tls_location(r->tls_cafile), tls_error());
	if (r->tls_cafile
#if OPENSSL_VERSION_NUMBER >= 0x30000000
	    && !have_pkcs11_ca
#endif
	)
	    SSL_CTX_set_client_CA_list(ctx, SSL_load_client_CA_file(r->tls_cafile)); // mTLS

	if (!r->tls_key && !r->tls_cert) {	// the realm of the certificate: its store also completes the chain
	    tac_realm *kr = r->parent;
	    while (!kr->tls_key && !kr->tls_cert)
		kr = kr->parent;
	    if (!use_certificate_of(ctx, dtls ? kr->dtls : kr->tls))
		TLS_FAIL("tls ca-file: the certificate of realm %s: %s", kr->name.txt, tls_error());
	}

	// Key; without "tls key-file", the parser copies the "tls cert-file" value to r->tls_key
	const char *key_directive = !r->tls_key || (r->tls_cert && !strcmp(r->tls_key, r->tls_cert)) ? "tls cert-file" : "tls key-file";
#if OPENSSL_VERSION_NUMBER >= 0x30000000
	if (have_pkcs11_key) {
	    if (!(pkey = load_key_from_token(r->tls_key, key_directive, ui_method, r)))
		goto fail;
	    if (SSL_CTX_use_PrivateKey(ctx, pkey) <= 0)
		TLS_FAIL("%s: SSL_CTX_use_PrivateKey: %s", key_directive, tls_error());
	} else
#endif
	if ((r->tls_key || r->tls_cert) && !SSL_CTX_use_PrivateKey_file(ctx, r->tls_key ? r->tls_key : r->tls_cert, SSL_FILETYPE_PEM))
	    TLS_FAIL("%s \"%s\": SSL_CTX_use_PrivateKey_file: %s", key_directive, tls_location(r->tls_key ? r->tls_key : r->tls_cert),
		      tls_error());

	// Cert
#if OPENSSL_VERSION_NUMBER >= 0x30000000
	if (have_pkcs11_cert) {
	    certs = load_chain_from_token(r->tls_cert, "tls cert-file", ui_method, r);
	    int num_certs = 0;
	    if (certs)
		num_certs = sk_X509_num(certs);
	    if (!num_certs)
		TLS_FAIL("tls cert-file: no certificate from the URI");
	    EVP_PKEY *key = SSL_CTX_get0_privatekey(ctx);	// from a key URI or a key file
	    X509 *leaf = NULL;
	    for (int i = 0; i < num_certs; i++) {
		X509 *candidate = sk_X509_value(certs, i);
		if (X509_check_private_key(candidate, key) == 1) {
		    leaf = candidate;
		    break;
		}
	    }
	    if (!leaf)
		TLS_FAIL("tls cert-file: no certificate from the URI matches the key of %s \"%s\"", key_directive, tls_location(r->tls_key));
	    ERR_clear_error();	// older errors, e.g. from the key checks of the other certificates
	    if (SSL_CTX_use_certificate(ctx, leaf) != 1)
		TLS_FAIL("tls cert-file: SSL_CTX_use_certificate: %s", tls_error());

	    for (int i = 0; i < sk_X509_num(certs); i++) {
		X509 *candidate = sk_X509_value(certs, i);
		if (!candidate || candidate == leaf) {
		    continue;
		}
		if (SSL_CTX_add1_chain_cert(ctx, candidate) != 1)
		    TLS_FAIL("tls cert-file: SSL_CTX_add1_chain_cert: %s", tls_error());
	    }
	    sk_X509_pop_free(certs, X509_free);
	    certs = NULL;
	} else
#endif
	if (r->tls_cert && !SSL_CTX_use_certificate_chain_file(ctx, r->tls_cert))
	    TLS_FAIL("tls cert-file \"%s\": SSL_CTX_use_certificate_chain_file: %s", tls_location(r->tls_cert), tls_error());

	// Cert chain
#if OPENSSL_VERSION_NUMBER >= 0x30000000
	if (have_pkcs11_cert_chain) {
	    certs = load_chain_from_token(r->tls_cert_chain, "tls cert-chain", ui_method, r);
	    int num_certs = 0;
	    if (certs)
		num_certs = sk_X509_num(certs);
	    if (!num_certs)
		TLS_FAIL("tls cert-chain: no certificate from the URI");
	    for (int i = 0; i < num_certs; i++) {
		X509 *ca = sk_X509_value(certs, i);
		if (ca && SSL_CTX_add1_chain_cert(ctx, ca) != 1)
		    TLS_FAIL("tls cert-chain: SSL_CTX_add1_chain_cert: %s", tls_error());
	    }
	    sk_X509_pop_free(certs, X509_free);
	    certs = NULL;
	} else
#endif
	if (r->tls_cert_chain && add_intermediates_from_pem(ctx, r->tls_cert_chain))
	    TLS_FAIL("tls cert-chain \"%s\": %s", tls_location(r->tls_cert_chain), tls_error());

#if OPENSSL_VERSION_NUMBER >= 0x30000000
	if ((have_pkcs11_cert || have_pkcs11_cert_chain)
	    && !SSL_CTX_build_cert_chain(ctx, SSL_BUILD_CHAIN_FLAG_UNTRUSTED | SSL_BUILD_CHAIN_FLAG_IGNORE_ERROR))
	    TLS_FAIL("tls cert-file: SSL_CTX_build_cert_chain: %s", tls_error());
#endif

	if (!SSL_CTX_check_private_key(ctx)) {
	    if (r->tls_cert && r->tls_key && strcmp(r->tls_cert, r->tls_key))
		TLS_FAIL("tls cert-file \"%s\" and tls key-file \"%s\": SSL_CTX_check_private_key: %s", tls_location(r->tls_cert),
			 tls_location(r->tls_key), tls_error());
	    TLS_FAIL("%s \"%s\": SSL_CTX_check_private_key: %s", key_directive, tls_location(r->tls_cert ? r->tls_cert : r->tls_key ? r->tls_key : ""),
		     tls_error());
	}

#if OPENSSL_VERSION_NUMBER >= 0x30000000
	EVP_PKEY_free(pkey);
	pkey = NULL;
#endif
	SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
	X509_VERIFY_PARAM_set_flags(SSL_CTX_get0_param(ctx), X509_V_FLAG_PARTIAL_CHAIN);
	SSL_CTX_set_alpn_select_cb(ctx, alpn_cb, NULL);
#ifdef SSL_CLIENT_HELLO_SUCCESS
	SSL_CTX_set_client_hello_cb(ctx, client_hello_cb, r->tls_sni_required == TRISTATE_YES ? ctx : NULL);
#endif
	if (r->tls_sni_required == TRISTATE_YES)
	    SSL_CTX_set_tlsext_servername_callback(ctx, sni_cb);
    }
#if OPENSSL_VERSION_NUMBER >= 0x30000000
    if (ui_method)
	UI_destroy_method(ui_method);
    ui_method = NULL;
#endif
    SSL_CTX_set_session_cache_mode(ctx, SSL_SESS_CACHE_OFF);
#ifndef OPENSSL_IS_BORINGSSL
    if (dtls)
	dtls_cookie_callbacks(ctx);
#endif

    char *sslkeylogfile = getenv("SSLKEYLOGFILE");
    if (sslkeylogfile) {
	if (SSLKEYLOGFILE < 0)
	    SSLKEYLOGFILE = open(sslkeylogfile, O_WRONLY | O_CREAT | O_APPEND, 0600);
	if (SSLKEYLOGFILE > -1)
	    SSL_CTX_set_keylog_callback(ctx, keylog_cb);
    }

    if (!set_cert_time_check(SSL_CTX_get0_param(ctx), r))
	TLS_FAIL("could not set the certificate time check");
    if (r->tls_verify_depth > -1)
	SSL_CTX_set_verify_depth(ctx, r->tls_verify_depth);
#ifdef OPENSSL_IS_BORINGSSL
    SSL_CTX_set_options(ctx, SSL_OP_NO_TICKET);
#endif
#if !defined(LIBRESSL_VERSION_NUMBER) && !defined(OPENSSL_IS_BORINGSSL) && OPENSSL_VERSION_NUMBER >= 0x10101000L
    if (!dtls)			// a DTLS record is not split, so a limit would make larger answers fail
	enable_server_record_size_limit(ctx);
#endif

    common_data.debug = debug_old;
    return ctx;

  fail:
#if OPENSSL_VERSION_NUMBER >= 0x30000000
    sk_X509_pop_free(certs, X509_free);
    EVP_PKEY_free(pkey);
    if (ui_method)
	UI_destroy_method(ui_method);
#endif
    SSL_CTX_free(ctx);
    ERR_clear_error();		// e.g. of the key checks before "no certificate ... matches the key": not for the next realm
    common_data.debug = debug_old;
    return NULL;
#undef TLS_FAIL
}

#if !defined(LIBRESSL_VERSION_NUMBER) && !defined(OPENSSL_IS_BORINGSSL) && OPENSSL_VERSION_NUMBER >= 0x10101000L
#ifndef TLSEXT_TYPE_record_size_limit
#define TLSEXT_TYPE_record_size_limit 28
#endif

typedef struct {
    uint16_t server_recv_limit; // our limit
    uint16_t client_recv_limit; // peer limit (0 = not sent)
} rsl_state_t;

static int rsl_ex_idx = -1;

static rsl_state_t *get_rsl_state(SSL *s)
{
    rsl_state_t *st = (rsl_state_t *)SSL_get_ex_data(s, rsl_ex_idx);
    if (!st) {
        st = OPENSSL_zalloc(sizeof(rsl_state_t));
        if (st) {
            st->server_recv_limit = 16384; // default limit on the server side
            if (!SSL_set_ex_data(s, rsl_ex_idx, st)) {
		OPENSSL_free(st);
		return NULL;
	    }
        }
    }
    return st;
}

static void rsl_ex_free(void *parent __attribute__((unused)), void *ptr, CRYPTO_EX_DATA *ad __attribute__((unused)),
                        int idx __attribute__((unused)), long argl __attribute__((unused)), void *argp __attribute__((unused)))
{
    OPENSSL_free(ptr);
}

static int rsl_server_parse_cb(SSL *s, unsigned int ext_type __attribute__((unused)), unsigned int context __attribute__((unused)),
                               const unsigned char *in, size_t inlen, X509 *x __attribute__((unused)),
			       size_t chainidx __attribute__((unused)), int *al, void *parse_arg __attribute__((unused)))
{
    if (inlen != 2) {
        *al = SSL_AD_DECODE_ERROR;
        return 0;
    }

    uint16_t limit;
    memcpy(&limit, in, sizeof(limit));
    limit = ntohs(limit);

    if (limit < 64) { // RFC 8449 minimum
        *al = SSL_AD_ILLEGAL_PARAMETER;
        return 0;
    }

    rsl_state_t *st = get_rsl_state(s);
    if (!st) {
        *al = SSL_AD_INTERNAL_ERROR;
        return 0;
    }

    st->client_recv_limit = limit;
    return 1;
}

// TLS 1.3 counts the content type byte in record_size_limit (RFC 8449 section 4)
static int rsl_type_byte(const SSL *s)
{
    return SSL_version(s) == TLS1_3_VERSION;
}

// server sends own record_size_limit in ServerHello / EncryptedExtensions
static int rsl_server_add_cb(SSL *s, unsigned int ext_type __attribute__((unused)), unsigned int context __attribute__((unused)),
                             const unsigned char **out, size_t *outlen, X509 *x __attribute__((unused)),
			     size_t chainidx __attribute__((unused)), int *al, void *add_arg __attribute__((unused)))
{
    rsl_state_t *st = get_rsl_state(s);
    if (!st || st->client_recv_limit == 0 || st->server_recv_limit < 64)
        return 0;
    // OpenSSL always answers max_fragment_length, and a client that gets both extensions aborts (RFC 8449 section 5)
    uint8_t mfl = SSL_SESSION_get_max_fragment_length(SSL_get_session(s));
    if (mfl >= TLSEXT_max_fragment_length_512 && mfl <= TLSEXT_max_fragment_length_4096)
	return 0;
    // The limit holds from the first encrypted record on (RFC 8449 section 4).
    size_t max_frag = st->client_recv_limit - rsl_type_byte(s);
    if (max_frag > 16384)
	max_frag = 16384;
    if (!SSL_set_max_send_fragment(s, max_frag))	// below 512
	return 0;

    uint16_t *net_val = OPENSSL_malloc(sizeof(uint16_t));
    if (!net_val) {
        *al = SSL_AD_INTERNAL_ERROR;
        return -1;
    }

    *net_val = htons(st->server_recv_limit + rsl_type_byte(s));
    *out = (const unsigned char *)net_val;
    *outlen = sizeof(uint16_t);
    return 1;
}

static void rsl_server_free_cb(SSL *s __attribute__((unused)), unsigned int ext_type __attribute__((unused)),
			      unsigned int context __attribute__((unused)), const unsigned char *out,
			      void *add_arg __attribute__((unused)))
{
    OPENSSL_free((void *)out);
}

static int enable_server_record_size_limit(SSL_CTX *ctx)
{
    if (SSL_extension_supported(TLSEXT_TYPE_record_size_limit) == 1) // natively supported
	return 1;

    if (rsl_ex_idx == -1) {
        rsl_ex_idx = SSL_get_ex_new_index(0, NULL, NULL, NULL, rsl_ex_free);
        if (rsl_ex_idx < 0)
	    return 0;
    }

    if (!SSL_CTX_add_custom_ext(ctx, TLSEXT_TYPE_record_size_limit,
				SSL_EXT_CLIENT_HELLO | SSL_EXT_TLS1_2_SERVER_HELLO | SSL_EXT_TLS1_3_ENCRYPTED_EXTENSIONS,
				rsl_server_add_cb, rsl_server_free_cb, NULL, rsl_server_parse_cb, NULL))
	return 0;
    return 1;
}
#endif
#endif

/*
 * ldapmavis-mt
 '
 ' multithread-enabled ldapmavis variant, for use with external-mt
 *
 * $Id$
 */

#include "misc/sysconf.h"
#include "mavis.h"
#include <sysexits.h>
#include <stdio.h>
#include <unistd.h>
#include <pthread.h>
#include "mavis_mt.h"
#include "misc/memops.h"
#include <time.h>
#include <ldap.h>
#include <ctype.h>
#include <limits.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <netinet/in.h>
#ifdef WITH_PCRE2
#include "misc/mypcre2.h"
#endif
#include "misc/utf.h"
#include "misc/version.h"
#include "misc/sig_segv.h"

#define TRISTATE_DUNNO  0
#define TRISTATE_YES    1
#define TRISTATE_NO     2
static int is_mt = TRISTATE_DUNNO;

static int scope = LDAP_SCOPE_SUBTREE;
static int scope_group = LDAP_SCOPE_SUBTREE;
static int scope_posixgroup = LDAP_SCOPE_SUBTREE;
static int ldap_tacmember_map_ou = 0;
static int ldap_tls_protocol_min = LDAP_OPT_X_TLS_PROTOCOL_TLS1_2;
static time_t ldap_timeout = 30;
static time_t ldap_network_timeout = 5;
static int capabilities = 0;
static int capabilities_set = 0;
static char *ldap_url = NULL;
static char *base_dn = NULL;
static char *base_dn_group = NULL;
static char *base_dn_posixgroup = NULL;
static char *ldap_tacmember_attr = NULL;
static char *ldap_filter = NULL;
static char *ldap_filter_group = NULL;
static char *ldap_dn = NULL;
static char *ldap_pw = NULL;
static int ldap_group_depth = -2;
static pcre2_code *ldap_memberof_regex = NULL;
static pcre2_code *ldap_memberof_filter = NULL;
static pcre2_code *ad_result_regex = NULL;
static pcre2_code *ad_dsid_regex = NULL;
static int ldap_sizelimit = 100;
static int ldap_skip_memberof = -1;
static int ldap_skip_posixgroup = -1;
static int ldap_skip_groupofnames = -1;
static int ldap_skip_starttls = 0;

static void usage(void)
{
    fprintf(stderr, "\nUsage: ldapmavis-mt\n\
\n\
Important environment variables and ther defaults:\n\
 LDAP_URL                      ldaps://localhost ldap://localhost\n\
 LDAP_USER                     unset (LDAP bind user DN)\n\
 LDAP_PASSWD                   unset (LDAP bind user password)\n\
 LDAP_BASE                     unset (LDAP search base)\n\
 LDAP_SIZELIMIT                100 (maximum number of LDAP search results; more groups: FAIL)\n\
 LDAP_MEMBEROF_FILTER          unset (regex, please adjust if needed)\n\
 LDAP_MEMBEROF_REGEX           ^cn=([^,]+),.* (please adjust this)\n\
\n\
Leaving the ones below as-is is likely safe:\n\
 LDAP_BASE_GROUP               same as LDAP_BASE\n\
 LDAP_BASE_POSIXGROUP          same as LDAP_BASE\n\
 LDAP_SCOPE                    sub (base, one, sub)\n\
 LDAP_SCOPE_GROUP              sub (base, one, sub)\n\
 LDAP_SCOPE_POSIXGROUP         sub (base, one, sub)\n\
 LDAP_TIMEOUT                  30 [seconds]\n\
 LDAP_NETWORK_TIMEOUT          5 [seconds]\n\
 LDAP_TACMEMBER                tacMember\n\
 LDAP_TACMEMBER_MAP_OU         unset (set to map OUs to TACMEMBER)\n\
 LDAP_NESTED_GROUP_DEPTH       unset (set to limit group membership lookup depth)\n\
 LDAP_SKIP_MEMBEROF            unset (0: don't skip memberOf lookups, 1: skip)\n\
 LDAP_SKIP_POSIXGROUP          unset (0: don't skip posixGroup lookups, 1: skip)\n\
 LDAP_SKIP_GROUPOFNAMES        unset (0: don't skip groupOfNames lookups, 1: skip)\n\
 LDAP_SKIP_STARTTLS            unset (0: StartTLS is mandatory on ldap://, 1: skip, clear text)\n"
#ifdef LDAP_OPT_X_TLS_PROTOCOL_TLS1_3
	    " LDAP_TLS_PROTOCOL_MIN         TLS1_2 (TLS1_0, TLS1_1, TLS1_2, TLS1_3)\n"
#else
	    " LDAP_TLS_PROTOCOL_MIN         TLS1_2 (TLS1_0, TLS1_1, TLS1_2)\n"
#endif
	    " LDAP_FILTER                   (&(objectclass=user)(sAMAccountName=%%s)) for AD,\n\
                               (uid=%%s) else\n\
 LDAP_FILTER_GROUP             (&(objectclass=groupOfNames)(member=%%s))\n\
                               (each filter has %%s exactly once; %%%% gives %%)\n\
\n\
Plese have a look at the \"ldap_set_option\" manual page for explanations on:\n\
 LDAP_OPT_X_TLS_CACERTDIR\n\
 LDAP_OPT_X_TLS_CACERTFILE\n\
 LDAP_OPT_X_TLS_CERTFILE\n\
 LDAP_OPT_X_TLS_CIPHER_SUITE\n\
 LDAP_OPT_X_TLS_CRLCHECK\n\
 LDAP_OPT_X_TLS_CRLFILE\n\
 LDAP_OPT_X_TLS_DHFILE\n\
 LDAP_OPT_X_TLS_ECNAME\n\
 LDAP_OPT_X_TLS_KEYFILE\n\
 LDAP_OPT_X_TLS_PROTOCOL_MAX\n\
 LDAP_OPT_X_TLS_PROTOCOL_MIN\n\
 LDAP_OPT_X_TLS_REQUIRE_CERT\n\
 LDAP_OPT_X_TLS_REQUIRE_SAN\n\
 LDAP_OPT_X_TLS_PEERKEY_HASH\n\
\n\
The server certificate is checked (LDAP_OPT_X_TLS_REQUIRE_CERT defaults to\n\
LDAP_OPT_X_TLS_DEMAND). Set LDAP_OPT_X_TLS_CACERTFILE to the CA of the server,\n\
or LDAP_OPT_X_TLS_REQUIRE_CERT=LDAP_OPT_X_TLS_NEVER to turn the check off.\n\
\n\
Copyright (C) 2023 by Marc Huber <Marc.Huber@web.de>\n\
");
    exit(-1);
}

static int LDAP_eval_rootdse(LDAP *ldap, LDAPMessage *res)
{
#define LDAP_CAP_ACTIVE_DIRECTORY_OID "1.2.840.113556.1.4.800"	// supportedCapabilities
#define LDAP_CAP_ACTIVE_DIRECTORY_ADAM_OID "1.2.840.113556.1.4.1851"	// supportedCapabilities
#define LDAP_SERVER_FAST_BIND_OID "1.2.840.113556.1.4.1781"	// supportedCapabilities
#define LDAP_EXTENSION_PASSWORD_MODIFY "1.3.6.1.4.1.4203.1.11.1"	// supportedExtension
#define LDAP_SERVER_START_TLS_OID "1.3.6.1.4.1.1466.20037"	// supportedExtension
#define CAP_AD 1
#define CAP_389DS 2
#define CAP_PWMODIFY 4
#define CAP_FASTBIND 8
    for (LDAPMessage * entry = ldap_first_entry(ldap, res); entry; entry = ldap_next_entry(ldap, entry)) {
	/* Print the DN string of the object */
	BerElement *be = NULL;
	char *attribute = NULL;
	for (attribute = ldap_first_attribute(ldap, entry, &be); attribute; attribute = ldap_next_attribute(ldap, entry, be)) {

	    if (!(capabilities & CAP_AD) && !strcasecmp(attribute, "supportedCapabilities")) {
		struct berval **v = ldap_get_values_len(ldap, entry, attribute);
		if (v) {
		    for (int i = 0; v[i]; i++) {
			if (!strcmp(v[i]->bv_val, LDAP_CAP_ACTIVE_DIRECTORY_OID)
			    || !strcmp(v[i]->bv_val, LDAP_CAP_ACTIVE_DIRECTORY_ADAM_OID)) {
			    capabilities |= CAP_AD;
			    if (ldap_skip_groupofnames < 0)
				ldap_skip_groupofnames = 1;
			    if (ldap_skip_posixgroup < 0)
				ldap_skip_posixgroup = 1;
			} else if (!strcmp(v[i]->bv_val, LDAP_SERVER_FAST_BIND_OID)) {
			    capabilities |= CAP_FASTBIND;
			}
		    }
		    ldap_value_free_len(v);
		}
	    } else if (!(capabilities & CAP_PWMODIFY) && !strcasecmp(attribute, "supportedExtension")) {
		struct berval **v = ldap_get_values_len(ldap, entry, attribute);
		if (v) {
		    for (int i = 0; v[i]; i++) {
			if (!strcmp(v[i]->bv_val, LDAP_EXTENSION_PASSWORD_MODIFY))
			    capabilities |= CAP_PWMODIFY;
		    }
		    ldap_value_free_len(v);
		}
	    } else if (!(capabilities & CAP_AD) && !strcasecmp(attribute, "vendorName")) {
		struct berval **v = ldap_get_values_len(ldap, entry, attribute);
		if (v) {
		    for (int i = 0; v[i]; i++) {
			if (strstr(v[i]->bv_val, "389 Project")) {
			    capabilities |= CAP_389DS;
			    break;
			}
		    }
		    ldap_value_free_len(v);
		}
	    }
	    ldap_memfree(attribute);
	}
	if (be)
	    ber_free(be, 0);
    }
    return capabilities;
}

static int LDAP_bind(LDAP *, const char *, const char *);

// StartTLS is mandatory on ldap:// unless LDAP_SKIP_STARTTLS=1.
// It is the first request: slapd refuses it while an earlier request is outstanding.
static int LDAP_starttls(LDAP *ldap)
{
    // opens the connection without a request; on ldaps:// this includes the TLS handshake
    int rc = ldap_connect(ldap);
    if (rc != LDAP_SUCCESS) {
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));
	return rc;
    }
    if (ldap_tls_inplace(ldap))
	return LDAP_SUCCESS;
    if (ldap_skip_starttls) {
	fprintf(stderr, "%d: the connection to the LDAP server has no TLS: the binds send the passwords in clear text\n", __LINE__);
	return LDAP_SUCCESS;
    }
    rc = ldap_start_tls_s(ldap, NULL, NULL);
    if (rc != LDAP_SUCCESS) {
	char *diag = NULL;
	ldap_get_option(ldap, LDAP_OPT_DIAGNOSTIC_MESSAGE, (void *) &diag);
	fprintf(stderr, "%d: StartTLS: %s%s%s\n", __LINE__, ldap_err2string(rc), diag ? ": " : "", diag ? diag : "");
	if (diag)
	    ldap_memfree(diag);
    }
    return rc;
}

// the address of the server of a connection (LDAP_OPT_CONNECT_CB); known 0: no open connection
struct peer {
    struct sockaddr_storage addr;
    int known;
};

static int same_address(const struct sockaddr *a, const struct sockaddr *b)
{
    if (a->sa_family != b->sa_family)
	return 0;
    if (a->sa_family == AF_INET) {
	const struct sockaddr_in *x = (const struct sockaddr_in *) a, *y = (const struct sockaddr_in *) b;
	return x->sin_port == y->sin_port && x->sin_addr.s_addr == y->sin_addr.s_addr;
    }
    if (a->sa_family == AF_INET6) {
	const struct sockaddr_in6 *x = (const struct sockaddr_in6 *) a, *y = (const struct sockaddr_in6 *) b;
	return x->sin6_port == y->sin6_port && x->sin6_scope_id == y->sin6_scope_id
	    && !memcmp(&x->sin6_addr, &y->sin6_addr, sizeof(x->sin6_addr));
    }
    if (a->sa_family == AF_UNIX)
	return !strncmp(((const struct sockaddr_un *) a)->sun_path, ((const struct sockaddr_un *) b)->sun_path,
			sizeof(((const struct sockaddr_un *) a)->sun_path));
    return 0;
}

// the user connection: keep the address of its server
static int peer_keep(LDAP *ld __attribute__((unused)), Sockbuf *sb __attribute__((unused)),
		     LDAPURLDesc *srv __attribute__((unused)), struct sockaddr *addr, struct ldap_conncb *ctx)
{
    struct peer *p = ctx->lc_arg;
    size_t len = addr->sa_family == AF_INET ? sizeof(struct sockaddr_in) : addr->sa_family == AF_INET6
	? sizeof(struct sockaddr_in6) : addr->sa_family == AF_UNIX ? sizeof(struct sockaddr_un) : 0;
    memcpy(&p->addr, addr, len);
    p->known = len > 0;
    return 0;
}

static void peer_drop(LDAP *ld __attribute__((unused)), Sockbuf *sb __attribute__((unused)), struct ldap_conncb *ctx)
{
    ((struct peer *) ctx->lc_arg)->known = 0;
}

// a second connection: only to the address of the user connection; libldap tries the next address or server
static int peer_same(LDAP *ld __attribute__((unused)), Sockbuf *sb __attribute__((unused)),
		     LDAPURLDesc *srv __attribute__((unused)), struct sockaddr *addr, struct ldap_conncb *ctx)
{
    struct peer *p = ctx->lc_arg;
    return p->known && same_address((struct sockaddr *) &p->addr, addr) ? 0 : -1;
}

static void peer_none(LDAP *ld __attribute__((unused)), Sockbuf *sb __attribute__((unused)),
		      struct ldap_conncb *ctx __attribute__((unused)))
{
}

// cb: NULL, or a connect callback for the connection (see struct peer)
static int LDAP_init(LDAP **ldap, struct ldap_conncb *cb, int *capabilities)
{
    int rc = ldap_initialize(ldap, ldap_url);
    if (rc != LDAP_SUCCESS) {
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));
	return rc;
    }
    if (cb && ldap_set_option(*ldap, LDAP_OPT_CONNECT_CB, cb) != LDAP_OPT_SUCCESS) {
	fprintf(stderr, "%d: LDAP_OPT_CONNECT_CB: %s\n", __LINE__, ldap_err2string(LDAP_NO_MEMORY));
	ldap_unbind_ext_s(*ldap, NULL, NULL);
	*ldap = NULL;
	return LDAP_NO_MEMORY;
    }

    int idle_timeout = 300;  // 5 minutes of total silence before probing
    int probe_interval = 60; // Wait 60 seconds between individual probes
    int probe_count = 1;     // Drop the connection after 1 unacknowledged probe
    ldap_set_option(*ldap, LDAP_OPT_X_KEEPALIVE_IDLE, &idle_timeout);
    ldap_set_option(*ldap, LDAP_OPT_X_KEEPALIVE_INTERVAL, &probe_interval);
    ldap_set_option(*ldap, LDAP_OPT_X_KEEPALIVE_PROBES, &probe_count);

    int i = LDAP_VERSION3;
    rc = ldap_set_option(*ldap, LDAP_OPT_PROTOCOL_VERSION, &i);
    if (rc != LDAP_SUCCESS)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));

    i = LDAP_OPT_X_TLS_DEMAND;
    rc = ldap_set_option(*ldap, LDAP_OPT_X_TLS_REQUIRE_CERT, &i);
    if (rc != LDAP_SUCCESS)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));

    rc = ldap_set_option(*ldap, LDAP_OPT_REFERRALS, LDAP_OPT_OFF);
    if (rc != LDAP_SUCCESS)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));

    rc = ldap_set_option(*ldap, LDAP_OPT_RESTART, LDAP_OPT_ON);
    if (rc != LDAP_SUCCESS)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));

    rc = ldap_set_option(*ldap, LDAP_OPT_X_TLS_PROTOCOL_MIN, &ldap_tls_protocol_min);
    if (rc != LDAP_SUCCESS)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));

    struct timeval tv = {.tv_sec = ldap_timeout };
    rc = ldap_set_option(*ldap, LDAP_OPT_TIMEOUT, &tv);
    if (rc != LDAP_SUCCESS)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));

    tv.tv_sec = ldap_network_timeout;
    rc = ldap_set_option(*ldap, LDAP_OPT_NETWORK_TIMEOUT, &tv);
    if (rc != LDAP_SUCCESS)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));

    char *tmp = NULL;
#ifdef LDAP_OPT_X_TLS_CACERTDIR
    tmp = getenv("LDAP_OPT_X_TLS_CACERTDIR");
    if (tmp)
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_CACERTDIR, tmp);
#endif

#ifdef LDAP_OPT_X_TLS_CACERTFILE
    tmp = getenv("LDAP_OPT_X_TLS_CACERTFILE");
    if (tmp)
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_CACERTFILE, tmp);
#endif

#ifdef LDAP_OPT_X_TLS_CERTFILE
    tmp = getenv("LDAP_OPT_X_TLS_CERTFILE");
    if (tmp)
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_CERTFILE, tmp);
#endif

#ifdef LDAP_OPT_X_TLS_CIPHER_SUITE
    tmp = getenv("LDAP_OPT_X_TLS_CIPHER_SUITE");
    if (tmp)
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_CIPHER_SUITE, tmp);
#endif

#ifdef LDAP_OPT_X_TLS_CRLCHECK
    tmp = getenv("LDAP_OPT_X_TLS_CRLCHECK");
    if (tmp) {
	int val = LDAP_OPT_X_TLS_CRL_NONE;
	if (!strcmp(tmp, "LDAP_OPT_X_TLS_CRL_PEER"))
	    val = LDAP_OPT_X_TLS_CRL_PEER;
	else if (!strcmp(tmp, "LDAP_OPT_X_TLS_CRL_ALL"))
	    val = LDAP_OPT_X_TLS_CRL_ALL;
	else if (!strcmp(tmp, "LDAP_OPT_X_TLS_CRL_NONE"))
	    fprintf(stderr, "LDAP_OPT_X_TLS_CRLCHECK: '%s' is not recognized\n", tmp);
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_CRLCHECK, &val);
    }
#endif

#ifdef LDAP_OPT_X_TLS_CRLFILE
    tmp = getenv("LDAP_OPT_X_TLS_CRLFILE");
    if (tmp)
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_CRLFILE, tmp);
#endif

#ifdef LDAP_OPT_X_TLS_DHFILE
    tmp = getenv("LDAP_OPT_X_TLS_DHFILE");
    if (tmp)
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_DHFILE, tmp);
#endif

#ifdef LDAP_OPT_X_TLS_ECNAME
    tmp = getenv("LDAP_OPT_X_TLS_ECNAME");
    if (tmp)
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_ECNAME, tmp);
#endif

#ifdef LDAP_OPT_X_TLS_KEYFILE
    tmp = getenv("LDAP_OPT_X_TLS_KEYFILE");
    if (tmp)
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_KEYFILE, tmp);
#endif

#ifdef LDAP_OPT_X_TLS_PROTOCOL_MAX
    tmp = getenv("LDAP_OPT_X_TLS_PROTOCOL_MAX");
    if (tmp) {
	int val = (int) strtol(tmp, NULL, 0);
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_PROTOCOL_MAX, &val);
    }
#endif

#ifdef LDAP_OPT_X_TLS_PROTOCOL_MIN
    tmp = getenv("LDAP_OPT_X_TLS_PROTOCOL_MIN");
    if (tmp) {
	int val = (int) strtol(tmp, NULL, 0);
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_PROTOCOL_MIN, &val);
    }
#endif

#ifdef LDAP_OPT_X_TLS_REQUIRE_CERT
    tmp = getenv("LDAP_OPT_X_TLS_REQUIRE_CERT");
    if (tmp) {
	int val = LDAP_OPT_X_TLS_DEMAND;
	if (!strcmp(tmp, "LDAP_OPT_X_TLS_HARD"))
	    val = LDAP_OPT_X_TLS_HARD;
	else if (!strcmp(tmp, "LDAP_OPT_X_TLS_NEVER"))
	    val = LDAP_OPT_X_TLS_NEVER;
	else if (!strcmp(tmp, "LDAP_OPT_X_TLS_ALLOW"))
	    val = LDAP_OPT_X_TLS_ALLOW;
	else if (!strcmp(tmp, "LDAP_OPT_X_TLS_TRY"))
	    val = LDAP_OPT_X_TLS_TRY;
	else if (strcmp(tmp, "LDAP_OPT_X_TLS_DEMAND"))
	    fprintf(stderr, "LDAP_OPT_X_TLS_REQUIRE_CERT: '%s' is not recognized, LDAP_OPT_X_TLS_DEMAND applies\n", tmp);
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_REQUIRE_CERT, &val);
    }
#endif

#ifdef LDAP_OPT_X_TLS_REQUIRE_SAN
    tmp = getenv("LDAP_OPT_X_TLS_REQUIRE_SAN");
    if (tmp) {
	int val = LDAP_OPT_X_TLS_NEVER;
	if (!strcmp(tmp, "LDAP_OPT_X_TLS_HARD"))
	    val = LDAP_OPT_X_TLS_HARD;
	else if (!strcmp(tmp, "LDAP_OPT_X_TLS_DEMAND"))
	    val = LDAP_OPT_X_TLS_DEMAND;
	else if (!strcmp(tmp, "LDAP_OPT_X_TLS_ALLOW"))
	    val = LDAP_OPT_X_TLS_ALLOW;
	else if (!strcmp(tmp, "LDAP_OPT_X_TLS_TRY"))
	    val = LDAP_OPT_X_TLS_TRY;
	else if (strcmp(tmp, "LDAP_OPT_X_TLS_NEVER"))
	    fprintf(stderr, "LDAP_OPT_X_TLS_REQUIRE_SAN: '%s' is not recognized\n", tmp);
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_REQUIRE_SAN, &val);
    }
#endif

#ifdef LDAP_OPT_X_TLS_PEERKEY_HASH
    tmp = getenv("LDAP_OPT_X_TLS_PEERKEY_HASH");
    if (tmp)
	ldap_set_option(*ldap, LDAP_OPT_X_TLS_PEERKEY_HASH, tmp);
#endif

    // the TLS context takes the options above only when it is made
    i = 0;
    rc = ldap_set_option(*ldap, LDAP_OPT_X_TLS_NEWCTX, &i);
    if (rc != LDAP_SUCCESS) {
	// without a context of its own, libldap would use its global context
	fprintf(stderr, "%d: TLS context: %s\n", __LINE__, ldap_err2string(rc));
	ldap_unbind_ext_s(*ldap, NULL, NULL);
	*ldap = NULL;
	return rc;
    }

    // StartTLS before any bind: the binds carry the passwords
    if ((rc = LDAP_starttls(*ldap)) != LDAP_SUCCESS) {
	ldap_unbind_ext_s(*ldap, NULL, NULL);
	*ldap = NULL;
	return rc;
    }

    rc = LDAP_bind(*ldap, ldap_dn, ldap_pw);
    if (rc != LDAP_SUCCESS) {
	// the root DSE searches below must not hide a failed bind
	fprintf(stderr, "%d: %s: %s\n", __LINE__, ldap_dn, ldap_err2string(rc));
	ldap_unbind_ext_s(*ldap, NULL, NULL);
	*ldap = NULL;
	return rc;
    }

    if (!capabilities_set) {
	char *attrs[] = { "+", NULL };	// OpenLDAP
	LDAPMessage *res = NULL;
	rc = ldap_search_ext_s(*ldap, "", LDAP_SCOPE_BASE, "(objectClass=*)", attrs, 0, NULL, NULL, NULL, ldap_sizelimit, &res);
	if (rc == LDAP_SUCCESS)
	    capabilities_set = 1;
	else
	    fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));
	if (ldap_count_entries(*ldap, res))
	    *capabilities = LDAP_eval_rootdse(*ldap, res);
	ldap_msgfree(res);
	res = NULL;
	rc = ldap_search_ext_s(*ldap, "", LDAP_SCOPE_BASE, "(objectClass=*)", NULL, 0, NULL, NULL, NULL, ldap_sizelimit, &res);
	if (rc == LDAP_SUCCESS)
	    capabilities_set = 1;
	else
	    fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));
	if (ldap_count_entries(*ldap, res))
	    *capabilities = LDAP_eval_rootdse(*ldap, res);
	ldap_msgfree(res);
    }
    if (rc != LDAP_SUCCESS)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));

    return rc;
}

static int LDAP_bind(LDAP *ldap, const char *ldap_dn, const char *ldap_password)
{
    struct berval *ber = NULL;
    if (ldap_dn && ldap_password) {
	ber = alloca(sizeof(struct berval));
	ber->bv_len = strlen(ldap_password);
	ber->bv_val = (char *) ldap_password;
    }
    return ldap_sasl_bind_s(ldap, ldap_dn, LDAP_SASL_SIMPLE, ber, NULL, NULL, NULL);
}

static int LDAP_bind_user(LDAP *ldap, const char *ldap_dn, const char *ldap_password)
{
    if (ldap_password && *ldap_password) {
	struct berval ber = {.bv_len = strlen(ldap_password), ber.bv_val = (char *) ldap_password };
	return ldap_sasl_bind_s(ldap, ldap_dn, LDAP_SASL_SIMPLE, &ber, NULL, NULL, NULL);
    }
    return LDAP_INVALID_CREDENTIALS;
}

// A value that the list cannot carry (see av_add_quoted()): an SSH key is skipped, a group fails the answer
static void add_list_value(av_ctx *ac, int attribute, char *value, size_t len)
{
    if (!av_add_quoted(ac, attribute, value, len))
	return;
    if (attribute == AV_A_SSHKEY) {
	fprintf(stderr, "user %s: SSHKEY value skipped: the list cannot carry it\n", av_get(ac, AV_A_USER));
	return;
    }
    fprintf(stderr, "user %s: a %s value cannot be quoted, the answer fails\n", av_get(ac, AV_A_USER), av_char[attribute].name);
    // a list never has a LF: the readers refuse the answer, as with av_list_set_malformed()
    av_set(ac, attribute, "\n");
}

struct dnhash {
    struct dnhash *next;
    size_t len;
    size_t match_start;
    size_t match_len;
    int add;
    char name[1];
};

static struct dnhash **dnhash_new(void)
{
    return (struct dnhash **) calloc(256, sizeof(struct dnhash));
}

static void dnhash_drop(struct dnhash **h)
{
    for (int i = 0; i < 256; i++)
	while (h[i]) {
	    struct dnhash *next = h[i]->next;
	    free(h[i]);
	    h[i] = next;
	}
    free(h);
}

static int dnhash_add(struct dnhash **ha, char *dn, size_t match_start, size_t match_len, int matched)
{
    u_char hash = 0;
    size_t len = 0;

    for (char *s = dn; *s; s++) {
	hash ^= (u_char) * s;
	len++;
    }
    struct dnhash *h = ha[hash];
    while (h && (h->len != len || strcmp(h->name, dn)))
	h = h->next;
    if (h)
	return -1;
    h = calloc(1, sizeof(struct dnhash) + len);
    h->len = len;
    h->match_start = match_start;
    h->match_len = match_len;
    h->add = matched;
    strncpy(h->name, dn, len);
    h->next = ha[hash];
    ha[hash] = h;
    return 0;
}

// one stderr line, which MAVIS logs; a matching error leaves the group out
static void dnhash_match_error(const char *name, int pcre_res, const char *dn)
{
    PCRE2_UCHAR buffer[256];
    pcre2_get_error_message(pcre_res, buffer, sizeof(buffer));
    fprintf(stderr, "%s: PCRE2 error %d (%s) for group \"%s\": group skipped\n", name, pcre_res, (char *) buffer, dn);
}

static int dnhash_match(struct dnhash **h, char *dn)
{
    if (ldap_memberof_filter) {
	pcre2_match_data *match_data = pcre2_match_data_create_from_pattern(ldap_memberof_filter, NULL);
	int pcre_res = mypcre2_match((pcre2_code *) ldap_memberof_filter, (PCRE2_SPTR8) dn, (PCRE2_SIZE) strlen(dn), 0, 0, match_data, NULL);

	pcre2_match_data_free(match_data);
	match_data = NULL;

	if (pcre_res < 0 && pcre_res != PCRE2_ERROR_NOMATCH) {
	    dnhash_match_error("LDAP_MEMBEROF_FILTER", pcre_res, dn);
	    return -1;
	}
	if (pcre_res == PCRE2_ERROR_NOMATCH)
	    return -1;
    }

    pcre2_match_data *match_data = pcre2_match_data_create_from_pattern(ldap_memberof_regex, NULL);
    int pcre_res = mypcre2_match((pcre2_code *) ldap_memberof_regex, (PCRE2_SPTR8) dn, (PCRE2_SIZE) strlen(dn), 0, 0, match_data, NULL);
    int rc = -1;
    if (pcre_res < 0 && pcre_res != PCRE2_ERROR_NOMATCH) {
	dnhash_match_error("LDAP_MEMBEROF_REGEX", pcre_res, dn);
    } else {
	int matched = (pcre_res > -1);
	size_t match_start = 0;
	size_t match_len = 0;
	// the ovector is set only by a match, and group 1 only if it took part in it
	PCRE2_SIZE *ovector = pcre2_get_ovector_pointer(match_data);
	if (matched && pcre2_get_ovector_count(match_data) > 1 && ovector[2] != PCRE2_UNSET) {
	    match_start = ovector[2];
	    match_len = ovector[3] - ovector[2];
	}
	rc = dnhash_add(h, dn, match_start, match_len, matched);
    }
    pcre2_match_data_free(match_data);
    return rc;
}

// DNs of one level of the group walk; it grows, as a group tree can be wide
struct dnlist {
    char **dn;
    size_t count;
    size_t size;
};

static void dnlist_add(struct dnlist *l, const char *dn)
{
    if (l->count == l->size) {
	l->size = l->size ? 2 * l->size : 64;
	l->dn = Xrealloc(l->dn, l->size * sizeof(char *));
    }
    l->dn[l->count++] = Xstrdup(dn);
}

static void dnlist_clear(struct dnlist *l)
{
    for (size_t i = 0; i < l->count; i++)
	free(l->dn[i]);
    l->count = 0;
}

static void dnlist_free(struct dnlist *l)
{
    dnlist_clear(l);
    free(l->dn);
}

// the search filter fmt with in, escaped as in RFC 4515 3, for its one %s; on the heap: the value can be long
static char *filter_new(const char *fmt, const char *in)
{
    static const char hex[] = "0123456789abcdef";
    char *value = Xcalloc(3, strlen(in) + 1);	// calloc() checks the product
    char *o = value;
    for (; *in; in++)
	if (*in == '*' || *in == '(' || *in == ')' || *in == '\\') {
	    *o++ = '\\';
	    *o++ = hex[(u_char) * in >> 4];
	    *o++ = hex[(u_char) * in & 15];
	} else
	    *o++ = *in;
    *o = 0;
    size_t n = strlen(fmt) + strlen(value);
    char *filter = Xcalloc(1, n);
    snprintf(filter, n, fmt, value);
    free(value);
    return filter;
}

// searches of the group walk in flight at a time: slapd limits them per connection (conn_max_pending)
#define GROUP_SEARCHES_PENDING 64

// results of the group walks: the group list is complete, or not because of the server or of the data of the user
#define GROUPS_COMPLETE 0
#define GROUPS_SERVER_ERROR -1
#define GROUPS_USER_ERROR -2

// Wait for the result of one group search. missing: what noSuchObject is (the search base does not exist).
static int group_search_result(LDAP *ldap, int msgid, LDAPMessage **res, int missing)
{
    struct timeval tv = {.tv_sec = ldap_timeout };
    int rc = ldap_result(ldap, msgid, LDAP_MSG_ALL, &tv, res);
    if (rc == 0) {
	ldap_abandon_ext(ldap, msgid, NULL, NULL);
	fprintf(stderr, "%d: group search: %s\n", __LINE__, ldap_err2string(LDAP_TIMEOUT));
	return GROUPS_SERVER_ERROR;
    }
    int err = LDAP_OTHER;
    if (rc < 0 || (rc = ldap_parse_result(ldap, *res, &err, NULL, NULL, NULL, NULL, 0)) != LDAP_SUCCESS) {
	if (rc < 0)
	    ldap_get_option(ldap, LDAP_OPT_RESULT_CODE, &rc);
	fprintf(stderr, "%d: group search: %s\n", __LINE__, ldap_err2string(rc));
	return GROUPS_SERVER_ERROR;
    }
    // a continuation reference: entries of another server, which the back-end does not follow
    if ((err == LDAP_SUCCESS || err == LDAP_SIZELIMIT_EXCEEDED) && ldap_count_references(ldap, *res) > 0)
	err = LDAP_REFERRAL;
    if (err == LDAP_SUCCESS)
	return GROUPS_COMPLETE;
    fprintf(stderr, "%d: group search: %s\n", __LINE__, ldap_err2string(err));
    // the number of groups of one user is no fault of the server
    if (err == LDAP_SIZELIMIT_EXCEEDED)
	return GROUPS_USER_ERROR;
    return err == LDAP_NO_SUCH_OBJECT ? missing : GROUPS_SERVER_ERROR;
}

// one walk from all direct groups: each group is found first at its lowest level, whatever the order; GROUPS_*
static int dnhash_add_entry(LDAP *ldap, struct dnhash **h, struct berval **direct, int level)
{
    if (level < 1 && ldap_group_depth != -2)
	return 0;

    struct dnlist list[2] = { 0 };
    int cur = 0;
    for (int i = 0; direct[i]; i++)
	if (!dnhash_match(h, direct[i]->bv_val))
	    dnlist_add(&list[cur], direct[i]->bv_val);
    level--;

    int error = 0;
    while (!error && list[cur].count && (level > 0 || ldap_group_depth == -2)) {
	char *attrs[] = { "memberOf", NULL };
	int next = cur ^ 1;

	for (size_t first = 0; first < list[cur].count; first += GROUP_SEARCHES_PENDING) {
	    int msgid[GROUP_SEARCHES_PENDING];
	    int success = 0;
	    for (size_t i = first; i < list[cur].count && i < first + GROUP_SEARCHES_PENDING; i++) {
		int rc = ldap_search_ext(ldap, list[cur].dn[i], LDAP_SCOPE_BASE, "(objectClass=*)", attrs, 0, NULL, NULL, NULL, ldap_sizelimit,
					 &msgid[success]);
		if (rc == LDAP_SUCCESS)
		    success++;
		else {
		    fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));
		    error = GROUPS_SERVER_ERROR;
		    break;
		}
	    }
	    // a fault in the data of the user must not hide a server error of a search in flight
	    for (int i = 0; error != GROUPS_SERVER_ERROR && i < success; i++) {
		LDAPMessage *res = NULL;
		// a memberOf value of a group that the server does not have; a result can have the type of its first message
		int rc = group_search_result(ldap, msgid[i], &res, GROUPS_USER_ERROR);
		if (rc == GROUPS_COMPLETE && ldap_count_entries(ldap, res) != 1) {
		    // the group is not visible: its parent groups are not known
		    fprintf(stderr, "%d: group search: no entry for %s\n", __LINE__, list[cur].dn[first + i]);
		    rc = GROUPS_USER_ERROR;
		}
		if (rc != GROUPS_COMPLETE)
		    error = rc;
		else if (!error) {
		    LDAPMessage *entry = ldap_first_entry(ldap, res);

		    BerElement *be = NULL;
		    for (char *attribute = ldap_first_attribute(ldap, entry, &be); attribute; attribute = ldap_next_attribute(ldap, entry, be)) {
			struct berval **v = ldap_get_values_len(ldap, entry, attribute);
			if (v && !strcasecmp(attribute, "memberOf"))
			    for (int j = 0; v[j]; j++)
				if (!dnhash_match(h, v[j]->bv_val))
				    dnlist_add(&list[next], v[j]->bv_val);
			ldap_value_free_len(v);
			ldap_memfree(attribute);
		    }
		    if (be)
			ber_free(be, 0);
		}
		if (res)
		    ldap_msgfree(res);
	    }
	    if (error)
		break;
	}
	dnlist_clear(&list[cur]);
	cur = next;
	level--;
    }

    dnlist_free(&list[0]);
    dnlist_free(&list[1]);
    return error;
}

// GROUPS_*
static int dnhash_add_entry_groupOfNames(LDAP *ldap, struct dnhash **h, char *dn, int level)
{
    if (level < 1 && ldap_group_depth != -2)
	return 0;

    struct dnlist list[2] = { 0 };
    int cur = 0;
    dnlist_add(&list[cur], dn);

    int error = 0;
    do {
	char *attrs[] = { "member", NULL };
	int next = cur ^ 1;

	for (size_t first = 0; first < list[cur].count; first += GROUP_SEARCHES_PENDING) {
	    int msgid[GROUP_SEARCHES_PENDING];
	    int success = 0;
	    for (size_t i = first; i < list[cur].count && i < first + GROUP_SEARCHES_PENDING; i++) {
		char *filter = filter_new(ldap_filter_group, list[cur].dn[i]);
		int rc = ldap_search_ext(ldap, base_dn_group, scope_group, filter, attrs, 0, NULL, NULL, NULL, ldap_sizelimit, &msgid[success]);
		free(filter);
		if (rc == LDAP_SUCCESS)
		    success++;
		else {
		    fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));
		    error = GROUPS_SERVER_ERROR;
		    break;
		}
	    }
	    // a size limit must not hide a server error of a search in flight
	    for (int i = 0; error != GROUPS_SERVER_ERROR && i < success; i++) {
		LDAPMessage *res = NULL;
		// noSuchObject: LDAP_BASE_GROUP does not exist
		int rc = group_search_result(ldap, msgid[i], &res, GROUPS_SERVER_ERROR);
		if (rc != GROUPS_COMPLETE)
		    error = rc;
		else if (!error) {
		    for (LDAPMessage * entry = ldap_first_entry(ldap, res); entry; entry = ldap_next_entry(ldap, entry)) {
			char *gdn = ldap_get_dn(ldap, entry);
			if (!dnhash_match(h, gdn))
			    dnlist_add(&list[next], gdn);
			ldap_memfree(gdn);
		    }
		}
		if (res)
		    ldap_msgfree(res);
	    }
	    if (error)
		break;
	}
	dnlist_clear(&list[cur]);
	cur = next;
	level--;
    } while (!error && list[cur].count && (level > 0 || ldap_group_depth == -2));

    dnlist_free(&list[0]);
    dnlist_free(&list[1]);
    return error;
}

struct ad_error_codes {
    char *id;
    char *text;
};

static struct ad_error_codes ad_error_codes[] = {
    { "525", "Invalid credentials." },	// "User not found.", actually
    { "52e", "Invalid credentials." },
    { "530", "Not permitted to logon at this time." },
    { "531", "Not permitted to logon at this workstation." },
    { "532", "Password expired." },
    { "533", "Account disabled." },
    { "701", "Account expired." },
    { "773", "User must reset password." },
    { "775", "User account locked." },
    { NULL, NULL },
};

static char *translate_ldap_error(char *err /* from ldap_err2string() */ , char *diag /* detailed errror */ , char **out /* freed by caller */ )
{
    if (capabilities & CAP_AD && diag && ad_result_regex) {
	struct ad_error_codes *a = NULL;
	pcre2_match_data *match_data = pcre2_match_data_create_from_pattern(ad_result_regex, NULL);
	int pcre_res = mypcre2_match((pcre2_code *) ad_result_regex, (PCRE2_SPTR8) diag, (PCRE2_SIZE) strlen(diag), 0, 0, match_data, NULL);
	if (pcre_res > 0) {
	    PCRE2_SIZE *ovector = pcre2_get_ovector_pointer(match_data);
	    // the data code in place: the server decides its length
	    const char *id = diag + ovector[2];
	    size_t match_len = ovector[3] - ovector[2];
	    a = ad_error_codes;
	    while (a->id && (strlen(a->id) != match_len || strncmp(a->id, id, match_len)))
		a++;
	}
	pcre2_match_data_free(match_data);
	if (a && a->id) {
	    size_t out_len = 30 + strlen(a->text);
	    *out = Xcalloc(1, out_len);
	    snprintf(*out, out_len, "Permission denied: %s", a->text);
	    return *out;
	}
    }
    if (!err && !diag)
	return "Permission denied.";
    size_t len = 30 + (err ? strlen(err) : 0) + (diag ? strlen(diag) : 0);
    // on the heap: the server decides the length of diag
    char *message = Xcalloc(1, len);
    snprintf(message, len, "%s%s%s", err ? err : "", (err && diag) ? ": " : "", diag ? diag : "");
    if (!strcmp(message, "invalidCredentials")) {
	free(message);
	return "Permission denied.";
    }
    for (char *m = message; *m; m++)
	if (*m == '\n')
	    *m = ' ';
    size_t out_len = len + 30;
    *out = Xcalloc(1, out_len);
    snprintf(*out, out_len, "Permission denied (%s).", message);
    free(message);
    return *out;
}

// the AD bind error allows a password change: 532 (password expired) or 773 (must reset password)
static int ad_password_must_change(const char *diag)
{
    if (!diag || !ad_dsid_regex)
	return 0;
    pcre2_match_data *match_data = pcre2_match_data_create_from_pattern(ad_dsid_regex, NULL);
    int pcre_res = mypcre2_match((pcre2_code *) ad_dsid_regex, (PCRE2_SPTR8) diag, (PCRE2_SIZE) strlen(diag), 0, 0, match_data, NULL);
    pcre2_match_data_free(match_data);
    return pcre_res > 0;
}

static pthread_mutex_t mutex_lock;

// the n ASCII digits at *s as a number, -1 for another character; *s moves past the digits
static int gt_digits(const char **s, const char *end, int n)
{
    int v = 0;
    for (int i = 0; i < n; i++, (*s)++) {
	if (*s == end || **s < '0' || **s > '9')
	    return -1;
	v = 10 * v + **s - '0';
    }
    return v;
}

// seconds as time_t; a 32-bit time_t gets the nearest time that it can hold
static time_t to_time_t(long long seconds)
{
    if (sizeof(time_t) < sizeof(long long))
	return seconds > INT32_MAX ? INT32_MAX : (seconds < INT32_MIN ? INT32_MIN : (time_t) seconds);
    return (time_t) seconds;
}

// the days from 1970-01-01 to a date of the proleptic Gregorian calendar
static long long days_from_civil(long long y, int m, int d)
{
    y -= m < 3;
    long long era = (y >= 0 ? y : y - 399) / 400;
    long long yoe = y - era * 400;
    long long doy = (153 * (m + (m > 2 ? -3 : 9)) + 2) / 5 + d - 1;
    return era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy - 719468;
}

// the POSIX time (whole seconds) of an LDAP GeneralizedTime (RFC 4517 3.3.13); -1 for another value
static int generalized_time(const struct berval *bv, time_t *t)
{
    static const int mdays[] = { 31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
    const char *s = bv->bv_val, *end = bv->bv_val + bv->bv_len;
    int year = gt_digits(&s, end, 4);
    int month = gt_digits(&s, end, 2);
    int day = gt_digits(&s, end, 2);
    int hour = gt_digits(&s, end, 2);
    if (year < 0 || month < 1 || month > 12 || day < 1 || day > mdays[month - 1] || hour < 0 || hour > 23)
	return -1;
    if (month == 2 && day == 29 && (year % 4 || (year % 100 == 0 && year % 400)))
	return -1;
    int minute = 0, second = 0, unit = 3600;
    if (s < end && *s >= '0' && *s <= '9') {
	minute = gt_digits(&s, end, 2);
	unit = 60;
	if (minute < 0 || minute > 59)
	    return -1;
	if (s < end && *s >= '0' && *s <= '9') {
	    second = gt_digits(&s, end, 2);
	    unit = 1;
	    if (second < 0 || second > 60)
		return -1;
	}
    }
    // the whole seconds of the fraction: a decimal carry from the last digit
    int fraction = 0;
    if (s < end && (*s == '.' || *s == ',')) {
	const char *first = ++s;
	if (s == end || *s < '0' || *s > '9')
	    return -1;
	while (s < end && *s >= '0' && *s <= '9')
	    s++;
	for (const char *d = s; d > first; d--)
	    fraction = ((d[-1] - '0') * unit + fraction) / 10;
    }
    int zone = 0;
    if (s < end && *s == 'Z')
	s++;
    else if (s < end && (*s == '+' || *s == '-')) {
	int sign = (*s++ == '-') ? -1 : 1;
	int zone_hour = gt_digits(&s, end, 2), zone_minute = 0;
	if (zone_hour < 0 || zone_hour > 23)
	    return -1;
	if (s < end) {
	    zone_minute = gt_digits(&s, end, 2);
	    if (zone_minute < 0 || zone_minute > 59)
		return -1;
	}
	zone = sign * (3600 * zone_hour + 60 * zone_minute);
    } else
	return -1;
    if (s != end)
	return -1;
    // POSIX time has no leap seconds: timegm() can count them (TZ=right/UTC)
    long long minute_start = 86400 * days_from_civil(year, month, day) + 3600 * hour + 60 * minute - zone;
    // a leap second is the last second of a UTC day
    if (second == 60 && (minute_start % 86400 + 86400) % 86400 != 86340)
	return -1;
    *t = to_time_t(minute_start + second + fraction);
    return 0;
}

// len bytes of s on stderr, bytes other than printable ASCII as \xHH; the caller locks stderr
static void print_printable(const char *s, size_t len)
{
    for (size_t i = 0; i < len; i++) {
	unsigned char c = (unsigned char) s[i];
	if (c < 0x20 || c > 0x7e)
	    fprintf(stderr, "\\x%02x", c);
	else
	    fputc(c, stderr);
    }
}

// a krbPasswordExpiration that is not a GeneralizedTime; MAVIS reads stderr lines of up to 8191 bytes
static void not_a_generalized_time(const struct berval *bv, const char *dn)
{
    size_t dn_len = strlen(dn);
    flockfile(stderr);
    fprintf(stderr, "%d: krbPasswordExpiration \"", __LINE__);
    print_printable(bv->bv_val, bv->bv_len > 64 ? 64 : bv->bv_len);
    fputs(bv->bv_len > 64 ? "...\" of " : "\" of ", stderr);
    print_printable(dn, dn_len > 1024 ? 1024 : dn_len);
    fputs(dn_len > 1024 ? "... is not a GeneralizedTime: no expiry\n" : " is not a GeneralizedTime: no expiry\n", stderr);
    funlockfile(stderr);
}

static void av_write(av_ctx *ac, uint32_t result)
{
    // only an ACK answer has the password state: a FAIL after a wrong password goes to the next module too
    char *answer = av_get(ac, AV_A_RESULT);
    if (!answer || strcmp(answer, AV_V_RESULT_OK)) {
	av_unset(ac, AV_A_PASSWORD_MUSTCHANGE);
	av_unset(ac, AV_A_PASSWORD_EXPIRY);
    } else {
	// the directory checks each password: the daemon must not keep a hash of it
	char *tactype = av_get(ac, AV_A_TACTYPE);
	if (tactype && (!strcmp(tactype, AV_V_TACTYPE_AUTH) || !strcmp(tactype, AV_V_TACTYPE_CHPW)))
	    av_set(ac, AV_A_PASSWORD_ONESHOT, "1");
    }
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

// GIDS: the primary gid, then the gidNumber of each memberUid group. Each posixGroup with the primary gid counts, with
// each name. memberUid holds the uid of the entry (caseExactIA5Match), which can differ from the user name of the request.
// "(memberUid=<value>)" at out, the value escaped as RFC 4515 3 asks (also a NUL); out has room for 3 * len + 13
static char *add_memberuid(char *out, const char *value, size_t len)
{
    static const char hex[] = "0123456789abcdef";
    out = stpcpy(out, "(memberUid=");
    for (size_t i = 0; i < len; i++)
	if (!value[i] || value[i] == '*' || value[i] == '(' || value[i] == ')' || value[i] == '\\') {
	    *out++ = '\\';
	    *out++ = hex[(u_char) value[i] >> 4];
	    *out++ = hex[(u_char) value[i] & 15];
	} else
	    *out++ = value[i];
    return stpcpy(out, ")");
}

// The content of a universal string type of BER as UTF-8 to out (size bytes), as pyasn1 decodes it for the Python
// back-end. -1: another type, or a code point that is not valid in the type.
static int ber_string_utf8(ber_tag_t tag, const u_char *s, size_t n, char *out, size_t size, size_t *len)
{
    // bytes per code unit (0: UTF-8) and the highest code point
    size_t width;
    u_int max;
    switch (tag) {
    case 0x0c:			// UTF8String
	width = 0, max = 0x10ffff;
	break;
    case 0x12:			// NumericString
    case 0x13:			// PrintableString
    case 0x16:			// IA5String
    case 0x17:			// UTCTime
    case 0x18:			// GeneralizedTime
    case 0x1a:			// VisibleString
	width = 1, max = 0x7f;
	break;
    case 0x07:			// ObjectDescriptor
    case 0x14:			// TeletexString
    case 0x15:			// VideotexString
    case 0x19:			// GraphicString
    case 0x1b:			// GeneralString
	width = 1, max = 0xff;
	break;
    case 0x1e:			// BMPString, UTF-16BE
	width = 2, max = 0x10ffff;
	break;
    case 0x1c:			// UniversalString, UTF-32BE
	width = 4, max = 0x10ffff;
	break;
    default:
	return -1;
    }
    size_t o = 0;
    for (size_t i = 0; i < n;) {
	u_int c = 0;
	if (!width) {
	    size_t k = s[i] < 0x80 ? 1 : s[i] < 0xc2 ? 0 : s[i] < 0xe0 ? 2 : s[i] < 0xf0 ? 3 : s[i] < 0xf5 ? 4 : 0;
	    if (!k || k > n - i)
		return -1;
	    c = k == 1 ? s[i] : s[i] & (0x7f >> k);
	    for (size_t j = 1; j < k; j++) {
		if ((s[i + j] & 0xc0) != 0x80)
		    return -1;
		c = c << 6 | (s[i + j] & 0x3f);
	    }
	    // no overlong form
	    if ((k == 3 && c < 0x800) || (k == 4 && c < 0x10000))
		return -1;
	    i += k;
	} else {
	    if (width > n - i)
		return -1;
	    for (size_t j = 0; j < width; j++)
		c = c << 8 | s[i++];
	    if (width == 2 && c >= 0xd800 && c <= 0xdbff && n - i >= 2 && (s[i] & 0xfc) == 0xdc) {
		c = 0x10000 + ((c - 0xd800) << 10) + (((u_int) (s[i] & 3) << 8 | s[i + 1]));
		i += 2;
	    }
	}
	if (c > max || (c >= 0xd800 && c <= 0xdfff))
	    return -1;
	size_t k = c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
	if (k > size - o)
	    return -1;
	static const u_char lead[] = { 0, 0, 0xc0, 0xe0, 0xf0 };
	out[o++] = (char) (lead[k] | (c >> (6 * (k - 1))));
	for (size_t j = k - 1; j > 0; j--)
	    out[o++] = (char) (0x80 | ((c >> (6 * (j - 1))) & 0x3f));
    }
    *len = o;
    return 0;
}

// An RFC 4514 hexstring (hex digits, without the "#") of one BER element of a character string type, as UTF-8 to out
// (size bytes). -1: not valid BER, another type, or more bytes after the element.
static int ber_string(const char *hex, size_t hexlen, char *out, size_t size, size_t *len)
{
    if (!hexlen || hexlen & 1)
	return -1;
    struct berval in = { .bv_len = hexlen / 2, .bv_val = Xcalloc(1, hexlen / 2) };
    for (size_t i = 0; i < hexlen; i += 2) {
	if (!isxdigit((u_char) hex[i]) || !isxdigit((u_char) hex[i + 1])) {
	    free(in.bv_val);
	    return -1;
	}
	char h[3] = { hex[i], hex[i + 1], 0 };
	in.bv_val[i / 2] = (char) strtol(h, NULL, 16);
    }
    int rc = -1;
    // a length field of at most 4 bytes, as liblber reads on each system (sizeof(ber_len_t)); liblber refuses an
    // indefinite length and a length longer than the data
    BerElement *ber = in.bv_len < 2 || (u_char) in.bv_val[1] <= 0x84 ? ber_init(&in) : NULL;
    struct berval value;
    ber_tag_t tag = ber ? ber_skip_element(ber, &value) : LBER_DEFAULT;
    ber_len_t rest = 1;
    if (tag != LBER_DEFAULT && ber_get_option(ber, LBER_OPT_REMAINING_BYTES, &rest) == LBER_OPT_SUCCESS && !rest)
	rc = ber_string_utf8(tag, (u_char *) value.bv_val, value.bv_len, out, size, len);
    if (ber)
	ber_free(ber, 1);
    free(in.bv_val);
    return rc;
}

// The uid value in the RDN of dn (also in a multi-valued RDN) to out (size bytes): the attribute type uid, userid or its
// OID, the value without the escapes of RFC 4514, or as BER for an unescaped leading "#". -1: none, or not valid BER.
static int rdn_uid(const char *dn, char *out, size_t size, size_t *len)
{
    static const char *types[] = { "uid=", "userid=", "0.9.2342.19200300.100.1.1=", NULL };
    for (const char *d = dn; *d && *d != ',';) {
	size_t t = 0;
	for (int i = 0; !t && types[i]; i++)
	    if (!strncasecmp(d, types[i], strlen(types[i])))
		t = strlen(types[i]);
	d += t;
	const char *value = d;
	size_t n = 0;
	// a backslash at the end of dn is not part of the value, as in the Perl and Python back-ends
	while (*d && *d != ',' && *d != '+' && !(*d == '\\' && !d[1])) {
	    char c = *d++;
	    if (c == '\\' && isxdigit((u_char) d[0]) && isxdigit((u_char) d[1])) {
		char hex[3] = { d[0], d[1], 0 };
		c = (char) strtol(hex, NULL, 16);
		d += 2;
	    } else if (c == '\\')
		c = *d++;
	    if (t && n == size)
		return -1;
	    if (t)
		out[n++] = c;
	}
	if (t && *value == '#')
	    return ber_string(value + 1, (size_t) (d - value - 1), out, size, len);
	if (t) {
	    *len = n;
	    return 0;
	}
	if (*d != '+')
	    break;
	d++;
    }
    return -1;
}

static u_char lower_ascii(u_char c)
{
    return c >= 'A' && c <= 'Z' ? c + 'a' - 'A' : c;
}

// uid is caseIgnoreMatch (RFC 4519); only ASCII letters, as in the Perl and Python back-ends, and a NUL counts
static int same_uid(const struct berval *uid, const char *s, size_t len)
{
    if (uid->bv_len != len)
	return 0;
    for (size_t i = 0; i < len; i++)
	if (lower_ascii((u_char) uid->bv_val[i]) != lower_ascii((u_char) s[i]))
	    return 0;
    return 1;
}

// The memberUid value of the login: the uid value that equals the user name of the request (ignoring case), else the uid
// of the RDN. -1: none fits. No other fallback: an ACL can hide uid values from LDAP_USER, so the only visible value can
// be the name of another user. The user name of the request is no
// fallback: the login filter can match another attribute, and the name can be the uid of another entry.
static int login_uid(struct berval **uids, char *username, char *dn, char **value, size_t *len)
{
    size_t n = strlen(username);
    if (!uids || !*uids)
	return -1;
    for (int i = 0; uids[i]; i++)
	if (same_uid(uids[i], username, n)) {
	    *value = uids[i]->bv_val, *len = n;
	    return 0;
	}
    // on the heap: a DN can be long; a BER value as UTF-8 is not longer than its hexstring
    size_t size = dn ? strlen(dn) + 1 : 0;
    char *rdn = dn ? Xcalloc(1, size) : NULL;
    int rdn_has_uid = rdn && !rdn_uid(dn, rdn, size, &n);
    for (int i = 0; rdn_has_uid && uids[i]; i++)
	if (same_uid(uids[i], rdn, n)) {
	    *value = uids[i]->bv_val, *len = n;
	    free(rdn);
	    return 0;
	}
    free(rdn);
    return -1;
}

// uid: the memberUid value (see login_uid()), NULL for no memberUid search; no gid and no uid: GIDS unset, no search
static int add_posixgroups(LDAP *ldap, av_ctx *ac, char *gid, char *uid, size_t uid_len)
{
    char *filter_uid = NULL;
    if (uid) {
	// on the heap: a uid value can be long
	filter_uid = Xcalloc(1, sizeof("(&(objectclass=posixGroup))") + 3 * uid_len + 13);
	strcpy(add_memberuid(stpcpy(filter_uid, "(&(objectclass=posixGroup)"), uid, uid_len), ")");
    }

    char *filter[2] = { gid ? filter_new("(&(objectclass=posixGroup)(gidNumber=%s))", gid) : NULL, filter_uid };
    char *attrs[] = { "cn", "gidNumber", NULL };
    int msgid[2] = { -1, -1 };

    // both searches in flight, the results read in this order
    for (int i = 0; i < 2; i++) {
	if (!filter[i])
	    continue;
	int rc = ldap_search_ext(ldap, base_dn_posixgroup, scope_posixgroup, filter[i], attrs, 0, NULL, NULL, NULL, ldap_sizelimit, &msgid[i]);
	if (rc != LDAP_SUCCESS) {
	    fprintf(stderr, "%d: posixGroup search: %s\n", __LINE__, ldap_err2string(rc));
	    free(filter[0]);
	    free(filter[1]);
	    return GROUPS_SERVER_ERROR;
	}
    }
    free(filter[0]);
    free(filter[1]);

    // GIDS comes from this lookup only, as in the Perl back-end; also for an answer after a search error
    av_set(ac, AV_A_GIDS, gid);

    // both results before the first name: a name that the list cannot carry must not hide a search error, and a size
    // limit of one search must not hide a server error of the other
    LDAPMessage *res[2] = { NULL, NULL };
    int groups = GROUPS_COMPLETE;
    for (int i = 0; i < 2 && groups != GROUPS_SERVER_ERROR; i++)
	if (msgid[i] > -1) {
	    // noSuchObject: LDAP_BASE_POSIXGROUP does not exist
	    int rc = group_search_result(ldap, msgid[i], &res[i], GROUPS_SERVER_ERROR);
	    if (rc != GROUPS_COMPLETE)
		groups = rc;
	}

    if (groups != GROUPS_COMPLETE) {
	for (int i = 0; i < 2; i++)
	    if (res[i])
		ldap_msgfree(res[i]);
	return groups;
    }

    for (int i = 0; i < 2; i++) {
	if (!res[i])
	    continue;
	for (LDAPMessage * entry = ldap_first_entry(ldap, res[i]); entry; entry = ldap_next_entry(ldap, entry)) {
	    struct berval **cn = ldap_get_values_len(ldap, entry, "cn");
	    // each name of the group
	    for (int j = 0; cn && cn[j]; j++)
		add_list_value(ac, AV_A_TACMEMBER, cn[j]->bv_val, cn[j]->bv_len);
	    ldap_value_free_len(cn);
	    if (i == 1) {
		struct berval **g = ldap_get_values_len(ldap, entry, "gidNumber");
		if (g && *g)
		    av_add(ac, AV_A_GIDS, ",", "%s", g[0]->bv_val);
		ldap_value_free_len(g);
	    }
	}
	ldap_msgfree(res[i]);
    }
    return GROUPS_COMPLETE;
}

// a unicodePwd value of AD: the password in double quotes, as UTF-16LE; 0: success
static int ad_unicode_pwd(const char *pw, char **out, size_t *out_len)
{
    // on the heap: a module before this one can send a long password
    size_t len = strlen(pw);
    size_t n = len + 2;
    char *quoted = Xcalloc(1, n);
    *quoted = '"';
    memcpy(quoted + 1, pw, len);
    quoted[len + 1] = '"';
    int res = utf8_to_utf16le(quoted, n, out, out_len);
    free(quoted);
    return res;
}

static void *run_thread(void *arg)
{
    av_ctx *ac = (av_ctx *) arg;
    LDAP *ldap = NULL;
    // the group searches of a password change connect to this server too: the user binds and changes the password here
    struct peer peer = {.known = 0 };
    struct ldap_conncb keep = {.lc_add = peer_keep,.lc_del = peer_drop,.lc_arg = &peer };
    struct ldap_conncb same = {.lc_add = peer_same,.lc_del = peer_none,.lc_arg = &peer };
    if (LDAP_SUCCESS != LDAP_init(&ldap, &keep, &capabilities)) {
	// ldap_initialize() may have succeeded, and a failed bind keeps the connection open
	if (ldap)
	    ldap_unbind_ext_s(ldap, NULL, NULL);
	av_set(ac, AV_A_RESULT, AV_V_RESULT_ERROR);
	av_write(ac, MAVIS_FINAL);
	return NULL;
    }

    int result = MAVIS_DOWN;

    char *attrs[] = {
	"shadowExpire", "memberOf", "dn", "uidNumber", "gidNumber", "loginShell",
	"homeDirectory", "sshPublicKey", "krbPasswordExpiration", "uid", ldap_tacmember_attr, NULL
    };
    char *username = av_get(ac, AV_A_USER);
    // a worker can find the server type after a failed start, so choose the default filter for each request
    const char *user_filter = ldap_filter ? ldap_filter : (capabilities & CAP_AD) ? "(&(objectclass=user)(sAMAccountName=%s))" : "(uid=%s)";
    char *filter = filter_new(user_filter, username);

    LDAPMessage *res = NULL;
    int rc = ldap_search_ext_s(ldap, base_dn, scope, filter, attrs, 0, NULL, NULL, NULL, ldap_sizelimit, &res);
    free(filter);
    if (rc != LDAP_SUCCESS)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(rc));

    if (rc == LDAP_SUCCESS && ldap_count_entries(ldap, res) != 1) {
	ldap_msgfree(res);
	av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	result = MAVIS_FINAL;
    } else if (rc == LDAP_SUCCESS) {
	LDAPMessage *entry = ldap_first_entry(ldap, res);

	char *dn = ldap_get_dn(ldap, entry);
	av_set(ac, AV_A_DN, dn);

	time_t expiry = 0;
	int has_expiry = 0;	// a GeneralizedTime can be before 1970
	int has_shadow_expire = 0;

	char *tactype = av_get(ac, AV_A_TACTYPE);
	int is_auth = !strcmp(tactype, AV_V_TACTYPE_AUTH) || !strcmp(tactype, AV_V_TACTYPE_CHPW);

	BerElement *be = NULL;
	struct dnhash **hash = dnhash_new();
	struct berval **memberof = NULL;
	struct berval **uids = NULL;
	char *gid = NULL;

	for (char *attribute = ldap_first_attribute(ldap, entry, &be); attribute; attribute = ldap_next_attribute(ldap, entry, be)) {
	    struct berval **v = ldap_get_values_len(ldap, entry, attribute);
	    if (v) {
		// also if LDAP_TACMEMBER is uid or gidNumber
		if (!strcasecmp(attribute, "uid"))
		    uids = v;
		else if (!strcasecmp(attribute, "gidNumber") && *v) {
		    av_set(ac, AV_A_GID, v[0]->bv_val);
		    gid = av_get(ac, AV_A_GID);
		}
		if (!strcasecmp(attribute, "memberOf") && ldap_skip_memberof != 1) {
		    memberof = v;
		    if (ldap_skip_groupofnames < 0)
			ldap_skip_groupofnames = 1;
		} else if (ldap_tacmember_attr && !strcasecmp(attribute, ldap_tacmember_attr)) {
		    for (int i = 0; v[i]; i++)
			add_list_value(ac, AV_A_TACMEMBER, v[i]->bv_val, v[i]->bv_len);
		} else if (!strcasecmp(attribute, "sshPublicKey")) {
		    for (int i = 0; v[i]; i++)
			add_list_value(ac, AV_A_SSHKEY, v[i]->bv_val, v[i]->bv_len);
		} else if (*v) {
		    if (!strcasecmp(attribute, "uidNumber")) {
			av_set(ac, AV_A_UID, v[0]->bv_val);
		    } else if (!strcasecmp(attribute, "loginShell")) {
			av_set(ac, AV_A_SHELL, v[0]->bv_val);
		    } else if (!strcasecmp(attribute, "homeDirectory")) {
			av_set(ac, AV_A_HOME, v[0]->bv_val);
		    }
		}
		if (v != memberof && v != uids)
		    ldap_value_free_len(v);
	    }
	    ldap_memfree(attribute);
	}
	if (be)
	    ber_free(be, 0);
	// not in the loop: LDAP_TACMEMBER can name shadowExpire
	struct berval **shadow = ldap_get_values_len(ldap, entry, "shadowExpire");
	if (shadow && *shadow) {
	    has_shadow_expire = 1;
	    long long days = strtoll(shadow[0]->bv_val, NULL, 10);
	    if (days > -1) {
		expiry = to_time_t(days > LLONG_MAX / 86400 ? LLONG_MAX : 86400 * days);
		has_expiry = 1;
	    }
	}
	if (shadow)
	    ldap_value_free_len(shadow);
	// as in the Perl and Python back-ends: krbPasswordExpiration only without shadowExpire, and only to log in
	struct berval **krb = (has_shadow_expire || !is_auth) ? NULL : ldap_get_values_len(ldap, entry, "krbPasswordExpiration");
	if (krb && *krb) {
	    // a malformed value does not refuse the login; the user bind checks the password
	    if (generalized_time(*krb, &expiry))
		not_a_generalized_time(*krb, dn);
	    else
		has_expiry = 1;
	}
	if (krb)
	    ldap_value_free_len(krb);
	ldap_msgfree(res);

	if (ldap_tacmember_map_ou) {
	    // Skip the entry's RDN. Keep the LDAP spelling of each parent OU value.
	    char *d = dn;
	    while (*d && *d != ',')
		d += (*d == '\\' && d[1]) ? 2 : 1;
	    while (*d) {
		char *attribute = ++d;
		while (*d && *d != ',' && *d != '+')
		    d += (*d == '\\' && d[1]) ? 2 : 1;
		if (!strncasecmp(attribute, "ou=", 3)) {
		    char *value = attribute + 3;
		    add_list_value(ac, AV_A_TACMEMBER, value, (size_t) (d - value));
		}
	    }
	}

	// AUTH and CHPW read the groups only after the password check: a wrong password causes no group search
	int read_groups = 0;
	int as_user = 0;	// the connection is bound as the user
	if (is_auth) {
	    char *cap = av_get(ac, AV_A_CALLER_CAP);
	    int caller_cap_chpw = (cap && strstr(cap, ":chpw:"));

	    if (has_expiry && expiry < time(NULL)) {
		av_set(ac, AV_A_USER_RESPONSE, "Password has expired.");
		if (caller_cap_chpw && (capabilities & (CAP_PWMODIFY | CAP_AD)))
		    av_set(ac, AV_A_PASSWORD_MUSTCHANGE, "1");
		else {
		    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
		    av_write(ac, MAVIS_FINAL);
		    dnhash_drop(hash);
		    if (memberof)
			ldap_value_free_len(memberof);
		    if (uids)
			ldap_value_free_len(uids);
		    ldap_memfree(dn);
		    if (ldap)
			ldap_unbind_ext_s(ldap, NULL, NULL);
		    return NULL;
		}
	    }
	    rc = LDAP_bind_user(ldap, dn, av_get(ac, AV_A_PASSWORD));
	    if (rc == LDAP_SUCCESS) {
		av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
		result = MAVIS_FINAL;
		read_groups = as_user = 1;
	    } else {
		char *diag = NULL;
		char *out = NULL;
		ldap_get_option(ldap, LDAP_OPT_DIAGNOSTIC_MESSAGE, (void *) &diag);
		char *err = ldap_err2string(rc);
		if (rc == LDAP_INVALID_CREDENTIALS && (capabilities & CAP_AD) && caller_cap_chpw && ad_password_must_change(diag)) {
		    if (!strcmp(tactype, AV_V_TACTYPE_AUTH)) {
			av_set(ac, AV_A_USER_RESPONSE, "Password has expired.");
			av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
			av_set(ac, AV_A_PASSWORD_MUSTCHANGE, "1");
			result = MAVIS_FINAL;
		    }
		    // the failed bind left the connection anonymous (RFC 4511 4.2.1): the bind of LDAP_USER below
		    read_groups = 1;
		} else {
		    av_set(ac, AV_A_USER_RESPONSE, translate_ldap_error(err, diag, &out));
		    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
		    // a refused password change ends here, as before: no other module may change the password
		    if (!strcmp(tactype, AV_V_TACTYPE_CHPW))
			result = MAVIS_FINAL;
		}
		if (out)
		    free(out);
		if (diag)
		    ldap_memfree(diag);
	    }
	} else {		// INFO
	    result = MAVIS_FINAL;
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
	    read_groups = 1;
	}

	// The group searches run as LDAP_USER for each request type, as for INFO. AUTH binds as LDAP_USER again; after an
	// AD "must change" bind failure the connection is anonymous and needs that bind too. CHPW keeps the user on this
	// connection (one user bind, so an OpenLDAP ppolicy grace login counts once, and a ppolicy reset permits only the
	// change there) and searches on a connection of its own.
	int is_chpw = !strcmp(tactype, AV_V_TACTYPE_CHPW);
	LDAP *search = ldap;
	// a group search runs only for the posixGroup lookup, memberOf values below the depth limit, or the groupOfNames walk
	// (the posixGroup lookup also without a gidNumber: memberUid makes a user a member of a posixGroup)
	// only the uid of the login: another uid value of the entry can be the name of another user
	char *uid = NULL;
	size_t uid_len = 0;
	if (ldap_skip_posixgroup != 1)
	    login_uid(uids, username, dn, &uid, &uid_len);	// uid stays NULL if none fits
	int posix = ldap_skip_posixgroup != 1 && (gid || uid);
	int walk = posix || (memberof && (ldap_group_depth == -2 || ldap_group_depth > 1))
	    || (ldap_skip_groupofnames != 1 && (ldap_group_depth == -2 || ldap_group_depth > 0));
	int search_rc = LDAP_SUCCESS;	// not rc: that one holds the result of the user bind
	int backend_error = 0;	// of the bind or a group search below, not a RESULT of the request
	if (read_groups && is_chpw && as_user && walk)
	    search_rc = LDAP_init(&search, &same, &capabilities);
	else if (read_groups && is_auth && !(is_chpw && as_user) && (walk || is_chpw))	// the AD change after "must change" too
	    search_rc = LDAP_bind(ldap, ldap_dn, ldap_pw);
	if (search_rc != LDAP_SUCCESS) {
	    fprintf(stderr, "%d: %s: %s\n", __LINE__, ldap_dn ? ldap_dn : "(anonymous)", ldap_err2string(search_rc));
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_ERROR);
	    result = MAVIS_FINAL;
	    read_groups = 0;
	    backend_error = 1;
	}
	if (read_groups) {
	    if (ldap_skip_posixgroup != 1 && !uid && uids && *uids)
		fprintf(stderr, "user %s: no uid value of the entry is the login or the uid of the RDN: no memberUid search\n",
			username);
	    // also without a search: GIDS comes from this lookup only
	    int groups = ldap_skip_posixgroup != 1 ? add_posixgroups(search, ac, gid, uid, uid_len) : GROUPS_COMPLETE;
	    if (groups == GROUPS_COMPLETE && memberof)
		groups = dnhash_add_entry(search, hash, memberof, ldap_group_depth);
	    if (groups == GROUPS_COMPLETE && ldap_skip_groupofnames != 1)
		groups = dnhash_add_entry_groupOfNames(search, hash, dn, ldap_group_depth);
	    if (groups == GROUPS_COMPLETE) {
		for (int i = 0; i < 256; i++)
		    for (struct dnhash * h = hash[i]; h; h = h->next)
			if (h->add) {
			    add_list_value(ac, AV_A_MEMBEROF, h->name, h->len);
			    add_list_value(ac, AV_A_TACMEMBER, h->name + h->match_start, h->match_len);
			}
	    } else {
		// a backend error lets the fallback users of the realm log in: not for a fault in the data of one user
		if (groups == GROUPS_USER_ERROR)
		    fprintf(stderr, "user %s: the group list is not complete, the answer fails\n", av_get(ac, AV_A_USER));
		av_set(ac, AV_A_RESULT, groups == GROUPS_USER_ERROR ? AV_V_RESULT_FAIL : AV_V_RESULT_ERROR);
		result = MAVIS_FINAL;
		read_groups = 0;
		backend_error = groups != GROUPS_USER_ERROR;
	    }
	}
	// an error answer has no groups and no list: a value that a reader refuses must not change it to FAIL
	if (backend_error) {
	    av_unset(ac, AV_A_GIDS);
	    for (int i = 0; i < AV_A_ARRAYSIZE; i++)
		if (av_list_attribute(i))
		    av_unset(ac, i);
	}
	// a group that the list cannot carry: the answer fails before a password change
	if (av_lists_check(ac) > -1) {
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	    result = MAVIS_FINAL;
	    read_groups = 0;
	}
	if (search && search != ldap)
	    ldap_unbind_ext_s(search, NULL, NULL);
	dnhash_drop(hash);
	if (memberof)
	    ldap_value_free_len(memberof);
	if (uids)
	    ldap_value_free_len(uids);

	// the change runs as the user, or as LDAP_USER after an AD "must change" bind failure
	if (read_groups && is_chpw) {
	    if (capabilities & CAP_AD) {
		char *oldpw16 = NULL;
		size_t oldpw16_len = 0;
		char *newpw16 = NULL;
		size_t newpw16_len = 0;

		if (!ad_unicode_pwd(av_get(ac, AV_A_PASSWORD), &oldpw16, &oldpw16_len)
		    && !ad_unicode_pwd(av_get(ac, AV_A_PASSWORD_NEW), &newpw16, &newpw16_len)) {

		    struct berval oldber;
		    oldber.bv_len = oldpw16_len;
		    oldber.bv_val = oldpw16;
		    struct berval *oldval[] = { &oldber, NULL };
		    LDAPMod oldattr;
		    oldattr.mod_bvalues = oldval;
		    oldattr.mod_type = "unicodePwd";
		    oldattr.mod_op = LDAP_MOD_DELETE | LDAP_MOD_BVALUES;

		    struct berval newber;
		    newber.bv_len = newpw16_len;
		    newber.bv_val = newpw16;
		    struct berval *newval[] = { &newber, NULL };
		    LDAPMod newattr;
		    newattr.mod_bvalues = newval;
		    newattr.mod_type = "unicodePwd";
		    newattr.mod_op = LDAP_MOD_ADD | LDAP_MOD_BVALUES;

		    LDAPMod *mod[3];
		    mod[0] = &oldattr;
		    mod[1] = &newattr;
		    mod[2] = NULL;

		    int rc = ldap_modify_ext_s(ldap, dn, mod, NULL, NULL);

		    if (rc == LDAP_SUCCESS) {
			av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
		    } else {
			av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
			av_set(ac, AV_A_USER_RESPONSE, ldap_err2string(rc));
		    }
		} else {
		    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
		    av_set(ac, AV_A_USER_RESPONSE, "The password is not valid UTF-8.");
		}
		if (oldpw16)
		    free(oldpw16);
		if (newpw16)
		    free(newpw16);
	    } else if (capabilities & CAP_PWMODIFY) {
		BerElement *ber = ber_alloc_t(LBER_USE_DER);
		ber_printf(ber, "{tststsN}",
			   LDAP_TAG_EXOP_MODIFY_PASSWD_ID, dn,
			   LDAP_TAG_EXOP_MODIFY_PASSWD_OLD, av_get(ac, AV_A_PASSWORD), LDAP_TAG_EXOP_MODIFY_PASSWD_NEW, av_get(ac, AV_A_PASSWORD_NEW));

		struct berval bv = { 0, NULL };
		ber_flatten2(ber, &bv, 0);
		int rc = ldap_extended_operation_s(ldap, LDAP_EXOP_MODIFY_PASSWD, &bv, NULL, NULL, NULL, NULL);
		ber_free(ber, 1);

		if (rc == LDAP_SUCCESS) {
		    av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
		} else {
		    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
		    av_set(ac, AV_A_USER_RESPONSE, ldap_err2string(rc));
		}
	    } else {
		av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	    }
	    result = MAVIS_FINAL;
	}

	ldap_memfree(dn);
    } else {
	ldap_msgfree(res);
	av_set(ac, AV_A_RESULT, AV_V_RESULT_ERROR);
	result = MAVIS_FINAL;
    }
    ldap_unbind_ext_s(ldap, NULL, NULL);
    av_write(ac, result);
    return NULL;
}

// filter_new() gives the filter to snprintf() with one string argument
static void check_filter(const char *name, const char *filter)
{
    int conversions = 0;
    for (const char *p = filter; conversions >= 0 && *p; p++)
	if (*p == '%') {
	    p++;
	    if (*p == 's')
		conversions++;
	    else if (*p != '%')
		conversions = -1;
	}
    if (conversions != 1) {
	fprintf(stderr, "%s \"%s\": the filter must have %%s exactly once and no other %% conversion (%%%% for a %%)\n", name, filter);
	exit(EXIT_FAILURE);
    }
}

static void set_scope(char *scope_str, int *scope)
{
    if (!strcasecmp(scope_str, "base"))
	*scope = LDAP_SCOPE_BASE;
    else if (!strcasecmp(scope_str, "one") || !strcasecmp(scope_str, "level") || !strcasecmp(scope_str, "onelevel"))
	*scope = LDAP_SCOPE_ONELEVEL;
    else if (!strcasecmp(scope_str, "sub") || !strcasecmp(scope_str, "subtree"))
	*scope = LDAP_SCOPE_SUBTREE;
    else
	fprintf(stderr, "LDAP scope '%s' not recognized, will be ignored.\n", scope_str);
}

int main(int argc, char **argv __attribute__((unused)))
{
    backend_set_not_dumpable();

    if (argc > 1)
	usage();

    ldap_url = getenv("LDAP_HOSTS");
    if (!ldap_url)
	ldap_url = getenv("LDAP_URL");
    if (!ldap_url)
	ldap_url = "ldaps://localhost ldap://localhost";

    char *tmp;
    tmp = getenv("LDAP_SCOPE");
    if (tmp)
	set_scope(tmp, &scope);

    tmp = getenv("LDAP_SCOPE_GROUP");
    if (tmp)
	set_scope(tmp, &scope_group);

    tmp = getenv("LDAP_SCOPE_POSIXGROUP");
    if (tmp)
	set_scope(tmp, &scope_posixgroup);

    base_dn = getenv("LDAP_BASE");
    if (!base_dn) {
	fprintf(stderr, "No Base DN specified, aborting.\n");
	exit(EXIT_FAILURE);
    }

    base_dn_group = getenv("LDAP_BASE_GROUP");
    if (!base_dn_group)
	base_dn_group = base_dn;

    base_dn_posixgroup = getenv("LDAP_BASE_POSIXGROUP");
    if (!base_dn_posixgroup)
	base_dn_posixgroup = base_dn;

    tmp = getenv("LDAP_TIMEOUT");
    if (tmp)
	ldap_timeout = atoi(tmp);

    tmp = getenv("LDAP_NETWORK_TIMEOUT");
    if (tmp)
	ldap_network_timeout = atoi(tmp);

    tmp = getenv("LDAP_SIZELIMIT");
    if (tmp)
	ldap_sizelimit = atoi(tmp);

    tmp = getenv("LDAP_MEMBEROF_REGEX");
    if (!tmp) {
	fprintf(stderr, "Please consider customizing \"LDAP_MEMBEROF_REGEX\", otherwise it will match all groups.\n");
	tmp = "^cn=([^,]+),.*";
    }
    PCRE2_SIZE erroffset;
    int errcode = 0;
    ldap_memberof_regex = mypcre2_compile((PCRE2_SPTR8) tmp, PCRE2_ZERO_TERMINATED, PCRE2_CASELESS | PCRE2_UTF, &errcode, &erroffset, NULL);
    if (!ldap_memberof_regex) {
	PCRE2_UCHAR buffer[256];
	pcre2_get_error_message(errcode, buffer, sizeof(buffer));
	fprintf(stderr, "In PCRE2 expression \"%s\" at offset %d: %s", tmp, (int) erroffset, buffer);
    }

    tmp = getenv("LDAP_MEMBEROF_FILTER");
    errcode = 0;
    if (tmp) {
	ldap_memberof_filter = mypcre2_compile((PCRE2_SPTR8) tmp, PCRE2_ZERO_TERMINATED, PCRE2_CASELESS | PCRE2_UTF, &errcode, &erroffset, NULL);
	if (!ldap_memberof_filter) {
	    PCRE2_UCHAR buffer[256];
	    pcre2_get_error_message(errcode, buffer, sizeof(buffer));
	    fprintf(stderr, "In PCRE2 expression \"%s\" at offset %d: %s", tmp, (int) erroffset, buffer);
	}
    }

    ldap_tacmember_attr = getenv("LDAP_TACMEMBER");
    if (!ldap_tacmember_attr)
	ldap_tacmember_attr = "tacMember";

    tmp = getenv("LDAP_NESTED_GROUP_DEPTH");
    if (tmp)
	ldap_group_depth = atoi(tmp);

    tmp = getenv("LDAP_TLS_PROTOCOL_MIN");
    if (tmp) {
	if (!strcmp(tmp, "TLS1_0"))
	    ldap_tls_protocol_min = LDAP_OPT_X_TLS_PROTOCOL_TLS1_0;
	else if (!strcmp(tmp, "TLS1_1"))
	    ldap_tls_protocol_min = LDAP_OPT_X_TLS_PROTOCOL_TLS1_1;
	else if (!strcmp(tmp, "TLS1_2"))
	    ldap_tls_protocol_min = LDAP_OPT_X_TLS_PROTOCOL_TLS1_2;
#ifdef LDAP_OPT_X_TLS_PROTOCOL_TLS1_3
	else if (!strcmp(tmp, "TLS1_3"))
	    ldap_tls_protocol_min = LDAP_OPT_X_TLS_PROTOCOL_TLS1_3;
#endif
	else
	    fprintf(stderr, "LDAP_TLS_PROTOCOL_MIN: %s unrecognized, ignoring\n", tmp);
    }

    ldap_filter = getenv("LDAP_FILTER");
    if (ldap_filter)
	check_filter("LDAP_FILTER", ldap_filter);
    ldap_filter_group = getenv("LDAP_FILTER_GROUP");
    if (ldap_filter_group)
	check_filter("LDAP_FILTER_GROUP", ldap_filter_group);
    ldap_dn = getenv("LDAP_USER");
    ldap_pw = getenv("LDAP_PASSWD");
    ldap_tacmember_map_ou = getenv("LDAP_TACMEMBER_MAP_OU") != NULL;

    tmp = getenv("LDAP_SKIP_MEMBEROF");
    if (tmp)
	ldap_skip_memberof = atoi(tmp);
    tmp = getenv("LDAP_SKIP_POSIXGROUP");
    if (tmp)
	ldap_skip_posixgroup = atoi(tmp);
    tmp = getenv("LDAP_SKIP_GROUPOFNAMES");
    if (tmp)
	ldap_skip_groupofnames = atoi(tmp);
    tmp = getenv("LDAP_SKIP_STARTTLS");
    if (tmp)
	ldap_skip_starttls = atoi(tmp);

    errcode = 0;
    ad_result_regex = mypcre2_compile((PCRE2_SPTR8) ",\\s+data\\s+([^,]+),", PCRE2_ZERO_TERMINATED, 0, &errcode, &erroffset, NULL);

    if (!ad_result_regex)
	fprintf(stderr, "trouble at line %d\n", __LINE__ - 1);
    if (!ad_result_regex) {
	PCRE2_UCHAR buffer[1024];
	pcre2_get_error_message(errcode, buffer, sizeof(buffer));
	fprintf(stderr, "PCRE2 error: %s\n", buffer);
    }

    ad_dsid_regex = mypcre2_compile((PCRE2_SPTR8) "DSID-.*, data (532|773)[, ]", PCRE2_ZERO_TERMINATED, 0, &errcode, &erroffset, NULL);
    if (!ad_dsid_regex)
	fprintf(stderr, "trouble at line %d\n", __LINE__ - 1);
    if (!ad_dsid_regex) {
	PCRE2_UCHAR buffer[1024];
	pcre2_get_error_message(errcode, buffer, sizeof(buffer));
	fprintf(stderr, "PCRE2 error: %s\n", buffer);
    }

    LDAP *ldap = NULL;
    int result = LDAP_init(&ldap, NULL, &capabilities);
    if (result)
	fprintf(stderr, "%d: %s\n", __LINE__, ldap_err2string(result));

    if (capabilities & CAP_389DS && (!ldap_dn || !ldap_pw))
	fprintf(stderr, "The 389 directory server will not return the memberOf attribute for anonymous binds. "
		"Please set the LDAP_USER and LDAP_PASSWD environment variables.\n");
    if (!ldap_filter_group)
	ldap_filter_group = "(&(objectclass=groupOfNames)(member=%s))";

    {
	struct rlimit rlim;
	getrlimit(RLIMIT_NOFILE, &rlim);
	rlim.rlim_cur = rlim.rlim_max;
	setrlimit(RLIMIT_NOFILE, &rlim);
    }

    while (1) {
	struct mavis_ext_hdr_v1 hdr;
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
#define BUFSIZE 4095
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
	char *user = av_get(ac, AV_A_USER);

	char *password = av_get(ac, AV_A_PASSWORD);
	if (password && !*password)
	    password = NULL;
	char *password_new = av_get(ac, AV_A_PASSWORD_NEW);
	if (password_new && !*password_new)
	    password_new = NULL;

	if (!tactype) {
	    av_write(ac, MAVIS_DOWN);
	} else if (!user || !*user) {
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	    av_write(ac, MAVIS_FINAL);
	} else if (!password && !strcmp(tactype, AV_V_TACTYPE_AUTH)) {
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	    av_write(ac, MAVIS_FINAL);
	} else if ((!password || !password_new) && !strcmp(tactype, AV_V_TACTYPE_CHPW)) {
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	    av_write(ac, MAVIS_FINAL);
	} else if (strcmp(tactype, AV_V_TACTYPE_AUTH) && strcmp(tactype, AV_V_TACTYPE_CHPW) && strcmp(tactype, AV_V_TACTYPE_INFO)) {
	    // this program checks only AUTH and CHPW and answers INFO: the next module, if any, decides; the result stays
	    av_write(ac, MAVIS_DOWN);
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

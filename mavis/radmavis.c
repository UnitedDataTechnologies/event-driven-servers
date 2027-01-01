/*
 * radmavis [ -c </path/to/freeradius_client.cfg> ] [group_attritute=<...>] [<option>=<...>] <...>
 *
 * $Id$
 */

#include "misc/sysconf.h"
#include "mavis.h"
#include <stdlib.h>
#include <string.h>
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

static void usage(void)
{
    fprintf(stderr,		// The comments are here to keep indent(1) from messing with code formatting.
	    "\n"		//
	    "Usage: radmavis <options>\n"	//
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
	    "  radmavis -c /etc/radcli/radiusclient.conf\n"
#else
	    "  radmavis authserver=localhost:1812:mysecret dictionary=/path/to/dictionary\n"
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

int main(int argc, char **argv)
{
    rc_handle *rh = NULL;
    char buf[4096], *user = NULL, *pass = NULL;
    int mfa = 0;
    enum { TACT_RADIUS, TACT_CHPW, TACT_OTHER } tact = TACT_RADIUS;
    VALUE_PAIR *send = NULL, *received = NULL;
    int group_attribute = -1;
    char *group_attribute_name = NULL;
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
	return ERROR_RC;
    }

    while (fgets(buf, sizeof(buf), stdin)) {
	int mavis_attr;
	char mavis_val[4096];
	if (2 == sscanf(buf, "%d%[^\n]\n", &mavis_attr, mavis_val) && *mavis_val) {
	    // the password goes back with the answer, unless an MFA request succeeds
	    if (mavis_attr != AV_A_PASSWORD)
		printf("%s", buf);
	    switch (mavis_attr) {
	    case AV_A_USER:
		user = strdup(mavis_val + 1);
		break;
	    case AV_A_PASSWORD:
		pass = strdup(mavis_val + 1);
		break;
	    case AV_A_TACTYPE:
		mfa = !strcmp(mavis_val + 1, AV_V_TACTYPE_MFA);
		if (mfa || !strcmp(mavis_val + 1, AV_V_TACTYPE_AUTH))
		    tact = TACT_RADIUS;
		else if (!strcmp(mavis_val + 1, AV_V_TACTYPE_CHPW))
		    tact = TACT_CHPW;
		else
		    tact = TACT_OTHER;
		break;
	    default:;
	    }
	} else if (!strcmp(buf, "=\n")) {
	    uint32_t service;
	    int result;
	    if (tact != TACT_RADIUS) {
		if (pass)
		    printf("%d %s\n", AV_A_PASSWORD, pass);
		if (tact == TACT_CHPW)	// RADIUS has no password change
		    printf("%d %s\n%d %s\n=%d\n", AV_A_USER_RESPONSE, "Password change is not supported.", AV_A_RESULT, AV_V_RESULT_FAIL,
			   MAVIS_FINAL);
		else		// not AUTH or MFA: the next module, if any, decides; the echo keeps the result
		    printf("=%d\n", MAVIS_DOWN);
		goto next;
	    }
	    // MFA: the RADIUS server asks the user for the second factor, as with radmavis-mt
	    char *radius_pass = mfa ? "push" : pass;
	    if (user && radius_pass) {
		rc_avpair_add(rh, &send, PW_USER_NAME, user, -1, 0);
		rc_avpair_add(rh, &send, PW_USER_PASSWORD, radius_pass, -1, 0);
		service = PW_AUTHENTICATE_ONLY;
		rc_avpair_add(rh, &send, PW_SERVICE_TYPE, &service, -1, 0);
#ifdef WITH_RADCLI
		*buf = 0;
#else
		strcpy(buf, "-");	// freeradius-client clears it for a reply that passes the check, and adds "\n" to each message
#endif
		result = rc_auth(rh, 0, send, &received, buf);
#ifndef WITH_RADCLI
		if (!strcmp(buf, "-"))
		    *buf = 0;
		else if (result != OK_RC && result != REJECT_RC)
		    result = BADRESP_RC;	// a server sent a challenge: the TIMEOUT_RC of the next server is no backend failure
#endif
		if (*buf) {
		    // a LF would end the line of the answer; the reader turns a CR back into a LF, as for radmavis-mt
		    for (char *t = buf; *t; t++)
			if (*t == '\n')
			    *t = '\r';
		    printf("%d %s\n", AV_A_COMMENT, buf);
		}
		if (received && !mfa && (group_attribute_name || group_attribute > -1)) {
		    // check for group attributes
		    av_ctx *ac = av_new(NULL, NULL);
		    int refused = 0;
		    for (VALUE_PAIR *r = received; r; r = r->next)
			if ((!strcmp(r->name, group_attribute_name) || ((int) group_attribute == (int) r->attribute))
			    && strncmp("CACS:", r->strvalue, 5)
			    && av_add_quoted(ac, AV_A_TACMEMBER, r->strvalue, r->type == PW_TYPE_STRING ? r->lvalue : strlen(r->strvalue))) {
			    fprintf(stderr, "user %s: a TACMEMBER value cannot be quoted, the answer fails\n", user);
			    refused = 1;
			}
		    // without one of its groups, a user could pass a rule that denies by group
		    if (refused)
			result = REJECT_RC;
		    else if (av_get(ac, AV_A_TACMEMBER))
			printf("%d %s\n", AV_A_TACMEMBER, av_get(ac, AV_A_TACMEMBER));
		    av_free(ac);
		}

	    } else
		result = REJECT_RC;

	    if (pass && !(mfa && result == OK_RC))
		printf("%d %s\n", AV_A_PASSWORD, pass);

	    if (mfa && result != OK_RC)
		result = REJECT_RC;	// a second factor that isn't accepted is a failed login, not a backend failure

	    switch (result) {
	    case OK_RC:
		if (!mfa) {
		    printf("%d 1\n", AV_A_PASSWORD_ONESHOT);
		    printf("%d %s\n", AV_A_DBPASSWORD, pass);
		}
		printf("%d %s\n", AV_A_RESULT, AV_V_RESULT_OK);
		printf("=%d\n", MAVIS_FINAL);
		break;
	    case REJECT_RC:
#ifdef WITH_RADCLI		/* freeradius-client has no CHALLENGE_RC */
	    case CHALLENGE_RC:	// radmavis can't relay a challenge
#else
	    case BADRESP_RC:	// freeradius-client: a challenge, or a reply that fails the check
#endif
		printf("%d %s\n", AV_A_RESULT, AV_V_RESULT_FAIL);
		printf("=%d\n", MAVIS_FINAL);
		break;
	    case TIMEOUT_RC:
#ifdef WITH_RADCLI
	    case BADRESP_RC:
#endif
	    case ERROR_RC:
		printf("%d %s\n", AV_A_RESULT, AV_V_RESULT_ERROR);
		printf("=%d\n", MAVIS_FINAL);
		break;
	    default:
		printf("=%d\n", MAVIS_DOWN);
		break;
	    }

	  next:
	    fflush(stdout);

	    rc_avpair_free(send);
	    rc_avpair_free(received);
	    send = NULL, received = NULL;
	    if (user) {
		free(user);
		user = NULL;
	    }
	    if (pass) {
		free(pass);
		pass = NULL;
	    }
	    mfa = 0;
	    tact = TACT_RADIUS;
	} else {
	    fprintf(stderr, "%s: Protocol violation. Exiting.\n", argv[0]);
	    exit(-1);
	}
    }

    exit(-1);
}

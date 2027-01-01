/*
 * pammavis [ -s service ]
 *
 * $Id$
 */

#include "misc/sysconf.h"
#include <string.h>
#include "mavis.h"
#include "misc/memops.h"
#include <pwd.h>
#include <sys/types.h>
#include <grp.h>
#include <errno.h>
#include <ctype.h>
#include <stdio.h>
#include <unistd.h>
#ifdef HAVE_SECURITY_PAM_APPL_H
#include <security/pam_appl.h>
#else
#include <pam/pam_appl.h>
#endif
#include "syscred.h"
#include "misc/version.h"
#include "misc/sig_segv.h"

static char *service = "mavis";

static void usage(void)
{
    fprintf(stderr,		// The comments are here to keep indent(1) from messing with code formatting.
	    "\n"		//
	    "Usage: pammavis <options>]\n"	//
	    "\n"		//
	    "Options:\n"	//
	    "  -s <service>     PAM service to use (default: mavis)\n"	//
	    "\n");
    exit(-1);
}

struct appdata {
    char *user;
    char *pass;
};


/*
 * The conversation function. Alas, OSF-RFC 86.0 doesn't go into
 * much detail, so this is largely based upon linux-pam documentation.
 */
static int pam_conv(int num_msg, PAM_CONV_ARG2_TYPE ** msg, struct pam_response **response, void *appdata_ptr)
{
    struct pam_response *reply = calloc(num_msg, sizeof(struct pam_response));

    for (int count = 0; count < num_msg; count++)
	switch (msg[count]->msg_style) {
	case PAM_PROMPT_ECHO_ON:
	    reply[count].resp = strdup(((struct appdata *) appdata_ptr)->user);
	    break;
	case PAM_PROMPT_ECHO_OFF:
	    reply[count].resp = strdup(((struct appdata *) appdata_ptr)->pass);
	case PAM_TEXT_INFO:
	    break;
	default:
	    while (--count > -1)
		free(reply[count].resp);
	    free(reply);
	    return PAM_CONV_ERR;	/* won't happen */
	}

    *response = reply;
    return PAM_SUCCESS;
}

static char *pam_user_copy(pam_handle_t *ph)
{
    const void *item = NULL;
    return pam_get_item(ph, PAM_USER, (void *) &item) == PAM_SUCCESS && item ? Xstrdup((char *) item) : NULL;
}

// pam_user: copies of PAM_USER after each step (a PAM module can change it)
static int check_auth(char *user, char *pass, int chpass, const char **pamerr, struct syscred_pam *pam_user)
{
    struct pam_conv pc = { 0 };
    struct appdata ad;
    pam_handle_t *ph;
    int res;

    ad.user = user, ad.pass = pass;
    *pamerr = NULL;		// no text of an earlier call
    syscred_pam_free(pam_user);

    pc.conv = &pam_conv;
    pc.appdata_ptr = &ad;

    res = pam_start(service, user, &pc, &ph);

    if (res != PAM_SUCCESS) {
	*pamerr = "pam_start() failed";
	return res;
    }

    res = chpass ? pam_chauthtok(ph, PAM_SILENT) : pam_authenticate(ph, PAM_SILENT);
    pam_user->name[pam_user->steps++] = pam_user_copy(ph);

    /* check whether user account is to be considered healthy */
    if (res == PAM_SUCCESS) {
	res = pam_acct_mgmt(ph, PAM_SILENT);
	pam_user->name[pam_user->steps++] = pam_user_copy(ph);
    }

    *pamerr = pam_strerror(ph, res);

    pam_end(ph, res);

    return res;
}

// the size of GIDS with the NUL; the manual names it
#define GIDS_LEN 2048

// A request with a password. c is the passwd entry from before PAM.
static int check_password(av_ctx *ac, struct syscred *c, char *user, int auth, int chpw)
{
    const char *pamerr = NULL;
    struct syscred_pam pam_user = { 0 };
    char *pass = av_get(ac, AV_A_PASSWORD);
    char *cap = av_get(ac, AV_A_CALLER_CAP);
    int res = check_auth(user, pass, 0, &pamerr, &pam_user);
    int mustchange = res == PAM_AUTHTOK_EXPIRED && auth && cap && strstr(cap, ":chpw:");

    if (res == PAM_USER_UNKNOWN) {
	syscred_pam_free(&pam_user);
	return MAVIS_DOWN;
    }
    if (res == PAM_SUCCESS || mustchange || (res == PAM_AUTHTOK_EXPIRED && chpw)) {
	// the entry of the user that PAM accepted, and its groups, before a password change
	enum syscred_status status = syscred_recheck(user, c);
	if (status == SYSCRED_OK)
	    status = syscred_pam_user(&pam_user, user, c);
	if (status == SYSCRED_OK)
	    status = syscred_groups(c, GIDS_LEN);
	syscred_pam_free(&pam_user);
	if (status != SYSCRED_OK)
	    return syscred_refuse(ac, c, status);
	if (chpw) {
	    pass = av_get(ac, AV_A_PASSWORD_NEW);
	    res = check_auth(user, pass, 1, &pamerr, &pam_user);
	    if (res == PAM_SUCCESS && (status = syscred_pam_user(&pam_user, user, c)) != SYSCRED_OK) {
		syscred_pam_free(&pam_user);
		return syscred_refuse(ac, c, status);
	    }
	}
    }
    syscred_pam_free(&pam_user);

    if (res == PAM_SUCCESS || mustchange) {
	syscred_accept(ac, c);
	av_set(ac, AV_A_DBPASSWORD, pass);
	if (res != PAM_SUCCESS)
	    av_set(ac, AV_A_PASSWORD_MUSTCHANGE, "1");
	else	// PAM checks each password: the daemon must not keep a hash of it
	    av_set(ac, AV_A_PASSWORD_ONESHOT, "1");
	av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
    } else {
	syscred_unset(ac);
	if (pamerr)
	    av_set(ac, AV_A_COMMENT, (char *) pamerr);
	av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
    }
    return MAVIS_FINAL;
}

// Changes ac into the answer, returns the result.
static int answer(av_ctx *ac)
{
    char *user = av_get(ac, AV_A_USER);
    char *pass = av_get(ac, AV_A_PASSWORD);
    char *tactype = av_get(ac, AV_A_TACTYPE);
    int auth = tactype && !strcmp(tactype, AV_V_TACTYPE_AUTH);
    int info = tactype && !strcmp(tactype, AV_V_TACTYPE_INFO);
    int chpw = tactype && !strcmp(tactype, AV_V_TACTYPE_CHPW);
    struct syscred c;
    enum syscred_status status;
    int result = MAVIS_FINAL;

    if (tactype && !auth && !info && !chpw)	// this program checks only AUTH and CHPW and answers INFO: the next module, if any, decides
	return MAVIS_DOWN;
    if (!user)
	return MAVIS_DOWN;
    if ((status = syscred_passwd(user, &c)) != SYSCRED_OK)	// no entry: as in pammavis-mt, the next module decides
	result = syscred_refuse(ac, &c, status);
    else if ((auth && !pass) || (chpw && (!pass || !av_get(ac, AV_A_PASSWORD_NEW)))) {
	syscred_unset(ac);
	av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
    } else if (pass && !info)	// INFO has no PAM step, as in pammavis-mt
	result = check_password(ac, &c, user, auth, chpw);
    else if ((status = syscred_groups(&c, GIDS_LEN)) != SYSCRED_OK)
	result = syscred_refuse(ac, &c, status);
    else {
	syscred_accept(ac, &c);
	if (info)
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
    }
    syscred_free(&c);
    return result;
}

int main(int argc, char **argv)
{
    extern char *optarg;
    extern int optind;
    int c;

    char buf[256];

    backend_set_not_dumpable();

    while ((c = getopt(argc, argv, "s:")) != EOF)
	switch (c) {
	case 's':
	    service = optarg;
	    break;
	default:
	    usage();
	    exit(EX_OK);
	}

    if (argv[optind])
	usage();

    if (snprintf(buf, sizeof(buf), "/etc/pam.d/%s", service) < (int) sizeof(buf)) {
	if (access(buf, F_OK))
	    fprintf(stderr,
		    "Service file %s for PAM service %s does not exist, you may need to specify "
		    "a valid service using the '-s <service>' option.\n", buf, service);
    }

    if (geteuid())
	fprintf(stderr, "Not running as root, PAM may or may not work as expected.\n");

    av_ctx *ac = av_new(NULL, NULL);
    char *line = NULL;
    size_t size = 0;
    ssize_t len;
    while ((len = getline(&line, &size, stdin)) > 0) {
	if (!strcmp(line, "=\n")) {
	    // the answer replaces the request: it has the pairs of the request that the answer keeps
	    int result = answer(ac);
	    size_t n = av_array_to_char_len(ac);
	    char *out = Xcalloc(1, n);
	    int l = av_array_to_char(ac, out, n, NULL);
	    printf("%s=%d\n", l > 0 ? out : "", result);
	    fflush(stdout);
	    free(out);
	    av_free(ac);
	    ac = av_new(NULL, NULL);
	} else {
	    char *end = line;
	    if (isdigit((unsigned char) *line))
		(void) strtol(line, &end, 10);
	    if (end == line || *end != ' ' || line[len - 1] != '\n' || memchr(line, 0, len)) {
		fprintf(stderr, "%s: Protocol violation. Exiting.\n", argv[0]);
		exit(-1);
	    }
	    av_char_to_array(ac, line, NULL);
	}
    }

    exit(-1);
}

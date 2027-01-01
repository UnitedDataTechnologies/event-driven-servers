/*
 * pammavis-mt [ -s service ]
 '
 ' multithread-enabled pammavis variant, for use with external-mt
 *
 * $Id$
 */

#include "misc/sysconf.h"
#include <string.h>
#include "mavis.h"
#include "misc/memops.h"
#include <pwd.h>
#include <sys/types.h>
#include <sys/resource.h>
#include <grp.h>
#include <errno.h>
#include <stdio.h>
#include <unistd.h>
#include <pthread.h>
#include "mavis_mt.h"
#ifdef HAVE_SECURITY_PAM_APPL_H
#include <security/pam_appl.h>
#else
#include <pam/pam_appl.h>
#endif
#include "syscred.h"
#include "misc/version.h"
#include "misc/sig_segv.h"

static char *service = "mavis";

#define TRISTATE_DUNNO  0
#define TRISTATE_YES    1
#define TRISTATE_NO     2
static int is_mt = TRISTATE_DUNNO;

static void usage(void)
{
    fprintf(stderr,		// The comments are here to keep indent(1) from messing with code formatting.
	    "\n"		//
	    "Usage: pammavis-mt <options>]\n"	//
	    "\n"		//
	    "Options:\n"	//
	    "  -s <service>     PAM service to use (default: mavis)\n"	//
	    "  -o <string>      generate v1 test output on stdout\n"	//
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

static pthread_mutex_t mutex_lock;

static void av_write(av_ctx * ac, uint32_t result)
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

// the size of GIDS with the NUL; the manual names it
#define GIDS_LEN 4096
// getgrouplist() of one thread at a time
static pthread_mutex_t mutex_groups = PTHREAD_MUTEX_INITIALIZER;

struct job {
    av_ctx *ac;
    struct syscred cred;	// read before PAM
};

static enum syscred_status get_groups(struct syscred *c)
{
    pthread_mutex_lock(&mutex_groups);
    enum syscred_status status = syscred_groups(c, GIDS_LEN);
    pthread_mutex_unlock(&mutex_groups);
    return status;
}

static void *run_thread(void *arg)
{
    struct job *job = (struct job *) arg;
    av_ctx *ac = job->ac;
    const char *pamerr = NULL;
    struct syscred_pam pam_user = { 0 };
    char *user = av_get(ac, AV_A_USER);
    char *pass = av_get(ac, AV_A_PASSWORD);
    char *cap = av_get(ac, AV_A_CALLER_CAP);
    int chpw = !strcmp(av_get(ac, AV_A_TACTYPE), AV_V_TACTYPE_CHPW);
    int res = check_auth(user, pass, 0, &pamerr, &pam_user);
    int mustchange = res == PAM_AUTHTOK_EXPIRED && !chpw && cap && strstr(cap, ":chpw:");

    if (res == PAM_SUCCESS || mustchange || (res == PAM_AUTHTOK_EXPIRED && chpw)) {
	// the entry of the user that PAM accepted, and its groups, before a password change
	enum syscred_status status = syscred_recheck(user, &job->cred);
	if (status == SYSCRED_OK)
	    status = syscred_pam_user(&pam_user, user, &job->cred);
	if (status == SYSCRED_OK)
	    status = get_groups(&job->cred);
	syscred_pam_free(&pam_user);
	if (status != SYSCRED_OK) {
	    av_write(ac, syscred_refuse(ac, &job->cred, status));
	    goto done;
	}
	if (chpw) {
	    pass = av_get(ac, AV_A_PASSWORD_NEW);
	    res = check_auth(user, pass, 1, &pamerr, &pam_user);
	    if (res == PAM_SUCCESS && (status = syscred_pam_user(&pam_user, user, &job->cred)) != SYSCRED_OK) {
		av_write(ac, syscred_refuse(ac, &job->cred, status));
		goto done;
	    }
	}
    }

    if (res == PAM_SUCCESS) {
	syscred_accept(ac, &job->cred);
	av_set(ac, AV_A_DBPASSWORD, pass);
	// PAM checks each password: the daemon must not keep a hash of it
	av_set(ac, AV_A_PASSWORD_ONESHOT, "1");
	av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
    } else if (mustchange) {
	syscred_accept(ac, &job->cred);
	av_set(ac, AV_A_PASSWORD_MUSTCHANGE, "1");
	av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
    } else {
	syscred_unset(ac);
	if (pamerr)
	    av_set(ac, AV_A_COMMENT, (char *) pamerr);
	av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
    }
    av_write(ac, MAVIS_FINAL);
  done:
    syscred_pam_free(&pam_user);
    syscred_free(&job->cred);
    free(job);
    return NULL;
}

static void generate_test_output(char *arg)
{
    char s[strlen(arg) + 1];
    char *t = s;

    while (*arg) {
	if (*arg == '\\' && *(arg + 1) == 'n')
	    *t++ = '\n', arg++;
	else if (*arg == '\\' && *(arg + 1) == 'r')
	    *t++ = '\r', arg++;
	else
	    *t++ = *arg;
	arg++;
    }
    *t = 0;
    av_ctx *ac = av_new(NULL, NULL);
    av_char_to_array(ac, s, NULL);
    av_write(ac, MAVIS_FINAL);
}

int main(int argc, char **argv)
{
    extern char *optarg;
    extern int optind;
    int c;
    struct mavis_ext_hdr_v1 hdr;

    backend_set_not_dumpable();

    while ((c = getopt(argc, argv, "s:o:")) != EOF)
	switch (c) {
	case 's':
	    service = optarg;
	    break;
	case 'o':
	    is_mt = TRISTATE_YES;
	    generate_test_output(optarg);
	    exit(EX_OK);
	default:
	    usage();
	    exit(EX_OK);
	}

    if (argv[optind])
	usage();

    {
	char buf[256];
	if (snprintf(buf, sizeof(buf), "/etc/pam.d/%s", service) < (int) sizeof(buf)) {
	    if (access(buf, F_OK))
		fprintf(stderr,
			"Service file %s for PAM service %s does not exist, you may need to specify "
			"a valid service using the '-s <service>' option.\n", buf, service);
	}
    }

    if (geteuid())
	fprintf(stderr, "Not running as root, PAM may or may not work as expected.\n");

    {
	struct rlimit rlim;
	getrlimit(RLIMIT_NOFILE, &rlim);
	rlim.rlim_cur = rlim.rlim_max;
	setrlimit(RLIMIT_NOFILE, &rlim);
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
		struct pollfd pfd = { .events = POLLIN };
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

	char *user = av_get(ac, AV_A_USER);
	if (!user) {
	    fprintf(stderr, "User not set\n");
	    exit(-1);
	}
	struct job *job = Xcalloc(1, sizeof(struct job));
	enum syscred_status status;
	char *tactype = av_get(ac, AV_A_TACTYPE);
	job->ac = ac;
	if (!tactype) {
	    av_write(ac, MAVIS_DOWN);
	} else if (strcmp(tactype, AV_V_TACTYPE_AUTH) && strcmp(tactype, AV_V_TACTYPE_CHPW) && strcmp(tactype, AV_V_TACTYPE_INFO)) {
	    // this program checks only AUTH and CHPW and answers INFO: the next module, if any, decides; the result stays
	    av_write(ac, MAVIS_DOWN);
	} else if ((status = syscred_passwd(user, &job->cred)) != SYSCRED_OK) {
	    av_write(ac, syscred_refuse(ac, &job->cred, status));
	} else if ((!av_get(ac, AV_A_PASSWORD) && !strcmp(tactype, AV_V_TACTYPE_AUTH))
		   || ((!av_get(ac, AV_A_PASSWORD) || !av_get(ac, AV_A_PASSWORD_NEW)) && !strcmp(tactype, AV_V_TACTYPE_CHPW))) {
	    syscred_unset(ac);
	    av_set(ac, AV_A_RESULT, AV_V_RESULT_FAIL);
	    av_write(ac, MAVIS_FINAL);
	} else if (!strcmp(tactype, AV_V_TACTYPE_INFO)) {
	    if ((status = get_groups(&job->cred)) != SYSCRED_OK)
		av_write(ac, syscred_refuse(ac, &job->cred, status));
	    else {
		syscred_accept(ac, &job->cred);
		av_set(ac, AV_A_RESULT, AV_V_RESULT_OK);
		av_write(ac, MAVIS_FINAL);
	    }
	} else if (is_mt == TRISTATE_YES) {
	    pthread_t thread;
	    pthread_attr_t thread_attr;
	    char *fname = "pthread_attr_init";
	    int res = pthread_attr_init(&thread_attr);
	    if (!res) {
		fname = "pthread_create";
		if ((res = pthread_attr_setdetachstate(&thread_attr, PTHREAD_CREATE_DETACHED)))
		    fname = "pthread_attr_setdetachstate";
		else if ((res = mavis_mt_raise_stack(&thread_attr)))
		    fname = "mavis_mt_raise_stack";
		else
		    res = pthread_create(&thread, &thread_attr, run_thread, job);
		pthread_attr_destroy(&thread_attr);
	    }
	    if (res) {
		char *err = strerror(res);
		syscred_unset(ac);
		av_setf(ac, AV_A_COMMENT, "%s(): %s%s[%d]", fname, err ? err : "", err ? " " : "", res);
		fprintf(stderr, "%s\n", av_get(ac, AV_A_COMMENT));
		av_set(ac, AV_A_RESULT, AV_V_RESULT_ERROR);
		av_write(ac, MAVIS_FINAL);
	    } else
		job = NULL;	// the thread frees it
	} else {
	    run_thread(job);
	    job = NULL;
	}
	if (job) {
	    syscred_free(&job->cred);
	    free(job);
	}
    }
    exit(EX_OK);
}

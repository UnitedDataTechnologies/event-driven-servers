/*
 * sig_segv.c (C)1999-2011 by Marc Huber <Marc.Huber@web.de>
 *
 * $Id$
 *
 */

#ifndef __GNUC__
#define __attribute__(A)
#endif				/* __GNUC__ */

static const char rcsid[] __attribute__((used)) = "$Id$";

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <unistd.h>
#include <sysexits.h>
#include <signal.h>
#include <limits.h>
#include <time.h>
#include <sys/time.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include "misc/sysconf.h"
#include "misc/memops.h"
#include "mavis/log.h"
#include "misc/sig_segv.h"
#include "mavis/mavis.h"
#include "misc/version.h"
#ifdef HAVE_EXECINFO_H
#include <execinfo.h>
#endif
#ifdef __linux__
#include <sys/prctl.h>
#endif

static char *coredumpdir = NULL;
static char *gcorecmd = NULL;
static char *gdbcmd = NULL;

#ifdef SA_SIGINFO
void (*coredump_handler)(int, siginfo_t *, void *);

void catchsegv(int sig __attribute__((unused)), siginfo_t * sip __attribute__((unused)), void *uap __attribute__((unused)))
#else
void (*coredump_handler)(int);

void catchsegv(int sig __attribute__((unused)))
#endif
{
    char buf[1024];
    FILE *g;

    logmsg("Caught SIGSEGV");
    logmsg("Apologies ... this shouldn't have happened. Please verify that");
    logmsg("you are running the most current version from");
    logmsg("    https://github.com/tacplus-ng/event-driven-servers/");
    logmsg("The version you're currently running is " VERSION);
    logmsg("If this issue persists even with the most recent version:");
    logmsg("Reconfigure with --ggdb, recompile and reinstall. Then send");
    logmsg("a bug report via GitHub issues at");
    logmsg("    https://github.com/tacplus-ng/event-driven-servers/issues");
    logmsg("and include the backtraces.");
    logmsg("Please do NOT mail bug reports to the private mail address of");
    logmsg("the author, unless you have a prior permit for that.");
    logmsg("Thank you.");

    snprintf(buf, sizeof(buf), "CRASHPID=%lu", (long unsigned) getpid());
    putenv(buf); // No need for setenv() -- buf is stack-allocated, but this function never returns

#ifdef HAVE_EXECINFO_H
    {
	void *array[40];
	int len = backtrace(array, 40);
	char **c = backtrace_symbols(array, len);
	logmsg("EXECINFO: backtrace start");
	while (len-- > 0)
	    logmsg("EXECINFO: %d %s", len, c[len]);
	logmsg("EXECINFO: backtrace end");
    }
#endif				/* HAVE_EXECINFO_H */

    if (!gdbcmd)
	gdbcmd = "(printf 'bt\nq\n';sleep 3)|gdb -n -q -p $CRASHPID 2>/dev/null";
    g = popen(gdbcmd, "r");
    if (g) {
	logmsg("GDB: running: \"%s\"", gdbcmd);
	logmsg("GDB: backtrace start");
	while (fgets(buf, sizeof(buf), g))
	    logmsg("GDB: %s", buf);
	pclose(g);
	logmsg("GDB: backtrace end");
    }
#ifdef EXC_BAD_INSTRUCTION
    signal(EXC_BAD_INSTRUCTION, SIG_DFL);
#endif
#ifdef SIGBUS
    signal(SIGBUS, SIG_DFL);
#endif
    signal(SIGSEGV, SIG_DFL);

    if (coredumpdir) {
	char cdf[PATH_MAX];

	snprintf(cdf, sizeof(cdf), "%s/core.%.8lx", coredumpdir, (u_long) time(NULL));

	UNUSED_RESULT(seteuid(getuid()));
	UNUSED_RESULT(setegid(getgid()));

#if 0
	struct rlimit rlim;
	if (getrlimit(RLIMIT_CORE, &rlim)) {
	    logerr("getrlimit (%s:%d)", __FILE__, __LINE__);
	    exit(EX_OSERR);
	}

	rlim.rlim_cur = rlim.rlim_max;
	setrlimit(RLIMIT_CORE, &rlim);
#endif

	if (chdir(coredumpdir)) {
	    logerr("SIGSEGV: chdir(%s) (%s:%d)", coredumpdir, __FILE__, __LINE__);
	    exit(EX_NOPERM);
	}

	rename("core", cdf);
	logmsg("SIGSEGV: Trying to dump core in %s", coredumpdir);

	if (gcorecmd) {
	    g = popen(gcorecmd, "r");
	    if (g) {
		while (fgets(buf, sizeof(buf), g))
		    logmsg("GCORE: %s", buf);
		pclose(g);
	    }
	} else
	    abort();
    }
    exit(EX_UNAVAILABLE);
}

// no core file and no debugger access by other processes of the user (Linux only): memory holds passwords and keys
int set_not_dumpable(void)
{
#ifdef PR_SET_DUMPABLE
    return prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
#else
    return 0;
#endif
}

// the environment of a MAVIS back-end (environ if env is NULL), without earlier values of MAVIS_NODUMP_ENV; free() it
char **backend_env(char **env, char *coredump_dir)
{
    extern char **environ;
    size_t n = 0, len = strlen(MAVIS_NODUMP_ENV "=");

    if (!env)
	env = environ;
    while (env[n])
	n++;
    char **e = Xcalloc(n + 2, sizeof(char *));
    n = 0;
    for (char **p = env; *p; p++)
	if (strncmp(*p, MAVIS_NODUMP_ENV "=", len))
	    e[n++] = *p;
    if (!coredump_dir)
	e[n] = MAVIS_NODUMP_ENV "=1";
    return e;
}

// in the child of a MAVIS back-end, with env from backend_env(); returns only if execve() fails
void child_exec_backend(char *path, char **argv, char **env, char *coredump_dir)
{
    struct rlimit rlim = { 0, 0 };

    if (!coredump_dir && setrlimit(RLIMIT_CORE, &rlim)) {
	static const char msg[] = "setrlimit (RLIMIT_CORE) failed\n";	// write(): async-signal-safe
	UNUSED_RESULT(write(2, msg, sizeof(msg) - 1));
	_exit(EX_OSERR);
    }
    execve(path, argv, env);
}

// at the start of a MAVIS back-end: execve() set the dumpable flag again
void backend_set_not_dumpable(void)
{
    if (getenv(MAVIS_NODUMP_ENV) && set_not_dumpable()) {
	fprintf(stderr, "prctl (PR_SET_DUMPABLE): %s\n", strerror(errno));
	exit(EX_OSERR);
    }
}

void setup_sig_segv(char *coredump_dir, char *gcore_cmd, char *debug_cmd)
{
    struct sigaction sa;

    if (coredump_dir)
	coredumpdir = Xstrdup(coredump_dir);
    else if (set_not_dumpable())
	logerr("prctl(PR_SET_DUMPABLE) (%s:%d)", __FILE__, __LINE__);
    if (gcore_cmd)
	gcorecmd = Xstrdup(gcore_cmd);
    if (debug_cmd)
	gdbcmd = Xstrdup(debug_cmd);

    sigaction(SIGSEGV, NULL, &sa);
#ifdef SA_SIGINFO
    coredump_handler = sa.sa_sigaction;
    sa.sa_sigaction = catchsegv;
    sa.sa_flags |= SA_SIGINFO;
#else
    coredump_handler = sa.sa_handler;
    sa.sa_handler = catchsegv;
#endif
    if (!gcorecmd) {
#ifdef SA_NOMASK
	sa.sa_flags |= SA_NOMASK;
#endif				/* SA_NOMASK */
#ifdef SA_NODEFER
	sa.sa_flags |= SA_NODEFER;
#endif				/* SA_NODEFER */
	;
    }
#ifdef EXC_BAD_INSTRUCTION
    sigaction(EXC_BAD_INSTRUCTION, &sa, NULL);
#endif
#ifdef SIGBUS
    sigaction(SIGBUS, &sa, NULL);
#endif
    sigaction(SIGSEGV, &sa, NULL);
}

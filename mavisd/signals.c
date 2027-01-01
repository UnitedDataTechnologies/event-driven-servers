/*
 * signals.c
 * (C)1998-2011 by Marc Huber <Marc.Huber@web.de>
 * All rights reserved.
 *
 * $Id$
 *
 */

#ifndef __GNUC__
#define __attribute__(A)
#endif				/* __GNUC__ */

static const char rcsid[] __attribute__((used)) = "$Id$";

#include "mavisd/headers.h"
#include "misc/memops.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <sysexits.h>

// written by catchterm(), read by io_main(): terminate() runs outside the signal handler
static int term_pipe[2] = { -1, -1 };
static struct context term_ctx;
static pid_t master_pid;

static void terminate(struct context *ctx __attribute__((unused)), int cur __attribute__((unused)))
{
    logmsg("SIGTERM: Terminating");
    mavis_drop(mcx);
    pid_unlink(&common_data.pidfile);
    exit(EX_OK);
}

// epoll_ctl() failed for the pipe: mavisd would not see SIGTERM
static void term_pipe_error(struct context *ctx __attribute__((unused)), int cur __attribute__((unused)))
{
    logmsg("cannot watch the termination pipe. Exiting.");
    pid_unlink(&common_data.pidfile);
    exit(EX_OSERR);
}

// The signal can come while mavisd is in syslog() or malloc(): only async-signal-safe calls here.
static void catchterm(int i)
{
    if (getpid() != master_pid) {
	// a back-end before execv(): the signal ends it, as without this handler
	signal(i, SIG_DFL);
	raise(i);
	return;
    }
    int e = errno;
    // EAGAIN: the pipe is full, and terminate() runs anyway
    while (write(term_pipe[1], "", 1) < 0 && errno == EINTR);
    errno = e;
}

void setup_signals()
{
    master_pid = getpid();
    if (pipe(term_pipe)) {
	logerr("pipe (%s:%d)", __FILE__, __LINE__);
	exit(EX_OSERR);
    }
    for (int i = 0; i < 2; i++) {
	fcntl(term_pipe[i], F_SETFD, fcntl(term_pipe[i], F_GETFD, 0) | FD_CLOEXEC);
	fcntl(term_pipe[i], F_SETFL, fcntl(term_pipe[i], F_GETFL, 0) | O_NONBLOCK);
    }
    term_ctx.io = io;
    term_ctx.sock = term_pipe[0];
    io_register(io, term_ctx.sock, &term_ctx);
    io_set_cb_i(io, term_ctx.sock, (void *) terminate);
    io_set_cb_e(io, term_ctx.sock, (void *) term_pipe_error);
    io_set_i(io, term_ctx.sock);

    struct sigaction sa = { 0 };
    sigfillset(&sa.sa_mask);
    sa.sa_handler = catchterm;
    sa.sa_flags = SA_RESTART;
    sigaction(SIGTERM, &sa, NULL);
    signal(SIGPIPE, SIG_IGN);
    signal(SIGCHLD, SIG_IGN);
}

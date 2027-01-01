/*
 * scm_spawn.c
 *
 * (C)2000-2011 Marc Huber <Marc.Huber@web.de>
 * All rights reserved.
 *
 */

#include "misc/sysconf.h"
#include "spawnd_headers.h"
#include "misc/io_child.h"
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/uio.h>
#include <sys/un.h>
#include <unistd.h>
#include <sysexits.h>

static const char rcsid[] __attribute__((used)) = "$Id$";

// the listeners that spawnd_accepted() turned off at the limit of users, when a user slot is free again
void spawnd_resume_listeners(void)
{
    if (spawnd_data.listeners_closed || !spawnd_data.listeners_inactive || common_data.users_cur >= common_data.users_max_total)
	return;
    logmsg("resuming normal operation");
    spawnd_data.listeners_inactive = 0;
    // spawnd_accepted() set "overload backlog" in each mode; "reset" binds the listeners again below
    if (spawnd_data.overload != S_reset)
	for (int i = 0; i < spawnd_data.listeners_max; i++)
	    if (spawnd_data.listener_arr[i]->listen_backlog != spawnd_data.listener_arr[i]->overload_backlog)
		listen(spawnd_data.listener_arr[i]->fn, spawnd_data.listener_arr[i]->listen_backlog);
    if (spawnd_data.overload == S_reset) {
	for (int i = 0; i < spawnd_data.listeners_max; i++)
	    spawnd_bind_listener(spawnd_data.listener_arr[i], spawnd_data.listener_arr[i]->fn);
	spawnd_exit_if_unbound();
    }
    // the listener input, or the timer of the datagrams that wait in the queue of a UDP listener
    for (int i = 0; i < spawnd_data.listeners_max; i++)
	if (spawnd_data.listener_arr[i]->fn > -1)
	    spawnd_accepted_next(spawnd_data.listener_arr[i]);
}

// SCM_DYING retires a worker and releases the slots of its users.
static void spawnd_cleanup(struct spawnd_context *ctx, int resume)
{
    DebugIn(DEBUG_PROC);

    io_close(ctx->io, ctx->fn);

    while (io_sched_pop(ctx->io, ctx));

    int i;
    for (i = 0; i < common_data.servers_cur && ctx != spawnd_data.server_arr[i]; i++);
    if (i < common_data.servers_cur) {
	common_data.users_cur -= ctx->use;
	if (ctx->use)
	    resume = 1;
	ctx->use = 0;
	spawnd_adjust_tracking(i, -1);
	common_data.servers_cur--;
	spawnd_data.server_arr[i] = spawnd_data.server_arr[common_data.servers_cur];
	spawnd_adjust_tracking(common_data.servers_cur, i);
	spawnd_data.server_arr[common_data.servers_cur] = NULL;
    }
    if (resume)			// a worker that ends gives back its user slots too
	spawnd_resume_listeners();
    spawnd_users_limit();

    free(ctx);

    DebugOut(DEBUG_PROC);
}

void spawnd_cleanup_internal(struct spawnd_context *ctx, int fd __attribute__((unused)))
{
    spawnd_cleanup(ctx, 1);
}

int spawnd_spawn_child(pid_t * pidp)
{
    int socks[2];
    pid_t pid;
    int flags;
    int bufsize = spawnd_data.scm_bufsize;
    int one = 1;
    char *argv[10];
    int i = 0;
    char *deb = alloca(20);

    memset(&argv, 0, sizeof(argv));

    argv[i++] = spawnd_data.child_path;
    if (common_data.version_only)
	argv[i++] = "-v";
    if (common_data.parse_only)
	argv[i++] = "-P";
    if (common_data.debug) {
	argv[i++] = "-d";
	snprintf(deb, 20, "%u", common_data.debug);
	argv[i++] = deb;
    }
    if (common_data.debugstderr)
	argv[i++] = "-D";
    argv[i++] = spawnd_data.child_config;
    argv[i++] = spawnd_data.child_id;
    argv[i++] = NULL;

    if (socketpair(PF_UNIX, SOCK_DGRAM, 0, socks)) {
	logerr("socketpair (%s:%d)", __FILE__, __LINE__);
	exit(EX_OSERR);
    }
    if (spawnd_send_secret(socks[0])) {
	logerr("send (%s:%d)", __FILE__, __LINE__);
	exit(EX_OSERR);
    }

    switch ((pid = fork())) {
    case 0:
	// io_destroy(common_data.io, NULL);
	close(socks[0]);
	dup2(socks[1], 0);
	close(socks[1]);
	if (bufsize) {
	    setsockopt(0, SOL_SOCKET, SO_SNDBUF, (char *) &bufsize, (socklen_t) sizeof(bufsize));
	    setsockopt(0, SOL_SOCKET, SO_RCVBUF, (char *) &bufsize, (socklen_t) sizeof(bufsize));
	}
	setsockopt(0, SOL_SOCKET, SO_KEEPALIVE, (char *) &one, (socklen_t) sizeof(one));

	if (common_data.parse_only)
	    execv(spawnd_data.child_path, argv);
	else {
	    int ids = io_child_set_ids(spawnd_data.uid, spawnd_data.gid);
	    if (ids < 0) {
		logerr("Can't set the user and group ids to %lu:%lu", (u_long) spawnd_data.uid, (u_long) spawnd_data.gid);
		// spawnd ends when no worker has read the configuration yet
		_exit(EX_CONFIG);
	    }
	    if (ids > 0)
		logmsg("The user and group ids stay %lu:%lu: the change to %lu:%lu failed (%s)", (u_long) geteuid(), (u_long) getegid(),
		       (u_long) spawnd_data.uid, (u_long) spawnd_data.gid, strerror(errno));

	    if (spawnd_data.cwd && chdir(spawnd_data.cwd))
		logerr("Can't chdir to %s", spawnd_data.cwd);

	    execv(spawnd_data.child_path, argv);
	}

	logerr("execl (%s, ...) (%s:%d)", spawnd_data.child_path, __FILE__, __LINE__);
	if (!strchr(spawnd_data.child_path, '/'))
	    logmsg("Try calling %s with its absolute path, and this " "problem will go away.", spawnd_data.child_path);
	exit(EX_OSERR);
    case -1:
	logerr("fork (%s:%d)", __FILE__, __LINE__);
	exit(EX_OSERR);
    default:
	close(socks[1]);
	flags = fcntl(socks[0], F_GETFD, 0) | FD_CLOEXEC;
	fcntl(socks[0], F_SETFD, flags);
	if (bufsize) {
	    setsockopt(socks[0], SOL_SOCKET, SO_SNDBUF, (char *) &bufsize, (socklen_t) sizeof(bufsize));
	    setsockopt(socks[0], SOL_SOCKET, SO_RCVBUF, (char *) &bufsize, (socklen_t) sizeof(bufsize));
	}
	setsockopt(socks[0], SOL_SOCKET, SO_KEEPALIVE, (char *) &one, (socklen_t) sizeof(one));
	if (pidp)
	    *pidp = pid;

	return socks[0];
    }
}

static void recv_childmsg(struct spawnd_context *ctx, int cur)
{
    int max = -1;
    union {
	struct scm_data_accept sd;
	struct scm_data_udpreturn udpreturn;
	u_char buf[sizeof(struct scm_data_udpreturn) + SCM_UDP_DATA_MAX];
    } u;
    struct scm_data_accept *sd = &u.sd;
    int result = common_data.scm_recv_msg(cur, sd, sizeof(u), NULL);

    if (result)
	spawnd_cleanup_internal(ctx, cur);
    else
	switch (sd->type) {
	case SCM_DONE:
	    common_data.users_cur -= ((struct scm_data *) sd)->count, ctx->use -= ((struct scm_data *) sd)->count;
	    spawnd_resume_listeners();
	    spawnd_users_limit();	// the count can stay at the limit (SCM_UDPUSER)
	    break;
	case SCM_BAD_CFG:
	    if (!spawnd_data.config_read) {	// no worker read this configuration: the start fails
		logmsg("Child reported fatal configuration problem. Exiting.");
		exit(EX_CONFIG);
	    }
	    logmsg("Child reported fatal configuration problem.");	// as for its exit with EX_CONFIG
	    break;
	case SCM_DYING:
	    spawnd_cleanup(ctx, 0);
	    break;
	case SCM_MAX:		// a worker sends it after it read the configuration
	    spawnd_data.config_read = 1;
	    max = ((struct scm_data *) sd)->count;
	    if (common_data.users_max > max) {
		common_data.users_max = max;
		common_data.users_max_total = common_data.users_max * common_data.servers_max;
		logmsg("child limits maximum number of users to %d", common_data.users_max);
		spawnd_users_limit();	// the title, and the listeners stop if the users are at the lower limit
	    }
	    break;
	case SCM_KEEPALIVE:
	    break;
	case SCM_UDPRETURN:
	    spawnd_udp_return(&u.udpreturn);
	    break;
	case SCM_UDPUSER:	// a DTLS handshake that waited, after the cookie: a user again, after its SCM_DONE
	    common_data.users_cur += ((struct scm_data *) sd)->count, ctx->use += ((struct scm_data *) sd)->count;
	    spawnd_users_limit();
	    break;
	default:
	    logmsg("Child used unknown message type %d", (int) sd->type);
	}
}

// The listeners, for the checks of the first worker after the start (a SIGHUP starts spawnd again).
// No wait: the worker reads them after its configuration, and spawnd has more to do.
static void send_listeners(int s)
{
    int flags = fcntl(s, F_GETFL, 0);
    fcntl(s, F_SETFL, flags | O_NONBLOCK);
    for (int i = 0; i < spawnd_data.listeners_max; i++) {
	struct spawnd_context *l = spawnd_data.listener_arr[i];
	struct scm_data_listener sd = { 0 };
	spawnd_listener_data(l, SCM_LISTENER, &sd.sd);
	socklen_t len = (socklen_t) sizeof(sd.sa);
	if (l->fn < 0 || getsockname(l->fn, &sd.sa.sa, &len))	// the bound address has the port of "port = 0"
	    sd.sa = l->sa;
	if (l->fn > -1) {	// from the socket, as a connection gets it (an inetd listener too)
	    if (socket_vrf(l->fn, sd.vrf, sizeof(sd.vrf)) < 0)
		logerr("getsockopt() for the VRF failed (%s:%d)", __FILE__, __LINE__);
	} else {		// not bound yet: the VRF of the "vrf" setting
#ifdef VRF_BINDTODEVICE
	    if (l->vrf)
		snprintf(sd.vrf, sizeof(sd.vrf), "%s", l->vrf);
#endif
#ifdef VRF_RTABLE
	    snprintf(sd.vrf, sizeof(sd.vrf), "%d", l->vrf_id < 0 ? getrtable() : l->vrf_id);
#endif
	}
	if (common_data.scm_send_msg(s, (struct scm_data *) &sd, -1)) {
	    logmsg("spawnd did not send %d of %d listeners to the worker for its checks", spawnd_data.listeners_max - i, spawnd_data.listeners_max);
	    break;
	}
    }
    fcntl(s, F_SETFL, flags);
}

void spawnd_add_child()
{
    if (common_data.servers_cur < common_data.servers_max) {
	pid_t pid;
	int cur = spawnd_spawn_child(&pid);
	if (cur > -1) {
	    struct spawnd_context *ctx = spawnd_new_context(common_data.io);
	    ctx->pid = pid;
	    ctx->fn = cur;
	    ctx->tv = io_now;

	    io_register(common_data.io, cur, ctx);
	    io_set_cb_i(common_data.io, cur, (void *) recv_childmsg);
	    io_set_cb_h(common_data.io, cur, (void *) spawnd_cleanup_internal);
	    io_set_cb_e(common_data.io, cur, (void *) spawnd_cleanup_internal);
	    io_clr_cb_o(common_data.io, cur);
	    io_set_i(common_data.io, cur);
	    spawnd_data.server_arr[common_data.servers_cur++] = ctx;
	    if (!spawnd_data.listeners_sent) {
		spawnd_data.listeners_sent = 1;
		send_listeners(cur);
	    }
	}
    }
}

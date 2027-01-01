/*
 * scm.c
 *
 * UNIX domain socket interface for spawnd compliant applications
 * (C)2000-2011 Marc Huber <Marc.Huber@web.de>
 *
 * $Id$
 *
 */

#define __SCM_C__
#include "misc/sysconf.h"
#include "misc/memops.h"
#include "log.h"
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/uio.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>
#include <errno.h>

#include "mavis/mavis.h"
#include "misc/io_sched.h"

static const char rcsid[] __attribute__((used)) = "$Id$";

int scm_send_msg(int sock, struct scm_data *sd, int fd)
{
    struct iovec vector = {.iov_base = sd };
    switch (sd->type) {
    case SCM_ACCEPT:
	vector.iov_len = sizeof(struct scm_data_accept);
	break;
    case SCM_UDPDATA:
    case SCM_UDPDATA_MORE:
	vector.iov_len = sizeof(struct scm_data_udp) + ((struct scm_data_udp *) sd)->data_len;
	break;
    case SCM_UDPRETURN:
	vector.iov_len = sizeof(struct scm_data_udpreturn) + ((struct scm_data_udpreturn *) sd)->data_len;
	break;
    case SCM_LISTENER:
	vector.iov_len = sizeof(struct scm_data_listener);
	break;
    default:
	vector.iov_len = sizeof(struct scm_data);
    }

    struct msghdr msg = {.msg_iov = &vector,.msg_iovlen = 1 };

    char buf[CMSG_SPACE(sizeof(int))] __attribute__((aligned(8))) = { 0 };
    if (fd > -1) {
	msg.msg_control = (caddr_t) buf;
	msg.msg_controllen = sizeof(buf);
	struct cmsghdr *cmsg = CMSG_FIRSTHDR(&msg);
	cmsg->cmsg_level = SOL_SOCKET;
	cmsg->cmsg_type = SCM_RIGHTS;
	cmsg->cmsg_len = CMSG_LEN(sizeof(int));
	memcpy(CMSG_DATA(cmsg), &fd, sizeof(int));
	msg.msg_controllen = cmsg->cmsg_len;
    }
#ifndef MSG_NOSIGNAL
#define MSG_NOSIGNAL 0
#endif				/* MSG_NOSIGNAL */

    errno = 0;
    int res = sendmsg(sock, &msg, MSG_NOSIGNAL);
    if (res < 0) {
	int e = errno;		// the caller reads it
	logmsg("scm_send_msg: sendmsg: %s", strerror(errno));
	errno = e;
    }
    return (res != (ssize_t) vector.iov_len);
}

// SCM_DONE and SCM_DYING that found the socket to spawnd full. spawnd counts the users of a worker by them.
static struct {
    int sock;
    int done;			// users that ended, at most the users of this worker
    int dying;
    int dying_sent;		// spawnd has dropped this worker and its users: send no more SCM_DONE
    int scheduled;		// retry_waiting() runs each RETRY_SECONDS
    int closed;			// scm_spawnd_closed(): the descriptor can be in use for something else
} waiting = {.sock = -1 };

#define RETRY_SECONDS 1

static int is_full(void)
{
    return errno == EAGAIN || errno == EWOULDBLOCK || errno == ENOBUFS;
}

// 0: all sent, or the socket is full. -1: another error.
static int send_waiting(void)
{
    // spawnd drops all users of a worker at SCM_DYING: the SCM_DONE count is then of no use
    struct scm_data sd = {.type = waiting.dying ? SCM_DYING : SCM_DONE,.count = waiting.dying ? 0 : waiting.done };
    if ((waiting.done || waiting.dying) && common_data.scm_send_msg(waiting.sock, &sd, -1))
	return is_full() ? 0 : -1;
    waiting.dying_sent |= waiting.dying;
    waiting.done = waiting.dying = 0;
    return 0;
}

static void forget_waiting(void)
{
    waiting.done = waiting.dying = 0;
    waiting.sock = -1;
}

// Only retry_waiting() removes the timer: a callback that removes another event can break io_sched_exec().
void scm_spawnd_closed(void)
{
    forget_waiting();
    waiting.closed = 1;
}

// After a send error other than a full socket. spawnd gone: nothing waits. Else the counts of spawnd for this worker
// can be wrong: SCM_DYING waits, and drops them.
static void send_error(void)
{
    if (errno == ECONNREFUSED || errno == ECONNRESET || errno == EPIPE || errno == ENOTCONN)
	forget_waiting();
    else
	waiting.dying = 1;
}

static void retry_waiting(void *key, int cur __attribute__((unused)))
{
    if (waiting.sock > -1 && send_waiting())
	send_error();		// scm_send_keepalive() then retires the worker
    if (waiting.sock < 0 || !(waiting.done || waiting.dying)) {
	forget_waiting();
	io_sched_pop(common_data.io, key);
	waiting.scheduled = 0;
    } else
	io_sched_renew_proc(common_data.io, key, (void *) retry_waiting);
}

static void schedule_waiting(void)
{
    if ((waiting.done || waiting.dying) && !waiting.scheduled) {
	io_sched_add(common_data.io, &waiting, (void *) retry_waiting, RETRY_SECONDS, 0);
	waiting.scheduled = 1;
    }
}

static int send_failed(int sock)
{
    waiting.sock = sock;
    send_error();
    schedule_waiting();
    return -1;
}

static int send_counted(int sock, int done, int dying)
{
    if (waiting.closed)
	return -1;
    if (waiting.dying_sent)
	return 0;
    waiting.sock = sock;
    waiting.done += done;
    waiting.dying |= dying;
    if (send_waiting())
	return send_failed(sock);
    schedule_waiting();
    return 0;
}

int scm_send_keepalive(int sock)
{
    if (waiting.closed || waiting.dying || waiting.dying_sent)	// SCM_DYING after an error of retry_waiting()
	return -1;
    struct scm_data sd = {.type = SCM_KEEPALIVE };
    return (common_data.scm_send_msg(sock, &sd, -1) && !is_full()) ? send_failed(sock) : 0;
}

int scm_send_done(int sock)
{
    return send_counted(sock, 1, 0);
}

int scm_send_dying(int sock)
{
    return send_counted(sock, 0, 1);
}

int scm_send_after_waiting(int sock, struct scm_data *sd)
{
    if (waiting.closed || waiting.dying || waiting.dying_sent)
	return 1;
    if (waiting.done && send_waiting())
	return send_failed(sock);
    if (waiting.done)
	return 1;
    if (common_data.scm_send_msg(sock, sd, -1))
	return is_full() ? 1 : -1;
    return 0;
}

int scm_dying(void)
{
    return !waiting.closed && (waiting.dying || waiting.dying_sent);
}

int scm_unread(int sock)
{
    char c;
    return recv(sock, &c, 1, MSG_PEEK) > 0;
}

int scm_recv_msg(int sock, struct scm_data_accept *sd, size_t sd_len, int *fd)
{
    if (fd)
	*fd = -1;

    struct iovec vector = {.iov_base = sd,.iov_len = sd_len };
    char buf[CMSG_SPACE(sizeof(int))] __attribute__((aligned(8)));
    struct cmsghdr *cmsg = (struct cmsghdr *) buf;
    cmsg->cmsg_len = CMSG_LEN(sizeof(int));
    struct msghdr msg = {.msg_iov = &vector,.msg_iovlen = 1,.msg_controllen = CMSG_SPACE(sizeof(int)),.msg_control = (caddr_t) cmsg };
    size_t len = 0;

    int res = Recvmsg(sock, &msg, MSG_PEEK);
    if (res < 1) {
	logmsg("scm_recv_msg: recvmsg: EoF");
	return -1;
    }

    int fd_peek = -1;
    if (sd->type == SCM_UDPDATA || sd->type == SCM_UDPDATA_MORE)
	len = sizeof(struct scm_data_udp) + ((struct scm_data_udp *) sd)->data_len;
    else if (sd->type == SCM_UDPRETURN)
	len = sizeof(struct scm_data_udpreturn) + ((struct scm_data_udpreturn *) sd)->data_len;
    if (len && len <= sd_len)
	vector.iov_len = len;
    if (sd->type == SCM_ACCEPT || sd->type == SCM_UDPDATA) {
	// MSG_PEEK apparently accepts the file descriptor. This is unexpected, and implementations may vary.
	struct cmsghdr *chdr = CMSG_FIRSTHDR(&msg);
	if (chdr)
	    memcpy(&fd_peek, CMSG_DATA(chdr), sizeof(int));
    }

    errno = 0;
    msg.msg_controllen = CMSG_SPACE(sizeof(int));
    res = Recvmsg(sock, &msg, 0);

    if (len && len > sd_len) {
	logmsg("scm_recv_msg: recvmsg: buffer too small (%lu < %lu)", sd_len, len);
	return -1;
    }
    if (0 < res) {
	if (sd->type == SCM_ACCEPT || sd->type == SCM_UDPDATA) {
	    struct cmsghdr *chdr = CMSG_FIRSTHDR(&msg);
	    if (chdr)
		memcpy(fd, CMSG_DATA(chdr), sizeof(int));
	    if (*fd > -1 && fd_peek > -1 && *fd != fd_peek) {
		close(fd_peek);
		fd_peek = -1;
	    } else if (*fd < 0)
		*fd = fd_peek;
	    // a received fd does not have close-on-exec: exec'd processes (MAVIS back-ends, log commands) must not get it
	    if (*fd > -1)
		fcntl(*fd, F_SETFD, FD_CLOEXEC);
	}
	return 0;
    }
    if (res < 0)
	logmsg("scm_recv_msg: recvmsg: %s", strerror(errno));
    return -1;
}

int fakescm_send_msg(int sock __attribute__((unused)), struct scm_data *sd, int fd)
{
    switch (sd->type) {
    case SCM_ACCEPT:
	common_data.scm_accept(fd, (struct scm_data_accept *) sd);
	break;
    case SCM_UDPDATA:
    case SCM_UDPDATA_MORE:
	if (common_data.scm_udpdata)
	    common_data.scm_udpdata(fd, (struct scm_data_udp *) sd);
	break;
    case SCM_UDPRETURN:	// single process: the worker gives it to spawnd in the same process
	spawnd_udp_return((struct scm_data_udpreturn *) sd);
	break;
    case SCM_DONE:		// the worker counted the user down in common_data.users_cur, which spawnd shares
	spawnd_resume_listeners();
	break;
    case SCM_UDPUSER:		// the worker counted the user of a DTLS handshake after its cookie
	spawnd_users_limit();
	break;
    case SCM_DYING:
	spawnd_close_listeners();
	break;
    case SCM_MAX:
	common_data.users_max = common_data.users_max_total = ((struct scm_data *) sd)->count;
	break;
    default:
	;
    }
    return 0;
}

int fakescm_recv_msg(int sock
		     __attribute__((unused)), struct scm_data_accept *sd
		     __attribute__((unused)), size_t sd_len __attribute__((unused)), int *fd __attribute__((unused)))
{
    return 0;
}

void scm_fatal(void)
{
    struct scm_data sd = {.type = SCM_BAD_CFG };
    common_data.scm_send_msg(0, &sd, -1);
    exit(EX_CONFIG);

}

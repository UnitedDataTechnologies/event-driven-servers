/*
 * accepted.c
 *
 * (C)1999-2011 by Marc Huber <Marc.Huber@web.de>
 * All rights reserved.
 *
 * $Id$
 *
 */

#include "spawnd_headers.h"
#include "misc/mymd5.h"
#include <netinet/tcp.h>
#include <netinet/in.h>
#include <sys/uio.h>
#include <sysexits.h>

static const char rcsid[] __attribute__((used)) = "$Id$";

struct track {
#define MD5_DIGEST_SIZE 16
    u_char digest[MD5_DIGEST_SIZE];
    int i;
    time_t expires;
    struct track *lru_prev;
    struct track *lru_next;
};

static void track_lru_remove(struct track_data *data, struct track *track)
{
    if (track->lru_prev)
	track->lru_prev->lru_next = track->lru_next;

    if (track->lru_next)
	track->lru_next->lru_prev = track->lru_prev;

    if (track == data->lru_first)
	data->lru_first = track->lru_next;

    if (track == data->lru_last)
	data->lru_last = track->lru_prev;

    track->lru_next = data->lru_first;
    data->lru_first = track;
}

static void track_lru_append(struct track_data *data, struct track *track)
{
    if (track == data->lru_first || track->lru_prev)
	track_lru_remove(data, track);
    track->lru_prev = data->lru_last;
    if (data->lru_last)
	data->lru_last->lru_next = track;
    if (!data->lru_first)
	data->lru_first = track;
    data->lru_last = track;
    track->lru_next = NULL;
    track->expires = io_now.tv_sec + data->tracking_period;
}

static int compare_track(const void *a, const void *b)
{
    return memcmp(&((struct track *) a)->digest, &((struct track *) b)->digest, MD5_DIGEST_SIZE);
}

static struct track *alloc_track(struct track_data *data)
{
    if (data->tracking_size && (!data->lru_first || data->lru_first->expires > io_now.tv_sec)) {
	int n = data->tracking_size;
#define ARRSIZE 1024
	if (n > ARRSIZE)
	    n = ARRSIZE;
#undef ARRSIZE
	data->tracking_size -= n;
	struct track *tracks = calloc(n, sizeof(struct track));
	for (int i = 1; i < n; i++) {
	    tracks[i].lru_prev = &tracks[i - 1];
	    tracks[i - 1].lru_next = &tracks[i];
	}
	tracks[n - 1].lru_next = data->lru_first;
	if (data->lru_first)
	    data->lru_first->lru_prev = &tracks[n - 1];
	if (!data->lru_last)
	    data->lru_last = &tracks[n - 1];
	data->lru_first = tracks;
    }
    struct track *track = data->lru_first;
    while (track && track->expires && track->expires < io_now.tv_sec) {
	track->expires = 0;
	track_lru_remove(data, track);
	RB_search_and_delete(data->db, track);
	track = track->lru_next;
    }

    track = data->lru_first;
    if (track && track->expires) {	// no more entries left, drop least recently used
	track->expires = 0;
	track_lru_remove(data, track);
	RB_search_and_delete(data->db, track);
    }
    if (track)
	track_lru_append(data, track);
    return track;
}

static int tracking_lookup(struct track_data *data, u_char *digest)
{
    if (data->db) {
	struct track t, *tp;
	memcpy(&t.digest, digest, MD5_DIGEST_SIZE);
	if ((tp = RB_lookup(data->db, &t))) {
	    track_lru_append(data, tp);
	    return tp->i;
	}
    }
    return -1;
}

static void spawnd_adjust_tracking_one(struct track_data *data, int old, int new)
{
    if (data->db) {
	rb_node_t *r;
	r = RB_first(data->db);
	while (r) {
	    rb_node_t *rn = RB_next(r);
	    struct track *t = RB_payload(r, struct track *);
	    if (new < 0) {
		t->expires = 0;
		track_lru_remove(data, t);
		RB_delete(data->db, r);
	    } else {
		if (t->i == old)
		    t->i = new;
	    }
	    r = rn;
	}
    }
}

void spawnd_adjust_tracking(int old, int new)
{
    for (int i = 0; i < spawnd_data.listeners_max; i++)
	if (spawnd_data.listener_arr[i]->track_data.db)
	    spawnd_adjust_tracking_one(&spawnd_data.listener_arr[i]->track_data, old, new);

    if (spawnd_data.track_data.db)
	spawnd_adjust_tracking_one(&spawnd_data.track_data, old, new);
}

static void tracking_register(struct track_data *data, u_char *digest, int i)
{
    if (data->tracking_period < 1)
	return;
    if (!data->db)
	data->db = RB_tree_new(compare_track, NULL);
    struct track t, *tp;
    memcpy(&t.digest, digest, MD5_DIGEST_SIZE);
    tp = RB_lookup(data->db, &t);
    if (!tp) {
	tp = alloc_track(data);
	if (!tp)
	    return;
	memcpy(tp->digest, digest, MD5_DIGEST_SIZE);
	RB_insert(data->db, tp);
    }
    tp->i = i;
}

struct udp_queue {
    sockaddr_union local_su;
    sockaddr_union remote_su;
    struct udp_queue *next;
    struct scm_data_udp sd_udp; // must be last
};

// The data of the listener ctx for a worker: with each connection (SCM_ACCEPT), and at the start of the worker (SCM_LISTENER)
void spawnd_listener_data(struct spawnd_context *ctx, enum scm_token type, struct scm_data_accept *sd)
{
    memset(sd, 0, sizeof(struct scm_data_accept));
    sd->type = type;
    sd->flags = ctx->sd_flags;
    sd->tls_versions = (ctx->socktype == SOCK_DGRAM) ? ctx->dtls_versions : ctx->tls_versions;
    sd->aaa_protocol = ctx->aaa_protocol;
    memcpy(sd->realm, ctx->tag, SCM_REALM_SIZE);
    sd->socktype = ctx->socktype;
    sd->protocol = ctx->protocol;
}

static int listener_index(struct spawnd_context *ctx)
{
    for (int i = 0; i < spawnd_data.listeners_max; i++)
	if (spawnd_data.listener_arr[i] == ctx)
	    return i;
    return -1;
}

// a datagram from remote_su for the workers; the caller sets local_su
static struct udp_queue *new_udp_queue(struct spawnd_context *ctx, sockaddr_union *remote_su, void *data, size_t len)
{
    struct udp_queue *u = Xcalloc(1, sizeof(struct udp_queue) + len);
    memcpy(&u->remote_su, remote_su, sizeof(sockaddr_union));
    u->sd_udp.type = SCM_UDPDATA;
    u->sd_udp.flags = ctx->sd_flags;
    u->sd_udp.tls_versions = ctx->dtls_versions;
    u->sd_udp.aaa_protocol = ctx->aaa_protocol;
    memcpy(u->sd_udp.realm, ctx->tag, SCM_REALM_SIZE);
    u->sd_udp.listener = listener_index(ctx);
    u->sd_udp.data_len = (short) len;
    memcpy(u->sd_udp.data, data, len);
    return u;
}

static struct udp_queue *read_udp_from_wire(struct spawnd_context *ctx, int s, sockaddr_union *remote_su)
{
    struct pollfd pollfd = { .fd = s, .events = POLLIN };
    if ((poll(&pollfd, 1, 0) != 1) || !(pollfd.revents & POLLIN))
	return NULL;

    char buf[SCM_UDP_DATA_MAX];
    char cbuf[512];

    struct iovec iov = {
	.iov_base = buf,
	.iov_len = sizeof(buf)
    };

    struct msghdr msg = {
	.msg_name = remote_su,
	.msg_namelen = sizeof(sockaddr_union),
	.msg_iov = &iov,
	.msg_iovlen = 1,
	.msg_flags = 0,
	.msg_control = (caddr_t) cbuf,
	.msg_controllen = sizeof(cbuf)
    };

    ssize_t len = Recvmsg(s, &msg, 0);
    if (len < 1 || (msg.msg_flags & MSG_TRUNC))	// larger than a worker takes: dropped
	return NULL;

    struct udp_queue *u = new_udp_queue(ctx, remote_su, buf, (size_t) len);
    u->local_su.sa.sa_family = remote_su->sa.sa_family;

    for (struct cmsghdr * cmsg = CMSG_FIRSTHDR(&msg); cmsg; cmsg = CMSG_NXTHDR(&msg, cmsg)) {
#ifdef IP_PKTINFO
#ifndef SOL_IP
#define SOL_IP IPPROTO_IP
#endif
	if (cmsg->cmsg_level == SOL_IP && cmsg->cmsg_type == IP_PKTINFO) {
	    memcpy(&u->local_su.sin.sin_addr, &((struct in_pktinfo *) CMSG_DATA(cmsg))->ipi_addr, 4);
	    u->local_su.sa.sa_family = AF_INET;
	    break;
	}
#elif defined(IP_RECVDSTADDR)
	if (cmsg->cmsg_level == IPPROTO_IP && cmsg->cmsg_type == IP_RECVDSTADDR) {
	    memcpy(&u->local_su.sin.sin_addr, CMSG_DATA(cmsg), 4);
	    u->local_su.sa.sa_family = AF_INET;
	    break;
	}
#endif
#ifdef IPV6_PKTINFO
#ifndef SOL_IPV6
#define SOL_IPV6 IPPROTO_IPV6
#endif
	if (cmsg->cmsg_level == SOL_IPV6 && cmsg->cmsg_type == IPV6_PKTINFO) {
	    struct in6_pktinfo *pi = (struct in6_pktinfo *) CMSG_DATA(cmsg);
	    memcpy(&u->local_su.sin6.sin6_addr, &pi->ipi6_addr, 16);
	    if (IN6_IS_ADDR_LINKLOCAL(&u->local_su.sin6.sin6_addr))	// bind() needs the interface of the address
		u->local_su.sin6.sin6_scope_id = pi->ipi6_ifindex;
	    u->local_su.sa.sa_family = AF_INET6;
	    break;
	}
#endif
    }
    su_convert(&u->local_su, remote_su->sa.sa_family);

    switch (remote_su->sa.sa_family) {
#ifdef AF_INET
    case AF_INET:
	u->local_su.sin.sin_port = htons(ctx->port);
	break;
#endif
#ifdef AF_INET6
    case AF_INET6:
	u->local_su.sin6.sin6_port = htons(ctx->port);
	break;
#endif
    default:
	free(u);
	return NULL;
    }
    return u;
}

#define UDP_QUEUE_MAX 64		// datagrams that wait in the queue of a listener; more stay in the socket buffers

static void udp_queue_append(struct spawnd_context *ctx, struct udp_queue *q)
{
    *ctx->udp_queue_tail = q;
    ctx->udp_queue_tail = &q->next;
    ctx->udp_queue_len++;
}

static struct udp_queue *read_udp(struct spawnd_context *ctx, int s, sockaddr_union *remote_su)
{
    struct udp_queue *u;

    if (ctx->udp_queue_start) {
	u = ctx->udp_queue_start;
	ctx->udp_queue_start = ctx->udp_queue_start->next;
	u->next = NULL;
	if (!ctx->udp_queue_start)
	    ctx->udp_queue_tail = &ctx->udp_queue_start;
	ctx->udp_queue_len--;
	memcpy(remote_su, &u->remote_su, sizeof(sockaddr_union));
	return u;
    }
    return read_udp_from_wire(ctx, s, remote_su);
}

static void setsockopts_udp(int s)
{
	// As for accepted TCP sockets: must not be inherited by a server spawned before it is handed over.
	fcntl(s, F_SETFD, fcntl(s, F_GETFD, 0) | FD_CLOEXEC);
	int one = 1;
	setsockopt(s, SOL_SOCKET, SO_REUSEADDR, (char *) &one, (socklen_t) sizeof(one));
#if defined(SO_REUSEPORT) && !defined(__linux__)
	setsockopt(s, SOL_SOCKET, SO_REUSEPORT, (char *) &one, (socklen_t) sizeof(one));
#endif
}

static int udp_queue_match(struct udp_queue *a, struct udp_queue *b)
{
    if (a->local_su.sa.sa_family != b->remote_su.sa.sa_family)
	return 0;
    switch (a->local_su.sa.sa_family) {
    case AF_INET:
	if (a->remote_su.sin.sin_port != b->remote_su.sin.sin_port)
	    return 0;
	if (a->local_su.sin.sin_port != b->local_su.sin.sin_port)
	    return 0;
	if (memcmp(&a->remote_su.sin.sin_addr, &b->remote_su.sin.sin_addr, 4))
	    return 0;
	if (memcmp(&a->local_su.sin.sin_addr, &b->local_su.sin.sin_addr, 4))
	    return 0;
	return -1;
    case AF_INET6:
	if (a->remote_su.sin6.sin6_port != b->remote_su.sin6.sin6_port)
	    return 0;
	if (a->local_su.sin6.sin6_port != b->local_su.sin6.sin6_port)
	    return 0;
	if (memcmp(&a->remote_su.sin6.sin6_addr, &b->remote_su.sin6.sin6_addr, 16))
	    return 0;
	if (memcmp(&a->local_su.sin6.sin6_addr, &b->local_su.sin6.sin6_addr, 16))
	    return 0;
	// the interface of a link-local address: the same addresses on two links are two clients
	if (a->remote_su.sin6.sin6_scope_id != b->remote_su.sin6.sin6_scope_id || a->local_su.sin6.sin6_scope_id != b->local_su.sin6.sin6_scope_id)
	    return 0;
	return -1;
    default:
	return 0;
    }
    return 0;
}

static void free_udp_queue(struct udp_queue **q) {
    while (*q) {
	struct udp_queue *next = (*q)->next;
	free(*q);
	*q = next;
    }
}

// the timer reads the queue of a UDP listener; the listener input waits until the queue is empty
void spawnd_accepted_next(struct spawnd_context *ctx)
{
    io_sched_del(common_data.io, ctx, (void *) spawnd_accepted);
    if (!spawnd_data.listeners_inactive) {
	if (ctx->udp_queue_start) {
	    io_sched_add(common_data.io, ctx, (void *) spawnd_accepted, 0, 0);
	    io_clr_i(common_data.io, ctx->fn);
	} else {
	    io_set_i(common_data.io, ctx->fn);
	}
    } else if (spawnd_data.overload == S_close && ctx->socktype == SOCK_DGRAM && ctx->fn > -1) {
	free_udp_queue(&ctx->udp_queue_start);	// at the limit, spawnd drops the queued datagrams too
	ctx->udp_queue_tail = &ctx->udp_queue_start;
	ctx->udp_queue_len = 0;
	io_set_i(common_data.io, ctx->fn);	// and spawnd_accepted() drops the new ones
    }
}

// The kernel can give a datagram of another client to the reply socket after spawnd read it; the worker gives it back.
void spawnd_udp_return(struct scm_data_udpreturn *r)
{
    if (spawnd_data.listeners_closed || r->listener < 0 || r->listener >= spawnd_data.listeners_max || r->data_len < 1 || r->data_len > SCM_UDP_DATA_MAX
	|| r->remote.sa.sa_family != r->local.sa.sa_family)
	return;
    struct spawnd_context *ctx = spawnd_data.listener_arr[r->listener];
    if (ctx->socktype != SOCK_DGRAM || ctx->udp_queue_len >= UDP_QUEUE_MAX)
	return;
    struct udp_queue *u = new_udp_queue(ctx, &r->remote, r->data, (size_t) r->data_len);
    memcpy(&u->local_su, &r->local, sizeof(sockaddr_union));
    udp_queue_append(ctx, u);
    spawnd_accepted_next(ctx);
}

// Sets the title. At the limit of users the listeners stop (spawnd_resume_listeners() starts them again). A worker
// can add a user itself (SCM_UDPUSER), so the count can be above the limit.
void spawnd_users_limit(void)
{
    if (spawnd_data.listeners_closed)
	return;
    if (common_data.users_cur < common_data.users_max_total) {
	set_proctitle(ACCEPT);
	return;
    }
    if (spawnd_data.listeners_inactive) {
	set_proctitle(ACCEPT_NO);
	return;
    }
    logmsg("limit of %d concurrent users reached, %s new connections", common_data.users_cur, spawnd_data.overload_hint);
    set_proctitle(ACCEPT_NO);
    spawnd_data.listeners_inactive = -1;
    for (int i = 0; i < spawnd_data.listeners_max; i++)
	if (spawnd_data.listener_arr[i]->listen_backlog != spawnd_data.listener_arr[i]->overload_backlog)
	    listen(spawnd_data.listener_arr[i]->fn, spawnd_data.listener_arr[i]->overload_backlog);
    switch (spawnd_data.overload) {
    case S_queue:
	for (int i = 0; i < spawnd_data.listeners_max; i++)
	    io_clr_i(spawnd_data.listener_arr[i]->io, spawnd_data.listener_arr[i]->fn);
	break;
    case S_reset:
	for (int i = 0; i < spawnd_data.listeners_max; i++) {
	    io_close(spawnd_data.listener_arr[i]->io, spawnd_data.listener_arr[i]->fn);
	    spawnd_data.listener_arr[i]->fn = -1;
	}
	break;
    default:
	;
    }
}

void spawnd_close_listeners(void)
{
    spawnd_data.listeners_closed = 1;
    for (int i = 0; i < spawnd_data.listeners_max; i++) {
	struct spawnd_context *ctx = spawnd_data.listener_arr[i];
	io_sched_drop(common_data.io, ctx);	// spawnd_accepted() for the UDP queue, spawnd_bind_listener() for a retry
	free_udp_queue(&ctx->udp_queue_start);
	ctx->udp_queue_tail = &ctx->udp_queue_start;
	ctx->udp_queue_len = 0;
	if (ctx->fn > -1) {
	    io_close(common_data.io, ctx->fn);
	    ctx->fn = -1;
	}
    }
}

void spawnd_accepted(struct spawnd_context *ctx, int cur __attribute__((unused)))
{
    int s = -1, min, min_i, res, flags;
    int one = 1;
    int iteration_cur = 0;
    struct in6_addr addr;
    sockaddr_union remote_su = { 0 };
    struct scm_data_accept *sd = NULL;
    // the send queues
    struct udp_queue *udp_queue_start = NULL;
    struct udp_queue **udp_queue_tail = &udp_queue_start;

    DebugIn(DEBUG_NET);

    if (ctx->socktype == SOCK_DGRAM) {
	if (common_data.users_cur >= common_data.users_max_total) {	// another listener took the last slot
	    spawnd_users_limit();	// "users max = 0": no context took the last slot
	    if (spawnd_data.overload == S_close && ctx->fn > -1)	// as for TCP: the datagram is dropped
		free(read_udp(ctx, ctx->fn, &remote_su));
	    spawnd_accepted_next(ctx);	// no timer; spawnd_resume_listeners() starts it again
	    DebugOut(DEBUG_NET);
	    return;
	}
	struct udp_queue *u = read_udp(ctx, ctx->fn, &remote_su);
	if (!u) {
	    spawnd_accepted_next(ctx);
	    DebugOut(DEBUG_NET);
	    return;
	}
	*udp_queue_tail = u;
	udp_queue_tail = &u->next;

	s = socket(remote_su.sa.sa_family, SOCK_DGRAM, 0);
	if (s < 0) {
	    free(u);
	    spawnd_accepted_next(ctx);
	    DebugOut(DEBUG_NET);
	    return;
	}
	setsockopts_udp(s);	// before su_bind(): BSD bind() checks SO_REUSEPORT of both sockets
	// the reply socket must be in the VRF of the listener, or the reply leaves through the default VRF
	if (spawnd_set_vrf(ctx, s, 1) || su_bind(s, &u->local_su) || su_connect(s, &remote_su)) {
	    char buf[INET6_ADDRSTRLEN];
	    logerr("UDP reply socket for %s (%s:%d)", su_ntoa(&remote_su, buf, (socklen_t) sizeof(buf)), __FILE__, __LINE__);
	    close(s);
	    free(u);
	    spawnd_accepted_next(ctx);
	    DebugOut(DEBUG_NET);
	    return;
	}

	// read the listener (also in a call of the timer, cur = -1) and the new socket s
	sockaddr_union remote_su_tmp;
	for (int i = 0; i < 32 && ctx->udp_queue_len < UDP_QUEUE_MAX; i++) {
	    struct udp_queue *q = read_udp_from_wire(ctx, ctx->fn, &remote_su_tmp);
	    if (!q)
		break;
	    udp_queue_append(ctx, q);
	}
	for (int i = 0; i < 32 && ctx->udp_queue_len < UDP_QUEUE_MAX; i++) {
	    struct udp_queue *q = read_udp_from_wire(ctx, s, &remote_su_tmp);
	    if (!q)
		break;
	    memcpy(&q->local_su, &u->local_su, sizeof(sockaddr_union));	// s has no IP_PKTINFO: it is bound to this address
	    udp_queue_append(ctx, q);
	}
	// incoming queue is filled, build out queue;
	for (struct udp_queue **qp = &ctx->udp_queue_start; *qp;) {
	    struct udp_queue *q = *qp;
	    if (!udp_queue_match(u, q)) {
		qp = &q->next;
		continue;
	    }
	    *qp = q->next;
	    if (!*qp)
		ctx->udp_queue_tail = qp;
	    ctx->udp_queue_len--;
	    u->sd_udp.more++;
	    q->sd_udp.type = SCM_UDPDATA_MORE;
	    q->next = NULL;
	    *udp_queue_tail = q;
	    udp_queue_tail = &q->next;
	}
    } else {
	socklen_t remote_su_len = (socklen_t) sizeof(remote_su);
	s = accept(ctx->fn, &remote_su.sa, &remote_su_len);
	if (s < 0) {
	    if (errno != EAGAIN && errno != EWOULDBLOCK)
		logerr("accept (%s:%d)", __FILE__, __LINE__);
	    DebugOut(DEBUG_NET);
	    return;
	}

	if (common_data.users_cur >= common_data.users_max_total) {
	    close(s);
	    DebugOut(DEBUG_NET);
	    return;
	}

	if (!spawnd_acl_check(&remote_su)) {
	    char buf[INET6_ADDRSTRLEN];
	    close(s);
	    if (errno != EAGAIN && errno != EWOULDBLOCK)
		logerr("connection attempt from [%s] rejected", su_ntoa(&remote_su, buf, (socklen_t) sizeof(buf)));
	    DebugOut(DEBUG_NET);
	    return;
	}

	flags = fcntl(s, F_GETFD, 0) | FD_CLOEXEC;
	fcntl(s, F_SETFD, flags);

	setsockopt(s, SOL_SOCKET, SO_KEEPALIVE, (char *) &one, (socklen_t) sizeof(one));
	switch (remote_su.sa.sa_family) {
#if defined(AF_INET) && defined(IPPROTO_IP) && defined(IP_TOS)
	case AF_INET:
	    if (ctx->dscp)
		setsockopt(s, IPPROTO_IP, IP_TOS, &ctx->dscp, sizeof(ctx->dscp));
	    break;
#endif
#if defined(AF_INET6) && defined(IPPROTO_IPV6) && defined(IPV6_TCLASS)
	case AF_INET6:
	    if (ctx->dscp)
		setsockopt(s, IPPROTO_IPV6, IPV6_TCLASS, &ctx->dscp, sizeof(ctx->dscp));
	    break;
#endif
	default:
	    ;
	}

#ifdef TCP_KEEPCNT		/* __linux__ */
	if ((ctx->keepcnt > -1)
	    && (setsockopt(s, IPPROTO_TCP, TCP_KEEPCNT, (char *) &ctx->keepcnt, (socklen_t) sizeof(ctx->keepcnt)) < 0))
	    ctx->keepcnt = -1;
#endif
#ifdef TCP_KEEPIDLE		/* __linux__ */
	if ((ctx->keepidle > -1)
	    && (setsockopt(s, IPPROTO_TCP, TCP_KEEPIDLE, (char *) &ctx->keepidle, (socklen_t) sizeof(ctx->keepidle)) < 0))
	    ctx->keepidle = -1;
#endif
#ifdef TCP_KEEPINTVL		/* __linux__ */
	if ((ctx->keepintvl > -1)
	    && (setsockopt(s, IPPROTO_TCP, TCP_KEEPINTVL, (char *) &ctx->keepintvl, (socklen_t) sizeof(ctx->keepintvl)) < 0))
	    ctx->keepintvl = -1;
#endif
#ifdef TCP_KEEPALIVE		/* __APPLE__ */
	if ((ctx->keepidle > -1)
	    && (setsockopt(s, IPPROTO_TCP, TCP_KEEPALIVE, (char *) &ctx->keepidle, (socklen_t) sizeof(ctx->keepidle)) < 0))
	    ctx->keepidle = -1;
#endif

	sd = alloca(sizeof(struct scm_data_accept));
	spawnd_listener_data(ctx, SCM_ACCEPT, sd);
    }

    /* Server selection algorithm */

    if (!common_data.singleprocess)
	while (common_data.servers_cur < common_data.servers_min)
	    spawnd_add_child();
    su_ptoh(&remote_su, &addr);

    if (common_data.singleprocess) {
	if (ctx->socktype == SOCK_DGRAM) {
	    int s_tmp = s;
	    res = 0;
	    for (struct udp_queue *q = udp_queue_start; q && !res; q = q->next) {
		res = common_data.scm_send_msg(-1, (struct scm_data *) &q->sd_udp, s_tmp);
		s_tmp = -1;
	    }
	    free_udp_queue(&udp_queue_start);
	} else 
	    common_data.scm_send_msg(-1, (struct scm_data *) sd, s);
    } else {
	struct track_data *track_data = (ctx->track_data.tracking_period > 0) ? &ctx->track_data : &spawnd_data.track_data;
	struct iovec iov[5];
	size_t iov_len = 0;
	// cover source address
	switch (remote_su.sa.sa_family) {
#ifdef AF_INET
	case AF_INET:
	    iov[iov_len].iov_base = &remote_su.sin.sin_addr;
	    iov[iov_len++].iov_len = 4;
	    break;
#endif
#ifdef AF_INET6
	case AF_INET6:
	    iov[iov_len].iov_base = &remote_su.sin6.sin6_addr;
	    iov[iov_len++].iov_len = 16;
	    break;
#endif
	default:
	    ;
	}
	// cover destination port
	iov[iov_len].iov_base = &ctx->port;
	iov[iov_len++].iov_len = sizeof(ctx->port);
	// u is hashed by md5v() below, so it has to outlive the if/else
	u_char u;
	if (sd) {
	    // TCP: cover protocol
	    u = IPPROTO_TCP;
	    iov[iov_len].iov_base = &u;
	    iov[iov_len++].iov_len = 1;
	} else {
	    // UDP: cover protocol and source port
	    u = IPPROTO_UDP;
	    iov[iov_len].iov_base = &u;
	    iov[iov_len++].iov_len = 1;
	    switch (remote_su.sa.sa_family) {
#ifdef AF_INET
	    case AF_INET:
		iov[iov_len].iov_base = &remote_su.sin.sin_port;
		iov[iov_len++].iov_len = sizeof(remote_su.sin.sin_port);
		break;
#endif
#ifdef AF_INET6
	    case AF_INET6:
		iov[iov_len].iov_base = &remote_su.sin6.sin6_port;
		iov[iov_len++].iov_len = sizeof(remote_su.sin6.sin6_port);;
		break;
#endif
	    default:
		;
	    }
	}

	u_char digest[MD5_DIGEST_SIZE];
	md5v(digest, sizeof(digest), iov, iov_len);

	min_i = tracking_lookup(track_data, digest);
	do {
	    min = common_data.users_max;
	    // A server told it may die (SCM_MAY_DIE) exits as soon as it is idle,
	    // without reading what is still queued on its socket: a connection
	    // handed to it now would be reset.
	    if (min_i > -1 && (spawnd_data.server_arr[min_i]->use >= common_data.users_max || spawnd_data.server_arr[min_i]->dying))
		min_i = -1;

	    if (min_i < 0)
		for (int i = 0; i < common_data.servers_min && i < common_data.servers_cur; i++)
		    if (!spawnd_data.server_arr[i]->dying && spawnd_data.server_arr[i]->use < common_data.users_min && spawnd_data.server_arr[i]->use < min)
			min_i = i, min = spawnd_data.server_arr[i]->use;

	    if (min_i < 0)
		for (int i = common_data.servers_min; i < common_data.servers_cur; i++)
		    if (!spawnd_data.server_arr[i]->dying && spawnd_data.server_arr[i]->use < common_data.users_min && spawnd_data.server_arr[i]->use < min)
			min_i = i, min = spawnd_data.server_arr[i]->use;

	    // A dying server is idle and exits soon: free its slot now, as it would be a moment later.
	    if (min_i < 0 && common_data.servers_cur == common_data.servers_max)
		for (int i = 0; i < common_data.servers_cur; i++)
		    if (spawnd_data.server_arr[i]->dying) {
			spawnd_cleanup_internal(spawnd_data.server_arr[i], spawnd_data.server_arr[i]->fn);
			break;
		    }

	    if (min_i < 0 && common_data.servers_cur < common_data.servers_max) {
		spawnd_add_child();
		min_i = common_data.servers_cur - 1, min = 0;
	    }

	    if (min_i < 0)
		for (int i = 0; i < common_data.servers_cur; i++)
		    if (spawnd_data.server_arr[i]->use < common_data.users_max && spawnd_data.server_arr[i]->use < min)
			min_i = i, min = spawnd_data.server_arr[i]->use;

	    /* min_i is our selected server. Or -1, which can't happen. */

	    if (min_i == -1) {
		logmsg("BUG (%s:%d)", __FILE__, __LINE__);
		exit(EX_SOFTWARE);
	    }

	    if (ctx->socktype == SOCK_DGRAM) {
		int s_tmp = s;
		res = 0;
		for (struct udp_queue *q = udp_queue_start; q && !res; q = q->next) {
		    res = common_data.scm_send_msg(spawnd_data.server_arr[min_i]->fn, (struct scm_data *) &q->sd_udp, s_tmp);
		    s_tmp = -1;
		}
	    } else {
		res = common_data.scm_send_msg(spawnd_data.server_arr[min_i]->fn, (struct scm_data *) sd, s);
	    }

	    if (res) {
		logerr("scm_send_msg (%s:%d), pid: %d", __FILE__, __LINE__, (int) spawnd_data.server_arr[min_i]->pid);
		spawnd_cleanup_internal(spawnd_data.server_arr[min_i], spawnd_data.server_arr[min_i]->fn);
		if (iteration_cur++ == common_data.servers_max) {
		    // a new worker can exit before the hand-over, e.g. after a configuration error
		    logmsg("Giving up on this connection. Spawned server processes are probably broken. (%s:%d)", __FILE__, __LINE__);
		    if (s > -1)
			close(s);
		    free_udp_queue(&udp_queue_start);
		    spawnd_accepted_next(ctx);
		    DebugOut(DEBUG_NET);
		    return;
		}
		min_i = -1;
	    } else if (track_data->tracking_period > 0)
		tracking_register(track_data, digest, min_i);
	}
	while (res);

	free_udp_queue(&udp_queue_start);

	if (s > -1)
	    close(s);

	spawnd_data.server_arr[min_i]->use++, common_data.users_cur++;
    }

    spawnd_users_limit();
    spawnd_accepted_next(ctx);
    DebugOut(DEBUG_NET);
}

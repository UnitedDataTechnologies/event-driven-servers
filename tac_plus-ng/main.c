/*
   Copyright (C) 1999-2022 Marc Huber (Marc.Huber@web.de)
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

#include "headers.h"
#include "misc/version.h"
#include <sys/resource.h>
#include <signal.h>
#include <netinet/tcp.h>
#include "misc/buffer.h"
#include "misc/strops.h"
#include "misc/mymd5.h"
#include "mavis/log.h"
#include "misc/mytimegm.h"

#ifdef VRF_BINDTODEVICE
#include <net/if.h>
#endif
#ifndef IFNAMSIZ
#define IFNAMSIZ 16
#endif

#ifdef WITH_SSL
#include <openssl/crypto.h>
#include <openssl/x509.h>
#include <openssl/x509v3.h>
#include <openssl/err.h>
#include <openssl/hmac.h>
#endif
#if (defined(WITH_SSL) || defined(WITH_CRYPTO)) && OPENSSL_VERSION_NUMBER >= 0x30000000
#include <openssl/types.h>
#include <openssl/evp.h>
#include <openssl/provider.h>
OSSL_PROVIDER *ossl_legacy = NULL;
OSSL_PROVIDER *ossl_default = NULL;
#endif

static const char rcsid[] __attribute__((used)) = "$Id$";

struct config config = { 0 };	/* configuration data */

#define DTLS_PENDING_SECONDS 5	// one HelloRetryRequest round trip, and two resends of the ClientHello (1 s, 2 s)
#if defined(WITH_SSL) && defined(DTLS1_3_VERSION) && !defined(OPENSSL_IS_BORINGSSL)
#define DTLS_PENDING		// a DTLS 1.3 handshake, or one of a ClientHello in fragments, waits for the ClientHello with the cookie in its worker
#define DTLS_PENDING_MAX 256	// as the DTLS listener of OpenSSL, and at most a quarter of the descriptors
static int dtls_pending_cur = 0;
static struct context *dtls_pending_first = NULL, *dtls_pending_last = NULL;
static void dtls_pending_start(struct context *);
static void dtls_pending_remove(struct context *);
static int dtls_pending_full(void);
static void dtls_pending_end_retired(void);
#endif

// The handshakes that wait for their cookie: a worker that retires exits only after them.
static int dtls_pending_count(void)
{
#ifdef DTLS_PENDING
    return dtls_pending_cur;
#else
    return 0;
#endif
}

int die_when_idle = 0;
static struct context *ctx_spawnd = NULL;
static void end_plain_udp_contexts(void);

static void cleanup_spawnd(struct context *ctx __attribute__((unused)), int cur __attribute__((unused)))
{
    if (ctx_spawnd) {
	scm_spawnd_closed();
	io_close(ctx->io, ctx_spawnd->sock);
	ctx_spawnd = NULL;
    }
    end_plain_udp_contexts();

    if (common_data.users_cur == 0 && !dtls_pending_count()) {
	drop_mcx(config.default_realm);
	logs_drain();		// the event loop does not run again: write the buffered records now
	if (!(common_data.debug & DEBUG_TACTRACE_FLAG))
	    report(NULL, LOG_INFO, ~0, "Exiting.");
	tac_exit(EX_OK);
    }

    die_when_idle = -1;
    set_proctitle(ACCEPT_NEVER);
}

// The worker retires. After SCM_DYING, keep the socket until the worker exits: spawnd can pass connections until it reads SCM_DYING.
static void retire_spawnd(void)
{
    if (scm_dying() && (common_data.users_cur || dtls_pending_count() || scm_unread(ctx_spawnd->sock))) {
	end_plain_udp_contexts();	// as cleanup_spawnd(): their next datagrams go to spawnd
	die_when_idle = -1;
	set_proctitle(ACCEPT_NEVER);
    } else
	cleanup_spawnd(ctx_spawnd, -1);
}

static int compare_session(const void *a, const void *b)
{
    int x = ((tac_session *) a)->session_id, y = ((tac_session *) b)->session_id;
    return (x > y) - (x < y);
}

static u_int context_id = 0;

static struct context *ctx_lru_first = NULL;
static struct context *ctx_lru_last = NULL;

static void context_lru_remove(struct context *ctx)
{
    if (ctx->lru_prev)
	ctx->lru_prev->lru_next = ctx->lru_next;

    if (ctx->lru_next)
	ctx->lru_next->lru_prev = ctx->lru_prev;

    if (ctx == ctx_lru_first)
	ctx_lru_first = ctx->lru_next;

    if (ctx == ctx_lru_last)
	ctx_lru_last = ctx->lru_prev;

    ctx->lru_prev = ctx->lru_next = NULL;
}

void context_lru_append(struct context *ctx)
{
    if (ctx->ended)		// a caller on the stack: an ended context is in no list
	return;
    if (ctx == ctx_lru_first || ctx->lru_prev)
	context_lru_remove(ctx);
    ctx->lru_prev = ctx_lru_last;
    if (ctx_lru_last)
	ctx_lru_last->lru_next = ctx;
    if (!ctx_lru_first)
	ctx_lru_first = ctx;
    ctx_lru_last = ctx;
    ctx->lru_next = NULL;
}

// The kernel gives the connected socket of a UDP client its datagrams while the context lives: end it, so the next one goes to spawnd.
static void end_plain_udp_contexts(void)
{
    for (struct context * next, *ctx = ctx_lru_first; ctx; ctx = next) {
	next = ctx->lru_next;	// cleanup() takes ctx out of the list
#ifdef WITH_SSL
	if (ctx->tls || ctx->use_dtls)	// a session, as TCP
	    continue;
#endif
	if (ctx->udp != BISTATE_YES)
	    continue;
	if (ctx->eap_hold_until >= io_now.tv_sec) {	// only its EAP conversations go on, up to the current hold; a later call ends it
	    ctx->udp_drain = 1;
	    continue;
	}
	if (ctx->out || ctx->delayed || RB_first(ctx->sessions)) {
	    io_clr_i(ctx->io, ctx->sock);	// tac_write() ends it after the last reply
	    ctx->dying = 1;
	    ctx->udp_drain = 1;
	} else
	    cleanup(ctx, ctx->sock);
    }
}

struct scm_data_accept_ext {
    tac_realm *realm;
    BISTATE(haproxy_untrusted);	// accept_control_tcp(): a peer of a "haproxy = yes" listener that is no trusted proxy
    time_t dtls_cookie_at;	// dtls_hello_check(): the time of the cookie check
    size_t vrf_len;
    char vrf[IFNAMSIZ + 1];
    union {
	struct scm_data_accept sd;
	struct scm_data_udp sd_udp;
    };
};

struct context_px {
    int sock;			/* socket for this connection */
    int type;
    io_context_t *io;
    struct scm_data_accept_ext sd;
};

static void cleanup_px(struct context_px *, int);

// At "last-recently-used limit", end the least recently used context other than self. users_cur counts the new user.
void users_make_room(struct context *self)
{
    struct context *oldest = (self && ctx_lru_first == self) ? self->lru_next : ctx_lru_first;
    // cleanup() counts the ended user down at once: the new user takes its slot
    if (oldest && config.ctx_lru_threshold && (common_data.users_cur > config.ctx_lru_threshold))
	cleanup(oldest, oldest->sock);
}

static void users_add(void)
{
    common_data.users_cur++;
    set_proctitle(die_when_idle ? ACCEPT_NEVER : ACCEPT_YES);
}

static void users_inc(void)
{
    users_add();
    users_make_room(NULL);
}

// Tell spawnd that a passed connection or datagram is done.
static void users_done(void)
{
    if (common_data.singleprocess) {	// spawnd in this process opens its listeners again
	struct scm_data sd = {.type = SCM_DONE,.count = 1 };
	common_data.scm_send_msg(-1, &sd, -1);
    } else if (ctx_spawnd && scm_send_done(ctx_spawnd->sock))
	die_when_idle = 1;
    set_proctitle(die_when_idle ? ACCEPT_NEVER : ACCEPT_YES);
}

void users_dec(void)
{
    common_data.users_cur--;
    users_done();
}

struct context *new_context(struct io_context *io, tac_realm *r)
{
    mem_t *mem = mem_create(M_POOL);
    struct context *c = mem_alloc(mem, sizeof(struct context));
    c->io = io;
    c->sock = -1;
    c->mem = mem;
    c->hint = "";
    if (r) {
	c->sessions = RB_tree_new(compare_session, NULL);
	c->id = context_id++;
	c->realm = r;
	c->debug = r->debug;
    } else {
	c->debug = common_data.debug;
    }
    return c;
}

static sigset_t master_set;
static void process_signals(void)
{
    sigprocmask(SIG_UNBLOCK, &master_set, NULL);
    sigprocmask(SIG_SETMASK, &master_set, NULL);
}

#ifdef WITH_DNS
static void expire_dns(tac_realm *r)
{
    /* purge old DNS cache */
    if (r->dnspurge_last + r->dns_caching_period < io_now.tv_sec) {
	r->dnspurge_last = io_now.tv_sec;
	if (r->dns_tree_ptr[2])
	    radix_drop(&r->dns_tree_ptr[2], NULL);
	r->dns_tree_ptr[2] = r->dns_tree_ptr[1];
	r->dns_tree_ptr[1] = NULL;
    }
    if (r->realms) {
	for (rb_node_t * rbn = RB_first(r->realms); rbn; rbn = RB_next(rbn))
	    expire_dns(RB_payload(rbn, tac_realm *));
    }
}
#endif

static void periodics(struct context *ctx, int cur __attribute__((unused)))
{
    io_sched_renew_proc(ctx->io, ctx, (void *) periodics);
    process_signals();
    io_child_reap();

    if (!die_when_idle) {
	if (config.suicide && (config.suicide < io_now.tv_sec)) {
	    report(NULL, LOG_INFO, ~0, "Retire timeout is up. Told parent about this.");
	    if (ctx_spawnd)
		scm_send_dying(ctx_spawnd->sock);
	    die_when_idle = -1;
	} else {
	    if (ctx_spawnd && scm_send_keepalive(ctx_spawnd->sock))
		die_when_idle = -1;
	}
    }

    if (die_when_idle) {
#ifdef DTLS_PENDING
	dtls_pending_end_retired();
#endif
	retire_spawnd();
    }

    expire_dynamic_users(config.default_realm);
    expire_dynamic_acls(config.default_realm);
    expire_dynamic_endpoints(config.default_realm);

#ifdef WITH_SSL
    eap_expire_sessions(config.default_realm);
#endif

#ifdef WITH_DNS
    expire_dns(config.default_realm);
#endif
}

// The UDP idle time of the context is over.
static int udp_idle(struct context *ctx)
{
    return ctx->udp && (ctx->host->udp_timeout || ctx->dying) && ctx->last_io + ctx->host->udp_timeout < io_now.tv_sec
	&& ctx->eap_hold_until < io_now.tv_sec;
}

static void periodics_ctx(struct context *ctx, int cur __attribute__((unused)))
{
    if (ctx->dtls_pending) {	// DTLS_PENDING_SECONDS after the last event, no ClientHello with the cookie
	if (ctx->mavis_pending && !die_when_idle) {	// no time limit for the device lookup: a full table ends the oldest
	    io_sched_renew_proc(ctx->io, ctx, (void *) periodics_ctx);
	    return;
	}
	report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "DTLS handshake of %s: no ClientHello with the cookie", ctx->peer_addr_ascii.txt);
	cleanup(ctx, ctx->sock);
	return;
    }
    if (!ctx->out && !ctx->delayed && !(ctx->udp_drain && RB_first(ctx->sessions))) {	// replies still to send
	if ((ctx->udp == BISTATE_NO) && (ctx->host->tcp_timeout || ctx->dying) && (ctx->last_io + ctx->host->tcp_timeout < io_now.tv_sec)) {
	    cleanup(ctx, ctx->sock);
	    return;
	}

	if (udp_idle(ctx)) {
	    cleanup(ctx, ctx->sock);
	    return;
	}

	// hdroff is reset after each complete packet, so a value > 0 means a partial packet; more bytes do not extend its time
	if (ctx->hdroff && (ctx->host->fragment_timeout || ctx->dying) && (ctx->pak_start + ctx->host->fragment_timeout < io_now.tv_sec)) {
	    cleanup(ctx, ctx->sock);
	    return;
	}
    }

    for (rb_node_t * rbnext, *rbn = RB_first(ctx->sessions); rbn; rbn = rbnext) {
	tac_session *s = RB_payload(rbn, tac_session *);
	rbnext = RB_next(rbn);
	if (s->session_timeout < io_now.tv_sec)
	    cleanup_session(s, 0);
    }

    tac_script_expire_exec_context(ctx);

    if (ctx->udp_drain && !ctx->out && !ctx->delayed && !RB_first(ctx->sessions) && ctx->eap_hold_until < io_now.tv_sec)	// the last session expired
	cleanup(ctx, ctx->sock);
    else if ((ctx->host->cleanup_when_idle == TRISTATE_YES) && !ctx->out && !ctx->delayed && !ctx->mavis_pending &&	// not while the device lookup waits
	!RB_first(ctx->sessions) && !RB_first(ctx->shellctxcache) &&
	ctx->eap_hold_until < io_now.tv_sec)
	cleanup(ctx, ctx->sock);
    else
	io_sched_renew_proc(ctx->io, ctx, (void *) periodics_ctx);
}

static void accept_control(struct context *, int __attribute__((unused)));
static void accept_control_final(struct context *);
// The first datagram of a new DTLS client, as dtls_hello_check() takes it
enum dtls_first {
    DTLS_FIRST_NONE,		// no DTLS context
    DTLS_FIRST_COOKIE,		// a ClientHello with a valid cookie: DTLSv1_listen()
    DTLS_FIRST_PENDING,		// the handshake waits for its cookie without a user (dtls_pending_start())
};
static void accept_control_common(int, struct scm_data_accept_ext *, sockaddr_union *, struct inject_buffer *, enum dtls_first);
static void accept_control_singleprocess(int, struct scm_data_accept *);
static void accept_control_udp_singleprocess(int s, struct scm_data_udp *sd);
static ssize_t recv_udp(struct context *, void *, size_t);
static void udp_collect(struct scm_data_udp *, tac_realm *, int *, struct inject_buffer ***);
static void udp_drop(int);
static void udp_collect_socket(int, struct scm_data_udp *, tac_realm *, int *, struct inject_buffer ***, int *);
static tac_realm *udp_realm(int, struct scm_data_accept_ext *);
static void udp_accept(int, struct scm_data_accept_ext *, tac_realm *, int, struct inject_buffer *);
static void accept_control_raw(int, struct scm_data_accept_ext *);
static void accept_control_px(int, struct scm_data_accept_ext *);
#if defined(WITH_SSL)
static void accept_control_check_tls(struct context *, int);
static void accept_control_tls(struct context *, int);
#endif
static void setup_signals(void);

int main(int argc, char **argv, char **envp)
{
    scm_main(argc, argv, envp);

    cfg_init();

    buffer_setsize(0x8000, 0x10);
#if (defined(WITH_SSL) || defined(WITH_CRYPTO)) && OPENSSL_VERSION_NUMBER >= 0x30000000
    ossl_legacy = OSSL_PROVIDER_load(NULL, "legacy");
    ossl_default = OSSL_PROVIDER_load(NULL, "default");
#endif

    if (!common_data.io)
	common_data.io = io_init();
    cfg_read_config(common_data.conffile, parse_decls, common_data.id ? common_data.id : common_data.progname);
    complete_realm(config.default_realm);

    if (common_data.parse_only)
	tac_exit(EX_OK);

    setup_signals();

    if (common_data.debug & DEBUG_TACTRACE_FLAG)
	fprintf(stderr, "Version: " VERSION "\n");
    else
	report(NULL, LOG_INFO, ~0, "Version " VERSION " initialized");

    umask(022);
    srandom(time(NULL)); // seed random(), whether it's being used or not

    mavis_detach();

    setup_sig_segv(common_data.coredumpdir, common_data.gcorepath, common_data.debug_cmd);

    if (common_data.singleprocess) {
	common_data.scm_accept = accept_control_singleprocess;
	common_data.scm_udpdata = accept_control_udp_singleprocess;
    } else {
	setproctitle_init(argv, envp);
	ctx_spawnd = new_context(common_data.io, NULL);
	ctx_spawnd->sock = dup(0);
	dup2(2, 0);
	fcntl(ctx_spawnd->sock, F_SETFL, O_NONBLOCK);
	// a log or MAVIS process with this socket keeps the queue of a worker that died: spawnd would keep its end
	fcntl(ctx_spawnd->sock, F_SETFD, FD_CLOEXEC);
	io_register(common_data.io, ctx_spawnd->sock, ctx_spawnd);
	io_set_cb_i(common_data.io, ctx_spawnd->sock, (void *) accept_control);
	io_clr_cb_o(common_data.io, ctx_spawnd->sock);
	io_set_cb_h(common_data.io, ctx_spawnd->sock, (void *) cleanup_spawnd);
	io_set_cb_e(common_data.io, ctx_spawnd->sock, (void *) cleanup_spawnd);
	io_set_i(common_data.io, ctx_spawnd->sock);
    }

    if (ctx_spawnd) {
	struct scm_data sd = {.type = SCM_MAX,.count = io_get_nfds_limit(common_data.io) / 4 };
	common_data.scm_send_msg(ctx_spawnd->sock, (struct scm_data *) &sd, -1);
    }

    io_sched_add(common_data.io, new_context(common_data.io, NULL), (void *) periodics, common_data.cleanup_interval, 0);

    init_mcx(config.default_realm);
    authen_init();

    set_proctitle(ACCEPT_YES);
    io_main(common_data.io);
}

#ifdef WITH_SSL
ssize_t update_bio(struct context *ctx)
{
    ssize_t len = 0;

    if (ctx->rbio) {
	if (ctx->inject_buf) {
	    while (ctx->inject_buf) {	// all datagrams that came from spawnd, in their order
		struct inject_buffer *b = ctx->inject_buf;
		ctx->inject_buf = b->next;
		BIO_write(ctx->rbio, b->data, (int) b->len);
		len += b->len;
		mem_free(ctx->mem, &b);
	    }
	} else {
	    char buf[8192];
	    len = recv_udp(ctx, buf, sizeof(buf));
	    if (len > 0)
		BIO_write(ctx->rbio, buf, len);
	}
	if (len > 0)
	    ctx->dtls_bytes_in += (uint64_t) len;
    }
    return len;
}
#endif

// Take ctx and its sessions out of every event source but the socket: timers, DNS, MAVIS. Safe to call again.
static void context_detach(struct context *ctx)
{
    io_sched_drop(ctx->io, ctx);

    for (rb_node_t * t = RB_first(ctx->sessions); t; t = RB_next(t))
	session_detach(RB_payload(t, tac_session *));

#ifdef WITH_DNS
    if (ctx->revmap_pending) {
	tac_realm *r = ctx->realm;
	while (r && !r->idc)
	    r = r->parent;
	if (r)
	    io_dns_cancel(r->idc, ctx);
	ctx->revmap_pending = 0;
    }
#endif
    if (ctx->mavis_pending && ctx->mavis_data && ctx->mavis_data->mcx)
	mavis_cancel(ctx->mavis_data->mcx, ctx);
    ctx->mavis_pending = 0;
}

// End the connection now: no event, timer or answer reaches ctx or its sessions again. 0: it was ended before.
static int context_end(struct context *ctx)
{
    if (ctx->ended)
	return 0;
    ctx->ended = 1;

#ifdef WITH_SSL
    if (ctx->tls) {
	update_bio(ctx);	// recv_udp() gives the datagrams of other clients back to spawnd
	SSL_shutdown(ctx->tls);
	SSL_free(ctx->tls);
	ctx->tls = NULL;
    }
#endif

    if (!ctx->msgid) {
#define STATICSTR(A,B) \
static str_t conn_ ## A = { .txt = #A, .len = sizeof(#A) - 1 }; \
static str_t msgid_ ## A = { .txt = B, .len = sizeof(B) - 1 }

	STATICSTR(stop, "CONN-STOP");
	ctx->msgid = &msgid_stop;
	ctx->acct_type = &conn_stop;
    }

    log_exec(NULL, ctx, S_connection, io_now.tv_sec);

    if (ctx->reset_tcp) {
	struct linger linger = {.l_onoff = 1 };;
	setsockopt(ctx->sock, SOL_SOCKET, SO_LINGER, &linger, sizeof(linger));
    }
    io_close(ctx->io, ctx->sock);
    ctx->sock = -1;

    context_detach(ctx);

#ifdef DTLS_PENDING
    if (ctx->dtls_pending)
	dtls_pending_remove(ctx);
    else
#endif
	users_dec();
    context_lru_remove(ctx);
    return 1;
}

// No frame of ctx is on the stack: free_ended() runs from io_sched_exec().
static void context_free(struct context *ctx)
{
    context_detach(ctx);	// what a caller on the stack added after the end

    // a packet that a session took is erased with the session
    if (mem_contains(ctx->mem, ctx->in))
	wipe_in(ctx->in);

    for (rb_node_t * u, *t = RB_first(ctx->sessions); t; t = u) {
	u = RB_next(t);
	cleanup_session(RB_payload(t, tac_session *), 0);
    }

    if (ctx->sessions)
	RB_tree_delete(ctx->sessions);

    if (ctx->shellctxcache)
	RB_tree_delete(ctx->shellctxcache);

    release_user_profile_cache(ctx);
    mem_destroy(ctx->mem);

    if (common_data.debug & DEBUG_TACTRACE_FLAG)
	die_when_idle = 1;

    if (ctx_spawnd && die_when_idle)
	retire_spawnd();
}

static struct context *ctx_ended = NULL;

static void free_ended(void *data __attribute__((unused)), int cur __attribute__((unused)))
{
    while (ctx_ended) {
	struct context *ctx = ctx_ended;
	ctx_ended = ctx->ended_next;
	context_free(ctx);
    }
    io_sched_drop(common_data.io, &ctx_ended);
}

// End the connection now, free it from the event loop: the callers on the stack can still read ctx and its sessions.
void cleanup(struct context *ctx, int cur __attribute__((unused)))
{
    if (!context_end(ctx))
	return;
    if (!ctx_ended)
	io_sched_add(common_data.io, &ctx_ended, (void *) free_ended, 0, 0);
    ctx->ended_next = ctx_ended;
    ctx_ended = ctx;
}

// Proxy structs from Willy Tarreau/HAProxy Technologies
// https://www.haproxy.org/download/1.8/doc/proxy-protocol.txt

struct proxy_hdr_v2 {
    uint8_t sig[12];		/* hex 0D 0A 0D 0A 00 0D 0A 51 55 49 54 0A */
    uint8_t ver_cmd;		/* protocol version and command */
    uint8_t fam;		/* protocol family and address */
    uint16_t len;		/* number of following bytes part of the header */
} __attribute__((__packed__));

union proxy_addr {
    struct {			/* for TCP/UDP over IPv4, len = 12 */
	uint32_t src_addr;
	uint32_t dst_addr;
	uint16_t src_port;
	uint16_t dst_port;
    } ipv4_addr;
    struct {			/* for TCP/UDP over IPv6, len = 36 */
	uint8_t src_addr[16];
	uint8_t dst_addr[16];
	uint16_t src_port;
	uint16_t dst_port;
    } ipv6_addr;
    struct {			/* for AF_UNIX sockets, len = 216 */
	uint8_t src_addr[108];
	uint8_t dst_addr[108];
    } unix_addr;
} __attribute__((__packed__));

//

static void cleanup_px(struct context_px *ctx, int cur __attribute__((unused)))
{
    io_sched_drop(ctx->io, ctx);
    io_close(ctx->io, ctx->sock);
    ctx->sock = -1;

    users_dec();
    free(ctx);

    if (ctx_spawnd && die_when_idle)
	retire_spawnd();
}

static void try_raw(struct context_px *ctx, int cur __attribute__((unused)))
{
    io_sched_drop(ctx->io, ctx);
    io_unregister(ctx->io, ctx->sock);
    accept_control_raw(ctx->sock, &ctx->sd);
    free(ctx);
}

static void catchhup(int i __attribute__((unused)))
{
    signal(SIGHUP, SIG_IGN);
    signal(SIGTERM, SIG_IGN);

    if (ctx_spawnd) {
	scm_send_dying(ctx_spawnd->sock);	// spawnd drops this worker and its users
	retire_spawnd();
    } else if (common_data.singleprocess) {	// spawnd in this process closes its listeners
	struct scm_data sd = {.type = SCM_DYING };
	common_data.scm_send_msg(-1, &sd, -1);
    }
    die_when_idle = -1;
    report(NULL, LOG_INFO, ~0, "SIGHUP: No longer accepting new connections.");
}

static void setup_signals()
{
    // block first: the handlers run only in process_signals(), not in syslog() or malloc()
    sigfillset(&master_set);
    sigdelset(&master_set, SIGSEGV);
    sigprocmask(SIG_SETMASK, &master_set, NULL);
    signal(SIGPIPE, SIG_IGN);
    signal(SIGCHLD, SIG_IGN);
    signal(SIGHUP, catchhup);
    signal(SIGTERM, catchhup);
}

static tac_realm *set_sd_realm(int, struct scm_data_accept_ext *);

static int haproxy_autodetect(int s, struct scm_data_accept_ext *sd_ext)
{
    radixtree_t *rxt = lookup_hosttree(sd_ext->realm);
    if (rxt) {
	sockaddr_union peer = { 0 };
	socklen_t peer_len = sizeof(peer);
	if (getpeername(s, &peer.sa, &peer_len))
	    return 0;
	struct in6_addr a = { 0 };
	su_ptoh(&peer, &a);
	check_aggregate(sd_ext->realm, &a, S_device);
	tac_host *h = radix_lookup(rxt, &a, NULL);
	if (h)
	    complete_host(h);
	else
	    h = sd_ext->realm->default_host;
	return (h->haproxy_autodetect == TRISTATE_YES);
    }
    return (sd_ext->realm->default_host->haproxy_autodetect == TRISTATE_YES);
}

// The peer of a Unix socket (tactrace.pl, a spawnd listener with a path) has no address for a device lookup.
static int unix_peer(int s)
{
    sockaddr_union peer = { 0 };
    socklen_t peer_len = sizeof(peer);
    return !getpeername(s, &peer.sa, &peer_len) && peer.sa.sa_family == AF_UNIX;
}

// A device with "haproxy auto-detect = yes" is a trusted proxy. A "haproxy = yes" listener takes no other peer.
static void accept_control_tcp(int s, struct scm_data_accept_ext *sd_ext)
{
    int haproxy = (sd_ext->sd.flags & SCM_FLAG_HAPROXY) ? 1 : 0;
    if ((haproxy && unix_peer(s)) || haproxy_autodetect(s, sd_ext))
	accept_control_px(s, sd_ext);
    else {
	sd_ext->haproxy_untrusted = haproxy ? BISTATE_YES : BISTATE_NO;
	accept_control_raw(s, sd_ext);
    }
}

static void accept_control_singleprocess(int s, struct scm_data_accept *sd)
{
    struct scm_data_accept_ext sd_ext = {.sd = *sd };
    set_sd_realm(s, &sd_ext);	// with the VRF of the socket, as accept_control_common() takes it
    users_inc();
    accept_control_tcp(s, &sd_ext);
}

static void free_inject_list(struct inject_buffer *b)
{
    while (b) {
	struct inject_buffer *next = b->next;
	free(b);
	b = next;
    }
}

static struct inject_buffer *new_inject_buffer(struct scm_data_udp *sd)
{
    struct inject_buffer *b = Xcalloc(1, sizeof(struct inject_buffer));
    memcpy(b->data, sd->data, sd->data_len);
    b->len = sd->data_len;
    return b;
}

// fakescm_send_msg() calls this for the first datagram (SCM_UDPDATA, with the socket), then for each of the sd->more behind it
static void accept_control_udp_singleprocess(int s, struct scm_data_udp *sd)
{
    static struct scm_data_accept_ext sd_ext;
    static tac_realm *realm = NULL;
    static int sock = -1;
    static short more = 0;
    static struct inject_buffer *head = NULL, **tail = &head;
    static int transport = 0;

    if (sd->type == SCM_UDPDATA) {
	sd_ext = (struct scm_data_accept_ext) {.sd_udp = *sd };
	realm = udp_realm(s, &sd_ext);
	transport = 0;
	sock = s;
	more = sd->more;
	head = NULL;
	tail = &head;
    } else if (more > 0)
	more--;
    else			// spawnd sends the sd->more datagrams right after the first one
	return;
    udp_collect(sd, realm, &transport, &tail);
    if (more)
	return;
    udp_accept(sock, &sd_ext, realm, transport, head);
    sock = -1;
    head = NULL;
}

static void accept_control_raw(int s, struct scm_data_accept_ext *sd)
{
    accept_control_common(s, sd, NULL, NULL, DTLS_FIRST_NONE);
}

static struct context_px *new_context_px(struct io_context *io, struct scm_data_accept_ext *sd)
{
    struct context_px *c = calloc(1, sizeof(struct context_px));
    c->io = io;
    c->sd = *sd;
    return c;
}

static void read_px(struct context_px *ctx, int cur)
{
    char tmp[240] = { 0 };
    struct proxy_hdr_v2 *hdr = (struct proxy_hdr_v2 *) tmp;
    union proxy_addr *addr = (union proxy_addr *) &tmp[sizeof(struct proxy_hdr_v2)];
    ssize_t len = Recv(cur, &tmp, sizeof(tmp), MSG_PEEK);
    uint16_t hlen;
    if ((len < (ssize_t) sizeof(struct proxy_hdr_v2))
	|| ((hdr->ver_cmd >> 4) != 2)
	|| (memcmp(hdr->sig, "\x0D\x0A\x0D\x0A\x00\x0D\x0A\x51\x55\x49\x54\x0A", 12))
	|| ((uint16_t) len < (hlen = ntohs(hdr->len)) + sizeof(struct proxy_hdr_v2))
	|| (hdr->fam == 0x11 && hlen < 12)
	|| (hdr->fam == 0x21 && hlen < 36)) {
	if (haproxy_autodetect(cur, &ctx->sd))
	    try_raw(ctx, cur);
	else
	    cleanup_px(ctx, cur);
	return;
    }
    UNUSED_RESULT(Read(cur, &tmp, sizeof(struct proxy_hdr_v2) + hlen));

    sockaddr_union from = { 0 };
    switch (hdr->fam) {
    case 0x11:
	from.sin.sin_family = AF_INET;
	from.sin.sin_addr.s_addr = addr->ipv4_addr.src_addr;
	from.sin.sin_port = addr->ipv4_addr.src_port;
	break;
    case 0x21:
	from.sin6.sin6_family = AF_INET6;
	from.sin6.sin6_port = addr->ipv6_addr.src_port;
	memcpy(&from.sin6.sin6_addr, addr->ipv6_addr.src_addr, 16);
	break;
    case 0x00:
	try_raw(ctx, cur);
	return;
    default:
	cleanup_px(ctx, cur);
	return;
    }

    io_sched_drop(ctx->io, ctx);
    io_unregister(ctx->io, ctx->sock);
    accept_control_common(ctx->sock, &ctx->sd, &from, NULL, DTLS_FIRST_NONE);
    free(ctx);
}

void reject_conn(struct context *ctx, const char *hint, const char *func, int line)
{
    char *tls = "";
    char *tls_space = "";
#ifdef WITH_SSL
    if (ctx->tls) {
	tls = (char *) SSL_get_version(ctx->tls);
	if (tls)
	    tls_space = " ";
	else
	    tls = "";
    }
#endif

    if (!hint)
	hint = "";
    if (*hint && hint != ctx->hint)
	ctx->hint = mem_strdup(ctx->mem, (char *) hint);	// ${hint} for the connection log
    char *prehint = "", *posthint = "";
    if (*hint)
	prehint = " (", posthint = ")";

    if (ctx->proxy_addr_ascii.txt) {
	if (!(common_data.debug & DEBUG_TACTRACE_FLAG))
	    report(NULL, LOG_INFO_CONN, ~0, "proxied %s%sconnection request from %s for %s to %s port %s (realm: %s%s%s) rejected%s%s%s [%s:%d]",
		   tls, tls_space, ctx->proxy_addr_ascii.txt, ctx->peer_addr_ascii.txt,
		   ctx->server_addr_ascii.txt, ctx->server_port_ascii.txt, ctx->realm->name.txt, ctx->vrf.txt ? ", vrf: " : "",
		   ctx->vrf.txt ? ctx->vrf.txt : "", prehint, hint, posthint, func, line);
    } else
	report(NULL, LOG_INFO_CONN, ~0, "%s%sconnection request from %s to %s port %s (realm: %s%s%s) rejected%s%s%s [%s:%d]",
	       tls, tls_space, ctx->peer_addr_ascii.txt,
	       ctx->server_addr_ascii.txt, ctx->server_port_ascii.txt, ctx->realm->name.txt, ctx->vrf.txt ? ", vrf: " : "", ctx->vrf.txt ? ctx->vrf.txt : "",
	       prehint, hint, posthint, func, line);

    STATICSTR(reject, "CONN-REJECT");

    ctx->msgid = &msgid_reject;
    ctx->acct_type = &conn_reject;

    ctx->reset_tcp = BISTATE_YES;
    cleanup(ctx, ctx->sock);
}

void complete_host(tac_host *);

// crl backend = mavis: the handshake gave a peer certificate, so the back-end must approve it
static int crl_check_due(struct context *ctx)
{
#if defined(WITH_SSL)
    return (ctx->realm->mavis_crl == TRISTATE_YES) && ctx->tls && tls_data_has_cert(ctx->tls_data);
#else
    (void) ctx;
    return 0;
#endif
}

#if defined(WITH_SSL)
static int query_mavis_host(struct context *, void (*)(struct context *));

static void complete_host_mavis_tls(struct context *ctx)
{
    if (query_mavis_host(ctx, complete_host_mavis_tls))
	return;

    // a CRL request that ended without an answer (a timeout, no module) does not pass
    if (ctx->cert_check == CERT_CHECK_SENT)
	ctx->cert_check = CERT_CHECK_FAILED;
    if (ctx->mavis_result == S_deny || (crl_check_due(ctx) && (ctx->cert_check != CERT_CHECK_OK))) {
	ctx->hint = "by MAVIS backend";
	reject_conn(ctx, ctx->hint, __func__, __LINE__);
	return;
    }
    accept_control_final(ctx);
}

static void accept_control_check_tls_final(struct context *ctx);

#ifndef OPENSSL_NO_PSK
static void complete_host_mavis_tls_psk(struct context *ctx)
{
    if (query_mavis_host(ctx, complete_host_mavis_tls_psk))
	return;

    if (ctx->mavis_result == S_deny) {
	ctx->hint = "by MAVIS backend";
	reject_conn(ctx, ctx->hint, __func__, __LINE__);
	return;
    }
    io_set_i(ctx->io, ctx->sock);
    accept_control_check_tls_final(ctx);
}
#endif

// check: h (or, without an address, its nearest parent with one) must cover the peer address
int name_selects_host(struct context *ctx, tac_host *h, int check)
{
    if (!h)
	return 0;
    tac_host *ha = h;
    while (check && ha && !ha->has_address)
	ha = ha->parent;
    if (!check || !ha)
	return 1;
    struct in6_addr addr = ctx->device_addr;
    check_aggregate(ha->realm, &addr, S_device);	// the realm of the hosttree below, not the one of the SNI
    void *covering[130] = { 0 };	// radix_lookup() adds each covering prefix, at most 129
    radix_lookup(ha->realm->hosttree, &addr, covering);
    for (int i = 0; covering[i]; i++)
	if (covering[i] == ha)
	    return 1;
    report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Name of device %s not validated: peer address %s not covered.", h->name.txt,
	   ctx->device_addr_ascii.txt);
    return 0;
}

// X509_NAME_oneline() into a buffer drops the fields that do not fit
static char *x509_name_oneline(mem_t *mem, const X509_NAME *x)
{
    char *t = X509_NAME_oneline(x, NULL, 0);
    if (!t)
	return NULL;
    char *res = mem_strdup(mem, t);
    OPENSSL_free(t);
    return res;
}

static int set_host_by_dn(struct context *ctx, char *in, int *m, int check)
{
    if (!in || !*in)
	return 0;
    int m_dflt = 0;
    if (!m)
	m = &m_dflt;

    in = mem_strdup(ctx->mem, in);	// parse_host() keeps a device name with '=' in lower case
    for (char *l = in; *l; l++)
	*l = tolower((u_char) *l);

    int c = 1;
    for (int i = 0; in[i]; i++)
	if ((in[i] == '/') && (!i || in[i - 1] != '\\'))
	    c++;

    if (in[0] == '/' && in[1] == 'c' && in[2] == 'n' && in[3] == '=') {
	// /CN=www.example.com/OU=IT Department/O=Example.corp/L=San Francisco/ST=California/C=US
	char *t = in;
	for (; c > *m; c--) {
	    tac_host *h = lookup_host(t, ctx->realm);
	    if (name_selects_host(ctx, h, check)) {
		ctx->host = h;
	        report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Matching device: %s (%s:%d)", ctx->host->name.txt, __func__, __LINE__);
		*m = c;
		return 1;
	    }
	    t++;
	    while (*t && (*t != '/' || *(t - 1) == '\\'))
		t++;
	    if (!*t)
		return 0;
	}
    } else {
	// /C=US/ST=California/L=San Francisco/O=Example Corp/OU=IT Department/CN=www.example.com
	char *t = in;
	char *e = t;
	while (*e)
	    e++;
	for (; c > *m; c--) {
	    tac_host *h = lookup_host(t, ctx->realm);
	    if (name_selects_host(ctx, h, check)) {
		ctx->host = h;
	        report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Matching device: %s (%s:%d)", ctx->host->name.txt, __func__, __LINE__);
		*m = c;
		return 1;
	    }
	    while (e > t && (*e != '/' || *(e - 1) == '\\'))
		e--;
	    *e = 0;
	    if (e == t)
		return 0;
	}
    }
    return 0;
}

static int set_host_by_cn(struct context *ctx, char *t, int *m, int check)
{
    if (!t)
	return 0;
    int m_dflt = 0;
    if (!m)
	m = &m_dflt;
    int c = 1;
    for (int i = 0; t[i]; i++)
	if (t[i] == '.')
	    c++;
    for (; c > *m; c--) {
	tac_host *h = lookup_host(t, ctx->realm);
	if (name_selects_host(ctx, h, check)) {
	    ctx->host = h;
	    report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Matching device: %s (%s:%d)", ctx->host->name.txt, __func__, __LINE__);
	    *m = c;
	    return 1;
	}
	t = strchr(t, '.');
	if (!t)
	    return 0;
	t++;
    }
    return 0;
}

#ifndef OPENSSL_NO_PSK
static void set_host_by_psk_identity(struct context *ctx, char *t, int check)
{
    char *at = strchr(t, '@');
    ctx->host = NULL;
    if (at) {
	tac_host *h = lookup_host(t, ctx->realm);
	if (name_selects_host(ctx, h, check)) {
	    ctx->host = h;
	    report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Matching device: %s (%s:%d)", ctx->host->name.txt, __func__, __LINE__);
	    return;
	}
	t = at + 1;
    }
    set_host_by_cn(ctx, t, NULL, check);
}
#endif

#if OPENSSL_VERSION_NUMBER < 0x30000000L
#define SSL_get1_peer_certificate SSL_get_peer_certificate
#endif

#if OPENSSL_VERSION_NUMBER >= 0x30200000
static int check_rpk(struct context *ctx, tac_host * h);
#endif

#ifdef OPENSSL_IS_BORINGSSL
static int ASN1_TIME_to_tm(const ASN1_TIME *s, struct tm *tm)
{
    memset(tm, 0, sizeof(struct tm));
    const char *data = (const char *) s->data;

    if (sscanf(data, "%2d%2d%2d%2d%2d%2d", &tm->tm_year, &tm->tm_mon, &tm->tm_mday, &tm->tm_hour, &tm->tm_min, &tm->tm_sec) != 6)
	return 0;

    tm->tm_mon -= 1;

    if (s->type == V_ASN1_GENERALIZEDTIME)
	tm->tm_year -= 1900;
    else if (s->type == V_ASN1_UTCTIME && tm->tm_year < 70)
	tm->tm_year += 100;

    return 1;
}
#endif

static int cert_verify(struct context *ctx);

// SSL_accept() failed: keep what OpenSSL knows about the failure for the connection log
// before the error queue is consumed and the SSL object is freed by cleanup()
static void set_tls_error(struct context *ctx)
{
    char buf[40];
    str_set(&ctx->tls_data->tls_conn_version, (char *) SSL_get_version(ctx->tls), 0);
    unsigned long e = ERR_peek_error();
    if (e) {
	const char *reason = ERR_reason_error_string(e);
	snprintf(buf, sizeof(buf), "%08lX", e);
	str_set(&ctx->tls_data->tls_conn_error_code, mem_strdup(ctx->mem, buf), 0);
	if (reason)
	    str_set(&ctx->tls_data->tls_conn_error, mem_strdup(ctx->mem, (char *) reason), 0);
    }
    long v = SSL_get_verify_result(ctx->tls);
    if (v != X509_V_OK) {
	snprintf(buf, sizeof(buf), "%ld", v);
	str_set(&ctx->tls_data->tls_peer_cert_verify_code, mem_strdup(ctx->mem, buf), 0);
	str_set(&ctx->tls_data->tls_peer_cert_verify, mem_strdup(ctx->mem, (char *) X509_verify_cert_error_string(v)), 0);
    }
}

// an empty error queue: a socket error in errno (OpenSSL 3 at a TCP reset), else EOF
static const char *tls_error_hint(struct context *ctx, int r, int sys_errno)
{
    unsigned long e = ERR_get_error();
    if (e)
	return ERR_error_string(e, NULL);
    if (sys_errno && SSL_get_error(ctx->tls, r) == SSL_ERROR_SYSCALL)
	return strerror(sys_errno);
    return "unexpected eof while reading";
}

// After the ServerHello, a DTLS 1.3 client waits for a lost part of the flight (RFC 9147 5.8): send it again.
// A BoringSSL build has no cookie exchange: only once for each datagram of the peer, whose address is not verified.
static void dtls_timer_set(struct context *);

static void dtls_timer(struct context *ctx, int cur __attribute__((unused)))
{
    io_sched_del(ctx->io, ctx, (void *) dtls_timer);
    if (udp_idle(ctx)) {	// the timer keeps periodics_ctx() away
	cleanup(ctx, ctx->sock);
	return;
    }
#ifdef OPENSSL_IS_BORINGSSL
    ctx->dtls_retransmitted = BISTATE_YES;
#endif
    ERR_clear_error();
    // a write that must wait is a lost datagram
    if (DTLSv1_handle_timeout(ctx->tls) < 0 && SSL_get_error(ctx->tls, -1) != SSL_ERROR_WANT_WRITE) {
	set_tls_error(ctx);
	reject_conn(ctx, "DTLS handshake timeout", __func__, __LINE__);
	return;
    }
    dtls_timer_set(ctx);	// the next time
}

static void dtls_timer_set(struct context *ctx)
{
    struct timeval tv;
    io_sched_del(ctx->io, ctx, (void *) dtls_timer);
    // not above another event, e.g. the end of a handshake that waits (its client sends again)
    if (ctx->udp && !ctx->dtls_pending
#ifdef OPENSSL_IS_BORINGSSL
	&& !ctx->dtls_retransmitted
#endif
	&& io_sched_peek(ctx->io, ctx) == (void *) periodics_ctx
	&& DTLSv1_get_timeout(ctx->tls, &tv))
	io_sched_add(ctx->io, ctx, (void *) dtls_timer, tv.tv_sec, tv.tv_usec);
}

static void fill_tls_data_fingerprint(mem_t *mem, struct tls_data *tls_data, X509 *cert)
{
    struct fingerprint *fp_sha1 = mem_alloc(mem, sizeof(struct fingerprint));
    fp_sha1->type = S_tls_peer_cert_sha1;
    struct fingerprint *fp_sha256 = mem_alloc(mem, sizeof(struct fingerprint));
    fp_sha256->type = S_tls_peer_cert_sha256;
    tls_data->fingerprint = fp_sha1;
    fp_sha1->next = fp_sha256;
    X509_digest(cert, EVP_sha1(), fp_sha1->hash, NULL);
    X509_digest(cert, EVP_sha256(), fp_sha256->hash, NULL);

}

// the peer sent an X.509 certificate (a raw public key or a PSK identity is no certificate)
int tls_data_has_cert(struct tls_data *tls_data)
{
    for (struct fingerprint * fp = tls_data ? tls_data->fingerprint : NULL; fp; fp = fp->next)
	if (fp->type == S_tls_peer_cert_sha1 || fp->type == S_tls_peer_cert_sha256)
	    return 1;
    return 0;
}

// a DNS or email SAN value as a C string; NULL for a value with a NUL or another control byte
static char *san_value(mem_t *mem, const ASN1_STRING *s)
{
    const u_char *d = ASN1_STRING_get0_data(s);
#if OPENSSL_VERSION_NUMBER < 0x40100000
    int len = ASN1_STRING_length(s);
#else
    int len = ASN1_STRING_get_length(s);
#endif
    for (int i = 0; i < len; i++)
	if (d[i] < 0x20 || d[i] == 0x7f)
	    return NULL;
    return mem_strndup(mem, (u_char *) d, len);
}

void fill_tls_data(mem_t *mem, struct tls_data *tls_data, X509 *cert, int san_too, SSL *ssl)
{
    char *hex = "0123456789abcdef";

    char buf[512];

    ASN1_INTEGER *serial_asn1 = X509_get_serialNumber(cert);
    if (serial_asn1) {
	char *b = buf;
#if OPENSSL_VERSION_NUMBER < 0x40100000
	u_char *data = serial_asn1->data;
	int data_len = serial_asn1->length;
#else
	const u_char *data = ASN1_STRING_get0_data(serial_asn1);
	int data_len = ASN1_STRING_get_length(serial_asn1);
#endif
	char *end = buf + sizeof(buf);
	for (int i = 0; i < data_len && b < end - 3; i++) {
	    *b++ = hex[data[i] >> 4];
	    *b++ = hex[data[i] & 0xf];
	}
	*b = 0;
	str_set(&tls_data->tls_peer_serial, mem_strdup(mem, buf), 0);
    }

    const X509_NAME *x;

    if ((x = X509_get_subject_name(cert))) {
	char *t = x509_name_oneline(mem, x);
	if (t)
	    str_set(&tls_data->tls_peer_cert_subject, t, 0);

	// the first CN attribute, as eap_cert_cn() reads it, in lower case; none with a control byte
	int idx = X509_NAME_get_index_by_NID(x, NID_commonName, -1);
	const X509_NAME_ENTRY *entry = (idx < 0) ? NULL : X509_NAME_get_entry(x, idx);
	const ASN1_STRING *data = entry ? X509_NAME_ENTRY_get_data(entry) : NULL;
	u_char *utf8 = NULL;
	int utf8_len = data ? ASN1_STRING_to_UTF8(&utf8, data) : -1;
	for (int i = 0; i < utf8_len; i++)
	    if (utf8[i] < 0x20 || utf8[i] == 0x7f)
		utf8_len = -1;
	if (utf8_len > 0) {
	    char *cn = mem_strndup(mem, utf8, (size_t) utf8_len);
	    for (char *l = cn; *l; l++)
		*l = tolower((u_char) *l);
	    str_set(&tls_data->tls_peer_cn, cn, (size_t) utf8_len);
	}
	OPENSSL_free(utf8);
    }

    if ((x = X509_get_issuer_name(cert))) {
	char *t = x509_name_oneline(mem, x);
	if (t)
	    str_set(&tls_data->tls_peer_cert_issuer, t, 0);
    }

    AUTHORITY_KEYID *aki = (AUTHORITY_KEYID *) X509_get_ext_d2i(cert, NID_authority_key_identifier, NULL, NULL);
    if (aki) {
	if (aki->keyid) {
#if OPENSSL_VERSION_NUMBER < 0x40100000
	    u_char *data = aki->keyid->data;
	    int data_len = aki->keyid->length;
#else
	    const u_char *data = ASN1_STRING_get0_data(aki->keyid);
	    int data_len = ASN1_STRING_get_length(aki->keyid);
#endif
	    char *s = mem_alloc(mem, 2 * data_len + 1);
	    char *p = s;

	    for (int i = 0; i < data_len; i++) {
		*p++ = hex[data[i] >> 4];
		*p++ = hex[data[i] & 0xf];
	    }
	    str_set(&tls_data->tls_peer_cert_aki, s, 2 * data_len);
	}
	AUTHORITY_KEYID_free(aki);
    }

    if (!tls_data->fingerprint)
	fill_tls_data_fingerprint(mem, tls_data, cert);

    if (san_too) {
	STACK_OF(GENERAL_NAME) * san;
	if (cert && (san = X509_get_ext_d2i(cert, NID_subject_alt_name, NULL, NULL))) {
	    int san_count = sk_GENERAL_NAME_num(san);
	    tls_data->tls_peer_cert_san = mem_alloc(mem, san_count * sizeof(char *));
	    for (int i = 0; i < san_count; i++) {
		GENERAL_NAME *val = sk_GENERAL_NAME_value(san, i);
#if OPENSSL_VERSION_NUMBER < 0x40100000
		int type = val->type;
#else
		int type;
		GENERAL_NAME_get0_value(val, &type);
#endif
		switch (type) {
		case GEN_DNS:
		case GEN_EMAIL: {
		    char *t = san_value(mem, val->d.dNSName);
		    if (t)
			tls_data->tls_peer_cert_san[tls_data->tls_peer_cert_san_count++] = t;
		    continue;
		}
		default:
		    continue;
		}
	    }
	    GENERAL_NAMES_free(san);
	}
    }

    BIO *bio = BIO_new(BIO_s_mem());
    if (bio) {
	if (cert) {
	    PEM_write_bio_X509(bio, cert);
	    STACK_OF(X509) *chain = SSL_get_peer_cert_chain(ssl);
	    if (chain) {
		int num = sk_X509_num(chain);
		for (int i = 0; i < num; i++) {
		    X509 *chain_cert = sk_X509_value(chain, i);
		    if (X509_cmp(cert, chain_cert) != 0)
			PEM_write_bio_X509(bio, chain_cert);
		}
	    }
	    BUF_MEM *bptr;
	    BIO_get_mem_ptr(bio, &bptr);
	    char *pem_str = mem_alloc(mem, bptr->length + 1);
	    memcpy(pem_str, bptr->data, bptr->length);
	    pem_str[bptr->length] = '\0';
	    tls_data->tls_peer_chain.txt = pem_str;
	    tls_data->tls_peer_chain.len = bptr->length;
	}
        BIO_free(bio);
	bio = NULL;
    }
}

static void accept_control_tls(struct context *ctx, int cur)
{
    const char *hint = "";
    io_clr_i(ctx->io, cur);
    io_clr_o(ctx->io, cur);

    ctx->last_io = io_now.tv_sec;

    int waited = SSL_want_write(ctx->tls);
#ifdef OPENSSL_IS_BORINGSSL
    struct timeval tv;
    // a write that waited goes on, it is no retransmission
    int expired = ctx->udp && !waited && DTLSv1_get_timeout(ctx->tls, &tv) && !tv.tv_sec && !tv.tv_usec;
#endif
    ssize_t len = update_bio(ctx);
    if (ctx->dtls_pending && len > 0)	// DTLS_PENDING_SECONDS after the last datagram
	io_sched_renew_proc(ctx->io, ctx, (void *) periodics_ctx);
#ifdef OPENSSL_IS_BORINGSSL
    if (expired)		// SSL_accept() sends the flight again itself
	ctx->dtls_retransmitted = BISTATE_YES;
    else if (len > 0)
	ctx->dtls_retransmitted = BISTATE_NO;
#endif
    int r = SSL_accept(ctx->tls);
    int sys_errno = errno;
    switch (r) {
    default:
	switch (SSL_get_error(ctx->tls, r)) {
	case SSL_ERROR_WANT_READ:
	    if (ctx->dtls_pending && waited)	// the HelloRetryRequest that waited is sent: DTLS_PENDING_SECONDS after it
		io_sched_renew_proc(ctx->io, ctx, (void *) periodics_ctx);
	    dtls_timer_set(ctx);
	    io_set_i(ctx->io, cur);
	    return;
	case SSL_ERROR_WANT_WRITE:	// OpenSSL 3 must not send a flight again in the middle of a write
	    io_sched_del(ctx->io, ctx, (void *) dtls_timer);
	    io_set_o(ctx->io, cur);
	    return;
	default:
	    set_tls_error(ctx);
	    hint = (ctx->hint && *ctx->hint) ? ctx->hint : tls_error_hint(ctx, r, sys_errno);
	    reject_conn(ctx, hint, __func__, __LINE__);
	    return;
	}
    case 0:
	set_tls_error(ctx);
	hint = tls_error_hint(ctx, r, sys_errno);
	reject_conn(ctx, hint, __func__, __LINE__);
	return;
    case 1:
	io_sched_del(ctx->io, ctx, (void *) dtls_timer);
	if (ctx->dtls_pending) {	// no cookie check (dtls_pending_promote()): not a user
	    reject_conn(ctx, "DTLS cookie", __func__, __LINE__);
	    return;
	}
	break;
    }

    char buf[40];
    str_set(&ctx->tls_data->tls_conn_version, (char *) SSL_get_version(ctx->tls), 0);
    str_set(&ctx->tls_data->tls_conn_cipher, (char *) SSL_get_cipher(ctx->tls), 0);
    snprintf(buf, sizeof(buf), "%d", SSL_get_cipher_bits(ctx->tls, NULL));
    str_set(&ctx->tls_data->tls_conn_cipher_strength, mem_strdup(ctx->mem, buf), 0);
// FIXME ... eventually remember SSL_get0_group_name(ctx->tls)

    if (ctx->alpn_passed == TRISTATE_NO) {
	reject_conn(ctx, "ALPN", __func__, __LINE__);
	return;
    }
    const unsigned char *alpn;
    unsigned int alpn_len;
    SSL_get0_alpn_selected(ctx->tls, &alpn, &alpn_len);
    ctx->radius_1_1 = (alpn_len == sizeof(ALPN_RADIUS_1_1) - 2 && !memcmp(alpn, &ALPN_RADIUS_1_1[1], alpn_len)) ? BISTATE_YES : BISTATE_NO;
#ifndef SSL_CLIENT_HELLO_SUCCESS	// no SSL_CTX_set_client_hello_cb() (LibreSSL, BoringSSL): refuse after the handshake
    if (ctx->alpn_offered != BISTATE_YES && !(ctx->tls_data && ctx->tls_data->tls_psk_identity.txt) && alpn_radius_1_1_only(ctx->realm)) {
	reject_conn(ctx, "ALPN radius/1.1 required", __func__, __LINE__);
	return;
    }
#endif
    if (ctx->sni_passed != BISTATE_YES) {
	reject_conn(ctx, "SNI", __func__, __LINE__);
	return;
    }
    tac_host *by_address = ctx->host;	// before the PSK branch: "goto done" uses it
    if (by_address)
	report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Initial device: %s (%s:%d)", ctx->host->name.txt, __func__, __LINE__);

#ifndef OPENSSL_NO_PSK
    if (ctx->tls_data->tls_psk_identity.txt) {
	if (SSL_version(ctx->tls) == TLS1_3_VERSION) {
	    unsigned char buf[ctx->host->tls_psk_key->key.len];
	    if (ctx->host->tls_psk_key->key.len != SSL_SESSION_get_master_key(SSL_get_session(ctx->tls), buf, ctx->host->tls_psk_key->key.len)
		|| CRYPTO_memcmp(buf, ctx->host->tls_psk_key->key.txt, ctx->host->tls_psk_key->key.len)) {
		// OpenSSL fall-through due to wrong client psk
		reject_conn(ctx, "PSK", __func__, __LINE__);
		return;
	    }
	}
	set_host_by_psk_identity(ctx, ctx->tls_data->tls_psk_identity.txt, ctx->tls_name_check);
	goto done;
    }
#endif

    if (!cert_verify(ctx)) {
	reject_conn(ctx, ctx->hint, __func__, __LINE__);
	return;
    }

    //ctx->host = NULL;

    X509 *cert = SSL_get1_peer_certificate(ctx->tls);

    char *hex = "0123456789abcdef";

    if (cert) {
#if OPENSSL_VERSION_NUMBER >= 0x30200000
	if (SSL_get_negotiated_client_cert_type(ctx->tls) == TLSEXT_cert_type_x509)
#endif
	{
	    fill_tls_data(ctx->mem, ctx->tls_data, cert, 0, ctx->tls);

	    if (ctx->host->tls_peer_cert_validation == S_cert || ctx->host->tls_peer_cert_validation == S_any) {
		time_t notafter = -1, notbefore = -1;

		ASN1_TIME *notafter_asn1 = X509_get_notAfter(cert);
		ASN1_TIME *notbefore_asn1 = X509_get_notBefore(cert);

		if (notafter_asn1 && notbefore_asn1) {
		    struct tm notafter_tm, notbefore_tm;
		    if ((1 == ASN1_TIME_to_tm(notafter_asn1, &notafter_tm)) && (1 == ASN1_TIME_to_tm(notbefore_asn1, &notbefore_tm))) {
			notafter = mytimegm(&notafter_tm);
			notbefore = mytimegm(&notbefore_tm);
		    }

		    if (notafter > -1 && notbefore > -1) {
			if (notafter < io_now.tv_sec) {
			    reject_conn(ctx, "cert expired", __func__, __LINE__);
			    X509_free(cert);
			    return;
			}
			if (notbefore > io_now.tv_sec) {
			    reject_conn(ctx, "cert not yet valid", __func__, __LINE__);
			    X509_free(cert);
			    return;
			}
			if (notafter < io_now.tv_sec + 30 * 86400)
			    report(NULL, LOG_INFO_CERT, ~0, "peer certificate for %s will expire in %lld days", ctx->peer_addr_ascii.txt,
				   (long long) (notafter - io_now.tv_sec) / 86400);
		    }
		    // crl check, this checks for files generated by mavis_tacplus-ng_crl.pl
		    if (ctx->host->realm->crl_basedir.txt) {
			X509 *cer = cert;
			int i = -1;
			STACK_OF(X509) * chain = SSL_get_peer_cert_chain(ctx->tls);
			int i_max = sk_X509_num(chain);
			tac_session session = {.ctx = ctx };

			do {
			    AUTHORITY_KEYID *aki = (AUTHORITY_KEYID *) X509_get_ext_d2i(cer, NID_authority_key_identifier, NULL, NULL);
			    size_t aki_len = 0;
			    if (aki && aki->keyid)
#if OPENSSL_VERSION_NUMBER < 0x40100000
				aki_len = aki->keyid->length * 2;
#else
				aki_len = ASN1_STRING_get_length(aki->keyid) * 2;
#endif
			    char aki_txt[aki_len + 1];

			    if (aki) {
				if (aki->keyid) {
				    char *p = aki_txt;
#if OPENSSL_VERSION_NUMBER < 0x40100000
				    u_char *data = aki->keyid->data;
				    int data_len = aki->keyid->length;
#else
				    const u_char *data = ASN1_STRING_get0_data(aki->keyid);
				    int data_len = ASN1_STRING_get_length(aki->keyid);
#endif
				    for (int i = 0; i < data_len; i++) {
					*p++ = hex[data[i] >> 4];
					*p++ = hex[data[i] & 0xf];
				    }
				}
				AUTHORITY_KEYID_free(aki);
			    }
			    aki_txt[aki_len] = 0;

			    ASN1_INTEGER *serial_asn1 = X509_get_serialNumber(cer);
#if OPENSSL_VERSION_NUMBER < 0x40100000
			    size_t serial_len = serial_asn1->length * 2;
#else
			    size_t serial_len = ASN1_STRING_get_length(serial_asn1) * 2;
#endif
			    size_t crlfile_len = ctx->host->realm->crl_basedir.len + 1 + (aki_len ? aki_len : (2 * MD5_LEN)) + 1 + serial_len + 1;

			    char crlfile[crlfile_len];
			    char *p = crlfile;
			    memcpy(p, ctx->host->realm->crl_basedir.txt, ctx->host->realm->crl_basedir.len);
			    p += ctx->host->realm->crl_basedir.len;
			    *p++ = '/';

			    const X509_NAME *x;
			    char buf[512];	// a full DN: without an AKI, its MD5 names the CRL directory
			    if (common_data.debug & DEBUG_NET_FLAG) {
				x = X509_get_subject_name(cer);
				if (x) {
				    BIO *bio = BIO_new(BIO_s_mem());

				    // X509_NAME_print_ex() returns the number of bytes it printed (0 for an empty name), or -1
				    if (bio && X509_NAME_print_ex(bio, x, 0, XN_FLAG_SEP_CPLUS_SPC | XN_FLAG_SPC_EQ | ASN1_STRFLGS_ESC_QUOTE) > 0) {
					int buf_len = BIO_read(bio, buf, sizeof(buf) - 1);
					if (buf_len > 0) {
					    buf[buf_len] = 0;
					    report(&session, LOG_DEBUG, DEBUG_NET_FLAG, "cert subject: %s", buf);
					}
				    }

				    BIO_free(bio);
				}
			    }

			    if (aki_len) {
				report(&session, LOG_DEBUG, DEBUG_NET_FLAG, "cert issuer AKI: %s", aki_txt);
				memcpy(p, aki_txt, aki_len);
				p += aki_len;
			    }

			    x = X509_get_issuer_name(cer);
			    int cert_issuer_len = 0;
			    char *cert_issuer = NULL;
			    if (x) {
				BIO *bio = BIO_new(BIO_s_mem());

				if (bio && X509_NAME_print_ex(bio, x, 0, XN_FLAG_SEP_CPLUS_SPC | XN_FLAG_SPC_EQ | ASN1_STRFLGS_ESC_QUOTE) > 0) {
				    cert_issuer_len = BIO_read(bio, buf, sizeof(buf) - 1);
				    if (cert_issuer_len > 0) {
					cert_issuer = buf;
					buf[cert_issuer_len] = 0;
				    }
				}

				BIO_free(bio);

				if (cert_issuer) {
				    report(&session, LOG_DEBUG, DEBUG_NET_FLAG, "cert issuer: %s", cert_issuer);
				    if (!aki_len) {
					u_char issuer_md5[MD5_LEN];
					struct iovec iov[1] = { {.iov_base = cert_issuer,.iov_len = cert_issuer_len } };
					md5v(issuer_md5, MD5_LEN, iov, 1);
					for (int i = 0; i < MD5_LEN; i++) {
					    *p++ = hex[issuer_md5[i] >> 4];
					    *p++ = hex[issuer_md5[i] & 0xf];
					}
				    }
				}
			    }
			    if (!cert_issuer && !aki_len) {	// an empty or unprintable issuer name: no CRL directory to check
				reject_conn(ctx, "cert issuer name not printable", __func__, __LINE__);
				X509_free(cert);
				return;
			    }
			    *p++ = '/';

#if OPENSSL_VERSION_NUMBER < 0x40100000
				u_char *data = serial_asn1->data;
				int data_len = serial_asn1->length;
#else
				const u_char *data = ASN1_STRING_get0_data(serial_asn1);
				int data_len = ASN1_STRING_get_length(serial_asn1);
#endif
			    if (serial_asn1) {
				for (int i = 0; i < data_len; i++) {
				    *p++ = hex[data[i] >> 4];
				    *p++ = hex[data[i] & 0xf];
				}
			    }
			    *p = 0;

			    report(&session, LOG_DEBUG, DEBUG_NET_FLAG, "revocation check: %s", crlfile);
			    if (!access(crlfile, F_OK)) {
				reject_conn(ctx, (i < 0) ? "peer cert revoked" : "ca cert revoked", __func__, __LINE__);
				X509_free(cert);
				return;
			    }
			    if (errno != ENOENT) {	// only a missing file means "not listed"
				report(NULL, LOG_ERR, ~0, "revocation check: %s: %s", crlfile, strerror(errno));
				reject_conn(ctx, "crl-dir lookup failed", __func__, __LINE__);
				X509_free(cert);
				return;
			    }
			    i++;
			    cer = sk_X509_value(chain, i);
			} while (i < i_max);
		    }
		}
	    }

	    ctx->host = NULL;
	    // find device object based on cert data
	    if (ctx->fingerprint_matched == BISTATE_NO) {
		// check SANs -- cycle through all DNS SANs and find the best host match

		int prio = 0;
		int check_name = by_address->tls_peer_cert_name_validation != TRISTATE_NO;

		STACK_OF(GENERAL_NAME) * san;
		if (cert && (san = X509_get_ext_d2i(cert, NID_subject_alt_name, NULL, NULL))) {
		    int current_dn_len = 0;
		    int current_cn_len = 0;
		    int san_count = sk_GENERAL_NAME_num(san);
		    ctx->tls_data->tls_peer_cert_san = mem_alloc(ctx->mem, san_count * sizeof(char *));
		    for (int i = 0; i < san_count; i++) {
			GENERAL_NAME *val = sk_GENERAL_NAME_value(san, i);
#if OPENSSL_VERSION_NUMBER < 0x40100000
			int type = val->type;
#else
			int type;
			GENERAL_NAME_get0_value(val, &type);
#endif
			switch (type) {
			case GEN_IPADD:
#define CERT_SAN_PRIO 8
			    if (prio < CERT_SAN_PRIO /* just once, so no <= */ ) {
#if OPENSSL_VERSION_NUMBER < 0x40100000
				u_char *data = val->d.iPAddress->data;
				int data_len = val->d.iPAddress->length;
#else
				const u_char *data = ASN1_STRING_get0_data(val->d.iPAddress);
				int data_len = ASN1_STRING_get_length(val->d.iPAddress);
#endif
				sockaddr_union su = { 0 };
				switch (data_len) {
				case 4:
				    su.sin.sin_family = AF_INET;
				    memcpy(&su.sin.sin_addr.s_addr, data, 4);
				    break;
				case 16:
				    su.sin6.sin6_family = AF_INET6;
				    memcpy(&su.sin6.sin6_addr.s6_addr, data, 16);
				    break;
				default:
				    continue;
				}
				su_convert(&su, AF_INET);
				struct in6_addr addr = { };
				su_ptoh(&su, &addr);
				if (by_address->tls_peer_cert_san_validation == TRISTATE_YES) {
				    if (memcmp(&addr, &ctx->device_addr, sizeof(addr))) {
					report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Cert SAN IP address not validated.");
					continue;
				    }
				    report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Cert SAN IP address validated.");
				    radixtree_t *rxt = lookup_hosttree(ctx->realm);
				    if (rxt) {
					struct in6_addr agg_addr = addr;
					check_aggregate(ctx->realm, &agg_addr, S_device);
					tac_host *h = radix_lookup(rxt, &agg_addr, NULL);
					if (h) {
					    ctx->host = h;
					    prio = CERT_SAN_PRIO;
					    report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Matching device: %s (%s:%d)", ctx->host->name.txt, __func__, __LINE__);
					}
				    }
				} else
				    report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Cert SAN IP address validation not enabled, skipped.");
			    }
#undef CERT_SAN_PRIO
			    continue;
			case GEN_DNS:
#define CERT_SAN_PRIO 4
			    if (prio <= CERT_SAN_PRIO) {
				char *t = san_value(ctx->mem, val->d.dNSName);
				if (!t)
				    continue;
				ctx->tls_data->tls_peer_cert_san[ctx->tls_data->tls_peer_cert_san_count++] = t;
				if (set_host_by_cn(ctx, t, &current_cn_len, check_name))
				    prio = CERT_SAN_PRIO;
			    }
#undef CERT_SAN_PRIO
			    continue;
			case GEN_DIRNAME:
#define CERT_SAN_PRIO 2
			    if (prio <= CERT_SAN_PRIO) {
				char *t = x509_name_oneline(ctx->mem, val->d.directoryName);
				if (set_host_by_dn(ctx, t, &current_dn_len, check_name))
				    prio = CERT_SAN_PRIO;
			    }
			    continue;
#undef CERT_SAN_PRIO
			default:
			    continue;
			}
		    }
		    GENERAL_NAMES_free(san);
		}
		// check for dn match:
		if (!ctx->host)
		    set_host_by_dn(ctx, (char *) ctx->tls_data->tls_peer_cert_subject.txt, NULL, check_name);

		// check for cn match
		sockaddr_union su = { 0 };
		if (!ctx->host && ctx->tls_data->tls_peer_cn.txt && !su_pton(&su, ctx->tls_data->tls_peer_cn.txt)) {
		    su_convert(&su, AF_INET);
		    struct in6_addr addr = { };
		    su_ptoh(&su, &addr);
		    if (by_address->tls_peer_cert_cn_validation == TRISTATE_YES) {
			if (!memcmp(&addr, &ctx->device_addr, sizeof(addr))) {
			    report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Cert CN IP address validated.");
			    radixtree_t *rxt = lookup_hosttree(ctx->realm);
			    if (rxt) {
				struct in6_addr agg_addr = addr;
				check_aggregate(ctx->realm, &agg_addr, S_device);
				tac_host *h = radix_lookup(rxt, &agg_addr, NULL);
				if (h) {
				    ctx->host = h;
				    report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Matching device: %s", ctx->host->name.txt);
				}
			    }
			} else
			    report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Cert CN IP address not validated.");
		    } else
			report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "Cert CN IP address validation not enabled, skipped.");
		}
		if (!ctx->host)
		    set_host_by_cn(ctx, ctx->tls_data->tls_peer_cn.txt, NULL, check_name);
	    }
	}
	X509_free(cert);
    }
#if OPENSSL_VERSION_NUMBER >= 0x30200000
    else if (0 == check_rpk(ctx, by_address)) {
	reject_conn(ctx, "rpk unknown", __func__, __LINE__);
	return;
    }
#endif
#ifndef OPENSSL_NO_PSK
  done:
#endif

    // fall back to IP address
    if (!ctx->host)
	ctx->host = by_address;

    if (ctx->host) {
	complete_host(ctx->host);
	if (ctx->host && ((ctx->host->try_mavis == TRISTATE_YES) || crl_check_due(ctx))) {
	    ctx->mavis_tried = 0;
	    complete_host_mavis_tls(ctx);
	    return;
	}
	accept_control_final(ctx);
	return;
    }
    reject_conn(ctx, hint, __func__, __LINE__);
}
#endif

static void accept_control_px(int s, struct scm_data_accept_ext *sd)
{
    struct context_px *ctx = new_context_px(common_data.io, sd);
    ctx->sock = s;
    io_register(ctx->io, ctx->sock, ctx);
    io_set_cb_i(ctx->io, ctx->sock, (void *) read_px);
    io_set_cb_h(ctx->io, ctx->sock, (void *) cleanup_px);
    io_set_cb_e(ctx->io, ctx->sock, (void *) cleanup_px);
    io_set_i(ctx->io, ctx->sock);
    io_sched_add(ctx->io, ctx, (void *) try_raw, 2, 0);
}

void complete_host(tac_host *h)
{
    if (!h->complete && h->parent) {
	tac_host *hp = h->parent;
	complete_host(hp);

#define HS(A,B) if (h->A == B) h->A = hp->A
	HS(anon_enable, TRISTATE_DUNNO);
	HS(augmented_enable, TRISTATE_DUNNO);
	HS(single_connection, TRISTATE_DUNNO);
	HS(authfallback, TRISTATE_DUNNO);
	HS(cleanup_when_idle, TRISTATE_DUNNO);
	HS(authz_if_authc, TRISTATE_DUNNO);
	HS(map_pap_to_login, TRISTATE_DUNNO);
	HS(try_mavis, TRISTATE_DUNNO);
	HS(haproxy_autodetect, TRISTATE_DUNNO);
	HS(password_expiry_warning, 0);
#ifdef WITH_DNS
	HS(lookup_revmap_nas, TRISTATE_DUNNO);
	if (h->lookup_revmap_nas == TRISTATE_DUNNO) {
	    tac_realm *r = h->realm;
	    while (r && (r->default_host->lookup_revmap_nas == TRISTATE_DUNNO))
		r = r->parent;
	    if (r)
		h->lookup_revmap_nas = r->default_host->lookup_revmap_nas;
	}
	HS(lookup_revmap_nac, TRISTATE_DUNNO);
	if (h->lookup_revmap_nac == TRISTATE_DUNNO) {
	    tac_realm *r = h->realm;
	    while (r && (r->default_host->lookup_revmap_nac == TRISTATE_DUNNO))
		r = r->parent;
	    if (r)
		h->lookup_revmap_nac = r->default_host->lookup_revmap_nac;
	}
#endif
	HS(welcome_banner, NULL);
	HS(welcome_banner_fallback, NULL);
	HS(reject_banner, NULL);
	HS(authfail_banner, NULL);
	HS(motd, NULL);
	HS(key, NULL);
	HS(radius_key, NULL);
	HS(target_realm, NULL);
	HS(authz_if_authc_profile, NULL);
#ifdef WITH_SSL
	HS(tls_peer_cert_san_validation, TRISTATE_DUNNO);
	HS(tls_peer_cert_cn_validation, TRISTATE_DUNNO);
	HS(tls_peer_cert_name_validation, TRISTATE_DUNNO);
#ifndef OPENSSL_NO_PSK
	HS(tls_psk_id, NULL);
	HS(tls_psk_key, NULL);
#endif
	HS(tls_peer_cert_validation, S_unknown);
	if (!h->tls_client_cert_type_len) {
	    h->tls_client_cert_type[0] = h->parent->tls_client_cert_type[0];
	    h->tls_client_cert_type[1] = h->parent->tls_client_cert_type[1];
	    h->tls_client_cert_type_len = h->parent->tls_client_cert_type_len;
	}
	if (!h->tls_server_cert_type_len) {
	    h->tls_server_cert_type[0] = h->parent->tls_server_cert_type[0];
	    h->tls_server_cert_type[1] = h->parent->tls_server_cert_type[1];
	    h->tls_server_cert_type_len = h->parent->tls_server_cert_type_len;
	}
	HS(type6key, NULL);
	HS(tacngkey, NULL);
#endif

#undef HS
#define HS(A) if(h->A < 0) h->A = hp->A
	HS(tcp_timeout);
	HS(udp_timeout);
	HS(fragment_timeout);
	HS(session_timeout);
	HS(context_timeout);
	HS(dns_timeout);
	HS(authen_max_attempts);
	HS(max_rounds);
#undef HS
	h->debug |= hp->debug;
	if (!(h->bug_compatibility & CLIENT_BUG_NO_INHERIT))
	    h->bug_compatibility |= hp->bug_compatibility;

	if (h->enable) {
	    if (hp->enable) {
		for (int level = TAC_PLUS_PRIV_LVL_MIN; level < TAC_PLUS_PRIV_LVL_MAX + 1; level++)
		    if (!h->enable[level])
			h->enable[level] = hp->enable[level];
	    }
	} else
	    h->enable = hp->enable;

	if (h->user_messages) {
	    for (enum user_message_enum um = 0; um < UM_MAX; um++)
		if (!h->user_messages[um])
		    h->user_messages[um] = hp->user_messages[um];
	} else
	    h->user_messages = hp->user_messages;

	h->complete = 1;
    }
}

#ifdef WITH_SSL
static int X509_verify_cert_post_handshake(SSL *ssl, mem_t *mem, char **reason)
{
    *reason = NULL;
    X509 *cert = SSL_get1_peer_certificate(ssl);
    if (!cert)
	return 0;

    if (X509_check_purpose(cert, X509_PURPOSE_SSL_CLIENT, 0) != 1) {
	*reason = "cert purpose";
	X509_free(cert);
	return 0;
    }

    STACK_OF(X509) * chain = SSL_get_peer_cert_chain(ssl);
    X509_STORE *store = SSL_CTX_get_cert_store(SSL_get_SSL_CTX(ssl));
    if (!store) {
	*reason = "SSL_CTX_get_cert_store";
	X509_free(cert);
	return 0;
    }

    X509_STORE_CTX *ctx = X509_STORE_CTX_new();
    if (!ctx) {
	*reason = "X509_STORE_CTX_new";
	X509_free(cert);
	return 0;
    }

    if (X509_STORE_CTX_init(ctx, store, cert, chain) != 1) {
	*reason = "X509_STORE_CTX_init";
	X509_STORE_CTX_free(ctx);
	X509_free(cert);
	return 0;
    }

    X509_STORE_CTX_set_ex_data(ctx, SSL_get_ex_data_X509_STORE_CTX_idx(), ssl);
    X509_VERIFY_PARAM *param = X509_STORE_CTX_get0_param(ctx);
    if (!X509_VERIFY_PARAM_set1(param, SSL_get0_param(ssl))) {
	*reason = "X509_VERIFY_PARAM_set1";
	X509_STORE_CTX_free(ctx);
	X509_free(cert);
	return 0;
    }
    report(NULL, LOG_DEBUG, DEBUG_NET_FLAG, "certificate chain time checks %s",
           (X509_VERIFY_PARAM_get_flags(param) & X509_V_FLAG_NO_CHECK_TIME) ? "disabled" : "enabled");

    int res = X509_verify_cert(ctx);
    if (res != 1) {
	unsigned long e = X509_STORE_CTX_get_error(ctx);
	char *es = ERR_error_string(e, NULL);
	if (es)
	    *reason = mem_strdup(mem, es);
    }

    X509_STORE_CTX_free(ctx);
    X509_free(cert);

    return res;
}

static int cert_verify(struct context *ctx)
{
#if OPENSSL_VERSION_NUMBER >= 0x30200000
    if (SSL_get_negotiated_client_cert_type(ctx->tls) == TLSEXT_cert_type_rpk)
	return 1;
#endif
    if (ctx->host->tls_peer_cert_validation == S_none)
	return 1;

    X509 *cert = SSL_get1_peer_certificate(ctx->tls);
    if (!cert) {
	ctx->hint = "no cert";
	return 0;
    }

    fill_tls_data_fingerprint(ctx->mem, ctx->tls_data, cert);

    if (X509_check_purpose(cert, X509_PURPOSE_SSL_CLIENT, 0) != 1) {
	ctx->hint = "cert purpose";
	X509_free(cert);
	return 0;
    }
    if (ctx->host->tls_peer_cert_validation == S_cert || ctx->host->tls_peer_cert_validation == S_any) {
	char *reason = NULL;
	if (X509_verify_cert_post_handshake(ctx->tls, ctx->mem, &reason) == 1) {
	    X509_free(cert);
	    return 1;
	}
	if (ctx->host->tls_peer_cert_validation == S_cert) {
	    ctx->hint = reason ? reason : "cert chain verification";
	    X509_free(cert);
	    return 0;
	}
    }

    if (ctx->host->tls_peer_cert_validation == S_hash || ctx->host->tls_peer_cert_validation == S_any) {
	if (ctx->host->mem) {	// dynamic host, compare cert fingerprint to the one supplied by MAVIS
	    for (struct fingerprint * fp = ctx->host->fingerprint; fp; fp = fp->next)
		if (!compare_fingerprint(fp, ctx->tls_data->fingerprint)) {
		    ctx->fingerprint_matched = BISTATE_YES;
		    X509_free(cert);
		    return 1;
		}
	} else {		// static host, lookup fingerprint
	    struct fingerprint *fp = lookup_fingerprint(ctx);
	    if (fp) {
		ctx->host = fp->host;
		ctx->fingerprint_matched = BISTATE_YES;
		X509_free(cert);
		return 1;
	    }
	}
    }

    ctx->hint = "cert verification";
    X509_free(cert);
    return 0;			// 0: failure, 1: success
}

#if OPENSSL_VERSION_NUMBER >= 0x30200000
// -1: error, 0: failure, 1: success
static int check_rpk(struct context *ctx, tac_host *h)
{
    if (SSL_get_negotiated_client_cert_type(ctx->tls) != TLSEXT_cert_type_rpk)
	return -1;

// I actually don't have a TLS client supporting RPK. Either that, or I don't see what
// options to use for "openssl s_client" to actually usa a RPK. The code below may or
// may not work.
    EVP_PKEY *rpk = SSL_get0_peer_rpk(ctx->tls);
    report(NULL, LOG_ERR, ~0, "%s %d: SSL_get0_peer_rpk() returned %p", __FILE__, __LINE__, rpk);	// FIXME
    if (!rpk)
	return 0;
    struct fingerprint *fp = mem_alloc(ctx->mem, sizeof(struct fingerprint));
    fp->type = S_tls_peer_cert_rpk;
    fp->next = ctx->tls_data->fingerprint;
    ctx->tls_data->fingerprint = fp;
    if (1 == EVP_PKEY_get_raw_public_key(rpk, NULL, &fp->rpk_len)) {
	fp->rpk = mem_alloc(ctx->mem, fp->rpk_len);
	if (1 != EVP_PKEY_get_raw_public_key(rpk, fp->rpk, &fp->rpk_len)) {
	    mem_free(ctx->mem, &fp->rpk);
	    mem_free(ctx->mem, &fp);
	    return 0;
	}
    }

    if (!fp->rpk_len)
	return 0;

    if (h->mem) {		// dynamic host, compare rpk to the one supplied by MAVIS
	for (struct fingerprint * fp = ctx->host->fingerprint; fp; fp = fp->next)
	    if (!compare_fingerprint(fp, ctx->tls_data->fingerprint)) {
		ctx->fingerprint_matched = BISTATE_YES;
		return 1;
	    }
    } else {			// static host, lookup fingerprint
	struct fingerprint *fp = lookup_fingerprint(ctx);
	if (fp) {
	    ctx->host = fp->host;
	    ctx->fingerprint_matched = BISTATE_YES;
	    return 1;
	}
    }
    return 0;
}
#endif

#endif

static tac_realm *set_sd_realm(int s, struct scm_data_accept_ext *sd)
{
    // Reminder to myself:
    //      sysctl -w net.ipv4.tcp_l3mdev_accept=1
    // is the "vrf-also" variant in case the spawnd configuration wasn't adjusted to use VRFs.
    if (s > 0) {
	int len = socket_vrf(s, sd->vrf, sizeof(sd->vrf));
	if (len < 0)
	    report(NULL, LOG_ERR, ~0, "getsockopt() for the VRF failed at %s:%d: %s", __FILE__, __LINE__, strerror(errno));
	else
	    sd->vrf_len = len;
    }

    tac_realm *r = config.default_realm;

    if (*sd->sd.realm)
	r = lookup_realm(sd->sd.realm, r);
    if (!r)
	r = config.default_realm;

    // Still at the default realm? Try the VRF name:
    if (sd->vrf_len && (r == config.default_realm))
	r = lookup_realm(sd->vrf, r);

    if (!r)
	r = config.default_realm;

    sd->realm = r;
    return r;
}

static void complete_host_mavis(struct context *);

static void set_ctx_info(struct context *ctx, struct scm_data_accept_ext *sd_ext)
{
    sockaddr_union me = { 0 };
    socklen_t me_len = (socklen_t) sizeof(me);
    if (!getsockname(ctx->sock, &me.sa, &me_len)) {
	char buf[256];
	su_convert(&me, AF_INET);
	snprintf(buf, 10, "%u", su_get_port(&me));
	str_set(&ctx->server_port_ascii, mem_strdup(ctx->mem, buf), 0);
	if (su_ntoa(&me, buf, sizeof(buf)))
	    str_set(&ctx->server_addr_ascii, mem_strdup(ctx->mem, buf), 0);
    }
    if (sd_ext->vrf_len)
	str_set(&ctx->vrf, mem_strndup(ctx->mem, (u_char *) sd_ext->vrf, sd_ext->vrf_len), 0);
}

#ifdef WITH_SSL
// the realm decides, or else "tls = auto" on the listener
static int tls_autodetect_on(tac_realm *r, u_int sd_flags)
{
    return r->tls_autodetect == TRISTATE_YES || (r->tls_autodetect == TRISTATE_DUNNO && (sd_flags & SCM_FLAG_TLSAUTO));
}

// the DTLS versions of auto-detection on a listener that names none
static u_int dtls_default_versions(void)
{
    u_int versions = DTLS1_2_VERSION & 0xff;
#ifdef DTLS1_3_VERSION
    versions <<= 8;
    versions |= DTLS1_3_VERSION & 0xff;
#endif
    return versions;
}

// none without a DTLS context
static u_int dtls_autodetect_versions(tac_realm *r)
{
    return r->dtls ? dtls_default_versions() : 0;
}

// a TLS or DTLS connection that the realm cannot take
static void report_tls_refused_as(char *detected, tac_realm *r)
{
    report(NULL, LOG_ERR, ~0, "%s but realm %s %s", detected, r->name.txt,
	   r->tls_failed ? "has no certificate TLS after a TLS setup error" : "isn't configured suitably");
}

static void report_tls_refused(struct context *ctx)
{
    report_tls_refused_as((ctx->tls_autodetect != TRISTATE_YES) ? "spawnd set TLS flag" : (ctx->use_dtls ? "DTLS detected" : "TLS detected"),
			  ctx->realm);
}
#endif

// DTLS_FIRST_PENDING: a DTLS 1.3 handshake (or a ClientHello in fragments) before the cookie, no user (users_done() was sent)
static void accept_control_common(int s, struct scm_data_accept_ext *sd_ext, sockaddr_union *device_addr, struct inject_buffer *inject_buf,
				  enum dtls_first first)
{
    fcntl(s, F_SETFD, FD_CLOEXEC);
    fcntl(s, F_SETFL, O_NONBLOCK);

    sockaddr_union peer = { 0 };
    socklen_t peer_len = (socklen_t) sizeof(peer);

    if (getpeername(s, &peer.sa, &peer_len)) {
	// error path
	report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "getpeername: %s", strerror(errno));
	close(s);		// not registered with the event loop yet
	free_inject_list(inject_buf);

	if (first != DTLS_FIRST_PENDING)
	    users_dec();

	if (ctx_spawnd && die_when_idle)
	    retire_spawnd();
	return;
    }

    sockaddr_union udp_peer = peer;	// su_convert() below can change peer
    tac_realm *r = set_sd_realm(s, sd_ext);
    struct context *ctx = new_context(common_data.io, r);

    char *proxy_addr_ascii = NULL;
    size_t proxy_addr_ascii_len = 0;
    char buf[256];
    if (device_addr) {		// proxied
	proxy_addr_ascii = mem_strdup(ctx->mem, su_ntoa(&peer, buf, sizeof(buf)) ? buf : "<unknown>");
	proxy_addr_ascii_len = strlen(proxy_addr_ascii);
    } else			// not proxied
	device_addr = &peer;

    su_convert(device_addr, AF_INET);
    su_ptoh(device_addr, &ctx->device_addr);

    tac_host *h = NULL;
    radixtree_t *rxt = lookup_hosttree(r);
    if (rxt) {
	struct in6_addr agg_addr = ctx->device_addr;
	check_aggregate(r, &agg_addr, S_device);
	h = radix_lookup(rxt, &agg_addr, NULL);
    }

    if (h) {
	complete_host(h);

	// a peer that is not a trusted proxy is rejected below, in the realm of the listener
	if (h->target_realm && r != h->target_realm && !sd_ext->haproxy_untrusted) {
	    r = h->target_realm;
	    ctx->realm = r;
	    rxt = lookup_hosttree(r);
	    if (rxt) {
		struct in6_addr agg_addr = ctx->device_addr;
		check_aggregate(r, &agg_addr, S_device);
		h = radix_lookup(rxt, &agg_addr, NULL);
		if (h)
		    complete_host(h);
	    }
	}
    }

    ctx->rad_acct = (sd_ext->sd.flags & SCM_FLAG_RADACCT) ? BISTATE_YES : BISTATE_NO;
    ctx->aaa_protocol = sd_ext->sd.aaa_protocol;
    ctx->last_io = io_now.tv_sec;
    ctx->sock = s;
    io_register(ctx->io, ctx->sock, ctx);
#if defined(WITH_SSL) && !defined(OPENSSL_IS_BORINGSSL)
    if (first == DTLS_FIRST_COOKIE)
	ctx->dtls_cookie_at = sd_ext->dtls_cookie_at;
#endif

#ifdef DTLS_PENDING
    if (first == DTLS_FIRST_PENDING) {
	if (h && dtls_pending_full() && dtls_pending_first) {	// a client of no device is rejected below
	    report(NULL, LOG_INFO, ~0, "DTLS ClientHello: %d handshakes wait for their cookie, the oldest ends", dtls_pending_cur);
	    cleanup(dtls_pending_first, dtls_pending_first->sock);
	}
	dtls_pending_start(ctx);
    } else
#endif
	context_lru_append(ctx);
#ifdef WITH_SSL
    ctx->tls_autodetect = tls_autodetect_on(ctx->realm, sd_ext->sd.flags) ? TRISTATE_YES : ctx->realm->tls_autodetect;
    ctx->plain_on_tls_listener = (sd_ext->sd.tls_versions && !(sd_ext->sd.flags & SCM_FLAG_TLSAUTO)
				  && ctx->realm->tls_autodetect == TRISTATE_YES) ? BISTATE_YES : BISTATE_NO;
    ctx->tls_versions = sd_ext->sd.tls_versions;
    if ((ctx->tls_autodetect == TRISTATE_YES) && !ctx->tls_versions) {
	if (ctx->realm->tls && sd_ext->sd.type == SCM_ACCEPT) {
	    ctx->tls_versions = TLS1_2_VERSION & 0xff;
	    ctx->tls_versions <<= 8;
	    ctx->tls_versions |= TLS1_3_VERSION & 0xff;
	} else if (sd_ext->sd.type == SCM_UDPDATA)
	    ctx->tls_versions = dtls_autodetect_versions(ctx->realm);
    }
    if (ctx->tls_versions && ctx->tls_autodetect != TRISTATE_YES) {
	ctx->use_tls = (sd_ext->sd.type == SCM_ACCEPT) ? BISTATE_YES : BISTATE_NO;
	ctx->use_dtls = (sd_ext->sd.type == SCM_UDPDATA) ? BISTATE_YES : BISTATE_NO;
    }
    ctx->use_tls_psk = (r->use_tls_psk && (sd_ext->sd.flags & SCM_FLAG_TLSPSK)) ? BISTATE_YES : BISTATE_NO;
#endif
    if (inject_buf) {
	ctx->udp = BISTATE_YES;
	ctx->lru_room_due = (first == DTLS_FIRST_NONE);	// users_add() in udp_accept()
	ctx->udp_peer = udp_peer;
	ctx->udp_listener = sd_ext->sd_udp.listener;
	ctx->inject_buf = inject_buf;
	for (struct inject_buffer *b = inject_buf; b; b = b->next)
	    mem_attach(ctx->mem, b);
    }

    str_set(&ctx->peer_addr_ascii, mem_strdup(ctx->mem, su_ntoa(&peer, buf, sizeof(buf)) ? buf : "<unknown>"), 0);
    snprintf(buf, sizeof(buf), "%u", su_get_port(&peer));
    str_set(&ctx->peer_port_ascii, mem_strdup(ctx->mem, buf), 0);

    str_set(&ctx->proxy_addr_ascii, proxy_addr_ascii, proxy_addr_ascii_len);

    if (device_addr == &peer) {
	ctx->device_addr_ascii = ctx->peer_addr_ascii;
	ctx->device_port_ascii = ctx->peer_port_ascii;
    } else {
	str_set(&ctx->device_addr_ascii, mem_strdup(ctx->mem, su_ntoa(device_addr, buf, sizeof(buf)) ? buf : "<unknown>"), 0);
	snprintf(buf, sizeof(buf), "%u", su_get_port(device_addr));
	str_set(&ctx->device_port_ascii, mem_strdup(ctx->mem, buf), 0);
    }
    ctx->host = h;

    set_ctx_info(ctx, sd_ext);

    if (sd_ext->haproxy_untrusted) {
	reject_conn(ctx, "peer without haproxy auto-detect = yes", __func__, __LINE__);
	return;
    }

    if (!h) {
	reject_conn(ctx, "host unknown", __func__, __LINE__);
	return;
    }

    if (!ctx->dtls_pending)	// the connection timeouts apply while the device lookup waits
	io_sched_add(ctx->io, ctx, (void *) periodics_ctx, 60, 0);
    complete_host_mavis(ctx);
}

static int query_mavis_host(struct context *ctx, void (*f)(struct context *))
{
    if (!ctx->mavis_tried && ctx->host && (ctx->host->try_mavis == TRISTATE_YES)) {
	ctx->mavis_tried = 1;
	mavis_ctx_lookup(ctx, f, AV_V_TACTYPE_HOST);
	return -1;
    }
    // crl backend = mavis: a CRL request checks the peer certificate, after the HOST request
    if ((ctx->cert_check == CERT_CHECK_NONE) && crl_check_due(ctx) && (ctx->mavis_result != S_deny)) {
	ctx->cert_check = CERT_CHECK_SENT;
	mavis_ctx_lookup(ctx, f, AV_V_TACTYPE_CRL);
	return -1;
    }
    return 0;
}

static void complete_host_mavis(struct context *ctx)
{
    if (query_mavis_host(ctx, complete_host_mavis))
	return;

    if (ctx->mavis_result == S_deny) {
	ctx->hint = "by MAVIS backend";
	reject_conn(ctx, ctx->hint, __func__, __LINE__);
	return;
    }

    ctx->key = ctx->host->key;

#ifdef WITH_SSL
    io_set_cb_i(ctx->io, ctx->sock, (void *) accept_control_check_tls);
    io_set_cb_o(ctx->io, ctx->sock, (void *) accept_control_check_tls);
    io_set_cb_h(ctx->io, ctx->sock, (void *) cleanup);
    io_set_cb_e(ctx->io, ctx->sock, (void *) cleanup);
    io_sched_add(ctx->io, ctx, (void *) periodics_ctx, 60, 0);
    io_set_i(ctx->io, ctx->sock);
    if (ctx->udp)
	accept_control_check_tls(ctx, ctx->sock);
#else
    accept_control_final(ctx);
#endif
}

// to spawnd, for a context of its own; sock is the reply socket that got it
static void udp_give_back(int sock, int listener, sockaddr_union *from, void *data, ssize_t len)
{
    if (len < 1 || len > SCM_UDP_DATA_MAX || (!ctx_spawnd && !common_data.singleprocess))
	return;
    union {
	struct scm_data_udpreturn r;
	u_char buf[sizeof(struct scm_data_udpreturn) + SCM_UDP_DATA_MAX];
    } u = { 0 };
    struct scm_data_udpreturn *r = &u.r;
    socklen_t local_len = (socklen_t) sizeof(r->local);
    if (getsockname(sock, &r->local.sa, &local_len))
	return;
    r->type = SCM_UDPRETURN;
    r->listener = listener;
    r->remote = *from;
    r->data_len = (short) len;
    memcpy(r->data, data, len);
    common_data.scm_send_msg(ctx_spawnd ? ctx_spawnd->sock : -1, (struct scm_data *) r, -1);
}

// su_equal() ignores the IPv6 scope id, but one address can be on two links
static int udp_peer_equal(sockaddr_union *a, sockaddr_union *b)
{
    return su_equal(a, b) && (a->sa.sa_family != AF_INET6 || b->sa.sa_family != AF_INET6 || a->sin6.sin6_scope_id == b->sin6.sin6_scope_id);
}

// A datagram of another client can wait on the socket: the kernel gave it to the socket before spawnd connected it.
static ssize_t recv_udp(struct context *ctx, void *buf, size_t len)
{
    while (1) {
	sockaddr_union from = { 0 };
	socklen_t from_len = (socklen_t) sizeof(from);
	ssize_t res;
	do
	    res = recvfrom(ctx->sock, buf, len, 0, &from.sa, &from_len);
	while (res < 0 && errno == EINTR);
	if (res < 0 || udp_peer_equal(&from, &ctx->udp_peer))
	    return res;
	udp_give_back(ctx->sock, ctx->udp_listener, &from, buf, res);
    }
}

// the rest of a datagram of a UDP context, cut to len bytes; 0 for an empty datagram
ssize_t recv_inject_datagram(struct context *ctx, void *buf, size_t len, enum io_status *status)
{
    ssize_t res;
    struct inject_buffer *b = ctx->inject_buf;
    if (b && b->len > b->off) {
	res = (ssize_t) (b->len - b->off < len ? b->len - b->off : len);
	memcpy(buf, b->data + b->off, (size_t) res);
	b->off = b->len = 0;
	if (b->next) {
	    ctx->inject_buf = b->next;
	    mem_free(ctx->mem, &b);
	}
    } else
	res = recv_udp(ctx, buf, len);
    *status = (res >= 0) ? io_status_ok : (errno == EAGAIN || errno == EWOULDBLOCK) ? io_status_retry : io_status_error;
    return res;
}

ssize_t recv_inject(struct context *ctx, void *buf, size_t len, int flags, enum io_status *status)
{
    if (!status)
	status = alloca(sizeof(enum io_status));

    ssize_t res = -1;
    errno = 0;

    if (ctx->inject_buf) {
	if (!ctx->inject_buf->len) {
	    res = recv_udp(ctx, ctx->inject_buf->data, INJECT_BUF_SIZE);
	    if (res > 0)
		ctx->inject_buf->len = res;
	}
	if (ctx->inject_buf->len > ctx->inject_buf->off) {	// else -1 (EAGAIN, an error), or 0 (an empty datagram)
	    if (ctx->inject_buf->len - ctx->inject_buf->off < len)
		len = ctx->inject_buf->len - ctx->inject_buf->off;
	    memcpy(buf, ctx->inject_buf->data + ctx->inject_buf->off, len);
	    res = len;
	    if (!(flags & MSG_PEEK))
		ctx->inject_buf->off += len;
	    if (ctx->inject_buf->off == ctx->inject_buf->len)
		ctx->inject_buf->off = ctx->inject_buf->len = 0;
	    if (!ctx->inject_buf->len && ctx->inject_buf->next) {
		struct inject_buffer *next = ctx->inject_buf->next;
		mem_free(ctx->mem, &ctx->inject_buf);
		ctx->inject_buf = next;
	    }
	}
    } else
	res = Recv(ctx->sock, buf, len, flags);

    if (res < 0) {
	if (errno == EAGAIN || errno == EWOULDBLOCK) {
	    res = 0;
	    *status = io_status_retry;
	} else
	    *status = io_status_error;
    } else if (res)
	*status = io_status_ok;
    else
	*status = io_status_close;

    return res;
}

#ifdef WITH_SSL
// the shortest ClientHello: version, random, session id and cookie lengths, one cipher suite, one compression method
#define DTLS_HELLO_MIN (2 + SSL3_RANDOM_SIZE + 1 + 1 + 2 + 2 + 1 + 1)

struct dtls_hello {
    const u_char *cookie;
    size_t cookie_len;
    int dtls13;			// supported_versions has DTLS 1.3
    int dtls12;			// DTLS 1.2: in supported_versions, or no supported_versions
    int cookie13;		// the cookie extension (RFC 8446 4.2.2): a ClientHello after a HelloRetryRequest
    size_t msg_seq;
};

// p stays in the fragment: it moves only over the bytes that the fragment holds
static void dtls_hello_skip(const u_char **p, size_t *left, size_t *seen, size_t k)
{
    size_t in = k < *seen ? k : *seen;
    *p += in;
    *left -= k;
    *seen -= in;
}

// The body of a ClientHello of msg_len bytes, of which the fragment holds frag_len bytes from offset 0. 1: the whole
// ClientHello; 2: a first fragment, valid up to its end (supported_versions only in a whole ClientHello). 0: none.
static int dtls_hello_body(const u_char *p, size_t frag_len, size_t msg_len, struct dtls_hello *hello)
{
    // each length is compared with the bytes of the message that are left; "seen" are those of the fragment
    size_t left = msg_len, seen = frag_len, n;
    int first = frag_len < msg_len ? 2 : 1;
    if (msg_len < DTLS_HELLO_MIN || frag_len > msg_len || seen < 2 || p[0] != 0xfe)	// version
	return 0;
    hello->cookie_len = 0;
    hello->dtls13 = 0;
    hello->cookie13 = 0;
    hello->dtls12 = p[1] <= (DTLS1_2_VERSION & 0xff);	// without supported_versions: a lower byte is a newer version
    dtls_hello_skip(&p, &left, &seen, 2 + SSL3_RANDOM_SIZE);
    if (!seen)
	return first;
    n = *p;			// session id; then the cookie length, one cipher suite and one compression method: 7 bytes
    if (n > SSL3_SESSION_ID_SIZE || left < 1 + n + 7)
	return 0;
    dtls_hello_skip(&p, &left, &seen, 1 + n);
    if (!seen)
	return first;
    n = *p;			// DTLSv1_listen() reads the cookie only from the first fragment
    if (left < 1 + n + 6 || seen < 1 + n)
	return 0;
    hello->cookie = p + 1;
    hello->cookie_len = n;
    dtls_hello_skip(&p, &left, &seen, 1 + n);
    if (seen < 2)
	return first;
    n = ((size_t) p[0] << 8) | p[1];
    if (n < 2 || (n & 1) || left < 2 + n + 2)	// cipher suites
	return 0;
    dtls_hello_skip(&p, &left, &seen, 2 + n);
    if (!seen)
	return first;
    n = *p;
    if (!n || left < 1 + n)	// compression methods
	return 0;
    dtls_hello_skip(&p, &left, &seen, 1 + n);
    if (!left)			// no extensions
	return first;
    if (left < 2 || (left > 2 && left < 2 + 4))	// the length of the extensions, and the header of one extension
	return 0;
    if (seen < 2)
	return first;
    if (left - 2 != (((size_t) p[0] << 8) | p[1]))
	return 0;
    dtls_hello_skip(&p, &left, &seen, 2);
    while (left) {
	if (left < 4)
	    return 0;
	if (seen < 4)
	    return first;
	n = ((size_t) p[2] << 8) | p[3];
	if (left - 4 < n)
	    return 0;
	if (first == 1 && p[0] == 0 && p[1] == 43) {	// supported_versions: a vector of 2-byte versions that fills the extension
	    if (!n || p[4] != n - 1 || p[4] < 2 || (p[4] & 1))
		return 0;
	    hello->dtls12 = 0;
	    for (size_t i = 5; i + 1 < 5 + (size_t) p[4]; i += 2) {
		hello->dtls13 |= p[i] == 0xfe && p[i + 1] == 0xfc;
		hello->dtls12 |= p[i] == 0xfe && p[i + 1] == 0xfd;
	    }
	}
	hello->cookie13 |= first == 1 && p[0] == 0 && p[1] == 44;
	dtls_hello_skip(&p, &left, &seen, 4 + n);
    }
    return first;
}
#endif
#if defined(WITH_SSL) && !defined(OPENSSL_IS_BORINGSSL)
#define DTLS_COOKIE_LEN 32	// HMAC-SHA256
#define DTLS_COOKIE_PERIOD 60	// seconds: the cookie key changes, and the key before stays valid for one more period
#define DTLS_HVR_LEN (DTLS1_RT_HEADER_LENGTH + DTLS1_HM_HEADER_LENGTH + 3 + DTLS_COOKIE_LEN)

static size_t dtls_cookie_address(const sockaddr_union *su, u_char *p)
{
    switch (su->sa.sa_family) {
    case AF_INET:
	memcpy(p, &su->sin.sin_addr, 4);
	memcpy(p + 4, &su->sin.sin_port, 2);
	return 6;
    case AF_INET6:
	memcpy(p, &su->sin6.sin6_addr, 16);
	memcpy(p + 16, &su->sin6.sin6_port, 2);
	memcpy(p + 18, &su->sin6.sin6_scope_id, 4);
	return 22;
    }
    return 0;
}

// The CLOCK_MONOTONIC second of a cookie check: a step of the wall clock does not change the key. -1: no clock
static time_t dtls_cookie_now(void)
{
    struct timespec now;
    return clock_gettime(CLOCK_MONOTONIC, &now) ? -1 : now.tv_sec;
}

// The cookie for the UDP client socket s: HMAC of the peer and local address and port. Its key comes from the
// secret of spawnd (the same in all its workers) and the period of the time at (age 0) or the period before (age 1).
static int dtls_cookie(int s, time_t at, int age, u_char *cookie)
{
    static int reported = 0;
    const u_char *secret = scm_secret();
    if (!secret) {
	if (!reported++)
	    report(NULL, LOG_ERR, ~0, "no secret from spawnd for DTLS cookies: RADIUS/DTLS clients are dropped");
	return 0;
    }
    sockaddr_union peer = { 0 }, local = { 0 };
    socklen_t peer_len = (socklen_t) sizeof(peer), local_len = (socklen_t) sizeof(local);
    if (at < 0 || getpeername(s, &peer.sa, &peer_len) || getsockname(s, &local.sa, &local_len))
	return 0;

    uint64_t period = (uint64_t) at / DTLS_COOKIE_PERIOD - (uint64_t) age;
    u_char p[8];
    for (int i = 0; i < 8; i++)
	p[i] = (u_char) (period >> (56 - 8 * i));
    u_char key[EVP_MAX_MD_SIZE];
    unsigned int key_len = 0;
    if (!HMAC(EVP_sha256(), secret, SCM_SECRET_LEN, p, sizeof(p), key, &key_len))
	return 0;

    u_char data[44];
    size_t len = dtls_cookie_address(&peer, data);
    len += dtls_cookie_address(&local, data + len);
    unsigned int cookie_len = 0;
    return HMAC(EVP_sha256(), key, (int) key_len, data, len, cookie, &cookie_len) && cookie_len == DTLS_COOKIE_LEN;
}

static int dtls_cookie_valid(int s, time_t at, const u_char *cookie, size_t len)
{
    u_char c[DTLS_COOKIE_LEN];
    for (int age = 0; age < 2; age++)
	if (len == DTLS_COOKIE_LEN && dtls_cookie(s, at, age, c) && !CRYPTO_memcmp(c, cookie, DTLS_COOKIE_LEN))
	    return 1;
    return 0;
}

// A ClientHello in one record of epoch 0 (1), or its first fragment (2, only msg_seq, and the cookie if it is in it). 0: none
static int dtls_hello_parse(const u_char *data, size_t len, struct dtls_hello *hello)
{
    if (len < DTLS1_RT_HEADER_LENGTH + DTLS1_HM_HEADER_LENGTH || data[0] != SSL3_RT_HANDSHAKE || data[1] != 0xfe || data[3] || data[4])
	return 0;
    const u_char *h = data + DTLS1_RT_HEADER_LENGTH;
    if (h[0] != SSL3_MT_CLIENT_HELLO)
	return 0;
    size_t record_len = ((size_t) data[11] << 8) | data[12];
    size_t msg_len = ((size_t) h[1] << 16) | ((size_t) h[2] << 8) | h[3];
    size_t frag_off = ((size_t) h[6] << 16) | ((size_t) h[7] << 8) | h[8];
    size_t frag_len = ((size_t) h[9] << 16) | ((size_t) h[10] << 8) | h[11];
    size_t msg_seq = ((size_t) h[4] << 8) | h[5];
    // a message from offset 0 that fills its record, with message sequence 0 or 1, as DTLSv1_listen() wants it
    if (record_len > len - DTLS1_RT_HEADER_LENGTH || frag_off || record_len != DTLS1_HM_HEADER_LENGTH + frag_len || msg_seq > 1)
	return 0;
    hello->msg_seq = msg_seq;
    return dtls_hello_body(h + DTLS1_HM_HEADER_LENGTH, frag_len, msg_len, hello);
}

// RFC 6347 4.2.1: the HelloVerifyRequest for the ClientHello data, with the cookie of the client socket s.
static void dtls_send_hvr(int s, const u_char *data)
{
    u_char hvr[DTLS_HVR_LEN] = { 0 };
    u_char cookie[DTLS_COOKIE_LEN];
    if (!dtls_cookie(s, dtls_cookie_now(), 0, cookie)) {
	report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "HelloVerifyRequest not sent: no cookie");
	return;
    }
    const u_char *h = data + DTLS1_RT_HEADER_LENGTH;
    // DTLS 1.0 in the record and the message; the epoch, record sequence and message sequence of the ClientHello
    hvr[0] = SSL3_RT_HANDSHAKE;
    hvr[1] = DTLS1_VERSION >> 8;
    hvr[2] = DTLS1_VERSION & 0xff;
    memcpy(hvr + 3, data + 3, 8);
    hvr[12] = DTLS1_HM_HEADER_LENGTH + 3 + DTLS_COOKIE_LEN;
    u_char *m = hvr + DTLS1_RT_HEADER_LENGTH;
    m[0] = DTLS1_MT_HELLO_VERIFY_REQUEST;
    m[3] = m[11] = 3 + DTLS_COOKIE_LEN;	// length and fragment length
    m[4] = h[4];
    m[5] = h[5];
    m[12] = DTLS1_VERSION >> 8;
    m[13] = DTLS1_VERSION & 0xff;
    m[14] = DTLS_COOKIE_LEN;
    memcpy(m + 15, cookie, DTLS_COOKIE_LEN);
    if (send(s, hvr, sizeof(hvr), MSG_DONTWAIT) != (ssize_t) sizeof(hvr))	// O_NONBLOCK comes later
	report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "HelloVerifyRequest not sent: %s", strerror(errno));
}

// The first datagram of a DTLS client, before it gets a context: a ClientHello with a valid cookie goes on.
// A ClientHello that offers DTLS 1.3 to a listener with DTLS 1.3 waits for its cookie in this worker: only the
// SSL object that sent the HelloRetryRequest can go on (RFC 9147 5.1). Else a ClientHello of DTLS 1.2 to a listener
// with DTLS 1.2 gets a HelloVerifyRequest (RFC 6347 4.2.1), and nothing stays. The first fragment of the first
// ClientHello (no cookie) can offer DTLS 1.3 after its end: it also waits for its cookie, and OpenSSL puts the
// fragments together. A listener without DTLS 1.3 sends the HelloVerifyRequest for it.
static enum dtls_first dtls_hello_check(int s, const u_char *data, size_t len, u_int versions, time_t at)
{
    struct dtls_hello hello;
    int parsed = dtls_hello_parse(data, len, &hello);
    if (!parsed)
	return DTLS_FIRST_NONE;
    int listener12 = !versions;
    for (u_int v = versions; v; v >>= 8)
	listener12 |= (v & 0xff) == (DTLS1_2_VERSION & 0xff) || (v & 0xff) == (DTLS1_VERSION & 0xff);
    // DTLSv1_listen() would refuse the version after the cookie: no context, no user
    if (hello.cookie_len && hello.dtls12 && listener12 && dtls_cookie_valid(s, at, hello.cookie, hello.cookie_len))
	return DTLS_FIRST_COOKIE;
    if (parsed == 2 && (hello.msg_seq || hello.cookie_len))	// only the first ClientHello can come without a cookie
	return DTLS_FIRST_NONE;
#ifdef DTLS_PENDING
    int dtls12 = hello.dtls12 && parsed != 2;	// supported_versions can be in a later fragment
    int listener13 = 0;
    for (u_int v = versions; v; v >>= 8)
	listener13 |= (v & 0xff) == (DTLS1_3_VERSION & 0xff);
    if (listener13 && (hello.dtls13 || parsed == 2) && !hello.msg_seq) {	// a second ClientHello needs the SSL object of its HelloRetryRequest
	// a full table: the oldest handshake ends for a client of a device (accept_control_common())
	if (!die_when_idle && (!dtls_pending_full() || (!(dtls12 && listener12) && dtls_pending_first)))
	    return DTLS_FIRST_PENDING;
	report(NULL, LOG_INFO, ~0, "DTLS ClientHello: %d handshakes wait for their cookie, %s", dtls_pending_cur,
	       dtls12 && listener12 ? "DTLS 1.2 cookie" : "dropped");
	if (parsed == 2)
	    return DTLS_FIRST_NONE;
    }
#endif
    if (!hello.dtls12 || !listener12)	// DTLSv1_listen() would refuse the version after the cookie
	return DTLS_FIRST_NONE;
    if (hello.cookie13)		// its HelloRetryRequest is gone: no HelloVerifyRequest in DTLS 1.3 (RFC 9147 5.1)
	return DTLS_FIRST_NONE;
    if (len < DTLS_HVR_LEN)	// a short first fragment: no reply larger than the datagram
	return DTLS_FIRST_NONE;
    dtls_send_hvr(s, data);
    return DTLS_FIRST_NONE;
}

// The cookie callbacks of the DTLS SSL_CTX, for DTLSv1_listen().
static int dtls_cookie_generate(SSL *ssl, unsigned char *cookie, unsigned int *cookie_len)
{
    struct context *ctx = SSL_get_app_data(ssl);
    if (!ctx || !dtls_cookie(ctx->sock, dtls_cookie_now(), 0, cookie))
	return 0;
    *cookie_len = DTLS_COOKIE_LEN;
    return 1;
}

#ifdef DTLS_PENDING
static int dtls_pending_promote(struct context *);
#endif

static int dtls_cookie_verify(SSL *ssl, const unsigned char *cookie, unsigned int cookie_len)
{
    struct context *ctx = SSL_get_app_data(ssl);
    if (!ctx)
	return 0;
    time_t at = ctx->dtls_cookie_at;	// the time of dtls_hello_check(): the device lookup can end after the next key
#ifdef DTLS_PENDING
    if (ctx->dtls_pending)	// OpenSSL checks the cookie when it comes
	at = dtls_cookie_now();
#endif
    if (!dtls_cookie_valid(ctx->sock, at, cookie, cookie_len))
	return 0;
#ifdef DTLS_PENDING
    if (ctx->dtls_pending)	// the HelloRetryRequest cookie of DTLS 1.3: OpenSSL takes these callbacks for it, too
	return dtls_pending_promote(ctx);
#endif
    return 1;
}

#ifdef DTLS_PENDING
static int dtls_pending_full(void)
{
    return dtls_pending_cur >= DTLS_PENDING_MAX || dtls_pending_cur >= io_get_nfds_limit(common_data.io) / 4;
}

static void dtls_pending_remove(struct context *ctx)
{
    if (ctx->dtls_pending_prev)
	ctx->dtls_pending_prev->dtls_pending_next = ctx->dtls_pending_next;
    else
	dtls_pending_first = ctx->dtls_pending_next;
    if (ctx->dtls_pending_next)
	ctx->dtls_pending_next->dtls_pending_prev = ctx->dtls_pending_prev;
    else
	dtls_pending_last = ctx->dtls_pending_prev;
    ctx->dtls_pending_prev = ctx->dtls_pending_next = NULL;
    dtls_pending_cur--;
}

// A retiring worker gives its handshakes that wait DTLS_PENDING_SECONDS from its first check, also when their clients keep sending.
static void dtls_pending_end_retired(void)
{
    static time_t since = 0;
    if (!since)
	since = io_now.tv_sec;
    while (dtls_pending_first && since + DTLS_PENDING_SECONDS <= io_now.tv_sec) {
	report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "DTLS handshake of %s: no ClientHello with the cookie before the worker exits",
	       dtls_pending_first->peer_addr_ascii.txt);
	cleanup(dtls_pending_first, dtls_pending_first->sock);
    }
}

// No user, and not in the least-recently-used list: dtls_pending_promote() makes it a user.
static void dtls_pending_start(struct context *ctx)
{
    ctx->dtls_pending = BISTATE_YES;
    dtls_pending_cur++;
    ctx->dtls_pending_prev = dtls_pending_last;
    if (dtls_pending_last)
	dtls_pending_last->dtls_pending_next = ctx;
    else
	dtls_pending_first = ctx;
    dtls_pending_last = ctx;
    io_sched_add(ctx->io, ctx, (void *) periodics_ctx, DTLS_PENDING_SECONDS, 0);
}

// The ClientHello with a valid cookie: the handshake becomes a user, if the worker can take one.
static int dtls_pending_promote(struct context *ctx)
{
    struct scm_data sd = {.type = SCM_UDPUSER,.count = 1 };
    if (common_data.users_cur >= io_get_nfds_limit(common_data.io) / 4
	|| (common_data.singleprocess && common_data.users_cur >= common_data.users_max_total)) {	// one count for spawnd and the worker
	report(NULL, LOG_INFO, ~0, "DTLS handshake of %s refused after the cookie: no user slot in this worker", ctx->peer_addr_ascii.txt);
	return 0;
    }
    int sent = ctx_spawnd && !die_when_idle ? scm_send_after_waiting(ctx_spawnd->sock, &sd) : 0;	// SCM_DYING: spawnd counts no user of a retired worker
    if (sent < 0) {		// the counts of spawnd are wrong: SCM_DYING frees them, and the worker retires
	scm_send_dying(ctx_spawnd->sock);
	die_when_idle = 1;
	set_proctitle(ACCEPT_NEVER);
    }
    if (sent) {
	report(NULL, LOG_INFO, ~0, "DTLS handshake of %s refused after the cookie: spawnd did not get the user", ctx->peer_addr_ascii.txt);
	return 0;
    }
    if (io_sched_peek(ctx->io, ctx) == (void *) periodics_ctx)	// the one of DTLS_PENDING_SECONDS, not the one of 60 s below it
	io_sched_pop(ctx->io, ctx);
    dtls_pending_remove(ctx);
    ctx->dtls_pending = BISTATE_NO;
    users_inc();
    if (common_data.singleprocess)	// spawnd in this process stops its listeners at the limit
	common_data.scm_send_msg(-1, &sd, -1);
    context_lru_append(ctx);
    return 1;
}

// Before the cookie, the worker sends no more bytes to the address than it got from there: a datagram above that is lost.
static int dtls_gate_write(BIO *b, const char *data, size_t len, size_t *written)
{
    struct context *ctx = (struct context *) BIO_get_data(b);
    if (ctx->dtls_pending && ctx->dtls_bytes_out + (uint64_t) len > ctx->dtls_bytes_in) {
	report(NULL, LOG_DEBUG, DEBUG_PACKET_FLAG, "DTLS handshake of %s: %zu bytes not sent before the cookie", ctx->peer_addr_ascii.txt, len);
	*written = len;
	return 1;
    }
    BIO_clear_retry_flags(b);
    int r = BIO_write_ex(BIO_next(b), data, len, written);
    BIO_copy_next_retry(b);
    if (r)			// a write that must wait comes again
	ctx->dtls_bytes_out += *written;
    return r;
}

static long dtls_gate_ctrl(BIO *b, int cmd, long num, void *ptr)
{
    return BIO_ctrl(BIO_next(b), cmd, num, ptr);
}

static int dtls_gate_create(BIO *b)
{
    BIO_set_init(b, 1);
    return 1;
}

// A filter in front of the socket BIO of a pending handshake: see dtls_gate_write().
static int dtls_gate_push(struct context *ctx)
{
    static BIO_METHOD *m = NULL;
    if (!m) {
	m = BIO_meth_new(BIO_get_new_index() | BIO_TYPE_FILTER, "DTLS gate");
	if (!m || !BIO_meth_set_write_ex(m, dtls_gate_write) || !BIO_meth_set_ctrl(m, dtls_gate_ctrl) || !BIO_meth_set_create(m, dtls_gate_create)) {
	    BIO_meth_free(m);
	    m = NULL;
	    return 0;
	}
    }
    BIO *wbio = SSL_get_wbio(ctx->tls), *gate = BIO_new(m);
    if (!wbio || !gate || !BIO_up_ref(wbio)) {
	BIO_free(gate);
	return 0;
    }
    BIO_set_data(gate, ctx);
    SSL_set0_wbio(ctx->tls, BIO_push(gate, wbio));
    return 1;
}
#endif

void dtls_cookie_callbacks(SSL_CTX *ctx)
{
    SSL_CTX_set_cookie_generate_cb(ctx, dtls_cookie_generate);
    SSL_CTX_set_cookie_verify_cb(ctx, dtls_cookie_verify);
}

// The first datagram is a ClientHello with a cookie: DTLSv1_listen() checks it and takes it as the second message.
static int dtls_listen(SSL *ssl)
{
#ifdef LIBRESSL_VERSION_NUMBER
    sockaddr_union peer;
    return (int) DTLSv1_listen(ssl, &peer);
#else
    BIO_ADDR *peer = BIO_ADDR_new();
    int r = peer ? DTLSv1_listen(ssl, peer) : -1;
    BIO_ADDR_free(peer);
    return r;
#endif
}
#endif

#ifdef WITH_SSL
static int dtls_ver_ok(u_int ver, u_char v)
{
    for (; ver; ver >>= 8)
	if ((ver & 0xff) == v)
	    return -1;
    return 0;
}

#define TLS_PEEK_LEN 6		// what accept_control_check_tls() reads of a record
#define DTLS13_MIN_RECORD (1 + 1 + 16)	// the shortest DTLS 1.3 ciphertext record: header byte, sequence number, 16 bytes (RFC 9147 4.2.3)

// 0x16 (handshake) or 0x17 (application data): a DTLS record of one of the versions, else 0
// A ClientHello can have the DTLS 1.0 record version for any DTLS version (RFC 6347 4.1).
static int dtls_record_type(u_int versions, u_char *buf, size_t len)
{
#ifdef DTLS1_3_VERSION
    // a DTLS 1.3 unified header (RFC 9147 4) is for encrypted records only: application data, as 0x17
    if (len >= DTLS13_MIN_RECORD && (buf[0] & 0xe0) == 0x20 && dtls_ver_ok(versions, DTLS1_3_VERSION & 0xff))
	return 0x17;
#endif
    if (len < TLS_PEEK_LEN || (buf[0] != 0x16 && buf[0] != 0x17) || buf[1] != 0xfe)
	return 0;
    // the record of a DTLS 1.2 ClientHello may carry version DTLS 1.0 (RFC 6347 4.1)
    if (dtls_ver_ok(versions, buf[2]) || (versions && buf[0] == 0x16 && buf[2] == (DTLS1_VERSION & 0xff)))
	return buf[0];
    return 0;
}

// RFC 5246 E.1: accept any {03,XX} as the record version of a ClientHello
static int tls_hello_record_version_ok(u_char *v)
{
    return v[0] == 0x03;
}
#endif

#if defined(WITH_SSL) && !defined(OPENSSL_NO_PSK)
static void get_tls13_hello_identifier(u_char *buf, size_t buf_len, char **identity, size_t *identity_len)
{
    u_char *buf_end = buf + buf_len;

    int next_len = 1;
    for (int step = 0; next_len <= buf_end - buf; step++) {
	switch (step) {
	case 0:		// handshake
	    if (*buf++ != 0x16)	// handshake
		return;
	    next_len = 2;
	    continue;
	case 1:		// record version
	    if (!tls_hello_record_version_ok(buf))
		return;
	    buf += 2;
	    next_len = 2;
	    continue;
	case 2:		// length, 2 bytes
	    {
		size_t len = *buf++;
		len <<= 8;
		len |= *buf++;
		if (len > (size_t) (buf_end - buf))	// not received completely
		    return;
		buf_end = buf + len;
		next_len = 1;
		continue;
	    }
	case 3:		// client hello
	    if (*buf++ != 0x01)
		return;
	    next_len = 3;
	    continue;
	case 4:		// length, 3 bytes
	    {
		size_t len = *buf++;
		len <<= 8;
		len |= *buf++;
		len <<= 8;
		len |= *buf++;
		if (len > (size_t) (buf_end - buf))	// in more than one record
		    return;
		next_len = 2;	// case 5 reads 2 bytes
		continue;
	    }
	case 5:		// TLS1.2
	    if (*buf++ != 0x03)
		return;
	    if (*buf++ != 0x03)
		return;
	    next_len = 32;
	    continue;
	case 6:		// random
	    buf += 32;
	    next_len = 1;
	    continue;
	case 7:		// session id length
	    next_len = *buf++;
	    continue;
	case 8:		// session id;
	    buf += next_len;
	    next_len = 2;
	    continue;
	case 9:		// cipher suites length
	    next_len = *buf++;
	    next_len <<= 8;
	    next_len |= *buf++;
	    continue;
	case 10:		// cipher suites
	    buf += next_len;
	    next_len = 1;
	    continue;
	case 11:		// compression methods length
	    next_len = *buf++;
	    continue;
	case 12:		// compression methods
	    buf += next_len;
	    next_len = 2;
	    continue;
	case 13:		// extensions length
	    next_len = *buf++;
	    next_len <<= 8;
	    next_len |= *buf++;
	    continue;
	case 14:		// extensions
	    buf_end = buf + next_len;
	    while (buf_end - buf >= 4) {
		size_t len = (buf[2] << 8) | buf[3];
		if (len > (size_t) (buf_end - buf - 4))
		    return;
		if (buf[0] == 0x00 && buf[1] == 41) {
		    buf += 4;
		    buf_end = buf + len;
		    // identities length
		    if (buf_end - buf < 2)
			return;
		    len = *buf++;
		    len <<= 8;
		    len |= *buf++;
		    if (len > (size_t) (buf_end - buf))
			return;
		    buf_end = buf + len;
		    // identity length
		    if (buf_end - buf < 2)
			return;
		    len = *buf++;
		    len <<= 8;
		    len |= *buf++;
		    if (len > (size_t) (buf_end - buf))
			return;
		    *identity = (char *) buf;
		    *identity_len = len;
		    return;
		}
		buf += 4 + len;
	    }
	    return;
	}
    }
}

// Wait in poll() for the rest of the first TLS record, but only while more of it arrives.
static int tls_hello_wait(struct context *ctx, u_char *buf, ssize_t buf_len)
{
    size_t need = 0;
    if (buf_len > 0 && buf[0] == 0x16)
	need = SSL3_RT_HEADER_LENGTH + ((buf_len < SSL3_RT_HEADER_LENGTH) ? 0 : ((buf[3] << 8) | buf[4]));
    int wait = (size_t) buf_len < need && need <= SSL3_RT_HEADER_LENGTH + SSL3_RT_MAX_PLAIN_LENGTH && buf_len > ctx->tls_hello_peeked;
    if (wait || ctx->tls_hello_peeked) {
	int lowat = wait ? (int) need : 1;
	if (setsockopt(ctx->sock, SOL_SOCKET, SO_RCVLOWAT, &lowat, (socklen_t) sizeof(lowat))) {
	    report(NULL, LOG_ERR, ~0, "setsockopt(SO_RCVLOWAT, %d): %s", lowat, strerror(errno));
	    wait = 0;
	}
    }
    ctx->tls_hello_peeked = wait ? buf_len : 0;
    return wait;
}
#endif

#ifdef WITH_SSL
static void accept_control_check_tls(struct context *ctx, int cur __attribute__((unused)))
{
    u_char tmp[DTLS13_MIN_RECORD];	// TCP reads TLS_PEEK_LEN bytes of it
    ssize_t len = recv_inject(ctx, tmp, ctx->udp ? sizeof(tmp) : TLS_PEEK_LEN, MSG_PEEK, NULL);
    if (len >= TLS_PEEK_LEN) {
	int dtls = ctx->udp ? dtls_record_type(ctx->tls_versions, tmp, (size_t) len) : 0;
	if (ctx->tls_autodetect == TRISTATE_YES && tmp[0] == 0x16) {
	    if (ctx->udp)
		ctx->use_dtls = (dtls == 0x16) ? BISTATE_YES : BISTATE_NO;
	    else
		ctx->use_tls = (tls_hello_record_version_ok(tmp + 1) && tmp[5] == 1) ? BISTATE_YES : BISTATE_NO;
	}
    }
#ifndef OPENSSL_NO_PSK
    if (ctx->realm->use_tls_psk) {
	u_char buf[SSL3_RT_HEADER_LENGTH + SSL3_RT_MAX_PLAIN_LENGTH];
	ssize_t buf_len = recv_inject(ctx, buf, sizeof(buf), MSG_PEEK, NULL);
	if (!ctx->udp && tls_hello_wait(ctx, buf, buf_len)) {
	    ctx->last_io = io_now.tv_sec;	// the timeout of the device counts from here, as for SSL_accept()
	    return;
	}
	if (buf_len > 0) {
	    char *identity = NULL;
	    size_t identity_len = 0;
	    get_tls13_hello_identifier(buf, (size_t) buf_len, &identity, &identity_len);
	    for (size_t i = 0; i < identity_len; i++)
		if (!isprint(identity[i]))
		    identity_len = 0;
	    if (identity_len) {
		ctx->mavis_tried = 0;
		if (!ctx->tls_data)
		    ctx->tls_data = mem_alloc(ctx->mem, sizeof(struct tls_data));
		str_set(&ctx->tls_data->tls_psk_identity, mem_strndup(ctx->mem, (u_char *) identity, identity_len), identity_len);
		ctx->use_tls_psk = BISTATE_YES;
	    }
	}
    }

    if (ctx->tls_data && ctx->tls_data->tls_psk_identity.len) {
	io_clr_i(ctx->io, ctx->sock);
	complete_host_mavis_tls_psk(ctx);
    } else
#endif
	accept_control_check_tls_final(ctx);
}

// The lowest TLS version a TLS (not DTLS) connection may negotiate. "tls min version" of the realm,
// else by the aaa.protocol of the listener: RADIUS over TLS (RFC 6614) allows TLS 1.2, TACACS+ over
// TLS (RFC 9887) requires TLS 1.3, and so does a listener that doesn't say.
int tls_min_version(struct context *ctx, tac_realm *r)
{
    if (r->tls_min_version > 0)
	return r->tls_min_version;
    if (ctx->aaa_protocol == S_radius_tls || (ctx->host->bug_compatibility & CLIENT_BUG_BAD_TLS_VERSION))
	return TLS1_2_VERSION;
    return TLS1_3_VERSION;
}

int tls_lowest_version(struct context *ctx, tac_realm *r)
{
    u_int versions = ctx->tls_versions;
    int ver = TLS1_3_VERSION & 0xff;
    while (versions) {
	int tmp = versions & 0xFF;
	if (ver && tmp < ver)
	    ver = tmp;
	versions >>= 8;
    }
    ver |= 0x0300;
    if (ver < tls_min_version(ctx, r))
	ver = tls_min_version(ctx, r);
    return ver;
}

// DTLS reads the datagrams that spawnd passes on from a memory BIO and writes to the socket
static int set_dtls_bio(struct context *ctx)
{
    BIO *rbio = BIO_new(BIO_s_mem());
    BIO *wbio = BIO_new_socket(ctx->sock, BIO_NOCLOSE);
    if (!rbio || !wbio || BIO_write(rbio, ctx->inject_buf->data, (int) ctx->inject_buf->len) != (int) ctx->inject_buf->len) {
	BIO_free(rbio);
	BIO_free(wbio);
	return 0;
    }
    // one call for both: SSL_set0_rbio() after SSL_set_fd() left LibreSSL a freed write BIO
    SSL_set_bio(ctx->tls, rbio, wbio);
    ctx->rbio = rbio;
    ctx->dtls_bytes_in = ctx->inject_buf->len;
    struct inject_buffer *b = ctx->inject_buf->next;
    mem_free(ctx->mem, &ctx->inject_buf);
    ctx->inject_buf = b;
    return 1;
}

static void accept_control_check_tls_final(struct context *ctx)
{
    if (ctx->host && (ctx->use_tls || ctx->use_dtls)) {
	if ((ctx->use_tls && !ctx->realm->tls && !ctx->realm->use_tls_psk) || (ctx->use_dtls && !ctx->realm->dtls && !ctx->realm->use_tls_psk)) {
	    report_tls_refused(ctx);
	    cleanup(ctx, ctx->sock);
	    return;
	}
	io_set_cb_i(ctx->io, ctx->sock, (void *) accept_control_tls);
	io_set_cb_o(ctx->io, ctx->sock, (void *) accept_control_tls);
	io_set_cb_h(ctx->io, ctx->sock, (void *) cleanup);
	io_set_cb_e(ctx->io, ctx->sock, (void *) cleanup);
	io_sched_add(ctx->io, ctx, (void *) periodics_ctx, ctx->dtls_pending ? DTLS_PENDING_SECONDS : 60, 0);

	if (ctx->realm->tls_sni_required != TRISTATE_YES)
	    ctx->sni_passed = BISTATE_YES;

	SSL_CTX *ssl_ctx = NULL;
	ctx->tls = NULL;

	if (ctx->use_tls_psk)
	    ssl_ctx = ctx->use_tls ? ctx->realm->tls_psk : (ctx->use_dtls ? ctx->realm->dtls_psk : NULL);
	else
	    ssl_ctx = ctx->use_tls ? ctx->realm->tls : (ctx->use_dtls ? ctx->realm->dtls : NULL);

	// the PSK callbacks of the handshake can change ctx->host
	ctx->tls_name_check = ctx->host->tls_peer_cert_name_validation != TRISTATE_NO;
	if (ssl_ctx)
	    ctx->tls = SSL_new(ssl_ctx);
	// the SSL_CTX can be the one of a parent realm, or older than the inherited "tls accept expired"
	if (ctx->tls && !set_cert_time_check(SSL_get0_param(ctx->tls), ctx->realm)) {
	    SSL_free(ctx->tls);
	    ctx->tls = NULL;
	}

	if (ctx->tls) {
	    if (!ctx->tls_data)
		ctx->tls_data = mem_alloc(ctx->mem, sizeof(struct tls_data));
	    SSL_set_app_data(ctx->tls, ctx);
	    int ver = 0, max = 0;
	    if (ctx->udp) {
		u_int versions = ctx->tls_versions;
#ifdef DTLS1_3_VERSION
		ver = DTLS1_3_VERSION & 0xff;
#else
		ver = DTLS1_2_VERSION & 0xff;
#endif
		while (versions) {
		    int tmp = versions & 0xFF;
		    if (ver && tmp > ver)
			ver = tmp;
		    if (!max || tmp < max)	// a lower number is a newer DTLS version
			max = tmp;
		    versions >>= 8;
		}
		ver |= 0xFE00;
	    } else
		ver = tls_lowest_version(ctx, ctx->realm);
	    SSL_set_min_proto_version(ctx->tls, ver);
	    if (max)		// "tls = DTLSv1.2": no DTLS 1.3
		SSL_set_max_proto_version(ctx->tls, 0xFE00 | max);
	    if (!ctx->udp)
		SSL_set_fd(ctx->tls, ctx->sock);
	    else if (!set_dtls_bio(ctx)) {
		report(NULL, LOG_ERR, ~0, "%s: no DTLS BIO for the connection", __func__);
		SSL_free(ctx->tls);	// no SSL_shutdown() in cleanup(): it would leave an error for the next connection
		ctx->tls = NULL;
		ERR_clear_error();
		cleanup(ctx, ctx->sock);
		return;
	    }
	    SSL_set_session_id_context(ctx->tls, (const unsigned char *) &ctx, sizeof(ctx));
#ifndef OPENSSL_IS_BORINGSSL
	    SSL_set_num_tickets(ctx->tls, 0);
#endif

	    if (!ctx->use_tls_psk) {
#if OPENSSL_VERSION_NUMBER >= 0x30200000
		if (ctx->host->tls_client_cert_type_len)
		    SSL_set1_client_cert_type(ctx->tls, ctx->host->tls_client_cert_type, ctx->host->tls_client_cert_type_len);
		if (ctx->host->tls_server_cert_type_len)
		    SSL_set1_server_cert_type(ctx->tls, ctx->host->tls_server_cert_type, ctx->host->tls_server_cert_type_len);
#endif
	    }
	    if (ctx->udp) {
#ifdef DTLS_PENDING
		if (ctx->dtls_pending) {	// the HelloRetryRequest with the cookie, then the second ClientHello: one SSL object
		    SSL_set_options(ctx->tls, SSL_OP_COOKIE_EXCHANGE);
		    if (!dtls_gate_push(ctx)) {
			reject_conn(ctx, "DTLS gate", __func__, __LINE__);
			return;
		    }
		} else
#endif
#ifndef OPENSSL_IS_BORINGSSL
		if (dtls_listen(ctx->tls) < 1) {	// dtls_hello_check() passed the first datagram: a ClientHello with a valid cookie
		    reject_conn(ctx, "DTLS cookie", __func__, __LINE__);
		    return;
		}
#endif
	    }
	}
	if (!ctx->tls) {	// "tls psk = yes" without a certificate, and no PSK in the handshake
	    if (ctx->realm->tls_failed)
		report_tls_refused(ctx);
	    else
		report(NULL, LOG_ERR, ~0, "%s: no TLS context for realm %s", __func__, ctx->realm->name.txt);
	    cleanup(ctx, ctx->sock);
	    return;
	}
	accept_control_tls(ctx, ctx->sock);
	return;
    }
    accept_control_final(ctx);
}
#endif

static void accept_control_final(struct context *ctx)
{
    if (!ctx->host) {
	reject_conn(ctx, ctx->hint, __func__, __LINE__);
	return;
    }

    static int count = 0;
    tac_session session = {.ctx = ctx };

    char *tls = "";
    char *tls_space = "";
#ifdef WITH_SSL
    if (ctx->tls) {
	tls = (char *) SSL_get_version(ctx->tls);
	if (tls)
	    tls_space = " ";
	else
	    tls = "";
    }
    if (ctx->tls_data && ctx->tls_data->tls_peer_chain.txt) {
	mem_free(ctx->mem, &ctx->tls_data->tls_peer_chain.txt);
	ctx->tls_data->tls_peer_chain.len = 0;
    }
#endif

    if (ctx->proxy_addr_ascii.txt) {
	if (!(common_data.debug & DEBUG_TACTRACE_FLAG))
	    report(&session, LOG_DEBUG, DEBUG_PACKET_FLAG, "proxied %s%sconnection request from %s for %s (realm: %s%s%s)", tls, tls_space,
		   ctx->proxy_addr_ascii.txt, ctx->peer_addr_ascii.txt, ctx->realm->name.txt, ctx->vrf.txt ? ", vrf: " : "",
		   ctx->vrf.txt ? ctx->vrf.txt : "");
    } else
	report(&session, LOG_DEBUG, DEBUG_PACKET_FLAG, "%s%sconnection request from %s (realm: %s%s%s)", tls, tls_space, ctx->peer_addr_ascii.txt,
	       ctx->realm->name.txt, ctx->vrf.txt ? ", vrf: " : "", ctx->vrf.txt ? ctx->vrf.txt : "");
#ifdef WITH_SSL
    if (ctx->alpn_passed == TRISTATE_YES)
	report(&session, LOG_DEBUG, DEBUG_PACKET_FLAG, "ALPN check succeeded");
#endif

    get_revmap_nas(&session);

    io_set_cb_i(ctx->io, ctx->sock, (void *) tac_read);
    io_set_cb_o(ctx->io, ctx->sock, (void *) tac_write);
    io_set_cb_h(ctx->io, ctx->sock, (void *) cleanup);
    io_set_cb_e(ctx->io, ctx->sock, (void *) cleanup);
    io_set_i(ctx->io, ctx->sock);
    io_sched_add(ctx->io, ctx, (void *) periodics_ctx, 60, 0);
    if (config.retire && (++count == config.retire) && !common_data.singleprocess) {
	report(&session, LOG_INFO, ~0, "Retire limit reached. Told parent about this.");
	if (ctx_spawnd)
	    scm_send_dying(ctx_spawnd->sock);
	die_when_idle = -1;
	set_proctitle(ACCEPT_NEVER);
    }
    STATICSTR(start, "CONN-START");
    ctx->msgid = &msgid_start;
    ctx->acct_type = &conn_start;
    log_exec(NULL, ctx, S_connection, io_now.tv_sec);
    ctx->msgid = NULL;
    tac_read(ctx, ctx->sock);
}

// A DTLS listener without auto-detection takes no plain RADIUS: accept_control_common() would set use_dtls.
static int udp_takes_plain(struct scm_data_udp *sd __attribute__((unused)), tac_realm *r __attribute__((unused)))
{
#ifdef WITH_SSL
    return !sd->tls_versions || tls_autodetect_on(r, sd->flags);
#else
    return !sd->tls_versions || (sd->flags & SCM_FLAG_TLSAUTO);	// a worker without SSL from another build
#endif
}

// A DTLS record has no RADIUS length field: decide as accept_control_common() and accept_control_check_tls() do.
static int udp_is_dtls(struct scm_data_udp *sd __attribute__((unused)), tac_realm *r __attribute__((unused)))
{
#ifdef WITH_SSL
    if (!tls_autodetect_on(r, sd->flags))
	return sd->tls_versions != 0;
    if (!r->dtls && !(r->use_tls_psk && r->dtls_psk))	// accept_control_check_tls_final() refuses DTLS here; PSK contexts can fail
	return 0;
    return dtls_record_type(sd->tls_versions ? sd->tls_versions : dtls_autodetect_versions(r), sd->data, sd->data_len) != 0;
#else
    return 0;
#endif
}

// a RADIUS request; the octets after its Length are padding
static int udp_radius_packet(struct scm_data_udp *sd)
{
    return sd->data_len > 0 && rad_datagram_request(sd->data, (size_t) sd->data_len);
}

#ifdef WITH_SSL
// a DTLS handshake that udp_is_dtls() refuses after a TLS setup error
static int udp_dtls_after_tls_error(struct scm_data_udp *sd, tac_realm *r)
{
    return r->tls_failed && tls_autodetect_on(r, sd->flags)
	&& dtls_record_type(sd->tls_versions ? sd->tls_versions : dtls_default_versions(), sd->data, sd->data_len) == 0x16;
}
#endif

// The realm that accept_control_common() takes for the client of the UDP socket s: that of the device, with its target-realm.
static tac_realm *udp_realm(int s, struct scm_data_accept_ext *sd_ext)
{
    tac_realm *r = set_sd_realm(s, sd_ext);
    sockaddr_union peer = { 0 };
    socklen_t peer_len = (socklen_t) sizeof(peer);
    radixtree_t *rxt = lookup_hosttree(r);
    if (!rxt || getpeername(s, &peer.sa, &peer_len))
	return r;
    struct in6_addr addr;
    su_convert(&peer, AF_INET);
    su_ptoh(&peer, &addr);
    check_aggregate(r, &addr, S_device);
    tac_host *h = radix_lookup(rxt, &addr, NULL);
    if (h) {
	complete_host(h);
	if (h->target_realm)
	    r = h->target_realm;
    }
    return r;
}

// Append sd to the list if it has the transport of the first RADIUS or DTLS datagram; else rad_read() would wait for the rest of it.
static void udp_collect(struct scm_data_udp *sd, tac_realm *r, int *transport, struct inject_buffer ***tail)
{
    if (!rad_dict_initialized())
	return;
    int t = udp_radius_packet(sd) && udp_takes_plain(sd, r) ? 1 : udp_is_dtls(sd, r) ? 2 : 0;
    if (t && (!*transport || t == *transport)) {
	*transport = t;
	**tail = new_inject_buffer(sd);
	*tail = &(**tail)->next;
    }
#ifdef WITH_SSL
    else if (!t && sd->type == SCM_UDPDATA && udp_dtls_after_tls_error(sd, r))
	report_tls_refused_as("DTLS detected", r);
#endif
}

// the datagrams that came on the reply socket s after spawnd read it, up to the first RADIUS or DTLS one
// reads counts the datagrams of the client, up to 32 in all calls for one socket
static void udp_collect_socket(int s, struct scm_data_udp *first, tac_realm *r, int *transport, struct inject_buffer ***tail, int *reads)
{
    union {
	struct scm_data_udp sd;
	u_char buf[sizeof(struct scm_data_udp) + SCM_UDP_DATA_MAX];
    } u;
    sockaddr_union peer = { 0 };
    socklen_t peer_len = (socklen_t) sizeof(peer);
    if (getpeername(s, &peer.sa, &peer_len))
	return;
    u.sd = *first;
    u.sd.type = SCM_UDPDATA_MORE;
    while (*reads < 32 && !*transport) {	// no more come from other clients: s is connected
	sockaddr_union from = { 0 };
	socklen_t from_len = (socklen_t) sizeof(from);
	ssize_t len = recvfrom(s, u.sd.data, SCM_UDP_DATA_MAX, MSG_DONTWAIT, &from.sa, &from_len);
	if (len < 0)
	    return;
	if (!udp_peer_equal(&from, &peer))	// it came before spawnd connected s, and spawnd did not read it
	    udp_give_back(s, first->listener, &from, u.sd.data, len);
	else {
	    u.sd.data_len = (short) len;
	    udp_collect(&u.sd, r, transport, tail);
	    (*reads)++;
	}
    }
}

// no RADIUS or DTLS datagram: later datagrams of this source must not go to a socket nobody reads
static void udp_drop(int s)
{
    if (s > -1)
	close(s);
    // not users_inc(): at "last-recently-used limit" it evicts a context
    users_done();
    if (ctx_spawnd && die_when_idle)
	retire_spawnd();
}

#if defined(WITH_SSL) && defined(OPENSSL_IS_BORINGSSL)
// The start of a ClientHello in a record of epoch 0, also its first fragment, with message sequence 0 or 1 (as dtls_hello_parse()).
// 13 and 12: record and handshake header. 2: the version (BoringSSL puts the fragments together).
static int dtls_hello_start(const u_char *data, size_t len)
{
    if (len < 13 + 12 + 2 || data[0] != SSL3_RT_HANDSHAKE || data[1] != 0xfe || data[3] || data[4] || data[13] != SSL3_MT_CLIENT_HELLO)
	return 0;
    const u_char *h = data + 13;
    size_t record_len = ((size_t) data[11] << 8) | data[12];
    size_t msg_len = ((size_t) h[1] << 16) | ((size_t) h[2] << 8) | h[3];
    size_t frag_len = ((size_t) h[9] << 16) | ((size_t) h[10] << 8) | h[11];
    struct dtls_hello hello;
    // the fragment is in its record, and more records can follow in the datagram
    return !h[4] && h[5] <= 1 && !h[6] && !h[7] && !h[8] && record_len >= 12 + frag_len && record_len <= len - 13
	&& dtls_hello_body(h + 12, frag_len, msg_len, &hello);
}
#endif

// The datagrams of a new UDP client (udp_collect()): a RADIUS packet, a DTLS ClientHello with a valid cookie, or one that
// waits for its cookie (dtls_pending_start()), makes a context.
static void udp_accept(int s, struct scm_data_accept_ext *sd_ext, tac_realm *r, int transport, struct inject_buffer *b)
{
    enum dtls_first first = DTLS_FIRST_NONE;
    int reads = 0;
    for (;;) {
#ifdef WITH_SSL
	if (transport == 2) {
#ifndef OPENSSL_IS_BORINGSSL
	    u_int versions = sd_ext->sd_udp.tls_versions ? sd_ext->sd_udp.tls_versions : dtls_autodetect_versions(r);
	    sd_ext->dtls_cookie_at = dtls_cookie_now();
#endif
	    // a datagram that starts no handshake drops only itself: the next one can start it (a later fragment first)
	    while (b && first == DTLS_FIRST_NONE) {
		const u_char *data = b->data;
		size_t len = b->len;
#ifndef OPENSSL_IS_BORINGSSL
		first = dtls_hello_check(s, data, len, versions, sd_ext->dtls_cookie_at);
#else
		if (dtls_hello_start(data, len))	// no DTLSv1_listen(), so no cookie
		    first = DTLS_FIRST_COOKIE;
#endif
		if (first == DTLS_FIRST_NONE) {
		    struct inject_buffer *next = b->next;
		    free(b);
		    b = next;
		}
	    }
	}
#endif
	if (b || s < 0)
	    break;
	// nothing of the batch is left: the next datagrams of the client on its socket
	struct inject_buffer **tail = &b;
	int before = reads;
	transport = 0;
	udp_collect_socket(s, &sd_ext->sd_udp, r, &transport, &tail, &reads);
	if (reads == before)	// the socket is empty, or 32 datagrams were read
	    break;
    }
    if (!b) {
	udp_drop(s);
	return;
    }
    if (first == DTLS_FIRST_PENDING) {
	users_done();		// no user before the cookie (dtls_pending_promote())
	if (die_when_idle) {	// SCM_DONE failed: a worker that retires starts no handshake that waits (dtls_hello_check())
	    free_inject_list(b);
	    if (s > -1)
		close(s);
	    if (ctx_spawnd)
		retire_spawnd();
	    return;
	}
    } else if (first == DTLS_FIRST_NONE)
	users_add();		// plain RADIUS: any source address, so rad_read() makes room only for a request that passes its checks
    else
	users_inc();
    accept_control_common(s, sd_ext, NULL, b, first);
}

// The warning for a TCP (or SCTP) listener that can take TACACS+ and RADIUS because nothing limits it
static void check_listener_protocols(struct scm_data_listener *l)
{
    if (l->sd.aaa_protocol != S_unknown || l->sd.socktype == SOCK_DGRAM || !rad_dict_initialized())
	return;
    struct scm_data_accept_ext sd_ext = {.sd = l->sd,.vrf_len = strnlen(l->vrf, sizeof(l->vrf)) };
    memcpy(sd_ext.vrf, l->vrf, sd_ext.vrf_len);
    tac_realm *r = set_sd_realm(-1, &sd_ext);
    int plain = 1, tls = 0;
#ifdef WITH_SSL
    // as accept_control_common(): a TLS listener takes plain connections, and a plain listener TLS, by auto-detection only
    int autodetect = tls_autodetect_on(r, l->sd.flags);
    plain = !l->sd.tls_versions || autodetect;
    tls = l->sd.tls_versions || autodetect;
#endif
    // not checked: TLS versions and certificates, and the settings of a device (bug compatibility, target-realm)
    int tacacs = (plain && r->allowed_protocol_tacacs_tcp == TRISTATE_YES) || (tls && r->allowed_protocol_tacacs_tls == TRISTATE_YES);
    int radius = (plain && r->allowed_protocol_radius_tcp == TRISTATE_YES) || (tls && r->allowed_protocol_radius_tls == TRISTATE_YES);
    if (!tacacs || !radius)
	return;
    char buf[sizeof(l->sa)];
    char *addr = su_ntoa(&l->sa, buf, sizeof(buf));
    if (l->sa.sa.sa_family == AF_UNIX)
	report(NULL, LOG_WARNING, ~0, "listener %s accepts TACACS+ and RADIUS; set \"aaa.protocol\" to limit it", addr ? addr : "-");
    else
	report(NULL, LOG_WARNING, ~0, "listener [%s]:%d accepts TACACS+ and RADIUS; set \"aaa.protocol\" to limit it", addr ? addr : "-",
	       su_get_port(&l->sa));
}

static void accept_control(struct context *ctx, int cur)
{
    int s = -1;

    union {
	struct scm_data_accept sd;
	struct scm_data_udp sd_udp;
	struct scm_data_listener listener;
	u_char buf[SCM_UDP_DATA_MAX + sizeof(struct scm_data_udp)];
    } u;

    if (common_data.scm_recv_msg(cur, &u.sd, sizeof(u), &s)) {
	cleanup_spawnd(ctx, cur);
	return;
    }

    if (config.dscp && (s > -1)) {
	// One of those will fail, but never mind ...
#if defined(IPPROTO_IP) && defined(IP_TOS)
	setsockopt(s, IPPROTO_IP, IP_TOS, &config.dscp, sizeof(config.dscp));
#endif
#if defined(IPPROTO_IPV6) && defined(IPV6_TCLASS)
	setsockopt(s, IPPROTO_IPV6, IPV6_TCLASS, &config.dscp, sizeof(config.dscp));
#endif
    }

    struct scm_data_accept_ext sd_ext = { 0 };

    switch (u.sd.type) {
    case SCM_MAY_DIE:
	if (common_data.users_cur || dtls_pending_count()) {	// no exit now: SCM_DYING frees what spawnd counts (SCM_UDPUSER, a SCM_DONE that waits)
	    scm_send_dying(ctx_spawnd->sock);
	    retire_spawnd();
	} else
	    cleanup_spawnd(ctx, cur);
	return;
    case SCM_LISTENER:
	check_listener_protocols(&u.listener);
	return;
    case SCM_UDPDATA:{
	    sd_ext.sd_udp = u.sd_udp;
	    tac_realm *r = udp_realm(s, &sd_ext);
	    int transport = 0;
	    struct inject_buffer *b = NULL, **bp = &b;
	    udp_collect(&u.sd_udp, r, &transport, &bp);
	    for (short i = 0; i < sd_ext.sd_udp.more; i++) {
		struct pollfd pfd = {.fd = cur,.events = POLLIN };
		// spawnd sends each datagram in a message of its own: the next one can come after this read
		if (poll(&pfd, 1, 5000) != 1 || common_data.scm_recv_msg(cur, &u.sd, sizeof(u), NULL)) {
		    free_inject_list(b);
		    if (s > -1)
			close(s);
		    users_done();
		    cleanup_spawnd(ctx, cur);
		    return;
		}
		udp_collect(&u.sd_udp, r, &transport, &bp);
	    }
	    udp_accept(s, &sd_ext, r, transport, b);
	    return;
	}
    case SCM_ACCEPT:
	sd_ext.sd = u.sd;
	users_inc();
	int one = 1;
	setsockopt(s, SOL_SOCKET, SO_KEEPALIVE, (char *) &one, (socklen_t) sizeof(one));
	setsockopt(s, IPPROTO_TCP, TCP_NODELAY, (char *) &one, (socklen_t) sizeof(one));
	set_sd_realm(s, &sd_ext);
	accept_control_tcp(s, &sd_ext);
	return;
    default:
	if (s > -1)
	    close(s);
    }
}

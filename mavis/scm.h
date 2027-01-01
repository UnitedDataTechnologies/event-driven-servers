/*
 * smc.h
 *
 * (C)2000-2011 Marc Huber <Marc.Huber@web.de>
 * All rights reserved.
 *
 * $Id: scm.h,v 1.2 2011/08/21 13:04:50 marc Exp marc $
 *
 */

#ifndef __SCM_H__
#define __SCM_H__

#include "misc/net.h"
#include <sys/socket.h>
#include <net/if.h>

enum scm_token { SCM_DONE = 0, SCM_KEEPALIVE, SCM_MAY_DIE, SCM_DYING, SCM_BAD_CFG, SCM_MAX,
    SCM_ACCEPT, SCM_UDPDATA, SCM_UDPDATA_MORE, SCM_UDPRETURN, SCM_UDPUSER, SCM_SECRET, SCM_LISTENER,
};

struct scm_data {
    enum scm_token type;
    int count;
};

struct scm_data_accept {
    enum scm_token type;
    u_int tls_versions;
    int aaa_protocol;
#define SCM_FLAG_HAPROXY 1
#define SCM_FLAG_RADACCT 2
#define SCM_FLAG_TLSPSK  4
#define SCM_FLAG_TLSAUTO  8
    u_int flags;
#define SCM_REALM_SIZE 16
    char realm[SCM_REALM_SIZE];
    int socktype;		// SOCK_STREAM, SOCK_SEQPACKET; SOCK_DGRAM
    int protocol;		// AF_INET, AF_INET6, ...
};

// To the first worker after the start of spawnd, one for each listener: the worker checks the listeners against its configuration
struct scm_data_listener {
    struct scm_data_accept sd;	// the data of a connection of this listener (SCM_ACCEPT, SCM_UDPDATA), with the type SCM_LISTENER
    sockaddr_union sa;
    char vrf[IFNAMSIZ];		// the VRF name that tac_plus-ng gets from a connection of this listener, or ""
};

struct scm_data_udp {
//----------------------------------------
// keep this consistent to scm_data_accept
    enum scm_token type;
    u_int tls_versions;
    int aaa_protocol;
    u_int flags;
    char realm[SCM_REALM_SIZE];
//----------------------------------------
    short data_len;
    short more;
    int listener;		// the index of the spawnd listener; SCM_UDPRETURN gives it back
    u_char data[] __attribute__((aligned(8)));
};

#define SCM_UDP_DATA_MAX 4096	// the largest datagram that spawnd passes (RFC 2865 3: the largest RADIUS packet)

// To a new worker, before any other message: the random secret of spawnd (the key of the DTLS cookies of tac_plus-ng).
#define SCM_SECRET_LEN 32
struct scm_data_secret {
    enum scm_token type;
    u_char secret[SCM_SECRET_LEN];
};

// To spawnd: a datagram of another client that came on the socket of a UDP client (spawnd_udp_return())
struct scm_data_udpreturn {
    enum scm_token type;
    int listener;		// of the SCM_UDPDATA that brought the socket
    sockaddr_union remote;	// the source of the datagram
    sockaddr_union local;	// its destination: the address of that socket
    short data_len;
    u_char data[] __attribute__((aligned(8)));
};

void spawnd_udp_return(struct scm_data_udpreturn *);
// Single process: the worker ended a user (SCM_DONE).
void spawnd_resume_listeners(void);
// The title, and at the limit of users the listeners stop: also for a user that a worker adds (SCM_UDPUSER).
void spawnd_users_limit(void);
// Single process: the daemon retires (SCM_DYING). The listeners close, and stay closed.
void spawnd_close_listeners(void);

int scm_send_msg(int, struct scm_data *, int);
// SCM_DONE (one user ended) and SCM_DYING. When the socket is full, they wait and a timer sends them. 0: sent or waiting.
// -1 after another error: the worker retires, and SCM_DYING waits (also after such an error of the timer), unless spawnd is gone.
int scm_send_done(int);
int scm_send_dying(int);
// A full socket is not an error. 0: sent or full, -1: the worker retires (an error here or before, as above).
int scm_send_keepalive(int);
// A message that must not pass the SCM_DONE that waits; spawnd reads nothing after SCM_DYING. 0: sent, 1: not sent, -1: an error, as above.
int scm_send_after_waiting(int, struct scm_data *);
// The socket to spawnd closes: forget the messages that wait, and send no more.
void scm_spawnd_closed(void);
// 1 after scm_send_dying(): SCM_DYING waits or is sent.
int scm_dying(void);
// 1 when a message from spawnd waits to be read.
int scm_unread(int);
int scm_recv_msg(int, struct scm_data_accept *, size_t, int *);
int fakescm_send_msg(int, struct scm_data *, int);
int fakescm_recv_msg(int, struct scm_data_accept *, size_t, int *);
void scm_main(int, char **, char **);
const u_char *scm_secret(void);	// the SCM_SECRET_LEN bytes of the secret of spawnd, or NULL
void scm_fatal(void);

#endif				/* __SCM_H__ */

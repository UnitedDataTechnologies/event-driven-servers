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

/* 
   Copyright (c) 1995-1998 by Cisco systems, Inc.

   Permission to use, copy, modify, and distribute this software for
   any purpose and without fee is hereby granted, provided that this
   copyright and permission notice appear on all copies of the
   software and supporting documentation, the name of Cisco Systems,
   Inc. not be used in advertising or publicity pertaining to
   distribution of the program without specific prior permission, and
   notice be given in supporting documentation that modification,
   copying and distribution is by permission of Cisco Systems, Inc.

   Cisco Systems, Inc. makes no representations about the suitability
   of this software for any purpose.  THIS SOFTWARE IS PROVIDED ``AS
   IS'' AND WITHOUT ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING,
   WITHOUT LIMITATION, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND
   FITNESS FOR A PARTICULAR PURPOSE.
*/

#include "headers.h"
#include "misc/mymd5.h"

static const char rcsid[] __attribute__((used)) = "$Id$";

#define RAD_PAK_SESSIONID(A) (((uint32_t) (A)->code << 8) | (uint32_t) (A)->identifier)

static int write_packet(struct context *, tac_pak *);
static tac_session *new_session(struct context *, tac_pak_hdr *, rad_pak_hdr *);

#define STR_TYPE(A) { A, sizeof(A) - 1}
static str_t types[] = {
    STR_TYPE(""),		// 0
    STR_TYPE("authen"),		// 1, TAC_PLUS_AUTHEN
    STR_TYPE("author"),		// 2, TAC_PLUS_AUTHOR
    STR_TYPE("acct"),		// 3, TAC_PLUS_ACCT
    STR_TYPE("status"),		// 4
};

#undef STR_TYPE

static void md5_xor(tac_pak_hdr *hdr, char *key, int keylen)
{
    if (key && *key) {
	u_char *data = tac_payload(hdr, u_char *);
	int data_len = ntohl(hdr->datalength), h = 0, iovcnt = 4;
	u_char digest[2][MD5_LEN];

	struct iovec iov[5] = {
	    {.iov_base = &hdr->session_id,.iov_len = sizeof(hdr->session_id) },
	    {.iov_base = key,.iov_len = keylen },
	    {.iov_base = &hdr->version,.iov_len = sizeof(hdr->version) },
	    {.iov_base = &hdr->seq_no,.iov_len = sizeof(hdr->seq_no) },
	    {.iov_base = NULL,.iov_len = MD5_LEN }
	};

	for (int i = 0; i < data_len; i += 16) {
	    int min = minimum(data_len - i, 16);
	    md5v(digest[h], MD5_LEN, iov, iovcnt);

	    for (int j = 0; j < min; j++)
		data[i + j] ^= digest[h][j];

	    iovcnt = 5;
	    iov[4].iov_base = digest[h];
	    h ^= 1;
	}
	hdr->flags ^= TAC_PLUS_UNENCRYPTED_FLAG;
    }
}

static tac_pak *new_pak(tac_session *session, u_char type, int len)
{
    tac_pak *pak = mem_alloc(session->ctx->mem, sizeof(struct tac_pak) + len);
    pak->length = TAC_PLUS_HDR_SIZE + len;
    pak->pak.tac.type = type;
    pak->pak.tac.flags = TAC_PLUS_UNENCRYPTED_FLAG;
    pak->pak.tac.seq_no = ++session->seq_no;
    pak->pak.tac.version = session->version;
    pak->pak.tac.session_id = session->session_id;
    pak->pak.tac.datalength = htonl(len);
    return pak;
}

static void set_response_authenticator(tac_session * session, rad_pak_hdr * pak);

// the bytes of the Message-Authenticator that new_rad_pak() adds to a reply with this code
static size_t rad_reply_ma_reserve(tac_session *session, u_char code)
{
    if ((code == RADIUS_CODE_ACCOUNTING_RESPONSE) && !session->radius_data->message_authenticator_seen)
	return 0;
    return rad_ma_reserve(session);
}

static tac_pak *new_rad_pak(tac_session *session, u_char code)
{
    size_t reserve = rad_reply_ma_reserve(session, code);
    session->radius_data->data_len += reserve;
    int len = session->radius_data->data_len + RADIUS_HDR_SIZE;
    tac_pak *pak = mem_alloc(session->ctx->mem, sizeof(struct tac_pak) + len);
    pak->length = len;
    pak->pak.rad.code = code;
    if (session->ctx->radius_1_1 == BISTATE_YES)
	pak->pak.rad.token = session->radius_data->pak_in->token;
    else
	pak->pak.rad.identifier = session->radius_data->pak_in->identifier;
    pak->pak.rad.length = htons((uint16_t) (session->radius_data->data_len + RADIUS_HDR_SIZE));
    u_char *data = RADIUS_DATA(&pak->pak.rad);
    // the Message-Authenticator goes first: radcli 1.5 refuses a reply that has it elsewhere
    memcpy(data + reserve, session->radius_data->data, session->radius_data->data_len - reserve);

    if (reserve) {
	// legacy accounting bug compatibility: an Accounting-Response signs a zero vector, unless it answers a Status-Server (RFC 5997 3)
	if ((session->ctx->host->bug_compatibility & CLIENT_BUG_RADIUS_ACCT_MA_LEGACY) &&
	    (code == RADIUS_CODE_ACCOUNTING_RESPONSE) &&
	    (session->radius_data->pak_in->code != RADIUS_CODE_STATUS_SERVER))
	    memset(pak->pak.rad.authenticator, 0, 16);
	else
	    memcpy(pak->pak.rad.authenticator, session->radius_data->pak_in->authenticator, 16);
	u_char *ma = data;
	/* RFC 3579 3.2: the value octets are zero when the HMAC is computed. */
	memset(ma + 2, 0, 16);
	*ma++ = RADIUS_A_MESSAGE_AUTHENTICATOR;
	*ma++ = RADIUS_MA_RESERVE;
	struct iovec iov = {.iov_base = &pak->pak.rad,.iov_len = len };
	hmac_md5v(ma, 16, session->radius_data->key->key, session->radius_data->key->len, &iov, 1);
	memset(pak->pak.rad.authenticator, 0, 16);
    }

    if (session->ctx->radius_1_1 == BISTATE_NO)
	set_response_authenticator(session, &pak->pak.rad);

    return pak;
}

/*
 * Bytes new_rad_pak() adds for the Message-Authenticator. RADIUS/1.1 has
 * no Message-Authenticator, so only RADIUS/1.0 replies need the 18-byte
 * attribute.
 */
size_t rad_ma_reserve(tac_session *session)
{
    if (session && session->ctx && session->ctx->radius_1_1 == BISTATE_NO)
	return RADIUS_MA_RESERVE;
    return 0;
}

/* send an accounting response packet */
void send_acct_reply(tac_session *session, u_char status, char *msg, char *data)
{
    int msg_len = msg ? (int) strlen(msg) : 0;
    int data_len = data ? (int) strlen(data) : 0;
    int len = TAC_ACCT_REPLY_FIXED_FIELDS_SIZE + msg_len + data_len;

    tac_pak *pak = new_pak(session, TAC_PLUS_ACCT, len);

    struct acct_reply *reply = tac_payload(&pak->pak.tac, struct acct_reply *);
    reply->status = status;
    reply->msg_len = htons((u_short) msg_len);
    reply->data_len = htons((u_short) data_len);

    u_char *p = (u_char *) reply + TAC_ACCT_REPLY_FIXED_FIELDS_SIZE;
    memcpy(p, msg, msg_len);
    p += msg_len;
    memcpy(p, data, data_len);

    if (write_packet(session->ctx, pak))
	cleanup(session->ctx, session->ctx->sock);
    else
	cleanup_session(session, 1);
}

// the reply has one byte for the argument count and one for each argument length
static int author_args_fit(tac_session *session, int arg_cnt, char **args)
{
    if (arg_cnt > 255) {
	report(session, LOG_ERR, ~0, "user %s: %d authorization arguments, the maximum is 255, authorization fails", session->username.txt, arg_cnt);
	return 0;
    }
    for (int i = 0; i < arg_cnt; i++) {
	size_t len = strlen(args[i]);
	if (len > 255) {
	    report(session, LOG_ERR, ~0, "user %s: authorization argument '%.*s' has %zu bytes, the maximum is 255, authorization fails",
		   session->username.txt, (int) strcspn(args[i], "=*"), args[i], len);
	    return 0;
	}
    }
    return 1;
}

/* send an authorization reply packet */
void send_author_reply_final(tac_session *session, u_char status, char *msg, char *data, int arg_cnt, char **args)
{
    if (session->bad_backend_data) {
	if (status == TAC_PLUS_AUTHOR_STATUS_PASS_ADD || status == TAC_PLUS_AUTHOR_STATUS_PASS_REPL) {
	    report(session, LOG_ERR, ~0, "user %s: malformed backend data or a regex match error, authorization fails", session->username.txt);
	    status = TAC_PLUS_AUTHOR_STATUS_FAIL;
	}
	arg_cnt = 0;
    }
    if (session->username_rewrite_error && status == TAC_PLUS_AUTHOR_STATUS_ERROR) {
	report(session, LOG_ERR, ~0, "user %s: user name rewrite error, authorization fails", session->username.txt);
	status = TAC_PLUS_AUTHOR_STATUS_FAIL;
	msg = NULL, data = NULL;
    }
    if (!author_args_fit(session, arg_cnt, args)) {
	if (status == TAC_PLUS_AUTHOR_STATUS_PASS_ADD || status == TAC_PLUS_AUTHOR_STATUS_PASS_REPL)
	    status = TAC_PLUS_AUTHOR_STATUS_FAIL;
	arg_cnt = 0;
    }
    int msg_len = msg ? (int) strlen(msg) : 0;
    int data_len = data ? (int) strlen(data) : 0;
    int arglen[arg_cnt + 1];
    int user_msg_len = session->user_msg.txt ? (int) strlen(session->user_msg.txt) : 0;

    if ((user_msg_len + msg_len) & ~0xffff)
	user_msg_len = 0;

    msg_len += user_msg_len;

    msg_len = minimum(msg_len, 0xffff);
    data_len = minimum(data_len, 0xffff);

    int len = TAC_AUTHOR_REPLY_FIXED_FIELDS_SIZE + msg_len + data_len;

    for (int i = 0; i < arg_cnt; i++) {
	arglen[i] = (int) strlen(args[i]);
	len += arglen[i] + 1;
    }

    tac_pak *pak = new_pak(session, TAC_PLUS_AUTHOR, len);

    struct author_reply *reply = tac_payload(&pak->pak.tac, struct author_reply *);
    reply->status = status;
    reply->msg_len = htons((u_short) msg_len);
    reply->data_len = htons((u_short) data_len);
    reply->arg_cnt = arg_cnt;
    session->arg_out_cnt = reply->arg_cnt;

    u_char *p = (u_char *) reply + TAC_AUTHOR_REPLY_FIXED_FIELDS_SIZE;

    session->arg_out_len = (u_char *) p;

    /* place arg sizes into packet  */
    for (int i = 0; i < arg_cnt; i++)
	*p++ = arglen[i];

    if (user_msg_len) {
	memcpy(p, session->user_msg.txt, user_msg_len);
	p += user_msg_len;
    }
    memcpy(p, msg, msg_len - user_msg_len);

    p += msg_len - user_msg_len;
    memcpy(p, data, data_len);
    p += data_len;

    session->argp_out = p;

    /* copy arg bodies into packet */
    for (int i = 0; i < arg_cnt; i++) {
	memcpy(p, args[i], arglen[i]);
	p += arglen[i];
    }

#define STATICSTR_HINT(A) \
static str_t hint_ ## A = { .txt = #A, .len = sizeof(#A) - 1 }

#define STATICSTR_MSGID(A,B) \
static str_t msgid_ ## A = { .txt = B, .len = sizeof(B) - 1 }

    STATICSTR_HINT(added);
    STATICSTR_HINT(replaced);
    STATICSTR_MSGID(pass, "AUTHZ-PASS");
    STATICSTR_MSGID(pass_add, "AUTHZ-PASS-ADD");
    STATICSTR_MSGID(replaced, "AUTHZ-PASS-REPL");
    STATICSTR_MSGID(fail, "AUTHZ-FAIL");

    switch (status) {
    case TAC_PLUS_AUTHOR_STATUS_PASS_ADD:
	session->result = &codestring[S_permit];
	session->hint = hint_added;
	if (arg_cnt) {
	    session->msgid = &msgid_pass_add;
	} else {
	    session->msgid = &msgid_pass;
	}
	break;
    case TAC_PLUS_AUTHOR_STATUS_PASS_REPL:
	session->result = &codestring[S_permit];
	session->hint = hint_replaced;
	session->msgid = &msgid_replaced;
	break;
    default:
	session->result = &codestring[S_deny];
	session->msgid = &msgid_fail;
    }

    log_exec(session, session->ctx, S_authorization, io_now.tv_sec);

    if (write_packet(session->ctx, pak))
	cleanup(session->ctx, session->ctx->sock);
    else
	cleanup_session(session, 1);
}

void send_author_reply_mfa(tac_session *session)
{
    if (!session->flag_mavis_mfa) {
	session->flag_mavis_mfa = 1;
	mavis_lookup(session, send_author_reply_mfa, AV_V_TACTYPE_MFA, PW_LOGIN);
	return;
    }
    // the saved data and arguments are for a PASS
    if (session->mavisauth_res != S_permit) {
	send_author_reply_final(session, TAC_PLUS_AUTHOR_STATUS_FAIL, session->author_data->msg, NULL, 0, NULL);
	return;
    }

    send_author_reply_final(session, session->author_data->status, session->author_data->msg, session->author_data->data, session->author_data->out_cnt,
			    session->author_data->out_args);
}

void send_author_reply(tac_session *session, u_char status, char *msg, char *data, int arg_cnt, char **args)
{
    if (session->user && session->want_mfa
	&& (status == TAC_PLUS_AUTHEN_STATUS_PASS || status == TAC_PLUS_AUTHOR_STATUS_PASS_ADD || status == TAC_PLUS_AUTHOR_STATUS_PASS_REPL)) {
	session->author_data->status = status;
	session->author_data->msg = msg;
	session->author_data->data = data;
	session->author_data->out_cnt = arg_cnt;;
	session->author_data->out_args = args;

	send_author_reply_mfa(session);
	return;
    }
    send_author_reply_final(session, status, msg, data, arg_cnt, args);
}

/* Send an authentication reply packet indicating an error has occurred. */

void send_authen_error(tac_session *session, char *fmt, ...)
{
    char buf[1024], *msg;
    va_list ap;

    va_start(ap, fmt);
    vsnprintf_buf(&msg, buf, sizeof(buf), fmt, ap);
    va_end(ap);

    report(session, LOG_ERR, ~0, "port %s: %s", session->port.txt ? session->port.txt : "(unknown)", msg);
    send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_ERROR, msg, 0, NULL, 0, 0);
    if (msg != buf)
	free(msg);
}

static int delay_packet(struct context *, tac_pak *, int);

/* create and send an authentication reply packet from tacacs+ to a NAS */

void send_authen_reply(tac_session *session, int status, char *msg, int msg_len, u_char *data, int data_len, u_char flags)
{
    if (session->bad_backend_data && status == TAC_PLUS_AUTHEN_STATUS_PASS) {
	report(session, LOG_ERR, ~0, "user %s: malformed backend data or a regex match error, authentication fails", session->username.txt);
	status = TAC_PLUS_AUTHEN_STATUS_FAIL;
    }
    if (session->username_rewrite_error && (status == TAC_PLUS_AUTHEN_STATUS_ERROR || status == TAC_PLUS_AUTHEN_STATUS_FOLLOW)) {
	report(session, LOG_ERR, ~0, "user %s: user name rewrite error, authentication fails", session->username.txt);
	status = TAC_PLUS_AUTHEN_STATUS_FAIL;
	msg = NULL, msg_len = 0, data = NULL, data_len = 0;
    }
    if (data && !data_len)
	data_len = (int) strlen((char *) data);
    if (msg && !msg_len)
	msg_len = (int) strlen(msg);

    msg_len = minimum(msg_len, 0xffff);
    data_len = minimum(data_len, 0xffff);

    int len = TAC_AUTHEN_REPLY_FIXED_FIELDS_SIZE + msg_len + data_len;
    tac_pak *pak = new_pak(session, TAC_PLUS_AUTHEN, len);

    struct authen_reply *reply = tac_payload(&pak->pak.tac, struct authen_reply *);
    reply->status = status;
    reply->msg_len = htons((u_short) msg_len);
    reply->data_len = htons((u_short) data_len);
    reply->flags = flags;

    u_char *p = (u_char *) reply + TAC_AUTHEN_REPLY_FIXED_FIELDS_SIZE;
    // msg and data may be NULL with length 0, memcpy() wants valid pointers even then
    if (msg_len)
	memcpy(p, msg, msg_len);
    p += msg_len;
    if (data_len)
	memcpy(p, data, data_len);

    if (status == TAC_PLUS_AUTHEN_STATUS_FAIL)
	session->authfail_delay++;
    else if (session->authen_data)
	session->authfail_delay = session->authen_data->iterations;

    if (session->authfail_delay && !(common_data.debug & DEBUG_TACTRACE_FLAG)) {
	if (delay_packet(session->ctx, pak, session->authfail_delay)) {
	    cleanup(session->ctx, session->ctx->sock);
	    return;
	}
    } else {
	if (write_packet(session->ctx, pak)) {
	    cleanup(session->ctx, session->ctx->sock);
	    return;
	}
    }

    switch (status) {
    case TAC_PLUS_AUTHEN_STATUS_FAIL:
    case TAC_PLUS_AUTHEN_STATUS_PASS:
    case TAC_PLUS_AUTHEN_STATUS_ERROR:
    case TAC_PLUS_AUTHEN_STATUS_FOLLOW:
	cleanup_session(session, 1);
    }
}

static void set_response_authenticator(tac_session *session, rad_pak_hdr *pak)
{
    struct iovec iov[4] = {
	{.iov_base = pak, 4 },
	{.iov_base = session->radius_data->pak_in->authenticator,.iov_len = 16 },
	{.iov_base = RADIUS_DATA(pak),.iov_len = RADIUS_DATA_LEN(pak) },
	{.iov_base = session->radius_data->key->key,.iov_len = session->radius_data->key->len }
    };
    md5v(pak->authenticator, MD5_LEN, iov, 4);
}

#define MAXIMUM_QUEUED_PACKETS 64

/*
 * RFC 2865 5.33: Proxy-State attributes are added by proxies and MUST be
 * copied unmodified, in order, into the reply. Walk the request attributes
 * and either measure them (*dst == NULL) or copy them to dst. Returns 0 if
 * the request attributes are malformed, else 1 with *len set.
 */
static int rad_copy_proxy_state(tac_session *session, u_char *dst, size_t *len)
{
    struct radius_data *rd = session ? session->radius_data : NULL;
    rad_pak_hdr *pak;
    u_char *p, *e;
    size_t total = 0;

    *len = 0;
    if (!rd || !(pak = rd->pak_in))
	return 1;
    if (ntohs(pak->length) < RADIUS_HDR_SIZE)
	return 0;

    p = RADIUS_DATA(pak);
    e = p + ntohs(pak->length) - RADIUS_HDR_SIZE;
    while (p + 2 <= e) {
	size_t alen = p[1];

	if (alen < 2 || alen > (size_t) (e - p))
	    return 0;
	if (p[0] == RADIUS_A_PROXY_STATE) {
	    if (dst)
		memcpy(dst + total, p, alen);
	    total += alen;
	}
	p += alen;
    }
    if (p != e)
	return 0;
    *len = total;
    return 1;
}

// the Proxy-State that a reply with this code echoes: only a reply with a Message-Authenticator, or over TLS or DTLS
int rad_echo_proxy_state_len(tac_session *session, u_char code, size_t *len)
{
    *len = 0;
    if (!rad_reply_ma_reserve(session, code) && session->ctx->aaa_protocol != S_radius_tls
	&& session->ctx->aaa_protocol != S_radius_dtls)
	return 1;
    return rad_copy_proxy_state(session, NULL, len);
}

// malformed backend data fails the request: an Access-Reject without attributes
static u_char rad_reply_code(tac_session *session, u_char status)
{
    if (session->bad_backend_data && status != RADIUS_CODE_ACCESS_REJECT && status != RADIUS_CODE_ACCOUNTING_RESPONSE) {
	report(session, LOG_ERR, ~0, "user %s: malformed backend data or a regex match error, access is rejected", session->username.txt);
	status = RADIUS_CODE_ACCESS_REJECT;
    }
    if (session->bad_backend_data) {
	memset(session->radius_data->data, 0, sizeof(session->radius_data->data));
	session->radius_data->data_len = 0;
    }
    return status;
}

// sends the attributes in session->radius_data as they are
static int rad_queue_reply(tac_session *session, u_char status)
{
    tac_pak *pak = new_rad_pak(session, status);

    if ((common_data.debug | session->ctx->debug) & DEBUG_PACKET_FLAG)
	dump_rad_pak(session, &pak->pak.rad);

    if (session->ctx->out) {
	*session->ctx->out_tail = pak;
	session->ctx->out_tail = &pak->next;
    } else {
	session->ctx->out = pak;
	session->ctx->out_tail = &pak->next;
    }
    if (session->ctx->out_count++ >= MAXIMUM_QUEUED_PACKETS) {
	report(session, LOG_WARNING, ~0, "output queue full (%u packets), closing connection", session->ctx->out_count);
	return -1;
    }

    io_set_o(session->ctx->io, session->ctx->sock);
    cleanup_session(session, 1);
    return 0;
}

#ifdef WITH_SSL
// for rad_send_eap_reply(), which adds the Proxy-State itself
static int rad_send_reply(tac_session *session, u_char status)
{
    return rad_queue_reply(session, rad_reply_code(session, status));
}
#endif

// the attributes so far and the Proxy-State of the request fit an Access-Accept
int rad_accept_fits(tac_session *session)
{
    size_t proxy_len;
    return rad_echo_proxy_state_len(session, RADIUS_CODE_ACCESS_ACCEPT, &proxy_len)
	&& session->radius_data->data_len + proxy_len + rad_reply_ma_reserve(session, RADIUS_CODE_ACCESS_ACCEPT) <= RADIUS_MAX_ATTRIBUTES;
}

// a reply without EAP: the Proxy-State of the request goes after the other attributes
static int rad_send_plain_reply(tac_session *session, u_char status)
{
    struct radius_data *rd = session->radius_data;
    size_t proxy_len, room;

    status = rad_reply_code(session, status);
    if (!rad_echo_proxy_state_len(session, status, &proxy_len)) {
	report(session, LOG_ERR, ~0, "malformed request attributes, no reply");
	cleanup_session(session, 1);
	return 0;
    }
    room = RADIUS_MAX_ATTRIBUTES - rad_reply_ma_reserve(session, status);
    if (rd->data_len + proxy_len > room) {
	report(session, LOG_ERR, ~0, "user %s: no room for the Proxy-State of the request, the reply has no other attributes",
	       session->username.txt);
	if (status == RADIUS_CODE_ACCESS_ACCEPT || status == RADIUS_CODE_ACCESS_CHALLENGE)
	    status = RADIUS_CODE_ACCESS_REJECT;
	rd->data_len = 0;
	if (proxy_len > room) {
	    report(session, LOG_ERR, ~0, "no room for the Proxy-State of the request, no reply");
	    cleanup_session(session, 1);
	    return 0;
	}
    }
    if (proxy_len)
	rad_copy_proxy_state(session, rd->data + rd->data_len, &proxy_len);
    rd->data_len += proxy_len;
    return rad_queue_reply(session, status);
}

void rad_send_authen_reply(tac_session *session, u_char status, char *msg)
{
    // the profile and MS-CHAPv2 attributes are for an Access-Accept
    if (status == RADIUS_CODE_ACCESS_REJECT)
	session->radius_data->data_len = 0;
    if (msg && *msg) {
	size_t msg_len = strlen(msg);
	size_t data_len = session->radius_data->data_len;
	size_t proxy_len;

	rad_echo_proxy_state_len(session, status, &proxy_len);	// for rad_send_plain_reply()
	if ((data_len + 2 + msg_len + proxy_len + RADIUS_HDR_SIZE + rad_ma_reserve(session) <= sizeof(session->radius_data->data))
	    && (msg_len + 2 < 256)) {
	    u_char *data = session->radius_data->data + data_len;
	    *data++ = RADIUS_A_REPLY_MESSAGE;
	    *data++ = (u_char) msg_len + 2;
	    memcpy(data, msg, msg_len);
	    session->radius_data->data_len = data_len + 2 + msg_len;
	}
    }
    if (rad_send_plain_reply(session, status))
	cleanup(session->ctx, session->ctx->sock);
}

void rad_send_acct_reply(tac_session *session)
{
    if (rad_send_plain_reply(session, RADIUS_CODE_ACCOUNTING_RESPONSE))
	cleanup(session->ctx, session->ctx->sock);
}

#ifdef WITH_SSL
/*
 * Remove every attribute of the given type from a RADIUS attribute buffer,
 * preserving the order of the remaining attributes. Returns the new length.
 * A malformed tail (which rad_check_failed() would have rejected on input)
 * is preserved as-is.
 */
static size_t rad_strip_attribute(u_char *data, size_t len, u_char type)
{
    size_t in = 0, out = 0;

    while (in + 2 <= len) {
	size_t alen = data[in + 1];
	if (alen < 2 || alen > len - in)
	    break;
	if (data[in] != type) {
	    if (out != in)
		memmove(data + out, data + in, alen);
	    out += alen;
	}
	in += alen;
    }
    if (in < len) {
	if (out != in)
	    memmove(data + out, data + in, len - in);
	out += len - in;
    }
    return out;
}

/*
 * Remove the attributes that rad_send_eap_reply() adds or forbids, so the
 * capacity checks and the MPPE writers see the same payload the NAS will.
 * Reply-Message is removed only from Access-Accept/Access-Reject (RFC 3579
 * 2.6.5); State is added by rad_send_eap_reply() to Access-Challenge.
 * Proxy-State is added by proxies and echoed unchanged (RFC 2865 5.33);
 * a value set by a profile must not be sent in addition to the echo.
 */
size_t rad_strip_eap_reply(tac_session *session, u_char code)
{
    struct radius_data *rd = session->radius_data;

    if (!rd)
	return 0;

    rd->data_len = rad_strip_attribute(rd->data, rd->data_len, RADIUS_A_EAP_MESSAGE);
    rd->data_len = rad_strip_attribute(rd->data, rd->data_len, RADIUS_A_STATE);
    rd->data_len = rad_strip_attribute(rd->data, rd->data_len, RADIUS_A_PROXY_STATE);
    rd->data_len = rad_strip_attribute(rd->data, rd->data_len, RADIUS_A_MESSAGE_AUTHENTICATOR);
    if (code == RADIUS_CODE_ACCESS_ACCEPT || code == RADIUS_CODE_ACCESS_REJECT)
	rd->data_len = rad_strip_attribute(rd->data, rd->data_len, RADIUS_A_REPLY_MESSAGE);

    return rd->data_len;
}

/*
 * RFC 2865 5.44: an Access-Accept carries at most one User-Name. Remove a
 * User-Name set by a profile before eap_add_user_name() adds the verified
 * certificate identity. This is separate from rad_strip_eap_reply() because
 * eap_add_mppe() calls that again after the certificate User-Name was added,
 * and stripping User-Name there would remove the required attribute.
 */
size_t rad_strip_user_name(tac_session *session)
{
    struct radius_data *rd = session->radius_data;

    if (!rd)
	return 0;

    rd->data_len = rad_strip_attribute(rd->data, rd->data_len, RADIUS_A_USER_NAME);
    return rd->data_len;
}

/*
 * Effective length of the reply attribute buffer once the attributes that
 * rad_send_eap_reply() removes are stripped: EAP-Message, State, Proxy-State
 * and Message-Authenticator always, Reply-Message for Access-Accept/Reject
 * (RFC 3579 2.6.5). rad_attr_add() and profile scripts may have filled the
 * buffer, so the capacity checks must use this value, not data_len.
 */
size_t rad_eap_effective_payload_len(tac_session *session, u_char code)
{
    struct radius_data *rd = session->radius_data;
    size_t in = 0, out = 0, len;

    if (!rd)
	return 0;

    len = rd->data_len;
    while (in + 2 <= len) {
	size_t alen = rd->data[in + 1];
	u_char type = rd->data[in];

	if (alen < 2 || alen > len - in)
	    break;
	if (type != RADIUS_A_EAP_MESSAGE && type != RADIUS_A_STATE &&
	    type != RADIUS_A_PROXY_STATE &&
	    type != RADIUS_A_MESSAGE_AUTHENTICATOR &&
	    !((code == RADIUS_CODE_ACCESS_ACCEPT || code == RADIUS_CODE_ACCESS_REJECT) &&
	      type == RADIUS_A_REPLY_MESSAGE))
	    out += alen;
	in += alen;
    }
    if (in < len)
	out += len - in;	/* malformed tail, preserved by rad_strip_attribute() */

    return out;
}

/*
 * Identifier of the incoming EAP response, for an EAP-Failure that has to
 * replace a reply the server cannot encode. RFC 3748 4.2: a Response carries
 * the Identifier of the Request it answers, and an EAP-Failure answering the
 * client's last Response must echo that Response's Identifier. The NAS may
 * split the EAP packet across several EAP-Message attributes anywhere,
 * including between the code and identifier bytes, so read the first two
 * bytes of the concatenated values like eap_collect() does. Return 0 when
 * there are fewer than two value bytes (for example an EAP-Start with a
 * zero-length value) or the attributes are malformed.
 */
u_char rad_request_eap_identifier(tac_session *session)
{
    struct radius_data *rd = session ? session->radius_data : NULL;
    rad_pak_hdr *pak;
    u_char *p, *e;
    size_t seen = 0;

    if (!rd || !(pak = rd->pak_in))
	return 0;
    if (ntohs(pak->length) < RADIUS_HDR_SIZE)
	return 0;

    p = RADIUS_DATA(pak);
    e = p + ntohs(pak->length) - RADIUS_HDR_SIZE;
    while (p + 2 <= e) {
	size_t alen = p[1], i;

	if (alen < 2 || alen > (size_t) (e - p))
	    return 0;
	if (p[0] == RADIUS_A_EAP_MESSAGE) {
	    for (i = 2; i < alen; i++) {
		if (seen == 1)
		    return p[i];	/* EAP identifier follows the code */
		seen++;
	    }
	}
	p += alen;
    }
    return 0;
}

/*
 * Room left for additional reply attributes in an EAP reply after the
 * effective profile payload, the echoed Proxy-State, the EAP-Message
 * attributes for eap_len bytes, the optional Access-Challenge State and the
 * Message-Authenticator reservation. The profile, User-Name and MS-MPPE
 * writers all use this one calculation so their checks cannot disagree with
 * rad_send_eap_reply(). Returns 0 if the request attributes are malformed or
 * the fixed parts alone do not fit.
 */
int rad_eap_reply_room(tac_session *session, u_char code, size_t eap_len,
		       size_t state_len, size_t *room)
{
    struct radius_data *rd;
    size_t base, proxy_len = 0, eap_attrs = 0, state_attrs = 0, used, i;

    if (!room)
	return 0;
    *room = 0;

    if (!session || !(rd = session->radius_data))
	return 0;
    if (!rad_copy_proxy_state(session, NULL, &proxy_len))
	return 0;

    if (state_len > EAP_MAX_RADIUS_ATTR)
	state_len = 0;		/* cannot encode a longer RADIUS State */

    base = rad_eap_effective_payload_len(session, code);
    for (i = 0; i < eap_len; i += EAP_MAX_RADIUS_ATTR)
	eap_attrs += 2 + (size_t) minimum(EAP_MAX_RADIUS_ATTR, (int) (eap_len - i));
    if (state_len && code == RADIUS_CODE_ACCESS_CHALLENGE)
	state_attrs = 2 + state_len;

    used = base + proxy_len + eap_attrs + state_attrs + rad_ma_reserve(session);
    if (used > RADIUS_MAX_ATTRIBUTES)
	return 0;

    *room = RADIUS_MAX_ATTRIBUTES - used;
    return 1;
}

/*
 * Preflight an EAP reply: can the effective profile payload plus the
 * EAP-Message attributes for eap_len bytes, optional Access-Challenge State,
 * the echoed Proxy-State attributes and the Message-Authenticator
 * reservation fit in one RADIUS packet?
 * Mirrors rad_send_eap_reply() so the caller can avoid caching a reply that
 * would have to be downgraded to EAP-Failure.
 */
int rad_eap_reply_fits(tac_session *session, u_char code, size_t eap_len, size_t state_len)
{
    size_t room;

    return rad_eap_reply_room(session, code, eap_len, state_len, &room);
}

/*
 * Send an Access-Challenge/Accept/Reject carrying the echoed Proxy-State
 * attributes, EAP-Message, optional State (Access-Challenge only), and the
 * Message-Authenticator that new_rad_pak() adds. Reply-Message and State
 * already in the attribute buffer are stripped from Access-Accept/Reject
 * (RFC 3579 2.6.5). Proxy-State from the Access-Request is copied first, in
 * order (RFC 2865 5.33); if it does not fit, the reply is downgraded to the
 * best-effort EAP-Failure path instead of silently dropping it.
 *
 * rad_send_reply() calls cleanup_session() on success; do not touch session
 * afterwards. If the output queue is full it returns nonzero without cleaning
 * up, so the two send paths below close the context themselves, like the
 * ordinary RADIUS callers.
 */
void rad_send_eap_reply(tac_session *session, u_char code, const u_char *eap, size_t eap_len, const u_char *state, size_t state_len)
{
    struct radius_data *rd = session->radius_data;
    size_t need = 0, room, i, proxy_len = 0;

    if (!rd) {
	report(session, LOG_ERR, ~0, "EAP reply without RADIUS data");
	cleanup_session(session, 1);
	return;
    }

    // the request fails (a regex match error, or malformed backend data): an EAP-Failure without the profile attributes
    if (session->bad_backend_data) {
	if (code != RADIUS_CODE_ACCESS_REJECT)
	    report(session, LOG_ERR, ~0, "user %s: malformed backend data or a regex match error, access is rejected", session->username.txt);
	goto best_effort;
    }

    if (state_len > EAP_MAX_RADIUS_ATTR)
	state_len = 0;		/* cannot encode a longer RADIUS State */

    /* Profile scripts can add EAP-Message or State directly; remove them so
       the reply has exactly one EAP packet and State only where we put it.
       Reply-Message is forbidden with EAP-Message (RFC 3579 2.6.5). */
    rd->data_len = rad_strip_eap_reply(session, code);

    /* RFC 2865 5.33: echo the request's Proxy-State attributes in order. */
    if (!rad_copy_proxy_state(session, NULL, &proxy_len)) {
	report(session, LOG_ERR, ~0, "EAP reply: malformed request attributes");
	goto best_effort;
    }

    /* rad_attr_add() may have filled the buffer close to the limit; guard
       before subtracting the Message-Authenticator reservation, or the
       unsigned subtraction would underflow. */
    if (rd->data_len > RADIUS_MAX_ATTRIBUTES - rad_ma_reserve(session)) {
	report(session, LOG_ERR, ~0, "EAP reply buffer already too large");
	goto best_effort;
    }

    room = RADIUS_MAX_ATTRIBUTES - rd->data_len - rad_ma_reserve(session);

    if (eap_len && !eap)
	goto best_effort;

    for (i = 0; i < eap_len; i += EAP_MAX_RADIUS_ATTR)
	need += 2 + (size_t) minimum(EAP_MAX_RADIUS_ATTR, (int) (eap_len - i));
    if (state_len && code == RADIUS_CODE_ACCESS_CHALLENGE)
	need += 2 + state_len;
    need += proxy_len;

    if (need > room) {
	report(session, LOG_ERR, ~0, "EAP reply too large");
	goto best_effort;
    }

    u_char *p = rd->data + rd->data_len;
    if (proxy_len) {
	if (!rad_copy_proxy_state(session, p, &proxy_len)) {
	    /* Cannot happen after the measure above; fail closed anyway. */
	    report(session, LOG_ERR, ~0, "EAP reply: malformed request attributes");
	    goto best_effort;
	}
	p += proxy_len;
	rd->data_len += proxy_len;
    }
    for (i = 0; i < eap_len; i += EAP_MAX_RADIUS_ATTR) {
	size_t n = (size_t) minimum(EAP_MAX_RADIUS_ATTR, (int) (eap_len - i));
	*p++ = RADIUS_A_EAP_MESSAGE;
	*p++ = (u_char) (2 + n);
	memcpy(p, eap + i, n);
	p += n;
	rd->data_len += 2 + n;
    }
    if (state_len && code == RADIUS_CODE_ACCESS_CHALLENGE) {
	*p++ = RADIUS_A_STATE;
	*p++ = (u_char) (2 + state_len);
	memcpy(p, state, state_len);
	p += state_len;
	rd->data_len += 2 + state_len;
    }

    if (rad_send_reply(session, code))
	cleanup(session->ctx, session->ctx->sock);
    return;

best_effort:
    /* Best effort: Proxy-State plus an EAP-Failure-only Access-Reject if it
       fits. RFC 3748 4.2: the Failure answers the client's EAP response, so
       take its identifier from the request's EAP-Message, not from the
       outgoing packet. On a direct no-State TLS Start send the Start carries
       identifier+1 and must not leak into the Failure. If even the Failure
       does not fit, drop the reply rather than send a reply that silently
       omits Proxy-State. */
    {
	u_char failure[4] = { EAP_CODE_FAILURE, rad_request_eap_identifier(session), 0, 4 };
	size_t failure_len = 2 + sizeof(failure);

	if (!rad_copy_proxy_state(session, NULL, &proxy_len))
	    proxy_len = 0;	/* malformed request: nothing to echo */
	if (proxy_len + failure_len + rad_ma_reserve(session) <= RADIUS_MAX_ATTRIBUTES) {
	    u_char *q;

	    rd->data_len = 0;
	    if (proxy_len)
		rad_copy_proxy_state(session, rd->data, &proxy_len);
	    q = rd->data + proxy_len;
	    *q++ = RADIUS_A_EAP_MESSAGE;
	    *q++ = (u_char) failure_len;
	    memcpy(q, failure, sizeof(failure));
	    rd->data_len = proxy_len + failure_len;
	    if (rad_queue_reply(session, RADIUS_CODE_ACCESS_REJECT))
		cleanup(session->ctx, session->ctx->sock);
	} else
	    cleanup_session(session, 1);
    }
}
#endif				/* WITH_SSL */

void rad_send_error(tac_session *session, uint32_t cause)
{
    size_t data_len = session->radius_data->data_len;
    size_t proxy_len;

    rad_echo_proxy_state_len(session, RADIUS_CODE_PROTOCOL_ERROR, &proxy_len);	// for rad_send_plain_reply()
    if (session->message.len &&
	(data_len + 2 + session->message.len + proxy_len + RADIUS_HDR_SIZE + rad_ma_reserve(session) <= sizeof(session->radius_data->data)) &&
	(session->message.len + 2 < 256)) {
	u_char *data = session->radius_data->data + data_len;
	*data++ = RADIUS_A_REPLY_MESSAGE;
	*data++ = (u_char) session->message.len + 2;
	memcpy(data, session->message.txt, session->message.len);
	data_len += 2 + session->message.len;
	session->radius_data->data_len = data_len;
    }
    if (data_len + 6 + proxy_len + RADIUS_HDR_SIZE + rad_ma_reserve(session) <= sizeof(session->radius_data->data)) {
	u_char *data = session->radius_data->data + data_len;
	*data++ = RADIUS_A_ERROR_CAUSE;
	*data++ = 6;
	cause = htonl(cause);
	memcpy(data, &cause, 4);
	session->radius_data->data_len = data_len + 6;
    }
    if (rad_send_plain_reply(session, RADIUS_CODE_PROTOCOL_ERROR))
	cleanup(session->ctx, session->ctx->sock);
}


static void write_delayed_packet(struct context *ctx, int cur __attribute__((unused)))
{
    while (ctx->delayed && ctx->delayed->delay_until <= io_now.tv_sec) {
	tac_pak *p = ctx->delayed->next;
	ctx->delayed->next = NULL;
	if (write_packet(ctx, ctx->delayed)) {
	    cleanup(ctx, ctx->sock);
	    return;
	}
	ctx->delayed = p;
	ctx->delayed_count--;
    }
    io_sched_del(ctx->io, ctx, (void *) write_delayed_packet);
    if (ctx->delayed)
	io_sched_add(ctx->io, ctx, (void *) write_delayed_packet, ctx->delayed->delay_until - io_now.tv_sec, 0);
}

static int delay_packet(struct context *ctx, tac_pak *p, int delay)
{
    p->delay_until = io_now.tv_sec + delay;

    tac_pak **pp;
    for (pp = &ctx->delayed; *pp && (*pp)->delay_until < p->delay_until; pp = &(*pp)->next);

    p->next = *pp;
    *pp = p;

    if (ctx->delayed_count++ >= MAXIMUM_QUEUED_PACKETS)
	return -1;

    if (ctx->delayed == p)
	io_sched_add(ctx->io, ctx, (void *) write_delayed_packet, delay, 0);

    return 0;
}

/* write a packet to the wire, encrypting it */
static int write_packet(struct context *ctx, tac_pak *p)
{
    p->pak.tac.flags |= ctx->flags;

    if ((common_data.debug | ctx->debug) & DEBUG_PACKET_FLAG) {
	tac_session dummy_session = {
	    .session_id = p->pak.tac.session_id,
	    .ctx = ctx,
	    .debug = ctx->debug,
	};
	report(&dummy_session, LOG_DEBUG, DEBUG_PACKET_FLAG, "Writing %s size=%d", summarise_outgoing_packet_type(&p->pak.tac), (int) p->length);
	dump_tacacs_pak(&dummy_session, &p->pak.tac);
    }

    /* encrypt the data portion */
    if (!ctx->unencrypted_flag && ctx->key)
	md5_xor(&p->pak.tac, ctx->key->key, ctx->key->len);

    if (ctx->out) {
	*ctx->out_tail = p;
	ctx->out_tail = &p->next;
    } else {
	ctx->out = p;
	ctx->out_tail = &p->next;
    }

    if (ctx->out_count++ >= MAXIMUM_QUEUED_PACKETS)
	return -1;

    io_set_o(ctx->io, ctx->sock);

    return 0;
}

static int authen_pak_looks_bogus(struct context *ctx)
{
    tac_pak_hdr *hdr = &ctx->in->pak.tac;
    struct authen_start *start = tac_payload(hdr, struct authen_start *);
    struct authen_cont *cont = tac_payload(hdr, struct authen_cont *);
    u_int datalength = ntohl(hdr->datalength);
    u_int len = (hdr->seq_no == 1)
	? (TAC_AUTHEN_START_FIXED_FIELDS_SIZE + start->user_len + start->port_len + start->rem_addr_len + start->data_len)
	: (TAC_AUTHEN_CONT_FIXED_FIELDS_SIZE + ntohs(cont->user_msg_len) + ntohs(cont->user_data_len));

    return (ctx->host->bug_compatibility & CLIENT_BUG_HEADER_LENGTH) ? (len > datalength) : (len != datalength);
}

static int author_pak_looks_bogus(struct context *ctx)
{
    tac_pak_hdr *hdr = &ctx->in->pak.tac;
    struct author *pak = tac_payload(hdr, struct author *);
    u_char *p = (u_char *) pak + TAC_AUTHOR_REQ_FIXED_FIELDS_SIZE;
    u_int datalength = ntohl(hdr->datalength);
    u_int len = TAC_AUTHOR_REQ_FIXED_FIELDS_SIZE + pak->user_len + pak->port_len + pak->rem_addr_len + pak->arg_cnt;

    if (len > datalength)
	return -1;

    for (int i = 0; i < (int) pak->arg_cnt; i++)
	len += p[i];

    return ((ctx->host->bug_compatibility & CLIENT_BUG_HEADER_LENGTH) ? (len > datalength) : (len != datalength));
}

static int accounting_pak_looks_bogus(struct context *ctx)
{
    tac_pak_hdr *hdr = &ctx->in->pak.tac;
    struct acct *pak = tac_payload(hdr, struct acct *);
    u_char *p = (u_char *) pak + TAC_ACCT_REQ_FIXED_FIELDS_SIZE;
    u_int datalength = ntohl(hdr->datalength);
    u_int len = TAC_ACCT_REQ_FIXED_FIELDS_SIZE + pak->user_len + pak->port_len + pak->rem_addr_len + pak->arg_cnt;

    if (len > datalength)
	return -1;

    for (int i = 0; i < (int) pak->arg_cnt; i++)
	len += p[i];

    return ((ctx->host->bug_compatibility & CLIENT_BUG_HEADER_LENGTH) ? (len > datalength) : (len != datalength));
}

static __inline__ tac_session *RB_lookup_session(rb_tree_t *rbt, int session_id)
{
    tac_session s = {.session_id = session_id };
    return RB_lookup(rbt, &s);
}

#ifdef WITH_SSL
static int tls_ver_ok(u_int ver, u_char v)
{
    for (; ver; ver >>= 8)
	if ((ver & 0xff) == v)
	    return -1;
    return 0;
}

// the listeners that took plain RADIUS or TACACS+ in this process only by "tls auto-detect = yes" of the realm
struct plain_tls_listener {
    struct plain_tls_listener *next;
    int udp;
    char *addr;
    char *port;
    char *vrf;
    char *realm;
};

static void warn_plain_on_tls_listener(struct context *ctx, char *protocol)
{
    static struct plain_tls_listener *warned = NULL;
    char *addr = ctx->server_addr_ascii.txt ? ctx->server_addr_ascii.txt : "-";
    char *port = ctx->server_port_ascii.txt ? ctx->server_port_ascii.txt : "-";
    char *vrf = ctx->vrf.txt ? ctx->vrf.txt : "";
    char *realm = ctx->realm->name.txt;

    ctx->plain_on_tls_listener = BISTATE_NO;
    for (struct plain_tls_listener *l = warned; l; l = l->next)
	if (l->udp == ctx->udp && !strcmp(l->addr, addr) && !strcmp(l->port, port) && !strcmp(l->vrf, vrf) && !strcmp(l->realm, realm))
	    return;

    struct plain_tls_listener *l = Xcalloc(1, sizeof(struct plain_tls_listener));
    l->udp = ctx->udp;
    l->addr = Xstrdup(addr);
    l->port = Xstrdup(port);
    l->vrf = Xstrdup(vrf);
    l->realm = Xstrdup(realm);
    l->next = warned;
    warned = l;
    report(NULL, LOG_WARNING, ~0, "TLS listener %s %s port %s%s%s takes plain %s from %s: realm %s has \"tls auto-detect = yes\""
	   " (one warning per listener and process)", ctx->udp ? "UDP" : "TCP", addr, port, *vrf ? " vrf " : "", vrf, protocol,
	   ctx->device_addr_ascii.txt, realm);
}
#endif

static int check_status(struct context *ctx, enum io_status status)
{
    switch (status) {
    case io_status_ok:
	return 0;
    default:
	ctx->reset_tcp = BISTATE_YES;
    case io_status_close:
	cleanup(ctx, ctx->sock);
    case io_status_retry:
	return -1;
    }
}

// An input packet can hold a password in clear text: erase it before its memory goes back.
void wipe_in(void *p)
{
    tac_pak *pak = p;
    if (pak)
	memwipe(&pak->pak, (size_t) pak->length);
}

static void free_in(struct context *ctx)
{
    wipe_in(ctx->in);
    mem_free(ctx->mem, &ctx->in);
}

// The session keeps the input packet, and erases it when it ends.
static void attach_in(tac_session *session, struct context *ctx)
{
    mem_attach(session->mem, mem_detach(ctx->mem, ctx->in));
    mem_add_free(session->mem, wipe_in, ctx->in);
}

// Stop reading and drop the input packet. tac_write() closes the connection after the queued reply.
static void close_after_reply(struct context *ctx, int cur __attribute__((unused)), int detached)
{
    io_clr_i(ctx->io, ctx->sock);	// -1 if the reply ended the connection
    if (detached)
	ctx->in = NULL;
    else
	free_in(ctx);
    ctx->hdroff = 0;
    ctx->dying = 1;
}

void tac_read(struct context *ctx, int cur)
{
    ssize_t len;
    int detached = 0;

    ctx->last_io = io_now.tv_sec;
    context_lru_append(ctx);

    if (ctx->hdroff != TAC_PLUS_HDR_SIZE) {
	enum io_status status = io_status_ok;
#ifdef WITH_SSL
	update_bio(ctx);
	if (ctx->tls)
	    len = io_SSL_read_ex(ctx->tls, &ctx->hdr.uchar + ctx->hdroff, TAC_PLUS_HDR_SIZE - ctx->hdroff, ctx->io, cur, (void *) tac_read, &status);
	else
#endif
	    len = recv_inject(ctx, &ctx->hdr.uchar + ctx->hdroff, TAC_PLUS_HDR_SIZE - ctx->hdroff, 0, &status);

	if (check_status(ctx, status))
	    return;

	if (!ctx->hdroff)
	    ctx->pak_start = io_now.tv_sec;
	ctx->hdroff += len;
	if (ctx->hdroff != TAC_PLUS_HDR_SIZE)
	    return;
    }
// B is the protocol as "aaa.protocol.allowed" spells it. tactrace.pl tests
// the rules of a realm over a socket pair, not its transport: no check then.
// aaa_protocol is S_unknown, the listener "aaa.protocol", or the protocol of an earlier packet
#define CHECK_PROTOCOL(A,B) \
	if (ctx->realm->allowed_protocol_ ## A != TRISTATE_YES && !(common_data.debug & DEBUG_TACTRACE_FLAG)) { \
		reject_conn(ctx, B " not in aaa.protocol.allowed", __func__, __LINE__); \
		return; \
	} \
	if (ctx->aaa_protocol != S_unknown && ctx->aaa_protocol != S_ ## A) { \
		reject_conn(ctx, B " is not the aaa.protocol of the listener", __func__, __LINE__); \
		return; \
	}

    // auto-detect radius, unless an earlier packet was TACACS+. aaa_protocol can't tell: a
    // listener "aaa.protocol = tacacs.*" sets it before the first packet, and RADIUS on that
    // listener has to reach CHECK_PROTOCOL to be rejected as such.
    if (rad_dict_initialized() && !ctx->tacacs_seen && ctx->hdroff > 0 && ctx->hdr.tac.version < TAC_PLUS_MAJOR_VER) {
#ifdef WITH_SSL
	if (ctx->tls) {
	    int ssl_version = SSL_version(ctx->tls);
	    if (!(ctx->host->bug_compatibility & CLIENT_BUG_BAD_TLS_VERSION) && (!tls_ver_ok(ctx->tls_versions, ssl_version & 0xff))) {
		ctx->reset_tcp = BISTATE_YES;
		reject_conn(ctx, NULL, __func__, __LINE__);
		return;
	    }
	    if (ctx->udp) {
		CHECK_PROTOCOL(radius_dtls, "radius.dtls");
		ctx->aaa_protocol = S_radius_dtls;
	    } else {
		CHECK_PROTOCOL(radius_tls, "radius.tls");
		ctx->aaa_protocol = S_radius_tls;
	    }
	} else
#endif
	{
	    if (ctx->udp) {
		CHECK_PROTOCOL(radius_udp, "radius.udp");
		ctx->aaa_protocol = S_radius_udp;
	    } else {
		CHECK_PROTOCOL(radius_tcp, "radius.tcp");
		ctx->aaa_protocol = S_radius_tcp;
	    }
	    if (!ctx->radius_1_1 && !ctx->host->radius_key) {
		reject_conn(ctx, NULL, __func__, __LINE__);	// also cleanup()
		return;
	    }
	}
#ifdef WITH_SSL
	if (ctx->tls && ctx->use_tls) {
#define S "radsec"
	    static struct tac_key key = {.len = sizeof(S) - 1,.key = S };
#undef S
	    ctx->key = &key;
	} else if (ctx->tls && ctx->use_dtls) {
#define S "radius/dtls"
	    static struct tac_key key = {.len = sizeof(S) - 1,.key = S };
#undef S
	    ctx->key = &key;
	} else
#endif
	    ctx->key = ctx->host->radius_key;

	if (ctx->key && !ctx->key->next)
	    ctx->key_fixed = BISTATE_YES;

	io_set_cb_i(ctx->io, ctx->sock, (void *) rad_read);
	rad_read(ctx, ctx->sock);
	return;
    }

    if (ctx->hdroff != TAC_PLUS_HDR_SIZE)
	return;

#ifdef WITH_SSL
    if (ctx->tls) {
	CHECK_PROTOCOL(tacacs_tls, "tacacs.tls");
	ctx->aaa_protocol = S_tacacs_tls;
	int ssl_version = SSL_version(ctx->tls);
	if (!(ctx->host->bug_compatibility & CLIENT_BUG_BAD_TLS_VERSION)
	    && (!tls_ver_ok(ctx->tls_versions, ssl_version & 0xff) || ssl_version != TLS1_3_VERSION)) {
	    ctx->reset_tcp = BISTATE_YES;
	    reject_conn(ctx, NULL, __func__, __LINE__);
	    return;
	}
	switch (ssl_version) {
	case TLS1_2_VERSION:
	case TLS1_3_VERSION:
	    break;
	default:
	    ssl_version = 0;
	    break;
	}
    } else
#endif
    {
	CHECK_PROTOCOL(tacacs_tcp, "tacacs.tcp");
	ctx->aaa_protocol = S_tacacs_tcp;
	// RFC 8907 10.5.2: plain TACACS+ needs a key; the debug setting 'key = ""' is a key
	if (!ctx->host->key) {
	    reject_conn(ctx, "no encryption key found", __func__, __LINE__);	// also cleanup()
	    return;
	}
    }
    ctx->tacacs_seen = BISTATE_YES;

    if ((ctx->hdr.tac.version & TAC_PLUS_MAJOR_VER_MASK) != TAC_PLUS_MAJOR_VER) {
	report(NULL, LOG_ERR, ~0, "%s: Illegal major version specified: found %d wanted %d", ctx->device_addr_ascii.txt, ctx->hdr.tac.version,
	       TAC_PLUS_MAJOR_VER);
	ctx->reset_tcp = BISTATE_YES;
	cleanup(ctx, cur);
	return;
    }
    u_int data_len = ntohl(ctx->hdr.tac.datalength);

    if (data_len & ~0xffffUL) {
	report(NULL, LOG_ERR, ~0, "%s: Illegal data size: %u", ctx->device_addr_ascii.txt, data_len);
	ctx->reset_tcp = BISTATE_YES;
	cleanup(ctx, cur);
	return;
    }
    if (!ctx->in) {
	ctx->in = mem_alloc(ctx->mem, sizeof(tac_pak) + data_len);
	ctx->in->offset = TAC_PLUS_HDR_SIZE;
	ctx->in->length = TAC_PLUS_HDR_SIZE + data_len;
	memcpy(&ctx->in->pak.tac, &ctx->hdr, TAC_PLUS_HDR_SIZE);
    }
    enum io_status status = io_status_ok;
#ifdef WITH_SSL
    update_bio(ctx);
    if (ctx->tls)
	len = io_SSL_read_ex(ctx->tls, &ctx->in->pak.uchar + ctx->in->offset, ctx->in->length - ctx->in->offset, ctx->io, cur, (void *) tac_read, &status);
    else
#endif
	len = recv_inject(ctx, &ctx->in->pak.uchar + ctx->in->offset, ctx->in->length - ctx->in->offset, 0, &status);

    if (check_status(ctx, status))
	return;

    ctx->in->offset += len;
    if (ctx->in->offset != ctx->in->length)
	return;

    tac_session *session = RB_lookup_session(ctx->sessions, ctx->hdr.tac.session_id);

    if (session) {
	// RFC 8907 3.5: one session is one authentication sequence, one authorization or one accounting exchange
	if (ctx->hdr.tac.type >= TAC_PLUS_AUTHEN && ctx->hdr.tac.type <= TAC_PLUS_ACCT && session->type != &types[ctx->hdr.tac.type]) {
	    report(session, LOG_ERR, ~0, "%s: Illegal packet type %d for %s session %.8x", ctx->device_addr_ascii.txt, (int) ctx->hdr.tac.type,
		   session->type->txt, ntohl(ctx->hdr.tac.session_id));
	    cleanup(ctx, cur);
	    return;
	}
	// RFC 8907 4.1: a client sends odd numbers only; an even number matched while the session waited for its reply
	if (!(ctx->hdr.tac.seq_no & 1)) {
	    report(session, LOG_ERR, ~0, "%s: sequence number %d ends session %.8x", ctx->device_addr_ascii.txt, (int) ctx->hdr.tac.seq_no,
		   ntohl(ctx->hdr.tac.session_id));
	    // no use of ctx after cleanup_session(), which may free it
	    free_in(ctx);
	    ctx->hdroff = 0;
	    cleanup_session(session, 1);
	    return;
	}
	if (session->seq_no / 2 == ctx->host->max_rounds) {
	    report(session, LOG_ERR, ~0,
		   "%s: Limit of %d rounds reached for session %.8x", ctx->device_addr_ascii.txt, (int) ctx->host->max_rounds,
		   ntohl(ctx->hdr.tac.session_id));
	    session->seq_no++;
	    send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_ERROR, "Too many rounds.", 0, NULL, 0, 0);
	    close_after_reply(ctx, cur, detached);
	    return;
	}
	session->seq_no++;
	if (!session->user_is_session_specific) {
	    // the cached MAVIS user can leave the cache before this packet: a login prefetch then asks for INFO again
	    if (session->user && session->user->dynamic && !session->flag_mavis_auth
		&& session->ctx->realm->mavis_login_prefetch == TRISTATE_YES)
		session->flag_mavis_info = 0;
	    session->user = NULL;	/* may be outdated */
	}
	if (session->seq_no != ctx->hdr.tac.seq_no) {
	    report(session, LOG_ERR, ~0,
		   "%s: Illegal sequence number %d (!= %d) for session %.8x",
		   ctx->device_addr_ascii.txt, (int) ctx->hdr.tac.seq_no, (int) session->seq_no, ntohl(ctx->hdr.tac.session_id));
	    cleanup(ctx, cur);
	    return;
	}
    } else {
	if (ctx->hdr.tac.seq_no == 1) {
	    session = new_session(ctx, &ctx->hdr.tac, NULL);
	    attach_in(session, ctx);
	    detached++;
	} else {
	    report(NULL, LOG_ERR, ~0,
		   "%s: %s packet (sequence number: %d) for session %.8x", "Stray", ctx->device_addr_ascii.txt, (int) ctx->hdr.tac.seq_no,
		   ntohl(ctx->hdr.tac.session_id));
	    cleanup(ctx, cur);
	    return;
	}
    }

    if (
#ifdef WITH_SSL
	   (ctx->tls && !(ctx->in->pak.tac.flags & TAC_PLUS_UNENCRYPTED_FLAG) && !(session->ctx->host->bug_compatibility & CLIENT_BUG_TLS_OBFUSCATED))
	   || (!ctx->tls &&
#endif
	       (ctx->in->pak.tac.flags & TAC_PLUS_UNENCRYPTED_FLAG) && !(session->ctx->host->bug_compatibility & CLIENT_BUG_NOT_OBFUSCATED)
#ifdef WITH_SSL
	   )
#endif
	) {
	char *msg =
#ifdef WITH_SSL
	    ctx->tls ? "Peers MUST NOT use Obfuscation with TLS." :
#endif
	    "Peers MUST use Obfuscation.";
	report(NULL, LOG_ERR, ~0, "%s: %s packet (sequence number: %d) for %ssession %.8x", "Encrypted", ctx->device_addr_ascii.txt,
	       (int) ctx->hdr.tac.seq_no,
#ifdef WITH_SSL
	       ctx->tls ? "TLS " :
#endif
	       "", ntohl(ctx->hdr.tac.session_id));
#ifdef WITH_SSL
	// RFC 9887: the reply over TLS is not obfuscated either
	if (ctx->tls)
	    ctx->unencrypted_flag = 1;
#endif
	// ${hint} of the CONN-STOP record
	ctx->hint =
#ifdef WITH_SSL
	    ctx->tls ? "obfuscated packet" :
#endif
	    "unobfuscated packet";
	switch (ctx->hdr.tac.type) {
	case TAC_PLUS_AUTHEN:
	    send_authen_reply(session, TAC_PLUS_AUTHEN_STATUS_ERROR, msg, 0, NULL, 0, 0);
	    break;
	case TAC_PLUS_AUTHOR:
	    send_author_reply(session, TAC_PLUS_AUTHOR_STATUS_ERROR, msg, NULL, 0, NULL);
	    break;
	case TAC_PLUS_ACCT:
	    send_acct_reply(session, TAC_PLUS_ACCT_STATUS_ERROR, msg, NULL);
	    break;
	default:
	    cleanup(ctx, cur);
	    return;
	}
	close_after_reply(ctx, cur, detached);
	return;
    }

    if (ctx->in->pak.tac.flags & TAC_PLUS_UNENCRYPTED_FLAG)
	ctx->unencrypted_flag = 1, ctx->key = NULL;


    if ((ctx->in->pak.tac.flags & TAC_PLUS_SINGLE_CONNECT_FLAG) && (ctx->host->single_connection == TRISTATE_YES)) {
	ctx->flags |= TAC_PLUS_SINGLE_CONNECT_FLAG;
	ctx->single_connection_flag = 1;
    }

    char msg[80];
    snprintf(msg, sizeof(msg), "Illegal packet (version=0x%.2x type=0x%.2x)", ctx->in->pak.tac.version, ctx->in->pak.tac.type);

    int more_keys = 0;
    do {
	int bogus = 0;

	if (!ctx->unencrypted_flag) {
	    if (more_keys) {
		md5_xor(&ctx->in->pak.tac, ctx->key->key, ctx->key->len);
		ctx->key = ctx->key->next;
		more_keys = 0;
	    }
	    if (ctx->key)
		md5_xor(&ctx->in->pak.tac, ctx->key->key, ctx->key->len);
	}

	int version_ok = 0;
	switch (ctx->hdr.tac.type) {
	case TAC_PLUS_AUTHEN:
	    bogus = authen_pak_looks_bogus(ctx);
	    version_ok = ctx->in->pak.tac.version == TAC_PLUS_VER_DEFAULT || ctx->in->pak.tac.version == TAC_PLUS_VER_ONE;
	    break;
	case TAC_PLUS_AUTHOR:
	    bogus = author_pak_looks_bogus(ctx);
	    version_ok = ctx->in->pak.tac.version == TAC_PLUS_VER_DEFAULT || (session->ctx->host->bug_compatibility & CLIENT_BUG_BAD_VERSION);
	    break;
	case TAC_PLUS_ACCT:
	    bogus = accounting_pak_looks_bogus(ctx);
	    version_ok = ctx->in->pak.tac.version == TAC_PLUS_VER_DEFAULT || (session->ctx->host->bug_compatibility & CLIENT_BUG_BAD_VERSION);
	    break;
	default:
	    // Unknown header type, there's no gain in checking secondary keys.
	    ;
	}

	if (bogus && !ctx->unencrypted_flag && ((more_keys = ctx->key && !ctx->key_fixed && ctx->key->next)))
	    continue;

	// No key of the device decodes the packet. ${hint} of the CONN-STOP record.
	if (bogus && !ctx->unencrypted_flag && ctx->key)
	    ctx->hint = "key mismatch";

#ifdef WITH_SSL
	if (ctx->plain_on_tls_listener && !ctx->tls && !bogus && version_ok)
	    warn_plain_on_tls_listener(ctx, "TACACS+");
#endif

	if ((common_data.debug | ctx->debug) & DEBUG_PACKET_FLAG)
	    dump_nas_pak(session, bogus);

	switch (ctx->hdr.tac.type) {

	case TAC_PLUS_AUTHEN:
	    if (!bogus && version_ok)
		authen(session, &ctx->in->pak.tac);
	    else
		send_authen_error(session, "%s", msg);
	    break;

	case TAC_PLUS_AUTHOR:
	    if (!bogus && version_ok)
		author(session, &ctx->in->pak.tac);
	    else
		send_author_reply(session, TAC_PLUS_AUTHOR_STATUS_ERROR, msg, NULL, 0, NULL);
	    break;

	case TAC_PLUS_ACCT:
	    if (!bogus && version_ok)
		accounting(session, &ctx->in->pak.tac);
	    else
		send_acct_reply(session, TAC_PLUS_ACCT_STATUS_ERROR, msg, NULL);
	    break;

	default:
	    report(session, LOG_ERR, ~0, "%s: %s", ctx->device_addr_ascii.txt, msg);
	    cleanup_session(session, 0);
	}
    } while (more_keys);

    if (ctx->key && ctx->key->warn && !ctx->key_fixed && (ctx->key->warn <= io_now.tv_sec))
	report(NULL, LOG_INFO_KEY, ~0, "%s uses deprecated key (line %d)", ctx->device_addr_ascii.txt, ctx->key->line);

    ctx->key_fixed = BISTATE_YES;
    if (detached)
	ctx->in = NULL;
    else
	free_in(ctx);
    ctx->hdroff = 0;
}

static int rad_check_failed(struct context *ctx, rad_pak_hdr *pak, int *message_authenticator_seen)
{
    u_char *p = RADIUS_DATA(pak);
    u_char *e = p + RADIUS_DATA_LEN(pak);
// Consistency check: Do the attribute lengths sum up exactly?
    u_char *message_authenticator = NULL;
    int eap_message = 0;
    while (p < e) {
	if (p + 1 == e || p[1] < 2)
	    break;
	if (p[0] == RADIUS_A_VENDOR_SPECIFIC) {
	    if (p[1] < 6 || p + p[1] > e)
		break;
	    // RFC 2865 5.26: ignore the content of a VSA without a vendor dictionary.
	    struct rad_dict *dict = rad_dict_lookup_by_id(get_uint(p + 2, 4));
	    if (dict) {
		u_char *pv = p + 6;
		u_char *ev = p + p[1];
		u_int type;
		u_char *val;
		size_t val_len;
		while (!rad_vsa_next(dict, &pv, ev, &type, &val, &val_len));
		if (pv != ev)
		    break;
	    }
	} else if (p[0] == RADIUS_A_MESSAGE_AUTHENTICATOR && p[1] == 18) {
	    message_authenticator = p + 2;
	} else if (p[0] == RADIUS_A_EAP_MESSAGE) {
	    eap_message = 1;
	}
	p += p[1];
    }

    if (p != e) {
	ctx->reset_tcp = BISTATE_YES;
	cleanup(ctx, -1);
	return -1;
    }

    // RFC 2866 section 3 defines the Request Authenticator of an
    // Accounting-Request as
    // MD5(Code + Identifier + Length + 16 zero octets + Attributes + Secret).
    // A request that does not verify against any configured RADIUS key is not
    // authentic and is discarded without a reply, as for a
    // Message-Authenticator mismatch. Not applicable to RADIUS/1.1 and (D)TLS.
    if ((ctx->radius_1_1 == BISTATE_NO) && (pak->code == RADIUS_CODE_ACCOUNTING_REQUEST)
#ifdef WITH_SSL
	&& !ctx->tls
#endif
	) {
	static const u_char zero[16] = { 0 };
	struct tac_key *k;
	for (k = ctx->host->radius_key; k; k = k->next) {
	    u_char digest[MD5_LEN];
	    struct iovec iov[4] = {
		{.iov_base = pak,.iov_len = 4 },
		{.iov_base = (void *) zero,.iov_len = 16 },
		{.iov_base = RADIUS_DATA(pak),.iov_len = RADIUS_DATA_LEN(pak) },
		{.iov_base = k->key,.iov_len = k->len }
	    };
	    md5v(digest, MD5_LEN, iov, 4);
	    if (!memcmp_const_time(digest, pak->authenticator, 16))
		break;
	}
	if (!k) {
	    report(NULL, LOG_INFO_KEY, ~0, "%s: Accounting-Request authenticator does not match any radius key", ctx->device_addr_ascii.txt);
	    ctx->reset_tcp = BISTATE_YES;
	    cleanup(ctx, -1);
	    return -1;
	}
	if (k->warn && (k->warn <= io_now.tv_sec))
	    report(NULL, LOG_INFO_KEY, ~0, "%s uses deprecated radius key (line %d)", ctx->device_addr_ascii.txt, k->line);
	ctx->key = k;
	ctx->key_fixed = BISTATE_YES;
    }
// The Message-Authenticator attribute is mandatory for RADIUS BLAST mitigation (but optional with TLS/DTLS)
    int message_authenticator_required = ctx->aaa_protocol != S_radius_dtls && ctx->aaa_protocol != S_radius_tls &&
	(pak->code == RADIUS_CODE_ACCESS_REQUEST || pak->code == RADIUS_CODE_ACCESS_ACCEPT || pak->code == RADIUS_CODE_ACCESS_REJECT
	 || pak->code == RADIUS_CODE_ACCESS_CHALLENGE);
    /* RFC 3579 3.2: an Access-Request carrying EAP-Message needs a valid
       Message-Authenticator on UDP/TCP regardless of bug compatibility. */
    int eap_message_required = eap_message && ctx->aaa_protocol != S_radius_dtls && ctx->aaa_protocol != S_radius_tls;
    if ((ctx->radius_1_1 == BISTATE_NO) && !message_authenticator &&
	(eap_message_required ||
	 (message_authenticator_required && !(ctx->host->bug_compatibility & CLIENT_BUG_NO_MESSAGE_AUTHENTICATOR)))) {
	report(NULL, LOG_INFO_CONN, ~0, "%s did not set Message-Authenticator attribute", ctx->device_addr_ascii.txt);
	ctx->reset_tcp = BISTATE_YES;
	cleanup(ctx, -1);
	return -1;
    }
// Packet looks sane, check message authentiator, if present
    if ((ctx->radius_1_1 == BISTATE_NO) && message_authenticator) {
	// The Request Authenticator of an Accounting-Request is computed after the Message-Authenticator, over 16 zero octets.
	int zero_authenticator = (pak->code == RADIUS_CODE_ACCOUNTING_REQUEST);
	u_char authenticator_original[16];
	memcpy(authenticator_original, pak->authenticator, 16);
	while (ctx->key) {
	    u_char ma_original[16];
	    u_char ma_calculated[16];
	    memcpy(ma_original, message_authenticator, 16);
	    memset(message_authenticator, 0, 16);
	    if (zero_authenticator)
		memset(pak->authenticator, 0, 16);
	    struct iovec iov = {.iov_base = &ctx->in->pak.uchar,.iov_len = ntohs(ctx->in->pak.rad.length) };
	    hmac_md5v(ma_calculated, sizeof(ma_calculated), ctx->key->key, ctx->key->len, &iov, 1);
	    memcpy(message_authenticator, ma_original, 16);
	    memcpy(pak->authenticator, authenticator_original, 16);
	    if (!memcmp_const_time(ma_original, ma_calculated, 16)) {
		*message_authenticator_seen = -1;
		if (ctx->key->warn && (ctx->key->warn <= io_now.tv_sec))
		    report(NULL, LOG_INFO_KEY, ~0, "%s uses deprecated radius key (line %d)", ctx->device_addr_ascii.txt, ctx->key->line);
		ctx->key_fixed = BISTATE_YES;
		return 0;
	    }
	    // an Accounting-Request: the Request Authenticator (or the TLS/DTLS connection) selected the one key
	    if (pak->code == RADIUS_CODE_ACCOUNTING_REQUEST)
		break;
	    // Check for key change within existing connection. This is unlikely to happen, and won't happen for (D)TLS.
	    if (
#ifdef WITH_SSL
		   !ctx->tls &&
#endif
		   ctx->key_fixed && ctx->host->radius_key && ctx->host->radius_key->next) {
		ctx->key_fixed = BISTATE_NO;
		ctx->key = ctx->host->radius_key;
	    } else
		ctx->key = ctx->key->next;
	}
	report(NULL, LOG_INFO_KEY, ~0, "%s uses unknown radius key", ctx->device_addr_ascii.txt);
	ctx->reset_tcp = BISTATE_YES;
	cleanup(ctx, -1);
	return -1;
    }
    return 0;
}

static void rad_set_fields(tac_session *session)
{
    session->radius_data->key = session->ctx->key;
    session->radius_data->key_fixed = session->ctx->key_fixed;
    session->radius_data->device_dns_name = session->ctx->device_dns_name;
    session->radius_data->device_addr_ascii = session->ctx->device_addr_ascii;
    rad_get(session->radius_data->pak_in, session->mem, -1, RADIUS_A_USER_NAME, S_string_keyword, &session->username.txt, &session->username.len);
    // MAVIS and the cache use the name before a NUL
    str_set(&session->username, session->username.txt, session->username.len);
    // RFC 2865 5.1: a User-Name has at least one octet; an empty name is as a missing one
    if (!session->username.len)
	session->username.txt = NULL;

    // these end at a NUL too, so that each condition, log and address sees the same text; empty is missing
    if (!rad_get
	(session->radius_data->pak_in, session->mem, -1, RADIUS_A_CALLING_STATION_ID, S_string_keyword, &session->nac_addr_ascii.txt,
	 &session->nac_addr_ascii.len)) {
	str_set(&session->nac_addr_ascii, session->nac_addr_ascii.txt, session->nac_addr_ascii.len);
	if (session->nac_addr_ascii.len)
	    session->nac_addr_valid = v6_ptoh(&session->nac_address, NULL, session->nac_addr_ascii.txt) ? 0 : 1;
	else
	    session->nac_addr_ascii.txt = NULL;
    }

    if (!rad_get(session->radius_data->pak_in, session->mem, -1, RADIUS_A_NAS_PORT_ID, S_string_keyword, &session->port.txt, &session->port.len)
	&& !str_set(&session->port, session->port.txt, session->port.len)->len)
	session->port.txt = NULL;
    if (!session->port.txt) {
	u_int port_id = 0;
	if (!rad_get(session->radius_data->pak_in, session->mem, -1, RADIUS_A_NAS_PORT, S_integer, &port_id, NULL)) {
	    char port[80];
	    snprintf(port, sizeof(port), "%u", port_id);
	    str_set(&session->port, mem_strdup(session->mem, port), 0);
	}
    }

    session->service_type = -1;
    size_t service_type_len = sizeof(session->service_type);
    if (!rad_get(session->radius_data->pak_in, session->mem, -1, RADIUS_A_SERVICE_TYPE, S_integer, &session->service_type, &service_type_len))
	rad_dict_get_val(-1, RADIUS_A_SERVICE_TYPE, session->service_type, &session->service.txt, &session->service.len);

    session->radius_data->device_addr = session->ctx->device_addr;

    if (!rad_get
	(session->radius_data->pak_in, session->mem, -1, RADIUS_A_NAS_IP_ADDRESS, S_ipv4addr, ((char *) &session->radius_data->device_addr) + 12, NULL)) {
	uint32_t *u32 = (uint32_t *) & session->radius_data->device_addr;
	u32[0] = 0;
	u32[1] = 0;
	u32[2] = 0xffff;
	u32[3] = ntohl(u32[3]);
    } else if (!rad_get(session->radius_data->pak_in, session->mem, -1, RADIUS_A_NAS_IPV6_ADDRESS, S_ipv4addr, &session->radius_data->device_addr, NULL)) {
	uint32_t *u32 = (uint32_t *) & session->radius_data->device_addr;
	for (int i = 0; i < 4; i++)
	    u32[i] = ntohl(u32[i]);
    }

    if (memcmp(&session->radius_data->device_addr, &session->ctx->device_addr, sizeof(session->ctx->device_addr))) {
	radixtree_t *rxt = lookup_hosttree(session->ctx->realm);
	if (rxt) {
	    struct in6_addr agg_addr = session->radius_data->device_addr;
	    check_aggregate(session->ctx->realm, &agg_addr, S_device);
	    tac_host *h = radix_lookup(rxt, &agg_addr, NULL);
	    if (h) {
		complete_host(h);
		session->host = h;
	    }
	}
	str_set(&session->radius_data->device_dns_name, NULL, 0);
	sockaddr_union su;
	if (!su_htop(&su, &session->radius_data->device_addr, AF_INET) || !su_htop(&su, &session->radius_data->device_addr, AF_INET6)) {
	    char buf[256];
	    str_set(&session->radius_data->device_addr_ascii, mem_strdup(session->mem, su_ntoa(&su, buf, sizeof(buf)) ? buf : NULL), 0);
	}
    }
}

#ifdef WITH_SSL
/*
 * Hand an Access-Request carrying EAP-Message to eap.c. EAP is a multi-packet
 * exchange, so the (code, identifier) retransmission shortcut in rad_read()
 * must not apply. A stale session with the same session id is removed before
 * the new one is created. Returns 1 once ctx->in has been detached into the
 * session's memory pool; on 0 the caller still owns ctx->in.
 */
static int rad_eap_read(struct context *ctx, rad_pak_hdr *pak)
{
    tac_session *old = RB_lookup_session(ctx->sessions,
					 ctx->radius_1_1 ? pak->token : RAD_PAK_SESSIONID(pak));
    if (old && old->mavis_pending)
	return 0;// a retransmission while MAVIS answers: the answer completes the first request

    if (old)
	/* Remove the stale session, but do not let cleanup_session() free the
	   context: we still need ctx->in and ctx below to build the new
	   session. */
	cleanup_session(old, 0);

    tac_session *session = new_session(ctx, NULL, pak);

    attach_in(session, ctx);
    ctx->in = NULL;

    session->radius_data = mem_alloc(session->mem, sizeof(struct radius_data));
    session->radius_data->pak_in = pak;
    rad_set_fields(session);

    eap_radius_request(session);
    return 1;
}
#endif				/* WITH_SSL */

// a datagram from spawnd that rad_read() did not read yet
static int inject_pending(struct context *ctx)
{
    return ctx->inject_buf && ctx->inject_buf->len > ctx->inject_buf->off;
}

static int rad_request_code(u_char code)
{
    return code == RADIUS_CODE_ACCESS_REQUEST || code == RADIUS_CODE_ACCOUNTING_REQUEST || code == RADIUS_CODE_STATUS_SERVER;
}

// the Length of the RADIUS request in a datagram, or 0; the octets after Length are padding (RFC 2865 3)
size_t rad_datagram_request(const u_char *buf, size_t len)
{
    if (len < RADIUS_HDR_SIZE || !rad_request_code(buf[0]))
	return 0;
    size_t length = (size_t) buf[2] << 8 | buf[3];
    return (length < RADIUS_HDR_SIZE || length > len || length > RADIUS_MAX_PACKET) ? 0 : length;
}

// RADIUS over UDP: one datagram is one packet. 0 if ctx->in holds it.
static int rad_read_datagram(struct context *ctx)
{
    u_char buf[INJECT_BUF_SIZE];
    size_t off = ctx->hdroff;	// tac_read() can have read the start of the first datagram
    memcpy(buf, &ctx->hdr, off);
    enum io_status status = io_status_ok;
    ssize_t len = recv_inject_datagram(ctx, buf + off, sizeof(buf) - off, &status);
    if (check_status(ctx, status))
	return -1;
    ctx->hdroff = 0;
    size_t length = rad_datagram_request(buf, off + (size_t) len);
    if (!length) {
	if (inject_pending(ctx))	// no event of the socket comes for the next datagram from spawnd
	    io_sched_add(ctx->io, ctx, (void *) rad_read, 0, 0);
	return -1;
    }
    memcpy(&ctx->hdr, buf, RADIUS_HDR_SIZE);
    ctx->hdroff = RADIUS_HDR_SIZE;
    ctx->pak_start = io_now.tv_sec;
    ctx->in = mem_alloc(ctx->mem, sizeof(tac_pak) + length - RADIUS_HDR_SIZE);
    ctx->in->offset = ctx->in->length = length;
    memcpy(&ctx->in->pak.rad, buf, length);
    return 0;
}

void rad_read(struct context *ctx, int cur)
{
    ssize_t len;

    if (cur < 0) {		// from the io_sched_add() below; an event of the socket can have read the datagram first
	io_sched_del(ctx->io, ctx, (void *) rad_read);
	if (!inject_pending(ctx))
	    return;
    }

    ctx->last_io = io_now.tv_sec;
    context_lru_append(ctx);

    if (ctx->udp
#ifdef WITH_SSL
	&& !ctx->tls
#endif
	) {
	if (rad_read_datagram(ctx))
	    return;
    } else {
	if (ctx->hdroff != RADIUS_HDR_SIZE) {
	    enum io_status status = io_status_ok;
#ifdef WITH_SSL
	    update_bio(ctx);
	    if (ctx->tls)
		len = io_SSL_read_ex(ctx->tls, &ctx->hdr.uchar + ctx->hdroff, RADIUS_HDR_SIZE - ctx->hdroff, ctx->io, cur, (void *) rad_read, &status);
	    else
#endif
		len = recv_inject(ctx, &ctx->hdr.uchar + ctx->hdroff, RADIUS_HDR_SIZE - ctx->hdroff, 0, &status);

	    if (check_status(ctx, status))
		return;

	    if (!ctx->hdroff)
		ctx->pak_start = io_now.tv_sec;
	    ctx->hdroff += len;
	    if (ctx->hdroff != RADIUS_HDR_SIZE)
		return;
	}

	if (!rad_request_code(ctx->hdr.rad.code)) {
	    cleanup(ctx, cur);
	    return;
	}

	int data_len = RADIUS_DATA_LEN(&ctx->hdr.rad);
	if (data_len < 0 || (data_len > (int) (0xffff - RADIUS_HDR_SIZE))) {
	    //report(NULL, LOG_ERR, ~0, "%s: Illegal data size: %u", ctx->device_addr_ascii.txt, data_len);
	    cleanup(ctx, cur);
	    return;
	}

	if (!ctx->in) {
	    ctx->in = mem_alloc(ctx->mem, sizeof(tac_pak) + data_len);
	    ctx->in->offset = RADIUS_HDR_SIZE;
	    ctx->in->length = RADIUS_HDR_SIZE + data_len;
	    memcpy(&ctx->in->pak.rad, &ctx->hdr, RADIUS_HDR_SIZE);
	}
	enum io_status status = io_status_ok;
#ifdef WITH_SSL
	update_bio(ctx);
	if (ctx->tls)
	    len = io_SSL_read_ex(ctx->tls, &ctx->in->pak.uchar + ctx->in->offset, ctx->in->length - ctx->in->offset, ctx->io, cur, (void *) rad_read, &status);
	else
#endif
	    len = recv_inject(ctx, &ctx->in->pak.uchar + ctx->in->offset, ctx->in->length - ctx->in->offset, 0, &status);

	if (check_status(ctx, status))
	    return;

	ctx->in->offset += len;
	if (ctx->in->offset != ctx->in->length)
	    return;
    }

    rad_pak_hdr *pak = &ctx->in->pak.rad;

    // the next datagram from spawnd: no event of the socket comes for it; cleanup() drops this timer
    if (inject_pending(ctx))
	io_sched_add(ctx->io, ctx, (void *) rad_read, 0, 0);

#ifdef WITH_SSL
    if (ctx->udp_drain && (ctx->eap_hold_until < io_now.tv_sec || !(pak->code == RADIUS_CODE_ACCESS_REQUEST && eap_has_message(pak)))) {	// retiring: the client sends it again to a new worker
	free_in(ctx);
	ctx->hdroff = 0;
	return;
    }
#endif

    int message_authenticator_seen = 0;
    if (rad_check_failed(ctx, &ctx->in->pak.rad, &message_authenticator_seen))
	return;
#ifdef WITH_SSL
    if (ctx->plain_on_tls_listener && !ctx->tls)
	warn_plain_on_tls_listener(ctx, "RADIUS");
#endif

    if (ctx->lru_room_due) {
	ctx->lru_room_due = BISTATE_NO;
	users_make_room(ctx);	// rad_read() appended ctx to the LRU list already
    }

#ifdef WITH_SSL
    if (pak->code == RADIUS_CODE_ACCESS_REQUEST &&
	ctx->realm->eap == TRISTATE_YES && eap_has_message(pak)) {
	/* rad_eap_read() detaches ctx->in into the session's memory pool and
	   eap_radius_request() may send a reply, so on success it can free ctx
	   (full output queue). Reset the header state before the call and do
	   not touch ctx afterwards. */
	ctx->hdroff = 0;
	if (!rad_eap_read(ctx, pak))
	    free_in(ctx);
	return;
    }
#endif

    tac_session *session = RB_lookup_session(ctx->sessions, ctx->radius_1_1 ? ctx->hdr.rad.token : RAD_PAK_SESSIONID(&ctx->hdr.rad));

    if (session) {
	// Currently, there's no support for multi-packet exchanges, so this is most likely
	// a retransmission. This shouldn't happen for RADSEC/TCP.
	free_in(ctx);
	ctx->hdroff = 0;
	return;
    }
    session = new_session(ctx, NULL, &ctx->hdr.rad);
    attach_in(session, ctx);
    /* The packet now belongs to session->mem; clear the context's pointer
       and reset the header state before the dispatch below. The dispatch may
       clean up the context (full output queue), so nothing in ctx may be
       touched after it returns. */
    ctx->in = NULL;
    ctx->hdroff = 0;

    if ((common_data.debug | ctx->debug) & DEBUG_PACKET_FLAG)
	dump_rad_pak(session, pak);

    if (!session->radius_data) {
	session->radius_data = mem_alloc(session->mem, sizeof(struct radius_data));
	session->radius_data->pak_in = pak;
	rad_set_fields(session);
	session->radius_data->message_authenticator_seen = message_authenticator_seen;
    }

    switch (pak->code) {
    case RADIUS_CODE_ACCESS_REQUEST:
	rad_authen(session);
	break;
    case RADIUS_CODE_ACCOUNTING_REQUEST:
	rad_acct(session);
	break;
    case RADIUS_CODE_STATUS_SERVER:
	if (ctx->rad_acct)
	    rad_send_acct_reply(session);
	else
	    rad_send_authen_reply(session, RADIUS_CODE_ACCESS_ACCEPT, NULL);
	break;
    default:
	report(session, LOG_ERR, ~0, "%s: code %d is unsupported", ctx->device_addr_ascii.txt, pak->code);
	if (
#ifdef WITH_SSL
	       ctx->tls ||
#endif
	       !ctx->udp)
	    rad_send_error(session, RADIUS_V_ERROR_CAUSE_UNSUPPORTED_SERVICE);
	else
	    cleanup_session(session, 0);
    }
}

static ssize_t write_ex(int fd, const void *buf, size_t count, enum io_status *status)
{
    ssize_t len = Write(fd, buf, count);
    if (len == 0)
	*status = io_status_close;
    else if (len < 0) {
	if (errno == EAGAIN || errno == EWOULDBLOCK) {
	    len = 0;
	    *status = io_status_retry;
	} else
	    *status = io_status_error;
    } else
	*status = io_status_ok;
    return len;
}

// "single-connection may-close = yes": no request of the context is open, queued or held by EAP
static int may_close(struct context *ctx)
{
    return ctx->host->cleanup_when_idle == TRISTATE_YES && !inject_pending(ctx) && !RB_first(ctx->sessions)
	&& (!ctx->single_connection_flag || (die_when_idle && !RB_first(ctx->shellctxcache)))
	&& ctx->eap_hold_until < io_now.tv_sec;
}

void tac_write(struct context *ctx, int cur)
{
    ctx->last_io = io_now.tv_sec;
    context_lru_append(ctx);
    while (ctx->out) {
	ssize_t len;
	enum io_status status = io_status_ok;
#ifdef WITH_SSL
	if (ctx->tls)
	    len =
		io_SSL_write_ex(ctx->tls, &ctx->out->pak.uchar + ctx->out->offset, ctx->out->length - ctx->out->offset, ctx->io, cur, (void *) tac_write,
				&status);
	else
#endif
	    len = write_ex(cur, &ctx->out->pak.uchar + ctx->out->offset, ctx->out->length - ctx->out->offset, &status);

	if (check_status(ctx, status))
	    return;

	ctx->out->offset += len;
	if (ctx->out->offset == ctx->out->length) {
	    tac_pak *n = ctx->out->next;
	    mem_free(ctx->mem, &ctx->out);
	    ctx->out = n;
	    ctx->out_count--;
	}
    }
    io_clr_o(ctx->io, cur);

    if (!ctx->delayed && ((ctx->dying && !(ctx->udp_drain && RB_first(ctx->sessions)))	// a request still waits for its reply
			  || (ctx->close_when_idle && may_close(ctx))))
	cleanup(ctx, cur);
}

static tac_session *new_session(struct context *ctx, tac_pak_hdr *tac_hdr, rad_pak_hdr *radhdr)
{
    tac_session *session = mem_alloc(ctx->mem, sizeof(tac_session));
    session->ctx = ctx;
    session->host = ctx->host;
    session->debug = ctx->debug;
    session->mem = mem_create(M_LIST);
    if (tac_hdr) {
	session->version = tac_hdr->version;
	session->session_id = tac_hdr->session_id;
	session->type = &types[tac_hdr->type & 3];
    } else {
	session->session_id = ctx->radius_1_1 ? radhdr->token : RAD_PAK_SESSIONID(radhdr);
	if (radhdr->code == RADIUS_CODE_ACCESS_REQUEST) {
	    session->type = &types[1];
	} else if (radhdr->code == RADIUS_CODE_ACCOUNTING_REQUEST) {
	    session->type = &types[3];
	} else if (radhdr->code == RADIUS_CODE_STATUS_SERVER) {
	    session->type = &types[4];
	}
    }
    session->seq_no = 1;
    session->session_timeout = io_now.tv_sec + ctx->host->session_timeout;
    session->password_expiry = -1;
    RB_insert(ctx->sessions, session);

    if ((ctx->host->single_connection == TRISTATE_YES) && !ctx->single_connection_flag) {
	if (ctx->single_connection_test)
	    ctx->single_connection_flag = 1;
	else
	    ctx->single_connection_test = 1;
    }

    if (session->ctx->realm->mavis_userdb != TRISTATE_YES)
	session->flag_mavis_info = 1;

    if (!(common_data.debug & DEBUG_TACTRACE_FLAG))
	report_escaped(session, LOG_DEBUG, DEBUG_PACKET_FLAG, "%sNew %s session%s", common_data.font_blue, codestring[tac_hdr ? S_tacacs : S_radius].txt,
		       common_data.font_plain);

    return session;
}

// Take the session out of its event sources: timers, the reverse lookup, the MAVIS request. Safe to call again.
void session_detach(tac_session *session)
{
    struct context *ctx = session->ctx;

    io_sched_drop(ctx->io, session);
#ifdef WITH_DNS
    if (session->revmap_pending) {
	tac_realm *r = ctx->realm;
	while (r && !r->idc)
	    r = r->parent;
	if (r)
	    io_dns_cancel(r->idc, session);
	if (session->revmap_timedout)	// retry in 10 seconds
	    add_revmap(ctx->realm, &session->nac_address, NULL, 10, 1);
	session->revmap_pending = 0;
    }
#endif
    if (session->mavis_pending) {
#ifdef WITH_SSL
	eap_authorize_cancel(session);
#endif
	mavis_session_cancel(session);
	session->mavis_pending = 0;
    }
}

void cleanup_session(tac_session *session, int may_clean_ctx)
{
    struct context *ctx = session->ctx;

    session_detach(session);

    release_session_users(session);

    tac_session s = {.session_id = session->session_id };
    RB_search_and_delete(ctx->sessions, &s);

    if (session->password)
	cleanse_string(session->password);
    if (session->password_new)
	cleanse_string(session->password_new);
    mem_destroy(session->mem);
    mem_free(ctx->mem, &session);
    if (may_clean_ctx && may_close(ctx)) {
	if (ctx->out || ctx->delayed)	// pending output
	    ctx->close_when_idle = 1;
	else
	    cleanup(ctx, ctx->sock);
    }
}

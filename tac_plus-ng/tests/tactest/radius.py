# Copyright (C) 2026 TaranacLabs
# All rights reserved.
#
# Redistribution and use in source and binary forms, with or without
# modification, are permitted provided that the following conditions
# are met:
#
# 1. Redistributions of source code must retain the above copyright
#    notice, this list of conditions and the following disclaimer.
#
# 2. Redistributions in binary form must reproduce the above copyright
#    notice, this list of conditions and the following disclaimer in
#    the documentation and/or other materials provided with the
#    distribution.
#
# THIS SOFTWARE IS PROVIDED ``AS IS'' AND ANY EXPRESSED OR IMPLIED
# WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF
# MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.
# IN NO EVENT SHALL ITS AUTHOR BE LIABLE FOR ANY DIRECT, INDIRECT,
# INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING,
# BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
# LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
# CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT
# LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN
# ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
# POSSIBILITY OF SUCH DAMAGE.


"""Minimal RADIUS client (RFC 2865/2866, RADIUS/TCP RFC 6613, RADIUS/TLS RFC 6614, RADIUS/DTLS RFC 7360).

  Packet      code, identifier, authenticator and attributes as fields;
              encode() can override the length and the Message-Authenticator
  Client      UDP, TCP, TLS over TCP or a datagram socket-like object
              (tls.DtlsSocket): send_raw(), recv_raw() with a timeout,
              exchange() checks the Response Authenticator,
              access_request() with a PAP User-Password of arbitrary bytes,
              accounting_request()

EAP helpers (RFC 3748, RFC 5216, RFC 5281, RFC 3579): eap_packet(),
eap_tls_packet() and eap_ttls_packet() build EAP packets, eap_tls_ack() the
empty fragment ACK, eap_ttls_start() an EAP-Request/TTLS Start (type 21 and
one Flags byte, with the Version in its low three bits),
eap_attributes() splits an EAP packet into 253-byte EAP-Message attributes,
and eap_from_reply() concatenates them again.

Message-Authenticator (RFC 3579 3.2) is added on request;
reply_message_authenticator() checks the one in a reply. Over TLS the
shared secret is "radsec" (RFC 6614 2.3), over DTLS "radius/dtls" (RFC 7360 2.1).
"""

import hashlib
import hmac
import os
import socket
import struct

ACCESS_REQUEST = 1
ACCOUNTING_REQUEST = 4

CODES = {1: "Access-Request", 2: "Access-Accept", 3: "Access-Reject", 4: "Accounting-Request",
         5: "Accounting-Response", 11: "Access-Challenge", 12: "Status-Server", 13: "Status-Client"}

# attributes
USER_NAME = 1
USER_PASSWORD = 2
CHAP_PASSWORD = 3
FRAMED_IP_ADDRESS = 8
REPLY_MESSAGE = 18
STATE = 24
PROXY_STATE = 33
ACCT_STATUS_TYPE = 40
ACCT_SESSION_ID = 44
CHAP_CHALLENGE = 60
EAP_MESSAGE = 79
MESSAGE_AUTHENTICATOR = 80

# EAP (RFC 3748); EAP-TLS types and flags (RFC 5216 3.1/3.2)
EAP_REQUEST = 1
EAP_RESPONSE = 2
EAP_SUCCESS = 3
EAP_FAILURE = 4
EAP_TYPE_IDENTITY = 1
EAP_TYPE_NAK = 3
EAP_TYPE_TLS = 13
EAP_TLS_L = 0x80
EAP_TLS_M = 0x40
EAP_TLS_S = 0x20

# EAP-TTLS (RFC 5281 3.1): type 21, the same L/M/S bits, and Version 0 in
# the low three bits of the Flags byte.
EAP_TYPE_TTLS = 21
EAP_TTLS_L = 0x80
EAP_TTLS_M = 0x40
EAP_TTLS_S = 0x20
EAP_TTLS_VERSION = 0

# EAP-TTLS AVPs (RFC 5281 10.1): 4-octet code, flags, 3-octet length,
# optional Vendor-ID, data, zero padding to a 4-octet boundary.
AVP_USER_NAME = 1
AVP_USER_PASSWORD = 2
AVP_FLAG_V = 0x80
AVP_FLAG_M = 0x40
AVP_HDR_LEN = 8
AVP_VENDOR_LEN = 4
AVP_CODE_RADIUS_VENDOR_SPECIFIC = 26

HEADER_LEN = 20


def _b(value):
    if isinstance(value, bytes):
        return value
    return str(value).encode()


def encrypt_password(password, secret, authenticator):
    """RFC 2865 5.2: pad to 16 bytes, XOR with the MD5 chain. password is any bytes."""
    p = _b(password)
    if not p or len(p) % 16:
        p += b"\x00" * (16 - len(p) % 16)
    out, prev = b"", authenticator
    for i in range(0, len(p), 16):
        block = bytes(a ^ b for a, b in zip(p[i:i + 16], hashlib.md5(_b(secret) + prev).digest()))
        out += block
        prev = block
    return out


class ProtocolError(Exception):
    """The server answered with something that is not a valid reply."""


class Packet:
    def __init__(self, code, identifier=None, authenticator=None, attributes=()):
        self.code = code
        self.identifier = os.urandom(1)[0] if identifier is None else identifier
        self.authenticator = authenticator if authenticator is not None else os.urandom(16)
        self.attributes = [(t, _b(v)) for t, v in attributes]

    def get(self, attr_type):
        """Values of every attribute of attr_type."""
        return [v for t, v in self.attributes if t == attr_type]

    @property
    def code_name(self):
        return CODES.get(self.code, str(self.code))

    def _attrs(self):
        out = b""
        for t, v in self.attributes:
            if len(v) > 253:
                raise ValueError("attribute %d longer than 253 bytes" % t)
            out += bytes([t, len(v) + 2]) + v
        return out

    def encode(self, secret=None, length=None, message_authenticator=False):
        """Serialize; message_authenticator adds an HMAC-MD5 over the packet (needs secret).

        message_authenticator may also be 16 bytes to send instead of the
        right value.
        """
        attrs = self._attrs()
        if message_authenticator:
            attrs += bytes([MESSAGE_AUTHENTICATOR, 18]) + bytes(16)
        real = HEADER_LEN + len(attrs)
        data = struct.pack("!BBH", self.code, self.identifier, real) + self.authenticator + attrs
        if isinstance(message_authenticator, bytes):
            data = data[:-16] + message_authenticator
        elif message_authenticator:
            # an Accounting-Request signs a zero Request Authenticator, which is computed after the Message-Authenticator
            signed = data[:4] + bytes(16) + data[20:] if self.code == ACCOUNTING_REQUEST else data
            mac = hmac.new(_b(secret), signed, hashlib.md5).digest()
            data = data[:-16] + mac
        if length is not None:
            data = data[:2] + struct.pack("!H", length) + data[4:]
        return data

    @classmethod
    def decode(cls, data):
        if len(data) < HEADER_LEN:
            raise ProtocolError("RADIUS packet too short (%d bytes)" % len(data))
        code, identifier, length = struct.unpack("!BBH", data[:4])
        if length != len(data):
            raise ProtocolError("RADIUS length field %d, packet has %d bytes" % (length, len(data)))
        pkt = cls(code, identifier, data[4:20], ())
        p = HEADER_LEN
        while p < length:
            if p + 2 > length or data[p + 1] < 2 or p + data[p + 1] > length:
                raise ProtocolError("malformed attribute at offset %d" % p)
            pkt.attributes.append((data[p], data[p + 2:p + data[p + 1]]))
            p += data[p + 1]
        pkt.raw = data
        return pkt

    def __repr__(self):
        return "Packet(%s, id=%d, attributes=%r)" % (self.code_name, self.identifier, self.attributes)


def eap_packet(code, identifier, eap_type=None, data=b""):
    """An EAP packet (RFC 3748 4): Success/Failure have no type byte."""
    if eap_type is None:
        return struct.pack("!BBH", code, identifier, 4)
    body = bytes([eap_type]) + data
    return struct.pack("!BBH", code, identifier, 4 + len(body)) + body


def eap_tls_packet(code, identifier, flags, data=b"", total=None):
    """EAP-TLS packet: type 13, flags byte, optional 4-byte total length."""
    body = bytes([EAP_TYPE_TLS, flags])
    if flags & EAP_TLS_L:
        body += struct.pack("!I", total if total is not None else len(data))
    body += data
    return struct.pack("!BBH", code, identifier, 4 + len(body)) + body


def eap_tls_ack(identifier):
    """Empty EAP-Response/EAP-TLS ACK: 6 bytes, flags=0."""
    return eap_tls_packet(EAP_RESPONSE, identifier, 0)


def eap_ttls_packet(code, identifier, flags, version=EAP_TTLS_VERSION, data=b"", total=None):
    """EAP-TTLS packet: type 21 and one Flags byte (Version in the low 3 bits).

    RFC 5281 3.1: L/M/S use the EAP-TLS bit values; the Version occupies
    the low three bits of the same Flags byte (TTLSv0 is 0). With L set,
    the four-octet TLS Message Length follows the Flags byte.
    """
    body = bytes([EAP_TYPE_TTLS, (flags & 0xE0) | (version & 0x07)])
    if flags & EAP_TTLS_L:
        body += struct.pack("!I", total if total is not None else len(data))
    body += data
    return struct.pack("!BBH", code, identifier, 4 + len(body)) + body


def eap_ttls_start(identifier):
    """EAP-Request/EAP-TTLS Start: type 21, S set, Version 0, no data (RFC 5281 3.1).

    Six bytes: the 4-byte EAP header, the type and the Flags byte.
    """
    return eap_ttls_packet(EAP_REQUEST, identifier, EAP_TTLS_S)


def eap_ttls_avp(code, data=b"", flags=0, vendor_id=None):
    """One EAP-TTLS AVP (RFC 5281 10.1).

    code is a RADIUS/Diameter AVP code; flags carries V/M. A Vendor-ID is
    required with V and forbidden without it. The 3-octet length includes
    the 8-octet header (12 with a Vendor-ID) but excludes the zero padding
    to a 4-octet boundary.
    """
    data = _b(data)
    if code == AVP_CODE_RADIUS_VENDOR_SPECIFIC:
        raise ValueError("RADIUS attribute 26 is not an EAP-TTLS AVP code")
    if flags & AVP_FLAG_V:
        if vendor_id is None:
            raise ValueError("the V flag requires a Vendor-ID")
    elif vendor_id is not None:
        raise ValueError("a Vendor-ID requires the V flag")
    hdr = AVP_HDR_LEN + (AVP_VENDOR_LEN if flags & AVP_FLAG_V else 0)
    length = hdr + len(data)
    if length > 0xffffff:
        raise ValueError("AVP length does not fit the 3-octet length field")
    out = struct.pack("!I", code) + bytes([flags & (AVP_FLAG_V | AVP_FLAG_M)]) + \
        length.to_bytes(3, "big")
    if flags & AVP_FLAG_V:
        out += struct.pack("!I", vendor_id)
    out += data
    return out + bytes((-length) % 4)


def eap_ttls_avps(*avps):
    """Concatenate encoded AVPs into a zero-or-more AVP sequence."""
    return b"".join(avps)


def eap_attributes(eap):
    """EAP-Message attributes, 253 bytes of value each, in order (RFC 3579 3.1)."""
    return [(EAP_MESSAGE, eap[i:i + 253]) for i in range(0, len(eap), 253)]


def eap_from_reply(reply):
    """The EAP packet in a reply: its EAP-Message values concatenated."""
    return b"".join(reply.get(EAP_MESSAGE))


def reply_message_authenticator(raw, request_authenticator, secret):
    """None if the reply has no Message-Authenticator, else whether it is right.

    RFC 3579 3.2: HMAC-MD5 over the reply with the Request Authenticator in
    place of the Response Authenticator and the attribute's value zeroed.
    """
    p, found = HEADER_LEN, None
    while p + 2 <= len(raw) and raw[p + 1] >= 2 and p + raw[p + 1] <= len(raw):
        if raw[p] == MESSAGE_AUTHENTICATOR and raw[p + 1] == 18:
            found = p + 2
        p += raw[p + 1]
    if found is None:
        return None
    data = raw[:4] + request_authenticator + raw[20:found] + bytes(16) + raw[found + 16:]
    return hmac.compare_digest(hmac.new(_b(secret), data, hashlib.md5).digest(), raw[found:found + 16])


class Client:
    """One UDP socket (or TCP connection with tcp=True) to the daemon. Usable as a context manager.

    tls: an ssl.SSLContext for RADIUS over TLS (implies tcp); the secret
    should then be "radsec". sock: a connected datagram socket-like object
    instead of a new UDP socket, e.g. tls.DtlsSocket. device binds the
    socket to a network device (SO_BINDTODEVICE, Linux), e.g. a VRF.
    """

    def __init__(self, addr, secret, timeout=5.0, source=None, tcp=False, tls=None, sock=None, device=None):
        host, port = addr[0], addr[1]
        family = socket.AF_INET6 if ":" in host else socket.AF_INET
        self.secret = _b(secret)
        self.timeout = timeout
        self.tcp = tcp or tls is not None
        if sock is not None:
            self.sock = sock
            self.sock.settimeout(timeout)
            return
        self.sock = socket.socket(family, socket.SOCK_STREAM if self.tcp else socket.SOCK_DGRAM)
        self.sock.settimeout(timeout)
        try:
            if device is not None:
                self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_BINDTODEVICE, device.encode())
            if source is not None:
                self.sock.bind((source, 0))
            self.sock.connect((host, port))
            if tls is not None:
                self.sock = tls.wrap_socket(self.sock, server_hostname=host)
        except Exception:
            self.sock.close()
            raise

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def close(self):
        self.sock.close()

    def send_raw(self, data):
        self.sock.sendall(data)

    def _exact(self, n):
        buf = b""
        while len(buf) < n:
            chunk = self.sock.recv(n - len(buf))
            if not chunk:
                raise ConnectionError("connection closed by the daemon after %d of %d bytes" % (len(buf), n))
            buf += chunk
        return buf

    def recv_raw(self):
        try:
            if not self.tcp:
                return self.sock.recv(65535)
            head = self._exact(4)
            return head + self._exact(struct.unpack("!H", head[2:4])[0] - 4)
        except socket.timeout:
            raise TimeoutError("no RADIUS reply from the daemon within %.1f s" % self.timeout)

    def exchange(self, request, message_authenticator=False):
        """Send request, return the reply after checking identifier and Response Authenticator.

        reply.message_authenticator: None (none in the reply), True or False (wrong).
        """
        self.send_raw(request.encode(self.secret, message_authenticator=message_authenticator))
        reply = Packet.decode(self.recv_raw())
        if reply.identifier != request.identifier:
            raise ProtocolError("reply identifier %d, request %d" % (reply.identifier, request.identifier))
        raw = reply.raw
        expected = hashlib.md5(raw[:4] + request.authenticator + raw[20:] + self.secret).digest()
        if expected != reply.authenticator:
            raise ProtocolError("wrong Response Authenticator -- wrong secret?")
        reply.message_authenticator = reply_message_authenticator(raw, request.authenticator, self.secret)
        return reply

    def access_request(self, user, password, attributes=(), message_authenticator=False):
        """Access-Request with a PAP User-Password; password may be any bytes, also not UTF-8."""
        req = Packet(ACCESS_REQUEST)
        req.attributes = [(USER_NAME, _b(user)),
                          (USER_PASSWORD, encrypt_password(password, self.secret, req.authenticator))]
        req.attributes += [(t, _b(v)) for t, v in attributes]
        return self.exchange(req, message_authenticator)

    def chap_request(self, user, password, ppp_id=1, message_authenticator=False):
        """Access-Request with CHAP (RFC 2865 5.3, 5.40): CHAP-Password is the id and MD5(id + secret + challenge)."""
        challenge = os.urandom(16)
        response = hashlib.md5(bytes([ppp_id]) + _b(password) + challenge).digest()
        req = Packet(ACCESS_REQUEST)
        req.attributes = [(USER_NAME, _b(user)), (CHAP_PASSWORD, bytes([ppp_id]) + response),
                          (CHAP_CHALLENGE, challenge)]
        return self.exchange(req, message_authenticator)

    def accounting_request(self, attributes, message_authenticator=False):
        """Accounting-Request; RFC 2866 3: the Request Authenticator is MD5(packet with 16 zero bytes + secret).

        message_authenticator may also be 16 bytes to send instead of the right value.
        """
        req = Packet(ACCOUNTING_REQUEST, authenticator=bytes(16), attributes=attributes)
        req.authenticator = hashlib.md5(req.encode(self.secret, message_authenticator=message_authenticator)
                                        + self.secret).digest()
        return self.exchange(req, message_authenticator)

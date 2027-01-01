# Copyright (C) 2026 United Data Technologies, Inc.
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


"""EAP over RADIUS: unit tests for the packet helpers in tactest.radius.

The end-to-end EAP-TLS conversations come later; these tests pin the wire
format (RFC 3748, RFC 5216 3.1/3.2, RFC 5281 3.1): EAP header lengths,
EAP-Message splitting at 253 bytes, State extraction, and the EAP-TLS and
EAP-TTLS flags (with the EAP-TTLS Version in the flags' low bits).
"""

import hashlib
import os
import pathlib
import re
import shlex
import shutil
import signal
import socket
import ssl
import struct
import subprocess
import threading


import tempfile
import time
import unittest

from tactest import (LINUX, SOURCE, DaemonTestCase, Stub, Syslog, features, needs_loopback_net, needs_syslog, needs_udp_diag,
                     radius, sample, syslog_outside, tls)
from tactest.daemon import parse_only, scratch_dir, udp_sockets
from tactest.failing_alloc import FailingAlloc
from test_mavis import Stub2
from test_report_escape import Terminal

needs_crypto = unittest.skipUnless("crypto" in features(),
                                   "MS-MPPE keys need a build with WITH_CRYPTO")

DICTIONARY = os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")

VENDOR_SPECIFIC = 26
VID_CISCO = 9
CISCO_AVPAIR = 1
VID_MICROSOFT = 311
MS_MPPE_ENCRYPTION_POLICY = 7
MS_MPPE_ENCRYPTION_TYPES = 8
MS_MPPE_SEND_KEY = 16
MS_MPPE_RECV_KEY = 17


def cisco_avpairs(packet):
    """Cisco-AVPair values (vendor 9, sub-type 1) in a RADIUS reply."""
    values = []
    for value in packet.get(VENDOR_SPECIFIC):
        if len(value) < 8 or struct.unpack("!I", value[:4])[0] != VID_CISCO:
            continue
        p = 4
        while p + 2 <= len(value):
            sub_type, sub_len = value[p], value[p + 1]
            if sub_len < 2 or p + sub_len > len(value):
                break
            if sub_type == CISCO_AVPAIR:
                values.append(value[p + 2:p + sub_len])
            p += sub_len
    return values


def mppe_vsa_values(packet, vendor_type):
    """Values of Microsoft vendor-specific attribute 311:vendor_type.

    The vendor value of MS-MPPE keys is salt (2 bytes) plus ciphertext; the
    policy/types values are a 4-byte integer.
    """
    values = []
    for value in packet.get(VENDOR_SPECIFIC):
        if len(value) < 6 or struct.unpack("!I", value[:4])[0] != VID_MICROSOFT:
            continue
        p = 4
        while p + 2 <= len(value):
            vtype, vlen = value[p], value[p + 1]
            if vlen < 2 or p + vlen > len(value):
                break
            if vtype == vendor_type:
                values.append(value[p + 2:p + vlen])
            p += vlen
    return values


def mppe_decrypt(value, secret, request_authenticator):
    """Decrypt an MS-MPPE key attribute (RFC 2548 2.4.2).

    value is salt (2 bytes, high bit set) plus ciphertext, a multiple of 16
    bytes. b(1) = MD5(secret + Request-Authenticator + salt),
    c(1) = p(1) xor b(1); b(i) = MD5(secret + c(i-1)). The first plaintext
    byte is the key length, followed by the key and zero padding.
    Returns (key, salt).
    """
    if len(value) < 18 or (len(value) - 2) % 16:
        raise ValueError("bad MS-MPPE value length %d" % len(value))
    salt = value[:2]
    if not salt[0] & 0x80:
        raise ValueError("MS-MPPE salt high bit not set")
    ciphertext = value[2:]
    plaintext = b""
    prev = request_authenticator + salt
    for i in range(0, len(ciphertext), 16):
        digest = hashlib.md5(secret + prev).digest()
        block = bytes(a ^ b for a, b in zip(ciphertext[i:i + 16], digest))
        plaintext += block
        prev = ciphertext[i:i + 16]
    key_len = plaintext[0]
    if key_len < 1 or key_len > len(plaintext) - 1:
        raise ValueError("bad MS-MPPE key length %d" % key_len)
    if any(plaintext[1 + key_len:]):
        raise ValueError("nonzero MS-MPPE padding")
    return plaintext[1:1 + key_len], salt


class EapPacket(unittest.TestCase):
    def test_packet_round_trip(self):
        """Code/Identifier/Length, the type byte, and the data in between."""
        data = radius.eap_packet(radius.EAP_RESPONSE, 7, radius.EAP_TYPE_IDENTITY, b"alice")
        code, identifier, length = struct.unpack("!BBH", data[:4])
        self.assertEqual((code, identifier, length), (radius.EAP_RESPONSE, 7, 10))
        self.assertEqual(data[4], radius.EAP_TYPE_IDENTITY)
        self.assertEqual(data[5:], b"alice")

    def test_success_and_failure_have_no_type(self):
        """EAP-Success/Failure are the 4-byte header alone (RFC 3748 4.2/4.3)."""
        for code in (radius.EAP_SUCCESS, radius.EAP_FAILURE):
            data = radius.eap_packet(code, 9)
            self.assertEqual(data, struct.pack("!BBH", code, 9, 4))

    def test_attributes_split_at_253_bytes(self):
        """EAP-Message values are at most 253 bytes, in order (RFC 3579 3.1)."""
        eap = bytes(range(256)) * 2        # 512 bytes
        attrs = radius.eap_attributes(eap)
        self.assertEqual([t for t, _ in attrs], [radius.EAP_MESSAGE] * 3)
        self.assertEqual([len(v) for _, v in attrs], [253, 253, 6])
        self.assertEqual(b"".join(v for _, v in attrs), eap)

    def test_exactly_253_bytes_is_one_attribute(self):
        attrs = radius.eap_attributes(b"x" * 253)
        self.assertEqual(len(attrs), 1)
        self.assertEqual(attrs[0], (radius.EAP_MESSAGE, b"x" * 253))

    def test_eap_from_reply_concatenates_attributes(self):
        """The values are concatenated in order to rebuild the EAP packet."""
        eap = bytes(range(200)) + bytes(range(56))
        packet = radius.Packet(11, attributes=radius.eap_attributes(eap))
        reply = radius.Packet.decode(packet.encode())
        self.assertEqual(radius.eap_from_reply(reply), eap)

    def test_state_extraction(self):
        """State is attribute 24 and survives a RADIUS round trip."""
        state = b"\x01\x02\x03\x04"
        packet = radius.Packet(11, attributes=[(radius.STATE, state)])
        reply = radius.Packet.decode(packet.encode())
        self.assertEqual(reply.get(radius.STATE), [state])
        self.assertEqual(radius.eap_from_reply(reply), b"")

    def test_tls_ack_is_six_bytes_with_flags_zero(self):
        """An empty EAP-Response/EAP-TLS ACK has the type and a zero flags byte."""
        ack = radius.eap_tls_ack(5)
        self.assertEqual(len(ack), 6)
        self.assertEqual(ack, struct.pack("!BBH", radius.EAP_RESPONSE, 5, 6) +
                         bytes([radius.EAP_TYPE_TLS, 0]))
        self.assertEqual(ack[5], 0)

    def test_tls_l_flag_carries_total_length(self):
        """L includes the 4-byte TLS Message Length (RFC 5216 3.1)."""
        data = b"\x16\x03\x03" + bytes(10)
        packet = radius.eap_tls_packet(radius.EAP_REQUEST, 1, radius.EAP_TLS_L | radius.EAP_TLS_M,
                                       data, total=1000)
        self.assertEqual(len(packet), 4 + 1 + 1 + 4 + len(data))
        self.assertEqual(packet[4], radius.EAP_TYPE_TLS)
        self.assertEqual(packet[5], radius.EAP_TLS_L | radius.EAP_TLS_M)
        self.assertEqual(struct.unpack("!I", packet[6:10])[0], 1000)
        self.assertEqual(packet[10:], data)

    def test_tls_l_flag_defaults_to_data_length(self):
        data = b"abc"
        packet = radius.eap_tls_packet(radius.EAP_REQUEST, 1, radius.EAP_TLS_L, data)
        self.assertEqual(struct.unpack("!I", packet[6:10])[0], len(data))

    def test_tls_reserved_bits_are_zero(self):
        """Generated packets use only L/M/S; the reserved bits stay zero."""
        start = radius.eap_tls_packet(radius.EAP_REQUEST, 1, radius.EAP_TLS_S)
        self.assertEqual(start[5], radius.EAP_TLS_S)
        self.assertEqual(start[5] & 0x1f, 0)
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 2, radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"x", total=1)
        self.assertEqual(first[5] & 0x1f, 0)
        ack = radius.eap_tls_ack(3)
        self.assertEqual(ack[5] & 0x3f, 0)

    def test_ttls_packet_round_trip(self):
        """Type 21, one Flags byte with Version in its low bits, then the data."""
        data = b"\x16\x03\x03" + bytes(5)
        packet = radius.eap_ttls_packet(radius.EAP_REQUEST, 3, radius.EAP_TTLS_S, data=data)
        code, identifier, length = struct.unpack("!BBH", packet[:4])
        self.assertEqual((code, identifier, length), (radius.EAP_REQUEST, 3, len(packet)))
        self.assertEqual(packet[4], radius.EAP_TYPE_TTLS)
        self.assertEqual(packet[5], radius.EAP_TTLS_S)
        self.assertEqual(packet[5] & 0x07, radius.EAP_TTLS_VERSION)
        self.assertEqual(packet[6:], data)

    def test_ttls_start_is_six_bytes_with_s_and_version_zero(self):
        """EAP-Request/TTLS Start: the header, type 21 and one Flags byte."""
        start = radius.eap_ttls_start(1)
        self.assertEqual(len(start), 6)
        self.assertEqual(start, struct.pack("!BBH", radius.EAP_REQUEST, 1, 6) +
                         bytes([radius.EAP_TYPE_TTLS, radius.EAP_TTLS_S]))

    def test_ttls_l_flag_carries_total_length(self):
        """L puts the 4-byte TLS Message Length immediately after Flags."""
        data = b"x" * 10
        packet = radius.eap_ttls_packet(radius.EAP_RESPONSE, 2, radius.EAP_TTLS_L | radius.EAP_TTLS_M,
                                        data=data, total=1000)
        self.assertEqual(len(packet), 4 + 1 + 1 + 4 + len(data))
        self.assertEqual(struct.unpack("!I", packet[6:10])[0], 1000)
        self.assertEqual(packet[10:], data)

    def test_ttls_reserved_bits_are_zero(self):
        """Generated TTLS packets use only L/M/S; reserved bits 0x18 stay zero."""
        self.assertEqual(radius.eap_ttls_start(1)[5] & 0x18, 0)
        first = radius.eap_ttls_packet(radius.EAP_REQUEST, 2,
                                       radius.EAP_TTLS_L | radius.EAP_TTLS_M, data=b"x", total=1)
        self.assertEqual(first[5] & 0x18, 0)


EAP_STATE_LEN = 16
EAP_INVALID_LIMIT = 5
# Fragment size of the test peer's own (client) flights. The server's limit
# is EAP_DEFAULT_MTU, lowered by Framed-MTU (minus the four bytes of 802.1X
# overhead when NAS-Port-Type is Wireless-802.11).
PEER_FRAGMENT = 3000
# Fragment size of the EAP-TTLS peer helper (same limit, separate name used
# by the TTLS tests).
EAP_MAX_FRAGMENT = 3000
EAP_DEFAULT_MTU = 1024
FRAMED_MTU = 12
NAS_PORT_TYPE = 61
NAS_PORT_TYPE_ETHERNET = 15
NAS_PORT_TYPE_IEEE_802_11 = 19


def eap_parse_hdr(eap):
    """Reference model of eap_parse_hdr() in eap.c (RFC 3748, RFC 5216 3.1/3.2,
    RFC 5281 3.1).

    Returns code/identifier/length/type/flags/version/data. Raises ValueError
    for a header shorter than 4 bytes, a declared length below 4 or beyond
    the buffer, a missing type/flags byte, the S bit in an EAP-Response, an
    EAP-TLS packet with L set but without the 4-byte TLS Message Length, an
    EAP-TLS packet with M set but no TLS data after the optional TLS Message
    Length, or an L flag without the 4-octet TLS Message Length. Trailing
    bytes beyond the declared length are padding and ignored. Reserved flag
    bits are ignored on receive.
    """
    if len(eap) < 4:
        raise ValueError("EAP packet shorter than the 4-byte header")
    code, identifier, length = struct.unpack("!BBH", eap[:4])
    if length < 4 or length > len(eap):
        raise ValueError("EAP length %d, buffer %d" % (length, len(eap)))
    parsed = {"code": code, "identifier": identifier, "length": length,
              "type": None, "flags": 0, "version": None, "data": b""}
    if code not in (radius.EAP_REQUEST, radius.EAP_RESPONSE):
        parsed["data"] = eap[4:length]
        return parsed
    if length < 5:
        raise ValueError("EAP Request/Response without a type byte")
    eap_type = eap[4]
    parsed["type"] = eap_type
    off = 5
    if eap_type == radius.EAP_TYPE_TLS:
        if length < 6:
            raise ValueError("EAP-TLS without a flags byte")
        flags = eap[5]
        if code == radius.EAP_RESPONSE and flags & radius.EAP_TLS_S:
            raise ValueError("S bit set in EAP-Response/EAP-TLS")
        parsed["flags"] = flags & (radius.EAP_TLS_L | radius.EAP_TLS_M | radius.EAP_TLS_S)
        off = 6
        if parsed["flags"] & radius.EAP_TLS_L and length < off + 4:
            raise ValueError("L bit set without the 4-byte TLS Message Length")
        data_off = off + 4 if parsed["flags"] & radius.EAP_TLS_L else off
        if parsed["flags"] & radius.EAP_TLS_M and length <= data_off:
            raise ValueError("M bit set without TLS data")
    elif eap_type == radius.EAP_TYPE_TTLS:
        if length < 6:
            raise ValueError("EAP-TTLS without a flags byte")
        flags = eap[5]
        if code == radius.EAP_RESPONSE and flags & radius.EAP_TTLS_S:
            raise ValueError("S bit set in EAP-Response/EAP-TTLS")
        parsed["version"] = flags & 0x07
        parsed["flags"] = flags & (radius.EAP_TTLS_L | radius.EAP_TTLS_M | radius.EAP_TTLS_S)
        off = 6
        if parsed["flags"] & radius.EAP_TTLS_L and length < off + 4:
            raise ValueError("EAP-TTLS L flag without a 4-byte TLS Message Length")
    parsed["data"] = eap[off:length]
    return parsed


def collect_eap_message(attributes, max_message=65535):
    """Reference model of eap_collect() in eap.c.

    EAP-Message values must be consecutive (RFC 3579 3.1) and are
    concatenated in order; an empty value is EAP-Start. Raises ValueError
    when EAP-Message is absent, non-consecutive, or over max_message.
    """
    seen = False
    block_done = False
    chunks = []
    for attr_type, value in attributes:
        if attr_type == radius.EAP_MESSAGE:
            if block_done:
                raise ValueError("EAP-Message attributes are not consecutive")
            seen = True
            chunks.append(value)
        elif seen:
            block_done = True
    if not seen:
        raise ValueError("no EAP-Message attribute")
    eap = b"".join(chunks)
    if len(eap) > max_message:
        raise ValueError("EAP-Message longer than max-message")
    return eap


def eap_get_state(attributes):
    """Reference model of eap_get_state() in eap.c.

    Returns the first State value, or None. Raises ValueError for a
    zero-length State or a State longer than EAP_STATE_LEN.
    """
    for attr_type, value in attributes:
        if attr_type == radius.STATE:
            if not value:
                raise ValueError("zero-length State")
            if len(value) > EAP_STATE_LEN:
                raise ValueError("State longer than %d bytes" % EAP_STATE_LEN)
            return value
    return None


class AvpError(ValueError):
    """A malformed EAP-TTLS AVP."""


class UnknownMandatoryAvp(AvpError):
    """An unknown AVP with the M bit set fails the negotiation (RFC 5281 10.1)."""


def eap_ttls_avp_parse(buf, max_message=65535):
    """Reference model of the C AVP iterator (RFC 5281 10.1).

    Returns a list of {"code", "flags", "vendor_id", "data"} for the known
    AVPs (User-Name 1, User-Password 2). Unknown AVPs with M set raise
    UnknownMandatoryAvp; unknown AVPs with M clear are ignored. Raises
    AvpError for a truncated AVP, a length below the header size, a length
    over the buffer or max_message, impossible padding, or AVP code 26
    (RADIUS attribute 26 is not used inside EAP-TTLS).
    """
    if len(buf) > max_message:
        raise AvpError("AVP sequence longer than max-message")
    avps = []
    off = 0
    while off < len(buf):
        if len(buf) - off < radius.AVP_HDR_LEN:
            raise AvpError("truncated AVP header")
        code = struct.unpack("!I", buf[off:off + 4])[0]
        flags = buf[off + 4]
        length = int.from_bytes(buf[off + 5:off + 8], "big")
        if code == radius.AVP_CODE_RADIUS_VENDOR_SPECIFIC:
            raise AvpError("RADIUS attribute 26 is not an AVP code")
        hdr = radius.AVP_HDR_LEN
        vendor_id = None
        if flags & radius.AVP_FLAG_V:
            hdr += radius.AVP_VENDOR_LEN
            if len(buf) - off < hdr:
                raise AvpError("truncated vendor-specific AVP header")
            vendor_id = struct.unpack("!I", buf[off + radius.AVP_HDR_LEN:off + hdr])[0]
        if length < hdr:
            raise AvpError("AVP length %d below header size %d" % (length, hdr))
        if length > max_message:
            raise AvpError("AVP length over max-message")
        if off + length > len(buf):
            raise AvpError("AVP length over buffer")
        padded = (length + 3) & ~3
        if off + padded > len(buf):
            raise AvpError("impossible AVP padding")
        data = buf[off + hdr:off + length]
        if code not in (radius.AVP_USER_NAME, radius.AVP_USER_PASSWORD):
            if flags & radius.AVP_FLAG_M:
                raise UnknownMandatoryAvp("unknown mandatory AVP code %d" % code)
        else:
            avps.append({"code": code,
                         "flags": flags & (radius.AVP_FLAG_V | radius.AVP_FLAG_M),
                         "vendor_id": vendor_id, "data": data})
        off += padded
    return avps


class EapParsing(unittest.TestCase):
    """RFC 3748 / RFC 5216 3.1/3.2 parsing rules.

    These tests pin the wire-format expectations with a reference model of
    the C helpers in eap.c; the C implementation itself is exercised
    end-to-end by the daemon tests added in Task 15.
    """

    def test_eap_header_accepts_declared_length(self):
        eap = radius.eap_packet(radius.EAP_RESPONSE, 4, radius.EAP_TYPE_IDENTITY, b"alice")
        parsed = eap_parse_hdr(eap)
        self.assertEqual(parsed["length"], len(eap))
        self.assertEqual(parsed["type"], radius.EAP_TYPE_IDENTITY)
        self.assertEqual(parsed["data"], b"alice")

    def test_eap_header_ignores_trailing_padding(self):
        """Octets beyond the EAP Length field are padding (RFC 5216 3.1/3.2)."""
        eap = radius.eap_tls_ack(7) + b"\x00\xff\x00"
        parsed = eap_parse_hdr(eap)
        self.assertEqual(parsed["length"], 6)
        self.assertEqual(parsed["flags"], 0)
        self.assertEqual(parsed["data"], b"")

    def test_eap_header_rejects_length_below_four(self):
        for length in (0, 1, 3):
            eap = struct.pack("!BBH", radius.EAP_RESPONSE, 1, length) + b"\x01"
            with self.assertRaises(ValueError):
                eap_parse_hdr(eap)

    def test_eap_header_rejects_length_beyond_buffer(self):
        eap = struct.pack("!BBH", radius.EAP_RESPONSE, 1, 100) + b"\x01\x00"
        with self.assertRaises(ValueError):
            eap_parse_hdr(eap)

    def test_eap_message_reassembles_253_byte_chunks_in_order(self):
        eap = bytes(range(256)) * 2
        attrs = [(radius.USER_NAME, b"alice")] + radius.eap_attributes(eap)
        self.assertEqual(collect_eap_message(attrs), eap)

    def test_eap_message_rejects_non_consecutive_attributes(self):
        """EAP-Message attributes must be consecutive (RFC 3579 3.1)."""
        eap = radius.eap_tls_ack(1)
        attrs = [(radius.EAP_MESSAGE, eap[:3]), (radius.STATE, b"\x01"),
                 (radius.EAP_MESSAGE, eap[3:])]
        with self.assertRaises(ValueError):
            collect_eap_message(attrs)

    def test_eap_message_zero_length_is_eap_start(self):
        """An EAP-Message attribute with a zero-length value starts EAP."""
        self.assertEqual(collect_eap_message([(radius.EAP_MESSAGE, b"")]), b"")

    def test_eap_message_rejects_oversized_concatenation(self):
        attrs = radius.eap_attributes(bytes(300))
        with self.assertRaises(ValueError):
            collect_eap_message(attrs, max_message=256)

    def test_eap_state_returns_first_attribute(self):
        attrs = [(radius.STATE, b"\x01\x02"), (radius.STATE, b"\x03\x04")]
        self.assertEqual(eap_get_state(attrs), b"\x01\x02")

    def test_eap_state_absent_returns_none(self):
        self.assertIsNone(eap_get_state([(radius.USER_NAME, b"alice")]))

    def test_eap_state_rejects_zero_length(self):
        with self.assertRaises(ValueError):
            eap_get_state([(radius.STATE, b"")])

    def test_eap_state_rejects_overlong_state(self):
        with self.assertRaises(ValueError):
            eap_get_state([(radius.STATE, bytes(EAP_STATE_LEN + 1))])

    def test_eap_tls_response_rejects_s_bit(self):
        """RFC 5216 3.2: the S bit MUST NOT be set in an EAP-Response."""
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, 2, radius.EAP_TLS_S)
        with self.assertRaises(ValueError):
            eap_parse_hdr(eap)

    def test_eap_tls_reserved_bits_ignored_on_receive(self):
        """Reserved bits are ignored, not rejected (RFC 5216 3.2)."""
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, 2, radius.EAP_TLS_M | 0x01, b"\x16")
        parsed = eap_parse_hdr(eap)
        self.assertEqual(parsed["flags"], radius.EAP_TLS_M)

    def test_eap_tls_l_flag_without_message_length_is_rejected(self):
        """RFC 5216 3.1: L requires the 4-byte TLS Message Length."""
        eap = struct.pack("!BBH", radius.EAP_RESPONSE, 2, 6) + bytes([radius.EAP_TYPE_TLS,
                                                                     radius.EAP_TLS_L])
        with self.assertRaises(ValueError):
            eap_parse_hdr(eap)

    def test_eap_tls_l_flag_with_message_length_is_accepted(self):
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, 2, radius.EAP_TLS_L, b"", total=0)
        parsed = eap_parse_hdr(eap)
        self.assertEqual(parsed["flags"], radius.EAP_TLS_L)
        self.assertEqual(parsed["data"], b"\x00\x00\x00\x00")

    def test_eap_tls_m_flag_without_data_is_rejected(self):
        """RFC 5216 2.1.5: M marks a non-final fragment, so it needs TLS data.

        An empty packet with M set cannot be the final handshake ACK (an ACK
        has no flags) and must be malformed, like L without its length.
        """
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, 2, radius.EAP_TLS_M)
        with self.assertRaises(ValueError):
            eap_parse_hdr(eap)

    def test_eap_tls_m_flag_with_data_is_accepted(self):
        """Positive control: M with TLS data is a non-final fragment."""
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, 2, radius.EAP_TLS_M, b"\x16")
        parsed = eap_parse_hdr(eap)
        self.assertEqual(parsed["flags"], radius.EAP_TLS_M)
        self.assertEqual(parsed["data"], b"\x16")

    def test_eap_tls_l_and_m_flags_without_tls_data_is_rejected(self):
        """RFC 5216 2.1.5: L|M needs TLS data after the 4-byte length.

        The declared length covers only the TLS Message Length, so the
        fragment carries no TLS bytes and M's claim that more fragments
        follow cannot be true. It must not be mistaken for an ACK.
        """
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, 2,
                                    radius.EAP_TLS_L | radius.EAP_TLS_M,
                                    b"", total=1)
        with self.assertRaises(ValueError):
            eap_parse_hdr(eap)

    def test_eap_tls_l_and_m_flags_with_tls_data_is_accepted(self):
        """Positive control: L|M with one TLS byte after the length is valid."""
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, 2,
                                    radius.EAP_TLS_L | radius.EAP_TLS_M,
                                    b"\x16", total=2)
        parsed = eap_parse_hdr(eap)
        self.assertEqual(parsed["flags"], radius.EAP_TLS_L | radius.EAP_TLS_M)
        self.assertEqual(parsed["data"], struct.pack("!I", 2) + b"\x16")

    def test_eap_tls_request_s_bit_accepted(self):
        """The S bit is valid in EAP-Request/EAP-TLS Start (RFC 5216 3.1)."""
        eap = radius.eap_tls_packet(radius.EAP_REQUEST, 1, radius.EAP_TLS_S)
        self.assertEqual(eap_parse_hdr(eap)["flags"], radius.EAP_TLS_S)

    def test_eap_ttls_start_parses_s_bit_and_version_zero(self):
        """RFC 5281 3.1: EAP-Request/TTLS Start has S set and Version 0."""
        parsed = eap_parse_hdr(radius.eap_ttls_start(1))
        self.assertEqual(parsed["type"], radius.EAP_TYPE_TTLS)
        self.assertEqual(parsed["flags"], radius.EAP_TTLS_S)
        self.assertEqual(parsed["version"], radius.EAP_TTLS_VERSION)
        self.assertEqual(parsed["data"], b"")

    def test_eap_ttls_response_rejects_s_bit(self):
        """RFC 5281 3.1: the S bit MUST NOT be set in an EAP-Response."""
        eap = radius.eap_ttls_packet(radius.EAP_RESPONSE, 2, radius.EAP_TTLS_S)
        with self.assertRaises(ValueError):
            eap_parse_hdr(eap)

    def test_eap_ttls_reserved_bits_ignored_on_receive(self):
        """Reserved bits 0x18 are ignored, not rejected."""
        data = b"abc"
        eap = struct.pack("!BBH", radius.EAP_RESPONSE, 2, 6 + len(data)) + \
            bytes([radius.EAP_TYPE_TTLS, 0x18]) + data
        parsed = eap_parse_hdr(eap)
        self.assertEqual(parsed["flags"], 0)
        self.assertEqual(parsed["version"], 0)
        self.assertEqual(parsed["data"], data)

    def test_eap_ttls_version_is_parsed(self):
        """The Version in the Flags low bits is exposed for negotiation."""
        eap = radius.eap_ttls_packet(radius.EAP_RESPONSE, 2, 0, version=1)
        self.assertEqual(eap_parse_hdr(eap)["version"], 1)

    def test_eap_ttls_short_packets_are_rejected(self):
        """An EAP-TTLS packet needs at least the type and flags bytes."""
        for length in (4, 5):
            body = bytes([radius.EAP_TYPE_TTLS, 0, 0])[:max(0, length - 4)]
            eap = struct.pack("!BBH", radius.EAP_RESPONSE, 1, length) + body
            with self.assertRaises(ValueError):
                eap_parse_hdr(eap)

    def test_eap_ttls_l_flag_without_length_is_rejected(self):
        """L carries a 4-octet TLS Message Length (RFC 5281 3.2)."""
        eap = struct.pack("!BBH", radius.EAP_RESPONSE, 1, 6) + \
            bytes([radius.EAP_TYPE_TTLS, radius.EAP_TTLS_L])
        with self.assertRaises(ValueError):
            eap_parse_hdr(eap)


class EapTtlsWireFormat(unittest.TestCase):
    """RFC 5281 3.1: EAP-TTLS has one Flags byte; Version is in its low bits.

    The packet is the 4-octet EAP header, type 21, one Flags byte where
    L=0x80, M=0x40, S=0x20, reserved bits are 0x18 and the Version is in
    bits 0-2, then the optional 4-octet TLS Message Length when L is set,
    then the data.
    """

    def test_ttls_start_is_six_bytes_with_s_and_version_zero(self):
        """Start: header, type 21 and one Flags byte (S set, Version 0)."""
        start = radius.eap_ttls_start(7)
        self.assertEqual(len(start), 6, start)
        self.assertEqual(start[4], radius.EAP_TYPE_TTLS, start)
        self.assertEqual(start[5] & radius.EAP_TTLS_S, radius.EAP_TTLS_S, start)
        self.assertEqual(start[5] & 0x07, 0, start)

    def test_ttls_version_one_in_flags_low_bits_is_parsed(self):
        """A Version 1 in bits 0-2 of Flags is parsed as version 1."""
        eap = struct.pack("!BBH", radius.EAP_RESPONSE, 1, 6) + \
            bytes([radius.EAP_TYPE_TTLS, 0x01])
        parsed = eap_parse_hdr(eap)
        self.assertEqual(parsed["version"], 1, parsed)
        self.assertEqual(parsed["flags"], 0, parsed)
        self.assertEqual(parsed["data"], b"", parsed)

    def test_ttls_l_flag_length_follows_the_flags_byte(self):
        """L: the 4-octet TLS Message Length starts right after Flags."""
        data = b"\x16\x03\x03" + bytes(4)
        packet = radius.eap_ttls_packet(radius.EAP_REQUEST, 2,
                                        radius.EAP_TTLS_L, data=data, total=1234)
        self.assertEqual(packet[4], radius.EAP_TYPE_TTLS, packet)
        self.assertEqual(packet[5], radius.EAP_TTLS_L, packet)
        self.assertEqual(struct.unpack("!I", packet[6:10])[0], 1234, packet)
        self.assertEqual(packet[10:], data, packet)


class EapTtlsAvp(unittest.TestCase):
    """RFC 5281 10.1: the EAP-TTLS AVP parser and encoder reference model.

    An AVP is a 4-octet code, a flags byte (V/M), a 3-octet length that
    includes the 8-octet header (12 with a Vendor-ID) but excludes padding,
    an optional 4-octet Vendor-ID, the data, and zero padding to a 4-octet
    boundary. Unknown AVPs with M set fail the negotiation; unknown AVPs
    with M clear are ignored. RADIUS attribute 26 is not an AVP code.
    """

    def test_user_name_avp(self):
        avp = radius.eap_ttls_avp(radius.AVP_USER_NAME, b"alice")
        self.assertEqual(len(avp), 16)
        self.assertEqual(avp[:4], struct.pack("!I", radius.AVP_USER_NAME))
        self.assertEqual(avp[4], 0)
        self.assertEqual(int.from_bytes(avp[5:8], "big"), 13)
        self.assertEqual(avp[8:13], b"alice")
        self.assertEqual(avp[13:], bytes(3))
        self.assertEqual(eap_ttls_avp_parse(avp),
                         [{"code": radius.AVP_USER_NAME, "flags": 0,
                           "vendor_id": None, "data": b"alice"}])

    def test_user_password_avp(self):
        avp = radius.eap_ttls_avp(radius.AVP_USER_PASSWORD, b"secret")
        parsed = eap_ttls_avp_parse(avp)
        self.assertEqual(len(parsed), 1)
        self.assertEqual(parsed[0]["code"], radius.AVP_USER_PASSWORD)
        self.assertEqual(parsed[0]["data"], b"secret")

    def test_four_octet_padding(self):
        """One data byte pads the 9-byte AVP to 12 bytes with zeroes."""
        avp = radius.eap_ttls_avp(radius.AVP_USER_NAME, b"x")
        self.assertEqual(len(avp), 12)
        self.assertEqual(avp[9:12], bytes(3))

    def test_length_excludes_padding(self):
        avp = radius.eap_ttls_avp(radius.AVP_USER_NAME, b"x")
        self.assertEqual(int.from_bytes(avp[5:8], "big"), 9)

    def test_vendor_avp_length_includes_header_and_vendor_id(self):
        avp = radius.eap_ttls_avp(radius.AVP_USER_NAME, b"bob",
                                   flags=radius.AVP_FLAG_V, vendor_id=311)
        self.assertEqual(len(avp), 16)
        self.assertEqual(avp[4], radius.AVP_FLAG_V)
        self.assertEqual(int.from_bytes(avp[5:8], "big"), 15)
        self.assertEqual(struct.unpack("!I", avp[8:12])[0], 311)
        self.assertEqual(avp[12:15], b"bob")
        parsed = eap_ttls_avp_parse(avp)
        self.assertEqual(parsed[0]["vendor_id"], 311)
        self.assertEqual(parsed[0]["data"], b"bob")

    def test_avp_sequence_with_user_name_and_password(self):
        seq = radius.eap_ttls_avps(radius.eap_ttls_avp(radius.AVP_USER_NAME, b"alice"),
                                   radius.eap_ttls_avp(radius.AVP_USER_PASSWORD, b"secret"))
        parsed = eap_ttls_avp_parse(seq)
        self.assertEqual([a["code"] for a in parsed],
                         [radius.AVP_USER_NAME, radius.AVP_USER_PASSWORD])
        self.assertEqual(parsed[0]["data"], b"alice")
        self.assertEqual(parsed[1]["data"], b"secret")

    def test_empty_avp_sequence(self):
        """Zero AVPs is a valid AVP sequence (RFC 5281 10.1)."""
        self.assertEqual(eap_ttls_avp_parse(b""), [])

    def test_truncated_avp_header(self):
        with self.assertRaises(AvpError):
            eap_ttls_avp_parse(b"\x00\x00\x01")

    def test_truncated_vendor_header(self):
        """V is set but the 4-octet Vendor-ID is missing."""
        raw = struct.pack("!I", radius.AVP_USER_NAME) + bytes([radius.AVP_FLAG_V]) + \
            (12).to_bytes(3, "big")
        with self.assertRaises(AvpError):
            eap_ttls_avp_parse(raw)

    def test_length_below_header_size(self):
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + (4).to_bytes(3, "big")
        with self.assertRaises(AvpError):
            eap_ttls_avp_parse(raw)

    def test_length_over_buffer(self):
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + \
            (100).to_bytes(3, "big") + b"x"
        with self.assertRaises(AvpError):
            eap_ttls_avp_parse(raw)

    def test_impossible_padding(self):
        """Length 9 needs three padding bytes, but the buffer ends after nine."""
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + \
            (9).to_bytes(3, "big") + b"x"
        with self.assertRaises(AvpError):
            eap_ttls_avp_parse(raw)

    def test_unknown_mandatory_avp_fails(self):
        raw = radius.eap_ttls_avp(99, b"x", flags=radius.AVP_FLAG_M)
        with self.assertRaises(UnknownMandatoryAvp):
            eap_ttls_avp_parse(raw)

    def test_unknown_optional_avp_is_ignored(self):
        seq = radius.eap_ttls_avp(99, b"x") + radius.eap_ttls_avp(radius.AVP_USER_NAME, b"alice")
        parsed = eap_ttls_avp_parse(seq)
        self.assertEqual(len(parsed), 1)
        self.assertEqual(parsed[0]["data"], b"alice")

    def test_unknown_vendor_avp_with_m_is_rejected(self):
        raw = radius.eap_ttls_avp(99, b"x", flags=radius.AVP_FLAG_V | radius.AVP_FLAG_M,
                                   vendor_id=9)
        with self.assertRaises(UnknownMandatoryAvp):
            eap_ttls_avp_parse(raw)

    def test_radius_attribute_26_is_rejected(self):
        """RADIUS attribute 26 (Vendor-Specific) is not used inside EAP-TTLS."""
        # Built by hand: the encoder also refuses code 26, and this pins the
        # parser's independent rejection of it.
        raw = struct.pack("!I", 26) + b"\x00" + (9).to_bytes(3, "big") + b"x" + bytes(3)
        with self.assertRaises(AvpError):
            eap_ttls_avp_parse(raw)

    def test_avp_length_over_max_message(self):
        avp = radius.eap_ttls_avp(radius.AVP_USER_NAME, b"alice")
        with self.assertRaises(AvpError):
            eap_ttls_avp_parse(avp, max_message=8)

    def test_sequence_over_max_message(self):
        seq = radius.eap_ttls_avps(radius.eap_ttls_avp(radius.AVP_USER_NAME, b"a"),
                                   radius.eap_ttls_avp(radius.AVP_USER_NAME, b"b"))
        with self.assertRaises(AvpError):
            eap_ttls_avp_parse(seq, max_message=8)

    def test_encoder_rejects_vendor_flag_without_vendor_id(self):
        with self.assertRaises(ValueError):
            radius.eap_ttls_avp(99, b"x", flags=radius.AVP_FLAG_V)

    def test_encoder_rejects_vendor_id_without_v_flag(self):
        with self.assertRaises(ValueError):
            radius.eap_ttls_avp(99, b"x", vendor_id=9)

    def test_encoder_rejects_code_26(self):
        with self.assertRaises(ValueError):
            radius.eap_ttls_avp(26, b"x")


class TlsProfile(unittest.TestCase):
    @unittest.skipUnless("openssl" in features(), "tac_plus-ng built without OpenSSL")
    @unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
    def test_context_pins_tls12_minimum_and_maximum(self):
        """EAP-TLS uses TLS 1.2 only: CA.context() must accept and keep both bounds."""
        ca = tls.CA("eap-tls12")
        self.addCleanup(ca.remove)
        ctx = ca.context(minimum=ssl.TLSVersion.TLSv1_2, maximum=ssl.TLSVersion.TLSv1_2)
        self.assertEqual(ctx.minimum_version, ssl.TLSVersion.TLSv1_2)
        self.assertEqual(ctx.maximum_version, ssl.TLSVersion.TLSv1_2)


def eap_policy(identity_source="cert-cn", verify_client="yes", dictionary="", users="", extra="", device="",
               method="tls", inner_method=""):
    """An EAP realm policy; leaves %s placeholders for server cert, key and CA.

    users adds user (and extra profile) blocks to the shared eap-profile,
    which sets a RADIUS attribute so an Access-Accept proves that the
    profile was evaluated. dictionary is prepended to the included
    dictionary, for tests that need a different type for an attribute.
    extra adds directives (timeout, max-message, max-sessions) to the
    eap block. device adds directives (for example a short UDP context
    lifetime) to the radius-nas device block. method selects eap-method;
    inner_method, when set, adds eap-inner-method (only pap is supported).
    """
    inner = "\t\teap-inner-method = %s\n" % inner_method if inner_method else ""
    return """
%s\tinclude = "%s"
\teap {
\t\teap-method = %s
%s\t\tcert-file = "%%s"
\t\tkey-file = "%%s"
\t\tca-file = "%%s"
\t\tverify-client = %s
\t\teap-identity-source = %s
%s\t}
\tdevice radius-nas {
\t\taddress = 127.0.0.6
\t\tkey = tactest
\t\tradius.key = radsecret
%s\t}
\tprofile eap-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tpermit
\t\t}
\t}
%s""" % (dictionary, DICTIONARY, method, inner, verify_client, identity_source, extra, device, users)


EAP_USERS = """
\tprofile eap-deny {
\t\tscript { deny }
\t}
\tprofile eap-message {
\t\tscript {
\t\t\tset radius[Reply-Message] = "welcome"
\t\t\tpermit
\t\t}
\t}
\tprofile eap-state {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tset radius[State] = "profile-state"
\t\t\tpermit
\t\t}
\t}
\tuser cert-user {
\t\tprofile = eap-profile
\t}
\tuser deny-user {
\t\tprofile = eap-deny
\t}
\tuser message-user {
\t\tprofile = eap-message
\t}
\tuser state-user {
\t\tprofile = eap-state
\t}
\tuser mfa-user {
\t\tmfa = yes
\t}
\tuser deny-login-user {
\t\tpassword login = deny
\t}
\tuser error-login-user {
\t\tpassword login = error
\t}
\tuser mavis-login-user {
\t\tpassword login = mavis
\t}
"""

EAP_POLICY = "\tradius.access log = authentication\n" + eap_policy(users=EAP_USERS)

# report() is syslog-only by default. "debug = 1" makes report() take the
# debug path and "debug redirect" sends that path to a file, so a test can
# read the warnings that are otherwise not captured by the harness.
EAP_REPORT_POLICY = "\tdebug redirect = \"$tmp/report.log\"\n\tdebug = 1\n" + eap_policy(users=EAP_USERS)

# A worker retires after its first accepted connection, and its UDP context
# is closed after every reply ("single-connection may-close = yes"). The EAP
# session must outlive the context; the worker must not exit while it is open.
EAP_RETIRE_POLICY = "\tretire limit = 1\n" + eap_policy(
    users=EAP_USERS, device="\t\tsingle-connection may-close = yes\n")

# Slow tests (TACTEST_SLOW=1): the per-context EAP hold must keep the UDP
# context past a 60 s periodics_ctx() tick even with udp_timeout = 1, and a
# retiring worker must exit once the hold has lapsed.
EAP_SLOW_HOLD_POLICY = "\tretire limit = 1\n" + eap_policy(
    users=EAP_USERS,
    extra="\t\ttimeout = 300\n",
    device="\t\tsingle-connection may-close = yes\n\t\tstateless timeout = 1\n")

EAP_RETIRE_SHORT_POLICY = "\tretire limit = 1\n" + eap_policy(
    users=EAP_USERS,
    extra="\t\ttimeout = 2\n",
    device="\t\tsingle-connection may-close = yes\n")


# The test dictionary makes State (24) a string so a profile can add it;
# the included dictionary would make rad_attr_add() skip an octets value.
EAP_STATE_DICTIONARY = """\tradius.dictionary {
\t\tattribute State 24 string
\t}
"""

EAP_STATE_POLICY = eap_policy(dictionary=EAP_STATE_DICTIONARY, users=EAP_USERS)

# The test dictionary makes Proxy-State (33) a string so a profile can add it.
EAP_PROXY_STATE_DICTIONARY = """\tradius.dictionary {
\t\tattribute Proxy-State 33 string
\t}
"""
EAP_PROXY_STATE_USERS = """
\tprofile eap-proxy-state {
\t\tscript {
\t\t\tset radius[Proxy-State] = "profile-proxy"
\t\t\tpermit
\t\t}
\t}
\tuser proxy-state-user {
\t\tprofile = eap-proxy-state
\t}
"""
EAP_PROXY_STATE_POLICY = eap_policy(dictionary=EAP_PROXY_STATE_DICTIONARY,
                                    users=EAP_PROXY_STATE_USERS)

EAP_DENY_ATTR_USERS = """
\tprofile eap-deny-attr {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tdeny
\t\t}
\t}
\tuser deny-attr-user {
\t\tprofile = eap-deny-attr
\t}
"""
EAP_DENY_ATTR_POLICY = eap_policy(users=EAP_DENY_ATTR_USERS)

# An EC server certificate with one ECDHE-ECDSA cipher: the EAP TLS context
# must use the realm's list, not OpenSSL's default (which also has AES256).
EAP_EC_CIPHER_POLICY = eap_policy(users=EAP_USERS).replace(
    "\n\teap {\n",
    "\n\ttls ciphers = ECDHE-ECDSA-AES128-GCM-SHA256\n\teap {\n", 1)

# A profile-set MS-MPPE-Encryption-Policy must not be duplicated by the
# default 311:7=1 that eap_add_mppe() appends (RFC 2548 2.4.4).
EAP_MPPE_PROFILE_USERS = """
\tprofile eap-mppe-profile {
\t\tscript {
\t\t\tset radius[Microsoft:MS-MPPE-Encryption-Policy] = Encryption-Required
\t\t\tpermit
\t\t}
\t}
\tuser cert-user {
\t\tprofile = eap-mppe-profile
\t}
"""

EAP_MPPE_PROFILE_POLICY = eap_policy(users=EAP_MPPE_PROFILE_USERS)

# A profile that fills the buffer with Reply-Message attributes and then
# sets an authorization attribute: the EAP reply must remove the
# Reply-Message before it uses room, so the Cisco-AVPair is not lost.
EAP_REPLY_MESSAGE_ROOM_USERS = (
    "\tprofile eap-message-room {\n\t\tscript {\n"
    + "".join('\t\t\tset radius[Reply-Message] = "%s"\n' % ("r" * 253) for _ in range(16))
    + '\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"\n'
    + "\t\t\tpermit\n\t\t}\n\t}\n"
    + "\tuser cert-user {\n\t\tprofile = eap-message-room\n\t}\n"
)

EAP_REPLY_MESSAGE_ROOM_POLICY = eap_policy(users=EAP_REPLY_MESSAGE_ROOM_USERS)

EAP_SAN_USERS = """
\tuser san-user {
\t\tprofile = eap-profile
\t}
\tuser cert-user {
\t\tprofile = eap-profile
\t}
\tuser first-san {
\t\tprofile = eap-profile
\t}
"""

EAP_SAN_POLICY = eap_policy(identity_source="cert-san", users=EAP_SAN_USERS)

# A certificate can carry several CN attributes. The first one in the
# RDNSequence must win; the test uses EAP-Response/Identity "second" so an
# Access-Accept with User-Name "first" proves the certificate identity won.
EAP_MULTI_CN_USERS = """
\tuser first {
\t\tprofile = eap-profile
\t}
\tuser cert-user {
\t\tprofile = eap-profile
\t}
"""

EAP_MULTI_CN_POLICY = eap_policy(users=EAP_MULTI_CN_USERS)

EAP_LAB_USERS = """
\tuser lab-user {
\t\tprofile = eap-profile
\t}
"""

EAP_LAB_POLICY = eap_policy(identity_source="eap-identity", verify_client="no", users=EAP_LAB_USERS)

EAP_TTLS_USERS = """
	user inner-user {
		profile = eap-profile
	}
"""

# EAP-TTLS/PAP: inner PAP authenticates the user, so verify-client is no
# by default and the outer EAP-Response/Identity is anonymous.
EAP_TTLS_POLICY = eap_policy(method="ttls", inner_method="pap",
                             identity_source="inner-identity", verify_client="no",
                             users=EAP_TTLS_USERS)

# EAP-TTLS/PAP with a client certificate as well: verify-client = yes.
EAP_TTLS_VERIFY_POLICY = eap_policy(method="ttls", inner_method="pap",
                                    identity_source="inner-identity", verify_client="yes",
                                    users=EAP_TTLS_USERS)

# Inner PAP users with local passwords. Kept separate from EAP_TTLS_USERS:
# EapTtlsPhase2 uses a policy without PAP passwords and expects a denial,
# while EapTtlsPap exercises successful local PAP.
EAP_TTLS_PAP_USERS = """
\tprofile eap-deny {
\t\tscript { deny }
\t}
\tuser pap-user {
\t\tpassword pap = clear papsecret
\t\tprofile = eap-profile
\t}
\tuser pap-deny-user {
\t\tpassword pap = clear papsecret
\t\tprofile = eap-deny
\t}
\tuser pap-mfa-user {
\t\tpassword pap = clear papsecret
\t\tmfa = yes
\t}
\tuser pap-login-deny-user {
\t\tpassword pap = clear papsecret
\t\tpassword login = deny
\t}
\tuser pap-login-error-user {
\t\tpassword pap = clear papsecret
\t\tpassword login = error
\t}
\tuser pap-mavis-user {
\t\tpassword pap = clear papsecret
\t\tpassword login = mavis
\t}
\tuser pap-nopassword-user {
\t\tprofile = eap-profile
\t}
"""

EAP_TTLS_PAP_POLICY = eap_policy(method="ttls", inner_method="pap",
                                 identity_source="inner-identity", verify_client="no",
                                 users=EAP_TTLS_PAP_USERS)

# verify-client = yes plus inner PAP users, for a successful certificate +
# inner-password exchange.
EAP_TTLS_VERIFY_PAP_POLICY = eap_policy(method="ttls", inner_method="pap",
                                        identity_source="inner-identity", verify_client="yes",
                                        users=EAP_TTLS_PAP_USERS)


def eap_ttls_transport_policy(users=EAP_TTLS_PAP_USERS):
    """EAP-TTLS/PAP over RADIUS/TLS: a TLS listener plus the TTLS realm credentials.

    The six %s placeholders are the TLS listener certificate/key/CA and the
    EAP TTLS certificate/key/CA; EapTlsTestCase formats them from its CA.
    """
    return """
\tinclude = "%s"
\ttls cert-file = %%s
\ttls key-file = %%s
\ttls ca-file = %%s
\teap {
\t\teap-method = ttls
\t\teap-inner-method = pap
\t\tcert-file = %%s
\t\tkey-file = %%s
\t\tca-file = %%s
\t\tverify-client = no
\t\teap-identity-source = inner-identity
\t}
\tdevice radius-nas {
\t\taddress = 127.0.0.6
\t\tkey = tactest
\t\tradius.key = radsecret
\t}
\tprofile eap-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tpermit
\t\t}
\t}
%s""" % (DICTIONARY, users)


EAP_TTLS_TRANSPORT_POLICY = eap_ttls_transport_policy()

# TTLS/PAP variants for timeout, max-message, and max-sessions limits.
EAP_TTLS_SHORT_TIMEOUT_POLICY = eap_policy(method="ttls", inner_method="pap",
                                           identity_source="inner-identity", verify_client="no",
                                           users=EAP_TTLS_PAP_USERS,
                                           extra="\t\ttimeout = 1\n")
EAP_TTLS_SMALL_MAX_MESSAGE_POLICY = eap_policy(method="ttls", inner_method="pap",
                                               identity_source="inner-identity", verify_client="no",
                                               users=EAP_TTLS_PAP_USERS,
                                               extra="\t\tmax-message = 256\n")
EAP_TTLS_SMALL_MAX_SESSIONS_POLICY = eap_policy(method="ttls", inner_method="pap",
                                                identity_source="inner-identity", verify_client="no",
                                                users=EAP_TTLS_PAP_USERS,
                                                extra="\t\tmax-sessions = 2\n")

# A second NAS in the same realm: EAP State must not be replayable from it.
OTHER_NAS_DEVICE = """
\tdevice other-nas {
\t\taddress = 127.0.0.7
\t\tkey = tactest
\t\tradius.key = radsecret2
\t}
"""

EAP_CLIENT_BINDING_POLICY = eap_policy(users=EAP_USERS + OTHER_NAS_DEVICE)

# A device host script that permits every user, including one without an
# account: EAP must not turn that permit into an Access-Accept.
EAP_HOST_PERMIT_POLICY = """
\tinclude = "%s"
\teap {
\t\teap-method = tls
\t\tcert-file = "%%s"
\t\tkey-file = "%%s"
\t\tca-file = "%%s"
\t\tverify-client = yes
\t\teap-identity-source = cert-cn
\t}
\tdevice radius-nas {
\t\taddress = 127.0.0.6
\t\tkey = tactest
\t\tradius.key = radsecret
\t\tscript { permit }
\t}
\tprofile eap-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tpermit
\t\t}
\t}
\tuser cert-user {
\t\tprofile = eap-profile
\t}
""" % DICTIONARY

# A device host script that denies every user: lookup_and_set_user() logs the
# deny itself, and eap_authorize() must not log it a second time.
EAP_HOST_DENY_POLICY = """
\tradius.access log = authentication
\tinclude = "%s"
\teap {
\t\teap-method = tls
\t\tcert-file = "%%s"
\t\tkey-file = "%%s"
\t\tca-file = "%%s"
\t\tverify-client = yes
\t\teap-identity-source = cert-cn
\t}
\tdevice radius-nas {
\t\taddress = 127.0.0.6
\t\tkey = tactest
\t\tradius.key = radsecret
\t\tscript { deny }
\t}
""" % DICTIONARY

# The parent realm is a lab setup (verify-client = no); the child has its
# own eap {} block and must get the method defaults, not the lab values.
EAP_CHILD_REALM_POLICY = """
\tinclude = "%s"
\teap {
\t\teap-method = tls
\t\tcert-file = "%%s"
\t\tkey-file = "%%s"
\t\tca-file = "%%s"
\t\tverify-client = no
\t\teap-identity-source = eap-identity
\t}
\trealm child {
\t\teap {
\t\t\teap-method = tls
\t\t}
\t\tdevice radius-nas {
\t\t\taddress = 127.0.0.6
\t\t\tkey = tactest
\t\t\tradius.key = radsecret
\t\t}
\t\tprofile eap-profile {
\t\t\tscript {
\t\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\t\tpermit
\t\t\t}
\t\t}
\t\tuser cert-user {
\t\t\tprofile = eap-profile
\t\t}
\t\tuser lab-user {
\t\t\tprofile = eap-profile
\t\t}
\t}
""" % DICTIONARY

# bug compatibility 32 must not waive the Message-Authenticator for EAP.
EAP_BUG_COMPAT_POLICY = """
\tinclude = "%s"
\teap {
\t\teap-method = tls
\t\tcert-file = "%%s"
\t\tkey-file = "%%s"
\t\tca-file = "%%s"
\t\tverify-client = yes
\t\teap-identity-source = cert-cn
\t}
\tdevice radius-nas {
\t\taddress = 127.0.0.6
\t\tkey = tactest
\t\tradius.key = radsecret
\t\tbug compatibility = 32
\t}
\tprofile eap-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tpermit
\t\t}
\t}
\tuser cert-user {
\t\tprofile = eap-profile
\t}
""" % DICTIONARY

# A DNS server that never answers keeps the reverse lookup pending.
EAP_DNS_POLICY_TEMPLATE = """
\tinclude = "%s"
\tdns servers = "127.0.0.1:%d"
\tdns reverse-lookup = yes
\tdns timeout = 1
\teap {
\t\teap-method = tls
\t\tcert-file = "%%s"
\t\tkey-file = "%%s"
\t\tca-file = "%%s"
\t\tverify-client = yes
\t\teap-identity-source = cert-cn
\t}
\tdevice radius-nas {
\t\taddress = 127.0.0.6
\t\tkey = tactest
\t\tradius.key = radsecret
\t}
\tprofile eap-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tpermit
\t\t}
\t}
\tuser cert-user {
\t\tprofile = eap-profile
\t}
"""


def eap_dns_policy(port):
    return EAP_DNS_POLICY_TEMPLATE % (DICTIONARY, port)


def assert_reply_message_authenticator(reply, expected: object = True):
    """Assert a reply's Message-Authenticator verdict is the expected one.

    Client.exchange() records the verdict into reply.message_authenticator:
    None when the attribute is missing, False when it is wrong. A valid
    Response Authenticator alone is not enough (RFC 3579 3.2). expected may
    be False or None for a test that deliberately wants an invalid verdict.
    """
    verdict = getattr(reply, "message_authenticator", None)
    if verdict is not expected:
        raise AssertionError(
            "%s reply Message-Authenticator verdict is %r, expected %r"
            % (reply.code_name, verdict, expected))


def client_hello(peer):
    """The first TLS flight (the ClientHello) of an EapTlsPeer."""
    try:
        peer.sslobj.do_handshake()
    except ssl.SSLWantReadError:
        hello = peer.outgoing.read()
    else:
        raise AssertionError("handshake completed without a client flight")
    if not hello:
        raise AssertionError("no ClientHello produced")
    return hello


class EapTlsPeer:
    """An EAP-TLS peer over ssl.SSLObject and memory BIOs (TLS 1.2 only).

    Sends EAP-Response packets in RADIUS Access-Requests and feeds the EAP
    data of the server's EAP-Requests to the SSLObject. Server fragments are
    reassembled; each fragment with M set is ACKed with an empty
    EAP-Response/EAP-TLS (six bytes, flags 0).
    """

    def __init__(self, client, ca, identity, cert=None, versions=None, message_authenticator=True,
                 proxy_state=None, server_hostname="localhost", framed_mtu=None,
                 framed_mtu_first_only=False, nas_port_type=None,
                 nas_port_type_later=False, ciphers=None):
        self.client = client
        self.identity = identity
        self.state = None
        self.identifier = 1
        self.proxy_state = proxy_state
        self.framed_mtu = framed_mtu
        self.framed_mtu_first_only = framed_mtu_first_only
        self.nas_port_type = nas_port_type
        self.nas_port_type_later = nas_port_type_later
        self.requests_sent = 0
        self.max_request_len = 0
        self.framed_mtu_sent = 0
        self.incoming = ssl.MemoryBIO()
        self.outgoing = ssl.MemoryBIO()
        if versions is None:
            versions = (ssl.TLSVersion.TLSv1_2, ssl.TLSVersion.TLSv1_2)
        self.ctx = ca.context(cert=cert, minimum=versions[0], maximum=versions[1], ciphers=ciphers)
        self.message_authenticator = message_authenticator
        self.sslobj = self.ctx.wrap_bio(self.incoming, self.outgoing,
                                        server_hostname=server_hostname)
        self.tls_requests = 0
        self.fragment_acks = 0
        self.client_fragment_acks = 0
        self.last_request = None
        self.last_reply = None
        self.replies = []

    def _proxy_state_attributes(self):
        """Proxy-State attributes for this Access-Request.

        proxy_state may be one bytes value or a list of them; a proxy chain
        can echo several Proxy-State attributes, each at most 253 bytes.
        """
        if self.proxy_state is None:
            return []
        if isinstance(self.proxy_state, (list, tuple)):
            return [(radius.PROXY_STATE, value) for value in self.proxy_state]
        return [(radius.PROXY_STATE, self.proxy_state)]

    def _mtu_attributes(self):
        """Framed-MTU and NAS-Port-Type for this Access-Request.

        framed_mtu_first_only sends Framed-MTU only once; nas_port_type_later
        sends NAS-Port-Type only after the first Access-Request, so a test can
        deliver the two attributes in different requests.
        """
        attrs = []
        if self.framed_mtu is not None:
            attrs.append((FRAMED_MTU, struct.pack("!I", self.framed_mtu)))
            self.framed_mtu_sent += 1
            if self.framed_mtu_first_only:
                # Only the first Access-Request (the Identity response) carries
                # Framed-MTU, as a NAS that sends it only once does.
                self.framed_mtu = None
        if self.nas_port_type is not None and (not self.nas_port_type_later or self.requests_sent):
            attrs.append((NAS_PORT_TYPE, struct.pack("!I", self.nas_port_type)))
        self.requests_sent += 1
        return attrs

    def _check_reply_message_authenticator(self, reply):
        """Every EAP reply must carry a valid Message-Authenticator (RFC 3579 3.2)."""
        assert_reply_message_authenticator(reply)

    def send_eap(self, eap):
        attrs = [(radius.USER_NAME, self.identity.encode())]
        attrs += radius.eap_attributes(eap)
        if self.state:
            attrs.append((radius.STATE, self.state))
        attrs += self._proxy_state_attributes()
        attrs += self._mtu_attributes()
        size = 20 + sum(2 + len(value) for _, value in attrs)
        if self.message_authenticator:
            size += 18
        if size > 4096:
            raise AssertionError("Access-Request is %d bytes, over the 4096-byte RADIUS limit"
                                 % size)
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=attrs)
        self.last_request = req
        r = self.client.exchange(req, message_authenticator=self.message_authenticator)
        self.last_reply = r
        self.replies.append(r)
        self._check_reply_message_authenticator(r)
        self.state = (r.get(radius.STATE) or [None])[0]
        return r

    def send_eap_start(self):
        """Send EAP-Start (zero-length EAP-Message); leaves peer.state at the Identity challenge's State."""
        attrs = [(radius.USER_NAME, self.identity.encode()), (radius.EAP_MESSAGE, b"")]
        attrs += self._mtu_attributes()
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=attrs)
        self.last_request = req
        r = self.client.exchange(req, message_authenticator=self.message_authenticator)
        self.last_reply = r
        self._check_reply_message_authenticator(r)
        self.state = (r.get(radius.STATE) or [None])[0]
        return r

    def send_eap_state(self, eap, state):
        """Send eap with an explicit State, without touching self.state."""
        attrs = [(radius.USER_NAME, self.identity.encode())] + radius.eap_attributes(eap)
        attrs.append((radius.STATE, state))
        attrs += self._proxy_state_attributes()
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=attrs)
        reply = self.client.exchange(req, message_authenticator=self.message_authenticator)
        self._check_reply_message_authenticator(reply)
        return reply

    def expect_start(self, reply):
        """Assert reply is an EAP-Request/EAP-TLS Start; return its identifier.

        RFC 5216 3.1: S appears only in the Start request, which carries no
        TLS data and is not fragmented. An empty fragment ACK (flags 0) also
        carries no data, so the S bit is what tells a Start apart from it.
        """
        if reply.code_name != "Access-Challenge":
            raise AssertionError("expected Access-Challenge Start, got %s: %r"
                                 % (reply.code_name, radius.eap_from_reply(reply)))
        eap = radius.eap_from_reply(reply)
        self.max_request_len = max(self.max_request_len, len(eap))
        identifier, flags, data, _ = self.parse_request(eap)
        if not flags & radius.EAP_TLS_S:
            raise AssertionError("EAP-Request/EAP-TLS is not a Start: flags %#x" % flags)
        if flags & (radius.EAP_TLS_L | radius.EAP_TLS_M):
            raise AssertionError("EAP-TLS Start is fragmented: flags %#x" % flags)
        if data:
            raise AssertionError("EAP-TLS Start carried data: %r" % data)
        self.identifier = identifier
        return identifier

    def start(self):
        """Identity -> EAP-Request/EAP-TLS Start; leaves peer.identifier at the Start id."""
        identity = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY,
                                     self.identity.encode())
        reply = self.send_eap(identity)
        self.expect_start(reply)

    def expect_fragment_ack(self, reply):
        """Expect an empty EAP-Request/EAP-TLS ACK (flags 0) for a client fragment."""
        if reply.code_name != "Access-Challenge":
            raise AssertionError("expected Access-Challenge fragment ACK, got %s: %r"
                                 % (reply.code_name, radius.eap_from_reply(reply)))
        identifier, flags, data, _ = self.parse_request(radius.eap_from_reply(reply))
        if flags or data:
            raise AssertionError("fragment ACK carried flags %#x and %d data bytes"
                                 % (flags, len(data)))
        self.client_fragment_acks += 1
        self.identifier = identifier

    def expect_success(self, reply, ack_identifier):
        """Assert reply is an Access-Accept carrying a matching EAP-Success.

        RFC 3748 4.2: EAP-Success is the 4-byte header alone, so the Length
        field must be 4. A four-byte reply whose Length field claims a longer
        packet is malformed and must not pass as a complete EAP-Success.
        """
        if reply.code_name != "Access-Accept":
            raise AssertionError("expected Access-Accept after the final ACK, got %s: %r"
                                 % (reply.code_name, radius.eap_from_reply(reply)))
        eap = radius.eap_from_reply(reply)
        if len(eap) != 4:
            raise AssertionError("EAP-Success must be a 4-byte packet, got %r" % eap)
        code, identifier, length = struct.unpack("!BBH", eap)
        if code != radius.EAP_SUCCESS:
            raise AssertionError("expected EAP-Success (3), got EAP code %d: %r" % (code, eap))
        if length != 4:
            raise AssertionError("EAP-Success Length field is %d, expected 4: %r"
                                 % (length, eap))
        if identifier != ack_identifier:
            raise AssertionError("EAP-Success identifier %d, ACK identifier %d"
                                 % (identifier, ack_identifier))
        if reply.get(radius.STATE):
            raise AssertionError("Access-Accept carries State: %r" % reply.get(radius.STATE))

    def peer_fragment_size(self):
        """Largest TLS fragment that keeps an Access-Request within 4096 bytes.

        The RADIUS header, User-Name, State, Proxy-State values, this
        request's Framed-MTU/NAS-Port-Type attributes, the
        Message-Authenticator and the two-byte EAP-Message headers count.
        The first fragment also carries the 4-byte TLS Message Length.
        """
        overhead = 20 + 2 + len(self.identity.encode())
        if self.message_authenticator:
            overhead += 18
        if self.state:
            overhead += 2 + len(self.state)
        if self.proxy_state is not None:
            values = self.proxy_state if isinstance(self.proxy_state, (list, tuple)) else [self.proxy_state]
            overhead += sum(2 + len(value) for value in values)
        if self.framed_mtu is not None:
            overhead += 6
        if self.nas_port_type is not None and (not self.nas_port_type_later or self.requests_sent):
            overhead += 6
        room = 4096 - overhead
        fragment = PEER_FRAGMENT
        while fragment > 0:
            eap_len = 10 + fragment     # header, type, flags, TLS Message Length
            chunks = (eap_len + 252) // 253
            if eap_len + 2 * chunks <= room:
                return fragment
            fragment -= 1
        raise AssertionError("no TLS fragment fits a 4096-byte Access-Request")

    def send_tls_flight(self, out):
        """Send a client TLS flight, fragmenting it when it exceeds PEER_FRAGMENT.

        RFC 5216 2.1.5: the first fragment carries L and the 4-byte total, M is
        set on all but the last fragment, and each fragment with M is answered
        by an empty EAP-Request/EAP-TLS ACK whose identifier the next fragment
        echoes. Returns the reply to the last fragment.
        """
        fragment = self.peer_fragment_size()
        if len(out) <= fragment:
            return self.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE,
                                                       self.identifier, 0, out))
        total = len(out)
        offset = 0
        while True:
            chunk = out[offset:offset + fragment]
            first = offset == 0
            offset += len(chunk)
            more = offset < total
            flags = radius.EAP_TLS_L if first else 0
            if more:
                flags |= radius.EAP_TLS_M
            packet = radius.eap_tls_packet(radius.EAP_RESPONSE, self.identifier,
                                           flags, chunk, total=total)
            reply = self.send_eap(packet)
            if not more:
                return reply
            self.expect_fragment_ack(reply)

    @staticmethod
    def parse_request(eap):
        """(identifier, flags, data, announced total) of an EAP-Request/EAP-TLS."""
        if len(eap) < 4:
            raise AssertionError("EAP-Request shorter than 4 bytes: %r" % eap)
        code, identifier, length = struct.unpack("!BBH", eap[:4])
        if code != radius.EAP_REQUEST:
            raise AssertionError("expected EAP-Request, got EAP code %d: %r" % (code, eap))
        if length < 6 or length > len(eap):
            raise AssertionError("bad EAP length %d in %r" % (length, eap))
        if eap[4] != radius.EAP_TYPE_TLS:
            raise AssertionError("expected EAP-TLS, got EAP type %d" % eap[4])
        flags = eap[5]
        off = 6
        total = None
        if flags & radius.EAP_TLS_L:
            if length < 10:
                raise AssertionError("EAP-TLS L flag without a 4-byte length")
            total = struct.unpack("!I", eap[6:10])[0]
            off = 10
        return identifier, flags, eap[off:length], total

    def receive_request(self, reply):
        """One EAP-Request/EAP-TLS, reassembling fragments; returns (identifier, data).

        RFC 5216 3.1: the TLS Message Length is required on the first fragment
        of a fragmented flight and must not appear on later fragments, where
        it must not overwrite the total announced by the first. An
        unfragmented Start carries neither M nor L. RFC 3748 4.1: each new
        server Request advances the identifier by one; the server answers an
        ACK and never retransmits a Request (the NAS retransmits
        Access-Requests), so a repeated identifier is a server bug and is
        rejected. RFC 5216 2.1.5: M claims that more fragments follow,
        so a fragment whose accumulated bytes reach the announced total is
        inconsistent and is rejected, as eap.c does.
        """
        chunks = []
        received = 0
        total = None
        first = True
        previous_eap = None
        while True:
            if reply.code_name != "Access-Challenge":
                raise AssertionError("expected Access-Challenge, got %s: %r"
                                     % (reply.code_name, radius.eap_from_reply(reply)))
            eap = radius.eap_from_reply(reply)
            self.max_request_len = max(self.max_request_len, len(eap))
            identifier, flags, data, announced = self.parse_request(eap)
            if flags & radius.EAP_TLS_S:
                raise AssertionError(
                    "S flag on a TLS flight; RFC 5216 3.1 allows it only in Start: flags %#x"
                    % flags)
            if previous_eap is not None:
                previous_identifier = previous_eap[1]
                if identifier == previous_identifier:
                    # RFC 3748 4.1: a new Request advances the identifier;
                    # the server answers an ACK and never retransmits a
                    # Request, so a repeated identifier is a server bug.
                    # ACKing it again would loop forever against a server
                    # that repeats one fragment.
                    raise AssertionError(
                        "server repeated EAP identifier %d: %r"
                        % (identifier, eap))
                expected = (previous_identifier + 1) & 0xff
                if identifier != expected:
                    raise AssertionError(
                        "EAP identifier %d does not follow %d (expected %d)"
                        % (identifier, previous_identifier, expected))
            if first:
                if flags & radius.EAP_TLS_M and announced is None:
                    raise AssertionError(
                        "first fragment of a fragmented flight has no TLS Message Length: flags %#x" % flags)
                total = announced
            elif announced is not None:
                raise AssertionError(
                    "TLS Message Length is only allowed on the first fragment: flags %#x" % flags)
            if data:
                self.tls_requests += 1
            chunks.append(data)
            received += len(data)
            previous_eap = eap
            if not flags & radius.EAP_TLS_M:
                break
            if total is not None and received >= total:
                raise AssertionError(
                    "More-bit fragment at/after the announced total: %d of %d bytes"
                    % (received, total))
            if not data:
                # RFC 5216 2.1.5: a fragment with M set carries more bytes;
                # an empty one adds nothing and would keep the loop going.
                raise AssertionError(
                    "fragment with M set and no data: flags %#x" % flags)
            self.fragment_acks += 1
            reply = self.send_eap(radius.eap_tls_ack(identifier))
            first = False
        data = b"".join(chunks)
        if total is not None and len(data) != total:
            raise AssertionError("reassembled %d bytes, server announced %d" % (len(data), total))
        self.identifier = identifier
        return identifier, data

    def handshake_after_start(self, max_rounds=10):
        """Run the client TLS handshake after the EAP-TLS Start was received.

        Leaves the peer at the identifier of the server's final flight; the
        caller sends the final empty EAP-Response/EAP-TLS ACK. Separated from
        handshake_to_final_ack() so a test can pause between the Start and the
        TLS flight (the UDP context hold test does that).
        """
        for _ in range(max_rounds):
            try:
                self.sslobj.do_handshake()
            except ssl.SSLWantReadError:
                out = self.outgoing.read()
                if not out:
                    raise AssertionError("SSLObject wants to read but has no output for the server")
                reply = self.send_tls_flight(out)
                _, data = self.receive_request(reply)
                self.incoming.write(data)
                continue
            except ssl.SSLWantWriteError:
                # A memory BIO has no fixed size; retry after draining it.
                self.outgoing.read()
                continue
            # do_handshake() returned None: the client handshake is complete.
            # The server's final flight was received in the previous round;
            # its ACK identifier is the last server identifier seen.
            return self.identifier
        raise AssertionError("TLS handshake did not complete in %d rounds" % max_rounds)

    def handshake_to_final_ack(self, max_rounds=10):
        """Run the client handshake and return the server's final-flight identifier.

        The final server flight has been received and fed to the SSLObject,
        but its empty EAP-Response/EAP-TLS ACK has not been sent yet. This
        lets a test send a malformed ACK instead of the well-formed one.
        """
        identity = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY,
                                     self.identity.encode())
        reply = self.send_eap(identity)
        self.expect_start(reply)
        return self.handshake_after_start(max_rounds)

    def handshake_reply(self, max_rounds=10):
        """Run the client handshake and return (ACK identifier, reply to the final ACK).

        RFC 5216 2.1.3: after the server's final TLS flight the peer sends an
        empty EAP-Response/EAP-TLS ACK. The reply may be EAP-Success or
        EAP-Failure; the caller decides which one is expected.
        """
        ack_identifier = self.handshake_to_final_ack(max_rounds)
        reply = self.send_eap(radius.eap_tls_ack(ack_identifier))
        return ack_identifier, reply

    def handshake(self, max_rounds=10):
        """Identity -> TLS Start, then run the client handshake to EAP-Success.

        Returns the number of server TLS flights. Raises AssertionError when
        the server does not answer the final ACK with an Access-Accept
        carrying a matching 4-byte EAP-Success.
        """
        ack_identifier, reply = self.handshake_reply(max_rounds)
        self.expect_success(reply, ack_identifier)
        return self.tls_requests

    def handshake_until_alert(self, max_rounds=10):
        """Run the client handshake until the server sends a TLS alert.

        Returns (identifier, alert) of the EAP-Request/EAP-TLS carrying the
        alert. The caller answers it with an empty EAP-Response/EAP-TLS and
        expects EAP-Failure (RFC 5216 2.1.3). The server must not send
        EAP-Failure before that response; receive_request() would reject an
        Access-Reject here.
        """
        identity = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY,
                                     self.identity.encode())
        reply = self.send_eap(identity)
        self.expect_start(reply)

        for _ in range(max_rounds):
            try:
                self.sslobj.do_handshake()
            except ssl.SSLWantReadError:
                out = self.outgoing.read()
                if not out:
                    raise AssertionError("SSLObject wants to read but has no output for the server")
                reply = self.send_tls_flight(out)
                identifier, data = self.receive_request(reply)
                if len(data) >= 5 and data[0] == 21:      # TLS alert record
                    return identifier, data
                self.incoming.write(data)
                continue
            except ssl.SSLWantWriteError:
                self.outgoing.read()
                continue
            raise AssertionError("TLS handshake completed without a server alert")
        raise AssertionError("no TLS alert in %d rounds" % max_rounds)


class _EapPeerFakeCa:
    def context(self, **kwargs):
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        return ctx


class _EapPeerFakeReply:
    def __init__(self, verdict):
        self.code_name = "Access-Reject"
        self.message_authenticator = verdict

    def get(self, attr_type):
        return []


class _EapPeerFakeClient:
    def __init__(self, verdict):
        self.verdict = verdict

    def exchange(self, request, message_authenticator=False):
        return _EapPeerFakeReply(self.verdict)


class _EapPeerFakeChallenge:
    """An Access-Challenge carrying one EAP packet, for the Start-bit tests."""

    def __init__(self, eap):
        self.code_name = "Access-Challenge"
        self.message_authenticator = True
        self.eap = eap

    def get(self, attr_type):
        if attr_type == radius.EAP_MESSAGE:
            return [self.eap]
        return []


class _EapPeerFakeChallengeClient:
    """Answers every Access-Request with the same Access-Challenge."""

    def __init__(self, eap):
        self.eap = eap

    def exchange(self, request, message_authenticator=False):
        return _EapPeerFakeChallenge(self.eap)


class _EapPeerFakeChallengeSequenceClient:
    """Answers Access-Requests with the given Access-Challenges, in order."""

    def __init__(self, eaps):
        self.eaps = list(eaps)
        self.exchanges = 0

    def exchange(self, request, message_authenticator=False):
        if self.exchanges >= len(self.eaps):
            raise AssertionError("unexpected Access-Request: %r" % request)
        eap = self.eaps[self.exchanges]
        self.exchanges += 1
        return _EapPeerFakeChallenge(eap)


class _EapPeerFakeAccept:
    """An Access-Accept carrying one EAP packet, for the EAP-Success tests."""

    def __init__(self, eap, state=None):
        self.code_name = "Access-Accept"
        self.eap = eap
        self.state = state

    def get(self, attr_type):
        if attr_type == radius.EAP_MESSAGE:
            return [self.eap]
        if attr_type == radius.STATE and self.state is not None:
            return [self.state]
        return []


class EapTlsPeerStartBitCheck(unittest.TestCase):
    """EAP review 16: a Start must carry the S bit, not merely be empty.

    RFC 5216 3.1: S appears only in the EAP-Request/EAP-TLS Start, which
    carries no TLS data. An empty fragment ACK (flags 0) also carries no
    data, so without the S check it would pass for a Start.
    """

    def peer(self, client=None):
        return EapTlsPeer(client or _EapPeerFakeClient(True), _EapPeerFakeCa(),
                          "cert-user")

    def test_empty_request_without_start_bit_is_rejected(self):
        reply = _EapPeerFakeChallenge(
            radius.eap_tls_packet(radius.EAP_REQUEST, 7, 0, b""))
        with self.assertRaisesRegex(AssertionError, "not a Start"):
            self.peer().expect_start(reply)

    def test_start_path_rejects_empty_request_without_start_bit(self):
        eap = radius.eap_tls_packet(radius.EAP_REQUEST, 7, 0, b"")
        peer = self.peer(_EapPeerFakeChallengeClient(eap))
        with self.assertRaisesRegex(AssertionError, "not a Start"):
            peer.start()

    def test_fragmented_start_is_rejected(self):
        reply = _EapPeerFakeChallenge(
            radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                  radius.EAP_TLS_S | radius.EAP_TLS_L, b"", total=0))
        with self.assertRaisesRegex(AssertionError, "fragmented"):
            self.peer().expect_start(reply)

    def test_start_bit_is_accepted(self):
        peer = self.peer()
        reply = _EapPeerFakeChallenge(
            radius.eap_tls_packet(radius.EAP_REQUEST, 7, radius.EAP_TLS_S))
        self.assertEqual(peer.expect_start(reply), 7)
        self.assertEqual(peer.identifier, 7)

    def test_s_on_a_tls_flight_is_rejected(self):
        reply = _EapPeerFakeChallenge(
            radius.eap_tls_packet(radius.EAP_REQUEST, 7, radius.EAP_TLS_S, b"a"))
        with self.assertRaisesRegex(AssertionError, "S flag on a TLS flight"):
            self.peer().receive_request(reply)


class EapTlsPeerFragmentLengthCheck(unittest.TestCase):
    """EAP review 17: a fragmented flight needs L on its first fragment only.

    RFC 5216 3.1: the TLS Message Length is required on the first fragment of
    a fragmented flight and must not appear on later fragments, where it must
    not overwrite the total announced by the first. An unfragmented Start
    carries neither M nor L.
    """

    def peer(self, replies):
        return EapTlsPeer(_EapPeerFakeChallengeSequenceClient(replies),
                          _EapPeerFakeCa(), "cert-user")

    def test_first_fragment_without_length_is_rejected(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_M, b"a" * 10)
        with self.assertRaisesRegex(AssertionError, "no TLS Message Length"):
            self.peer([]).receive_request(_EapPeerFakeChallenge(first))

    def test_length_on_later_fragment_is_rejected(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=100)
        later = radius.eap_tls_packet(radius.EAP_REQUEST, 8,
                                      radius.EAP_TLS_L, b"b" * 10, total=200)
        with self.assertRaisesRegex(AssertionError, "only allowed on the first fragment"):
            self.peer([later]).receive_request(_EapPeerFakeChallenge(first))

    def test_fragmented_flight_with_length_on_first_fragment_is_accepted(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=20)
        last = radius.eap_tls_packet(radius.EAP_REQUEST, 8, 0, b"b" * 10)
        peer = self.peer([last])
        identifier, data = peer.receive_request(_EapPeerFakeChallenge(first))
        self.assertEqual(identifier, 8)
        self.assertEqual(data, b"a" * 10 + b"b" * 10)
        self.assertEqual(peer.fragment_acks, 1)

    def test_unfragmented_request_without_length_is_accepted(self):
        start = radius.eap_tls_packet(radius.EAP_REQUEST, 7, radius.EAP_TLS_S)
        identifier = self.peer([]).expect_start(_EapPeerFakeChallenge(start))
        self.assertEqual(identifier, 7)


class EapTlsPeerFragmentIdentifierCheck(unittest.TestCase):
    """EAP review 13 and follow-up 2-1: server fragment identifiers.

    RFC 3748 4.1: every new Request advances the Identifier by one. The
    server answers an ACK and never retransmits a Request (the NAS
    retransmits Access-Requests), so any repeated identifier is a server
    bug. eap.c increments the identifier per fragment, but the peer used to
    accept any identifier, and it ACKed an identical repeat again, which
    looped until the harness timeout against a server repeating one
    fragment.
    """

    def peer(self, replies):
        return EapTlsPeer(_EapPeerFakeChallengeSequenceClient(replies),
                          _EapPeerFakeCa(), "cert-user")

    def test_repeated_identifier_with_different_content_is_rejected(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=20)
        repeated = radius.eap_tls_packet(radius.EAP_REQUEST, 7, 0, b"b" * 10)
        with self.assertRaisesRegex(AssertionError,
                                    "server repeated EAP identifier 7"):
            self.peer([repeated]).receive_request(_EapPeerFakeChallenge(first))

    def test_non_consecutive_identifier_is_rejected(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=20)
        skipped = radius.eap_tls_packet(radius.EAP_REQUEST, 9, 0, b"b" * 10)
        with self.assertRaisesRegex(AssertionError,
                                    "EAP identifier 9 does not follow 7"):
            self.peer([skipped]).receive_request(_EapPeerFakeChallenge(first))

    def test_identical_repeated_fragment_is_rejected(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=20)
        last = radius.eap_tls_packet(radius.EAP_REQUEST, 8, 0, b"b" * 10)
        peer = self.peer([first, last])
        with self.assertRaisesRegex(AssertionError,
                                    "server repeated EAP identifier 7"):
            peer.receive_request(_EapPeerFakeChallenge(first))
        self.assertEqual(peer.fragment_acks, 1,
                         "repeated fragment was ACKed again")
        self.assertEqual(peer.tls_requests, 1,
                         "repeated fragment was appended twice")

    def test_repeated_fragment_does_not_loop_on_acks(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=20)
        # A fake server that answers every ACK with the same fragment. Before
        # the fix the peer ACKed each copy and kept sending Access-Requests
        # until the harness timeout.
        client = _EapPeerFakeChallengeSequenceClient([first] * 8)
        peer = EapTlsPeer(client, _EapPeerFakeCa(), "cert-user")
        with self.assertRaisesRegex(AssertionError,
                                    "server repeated EAP identifier 7"):
            peer.receive_request(_EapPeerFakeChallenge(first))
        self.assertEqual(client.exchanges, 1,
                         "peer sent another Access-Request for the repeat")
        self.assertEqual(peer.fragment_acks, 1)

    def test_consecutive_identifiers_are_accepted(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=20)
        last = radius.eap_tls_packet(radius.EAP_REQUEST, 8, 0, b"b" * 10)
        peer = self.peer([last])
        identifier, data = peer.receive_request(_EapPeerFakeChallenge(first))
        self.assertEqual(identifier, 8)
        self.assertEqual(data, b"a" * 10 + b"b" * 10)
        self.assertEqual(peer.fragment_acks, 1)

    def test_identifier_wraps_from_255_to_0(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 255,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=20)
        last = radius.eap_tls_packet(radius.EAP_REQUEST, 0, 0, b"b" * 10)
        peer = self.peer([last])
        identifier, data = peer.receive_request(_EapPeerFakeChallenge(first))
        self.assertEqual(identifier, 0)
        self.assertEqual(data, b"a" * 10 + b"b" * 10)


class EapTlsPeerFragmentTotalCheck(unittest.TestCase):
    """EAP review 14: a More-bit fragment must not reach the announced total.

    RFC 5216 2.1.5: M claims that more fragments follow. Once the accumulated
    bytes reach the TLS Message Length, that claim is inconsistent; eap.c
    answers such a fragment with EAP-Failure instead of an ACK, and the peer
    must reject it too. Without the check the fragment was ACKed and an empty
    final fragment then satisfied the post-loop length check.
    """

    def peer(self, replies):
        return EapTlsPeer(_EapPeerFakeChallengeSequenceClient(replies),
                          _EapPeerFakeCa(), "cert-user")

    def test_more_bit_fragment_at_total_is_rejected(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=10)
        last = radius.eap_tls_packet(radius.EAP_REQUEST, 8, 0, b"")
        with self.assertRaisesRegex(AssertionError,
                                    "More-bit fragment at/after the announced total"):
            self.peer([last]).receive_request(_EapPeerFakeChallenge(first))

    def test_more_bit_fragment_past_total_is_rejected(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=5)
        last = radius.eap_tls_packet(radius.EAP_REQUEST, 8, 0, b"")
        with self.assertRaisesRegex(AssertionError,
                                    "More-bit fragment at/after the announced total"):
            self.peer([last]).receive_request(_EapPeerFakeChallenge(first))

    def test_intermediate_more_bit_fragment_reaching_total_is_rejected(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=20)
        second = radius.eap_tls_packet(radius.EAP_REQUEST, 8,
                                       radius.EAP_TLS_M, b"b" * 10)
        last = radius.eap_tls_packet(radius.EAP_REQUEST, 9, 0, b"")
        with self.assertRaisesRegex(AssertionError,
                                    "More-bit fragment at/after the announced total"):
            self.peer([second, last]).receive_request(_EapPeerFakeChallenge(first))

    def test_valid_fragmented_flight_is_accepted(self):
        first = radius.eap_tls_packet(radius.EAP_REQUEST, 7,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"a" * 10, total=20)
        last = radius.eap_tls_packet(radius.EAP_REQUEST, 8, 0, b"b" * 10)
        peer = self.peer([last])
        identifier, data = peer.receive_request(_EapPeerFakeChallenge(first))
        self.assertEqual(identifier, 8)
        self.assertEqual(data, b"a" * 10 + b"b" * 10)
        self.assertEqual(peer.fragment_acks, 1)
        self.assertEqual(peer.tls_requests, 2)


class EapTlsPeerMessageAuthenticatorCheck(unittest.TestCase):
    """EAP review 15: the peer send helpers reject a reply without a valid MA.

    Client.exchange() records None when the reply's Message-Authenticator is
    missing and False when it is wrong, after checking the Response
    Authenticator. The helpers must not accept such a reply.
    """

    def peer(self, verdict):
        return EapTlsPeer(_EapPeerFakeClient(verdict), _EapPeerFakeCa(), "cert-user")

    def assert_helpers_reject(self, verdict):
        helpers = (
            ("send_eap", lambda peer: peer.send_eap(radius.eap_tls_ack(1))),
            ("send_eap_start", lambda peer: peer.send_eap_start()),
            ("send_eap_state", lambda peer: peer.send_eap_state(
                radius.eap_tls_ack(1), b"state")),
        )
        for name, send in helpers:
            with self.subTest(helper=name, verdict=verdict):
                with self.assertRaisesRegex(AssertionError, "Message-Authenticator"):
                    send(self.peer(verdict))

    def test_missing_message_authenticator_is_rejected(self):
        self.assert_helpers_reject(None)

    def test_wrong_message_authenticator_is_rejected(self):
        self.assert_helpers_reject(False)


class EapReplyMessageAuthenticatorCheck(unittest.TestCase):
    """EAP review follow-up 12: the shared reply verdict helper.

    Direct Client.exchange() calls must not accept a reply whose recorded
    Message-Authenticator verdict is missing or wrong.
    """

    def test_valid_message_authenticator_is_accepted(self):
        assert_reply_message_authenticator(_EapPeerFakeReply(True))

    def test_missing_message_authenticator_is_rejected(self):
        with self.assertRaisesRegex(AssertionError, "Message-Authenticator"):
            assert_reply_message_authenticator(_EapPeerFakeReply(None))

    def test_wrong_message_authenticator_is_rejected(self):
        with self.assertRaisesRegex(AssertionError, "Message-Authenticator"):
            assert_reply_message_authenticator(_EapPeerFakeReply(False))

    def test_expected_missing_message_authenticator_is_accepted(self):
        assert_reply_message_authenticator(_EapPeerFakeReply(None), None)

    def test_expected_wrong_message_authenticator_is_accepted(self):
        assert_reply_message_authenticator(_EapPeerFakeReply(False), False)


class EapTlsPeerSuccessLengthCheck(unittest.TestCase):
    """EAP review 18: EAP-Success must announce its real length.

    RFC 3748 4.2: the Length field covers the whole EAP packet. EAP-Success
    is the 4-byte header alone, so a four-byte reply whose Length field
    claims 8 bytes must not pass as a complete EAP-Success.
    """

    def peer(self):
        return EapTlsPeer(_EapPeerFakeClient(True), _EapPeerFakeCa(), "cert-user")

    def test_length_field_longer_than_packet_is_rejected(self):
        eap = struct.pack("!BBH", radius.EAP_SUCCESS, 7, 8)
        with self.assertRaisesRegex(AssertionError, "Length field"):
            self.peer().expect_success(_EapPeerFakeAccept(eap), 7)

    def test_valid_success_is_accepted(self):
        eap = struct.pack("!BBH", radius.EAP_SUCCESS, 7, 4)
        self.peer().expect_success(_EapPeerFakeAccept(eap), 7)


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsPeer(EapTlsPeer):
    """An EAP-TTLS peer over ssl.SSLObject and memory BIOs (TLS 1.2 only).

    Every packet uses the TTLS header: type 21 and one Flags byte carrying
    L/M/S with the Version in its low three bits (RFC 5281 3.1). Server
    fragments are reassembled; each fragment with M set is ACKed with an
    empty EAP-Response/EAP-TTLS. After the TLS handshake the server starts
    phase 2 with an empty EAP-Request/EAP-TTLS (no AVPs, Version 0);
    phase2_write() sends the tunneled AVPs.
    """

    def parse_ttls_request(self, eap):
        """(identifier, flags, version, data, announced total) of EAP-Request/TTLS."""
        if len(eap) < 4:
            raise AssertionError("EAP-Request shorter than 4 bytes: %r" % eap)
        code, identifier, length = struct.unpack("!BBH", eap[:4])
        if code != radius.EAP_REQUEST:
            raise AssertionError("expected EAP-Request, got EAP code %d: %r" % (code, eap))
        if length < 6 or length > len(eap):
            raise AssertionError("bad EAP length %d in %r" % (length, eap))
        if eap[4] != radius.EAP_TYPE_TTLS:
            raise AssertionError("expected EAP-TTLS, got EAP type %d" % eap[4])
        flags = eap[5]
        version = flags & 0x07
        flags &= 0xE0
        off = 6
        total = None
        if flags & radius.EAP_TTLS_L:
            if length < 10:
                raise AssertionError("EAP-TTLS L flag without a 4-byte length")
            total = struct.unpack("!I", eap[6:10])[0]
            off = 10
        return identifier, flags, version, eap[off:length], total

    def expect_start(self, reply):
        """Assert reply is an EAP-Request/EAP-TTLS Start; return its identifier.

        The base helper parses EAP-TLS; EAP-TTLS carries the Version in the
        low three bits of the flags byte, so it needs its own check.
        """
        if reply.code_name != "Access-Challenge":
            raise AssertionError("expected Access-Challenge Start, got %s: %r"
                                 % (reply.code_name, radius.eap_from_reply(reply)))
        eap = radius.eap_from_reply(reply)
        self.max_request_len = max(self.max_request_len, len(eap))
        identifier, flags, version, data, _ = self.parse_ttls_request(eap)
        if flags != radius.EAP_TTLS_S:
            raise AssertionError("EAP-Request/EAP-TTLS is not a Start: flags %#x" % flags)
        if version != radius.EAP_TTLS_VERSION:
            raise AssertionError("EAP-TTLS Start carried version %d" % version)
        if data:
            raise AssertionError("EAP-TTLS Start carried data: %r" % data)
        self.identifier = identifier
        return identifier

    def expect_fragment_ack(self, reply):
        """Expect an empty EAP-Request/EAP-TTLS ACK (flags 0, Version 0)."""
        if reply.code_name != "Access-Challenge":
            raise AssertionError("expected Access-Challenge fragment ACK, got %s: %r"
                                 % (reply.code_name, radius.eap_from_reply(reply)))
        identifier, flags, version, data, _ = self.parse_ttls_request(radius.eap_from_reply(reply))
        if flags or version or data:
            raise AssertionError("TTLS fragment ACK carried flags %#x, version %d, %d data bytes"
                                 % (flags, version, len(data)))
        self.client_fragment_acks += 1
        self.identifier = identifier

    def send_tls_flight(self, out):
        """Send a client TLS flight with TTLS headers, fragmenting when needed."""
        if len(out) <= EAP_MAX_FRAGMENT:
            return self.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                       self.identifier, 0, data=out))
        total = len(out)
        offset = 0
        while True:
            chunk = out[offset:offset + EAP_MAX_FRAGMENT]
            first = offset == 0
            offset += len(chunk)
            more = offset < total
            flags = radius.EAP_TTLS_L if first else 0
            if more:
                flags |= radius.EAP_TTLS_M
            packet = radius.eap_ttls_packet(radius.EAP_RESPONSE, self.identifier,
                                            flags, data=chunk, total=total)
            reply = self.send_eap(packet)
            if not more:
                return reply
            self.expect_fragment_ack(reply)

    def receive_request(self, reply):
        """One EAP-Request/EAP-TTLS, reassembling fragments; returns (identifier, data)."""
        chunks = []
        total = None
        while True:
            if reply.code_name != "Access-Challenge":
                raise AssertionError("expected Access-Challenge, got %s: %r"
                                     % (reply.code_name, radius.eap_from_reply(reply)))
            identifier, flags, version, data, announced = self.parse_ttls_request(
                radius.eap_from_reply(reply))
            if version != radius.EAP_TTLS_VERSION:
                raise AssertionError("server sent EAP-TTLS version %d" % version)
            if announced is not None:
                total = announced
            if data:
                self.tls_requests += 1
            chunks.append(data)
            if not flags & radius.EAP_TTLS_M:
                break
            self.fragment_acks += 1
            reply = self.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                         identifier, 0))
        data = b"".join(chunks)
        if total is not None and len(data) != total:
            raise AssertionError("reassembled %d bytes, server announced %d" % (len(data), total))
        self.identifier = identifier
        return identifier, data

    def start(self):
        """Identity -> EAP-Request/EAP-TTLS Start; leaves peer.identifier at Start id."""
        identity = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY,
                                     self.identity.encode())
        reply = self.send_eap(identity)
        identifier, flags, version, data, _ = self.parse_ttls_request(radius.eap_from_reply(reply))
        if flags != radius.EAP_TTLS_S or version != radius.EAP_TTLS_VERSION or data:
            raise AssertionError("bad EAP-TTLS Start: flags %#x, version %d, %d data bytes"
                                 % (flags, version, len(data)))
        self.identifier = identifier

    def handshake_phase2(self, max_rounds=10):
        """Run the TLS handshake and return the empty phase-2 request.

        Returns (final ACK identifier, phase-2 request identifier, reply).
        RFC 5281 3.2: the peer ACKs the server's final TLS flight with an
        empty EAP-Response/EAP-TTLS; the server then starts phase 2.
        """
        self.start()
        for _ in range(max_rounds):
            try:
                self.sslobj.do_handshake()
            except ssl.SSLWantReadError:
                out = self.outgoing.read()
                if not out:
                    raise AssertionError("SSLObject wants to read but has no output for the server")
                reply = self.send_tls_flight(out)
                _, data = self.receive_request(reply)
                self.incoming.write(data)
                continue
            except ssl.SSLWantWriteError:
                self.outgoing.read()
                continue
            ack_identifier = self.identifier
            reply = self.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                         ack_identifier, 0))
            if reply.code_name != "Access-Challenge":
                raise AssertionError("expected the phase-2 Access-Challenge, got %s: %r"
                                     % (reply.code_name, radius.eap_from_reply(reply)))
            identifier, flags, version, data, _ = self.parse_ttls_request(
                radius.eap_from_reply(reply))
            if flags or version != radius.EAP_TTLS_VERSION or data:
                raise AssertionError("bad phase-2 request: flags %#x, version %d, %d data bytes"
                                     % (flags, version, len(data)))
            self.identifier = identifier
            return ack_identifier, identifier, reply
        raise AssertionError("TLS handshake did not complete in %d rounds" % max_rounds)

    def answer_alert(self, reply):
        """Answer a TTLS Challenge carrying a TLS alert; returns the next reply."""
        if reply.code_name != "Access-Challenge":
            return reply
        identifier, _, _, data, _ = self.parse_ttls_request(radius.eap_from_reply(reply))
        if not data or data[0] != 21:
            raise AssertionError("expected a TLS alert, got %r" % data[:8])
        return self.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE, identifier, 0))

    def phase2_write(self, data):
        """Write application data through the TLS tunnel as EAP-Response/TTLS.

        ssl.SSLObject.write() emits one or more TLS records into the outgoing
        memory BIO; those ciphertext bytes are the EAP-TTLS phase-2 payload.
        """
        written = self.sslobj.write(data)
        if written != len(data):
            raise AssertionError("SSLObject wrote %d of %d bytes" % (written, len(data)))
        out = self.outgoing.read()
        if not out:
            raise AssertionError("SSLObject produced no TLS record for %d bytes" % len(data))
        return self.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                    self.identifier, 0, data=out))

    def phase2_write_l(self, data, total=None):
        """Write application data with the TTLS L flag and a TLS Message Length.

        RFC 5281 3.2: L marks the first fragment and carries the four-octet
        TLS Message Length before the TLS data.
        """
        written = self.sslobj.write(data)
        if written != len(data):
            raise AssertionError("SSLObject wrote %d of %d bytes" % (written, len(data)))
        out = self.outgoing.read()
        if not out:
            raise AssertionError("SSLObject produced no TLS record for %d bytes" % len(data))
        return self.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                    self.identifier, radius.EAP_TTLS_L,
                                                    data=out,
                                                    total=len(out) if total is None else total))

    def phase2_write_flags(self, data, flags, total=None):
        """Write application data with explicit TTLS flags (for fragment tests)."""
        written = self.sslobj.write(data)
        if written != len(data):
            raise AssertionError("SSLObject wrote %d of %d bytes" % (written, len(data)))
        out = self.outgoing.read()
        if not out:
            raise AssertionError("SSLObject produced no TLS record for %d bytes" % len(data))
        return self.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                    self.identifier, flags,
                                                    data=out, total=total))

    def phase2_write_split(self, data, split):
        """Send one TLS record split across two EAP-Response/TTLS packets."""
        written = self.sslobj.write(data)
        if written != len(data):
            raise AssertionError("SSLObject wrote %d of %d bytes" % (written, len(data)))
        out = self.outgoing.read()
        if split <= 0 or split >= len(out):
            raise AssertionError("split %d outside a %d-byte TLS record" % (split, len(out)))
        first = self.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                     self.identifier, 0, data=out[:split]))
        self.expect_phase2_prompt(first)
        return self.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                    self.identifier, 0, data=out[split:]))

    def expect_phase2_prompt(self, reply):
        """Expect the server's empty EAP-Request/TTLS and adopt its identifier."""
        if reply.code_name != "Access-Challenge":
            raise AssertionError("expected a phase-2 prompt, got %s: %r"
                                 % (reply.code_name, radius.eap_from_reply(reply)))
        identifier, flags, version, data, _ = self.parse_ttls_request(
            radius.eap_from_reply(reply))
        if flags or version != radius.EAP_TTLS_VERSION or data:
            raise AssertionError("bad phase-2 prompt: flags %#x, version %d, %d data bytes"
                                 % (flags, version, len(data)))
        self.identifier = identifier
        return identifier

    def phase2_failure(self, reply):
        """Assert an Access-Reject carrying a 4-byte EAP-Failure; return its identifier."""
        if reply.code_name != "Access-Reject":
            raise AssertionError("expected Access-Reject, got %s: %r"
                                 % (reply.code_name, radius.eap_from_reply(reply)))
        eap = radius.eap_from_reply(reply)
        if len(eap) != 4:
            raise AssertionError("EAP-Failure must be 4 bytes, got %r" % eap)
        code, identifier, length = struct.unpack("!BBH", eap)
        if code != radius.EAP_FAILURE or length != 4:
            raise AssertionError("expected EAP-Failure, got %r" % eap)
        return identifier


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
@needs_loopback_net
class EapTlsTestCase(DaemonTestCase):
    """An EAP realm with TLS credentials from a throw-away CA.

    POLICY is the EAP policy with the CA's server certificate/key and root
    certificate; client certificates are issued by the same CA.
    """

    UDP = True
    POLICY = EAP_POLICY
    TLS_TRANSPORT = False

    @classmethod
    def server_certificate(cls):
        """(certificate, key) for the EAP TLS server; subclasses may override."""
        return cls.ca.server

    @classmethod
    def client_certificate(cls):
        """Client certificate presented by EapTlsPeer; subclasses may override."""
        return cls.ca.issue("cert-user", "/CN=cert-user")

    @classmethod
    def setUpClass(cls):
        cls.ca = tls.CA(cls.__name__ + "-ca")
        try:
            cls.client_cert = cls.client_certificate()
            # A subclass may set CONFIG = None to start its own daemon per
            # test; keep that None instead of overwriting it with POLICY,
            # so no unused class daemon is started before the test's own.
            if cls.CONFIG is not None:
                server = cls.server_certificate()
                if cls.TLS_TRANSPORT:
                    # TLS listener and EAP TLS both use the CA's server credentials.
                    cls.CONFIG = cls.POLICY % (server[0], server[1], cls.ca.cert,
                                               server[0], server[1], cls.ca.cert)
                else:
                    cls.CONFIG = cls.POLICY % (server[0], server[1], cls.ca.cert)
            super().setUpClass()
        except Exception:
            cls.ca.remove()
            raise

    @classmethod
    def tearDownClass(cls):
        try:
            super().tearDownClass()
        finally:
            if not cls._failed:
                cls.ca.remove()

    def radius(self, secret, **kw):
        kw.setdefault("source", "127.0.0.6")
        return super().radius(secret, **kw)

    def exchange_checked(self, client, request, message_authenticator=True,
                         expected: object = True):
        """Exchange request and assert the reply's Message-Authenticator verdict.

        Direct Client.exchange() calls bypass EapTlsPeer's check. Use this
        helper where a reply is expected so the recorded verdict is asserted
        too. expected may be False or None for a deliberately invalid reply.
        """
        reply = client.exchange(request, message_authenticator=message_authenticator)
        assert_reply_message_authenticator(reply, expected)
        return reply

    def client_hello_reply(self, client, state, identifier):
        """Answer the TLS Start (identifier) on the State with a ClientHello; return the reply."""
        peer = EapTlsPeer(client, self.ca, "cert-user", cert=self.client_cert)
        peer.state = state
        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            pass
        hello = peer.outgoing.read()
        self.assertTrue(hello, "no ClientHello produced")
        return peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE, identifier, 0, hello))

    def assert_server_flight(self, reply):
        """The reply to a ClientHello carries the server flight: a TLS handshake record."""
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        _, _, data, _ = EapTlsPeer.parse_request(radius.eap_from_reply(reply))
        self.assertTrue(data, "server sent no TLS data")
        self.assertEqual(data[0], 22, "expected a TLS handshake record, got %r" % data[:8])

    def assert_eap_failure(self, peer):
        """The final ACK gets an Access-Reject carrying EAP-Failure and its identifier."""
        ack_identifier, reply = peer.handshake_reply()
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        eap = radius.eap_from_reply(reply)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(struct.unpack("!BBH", eap),
                         (radius.EAP_FAILURE, ack_identifier, 4))

    def assert_access_accept_with_mppe_keys(self, peer):
        """The final ACK got an Access-Accept with EAP-Success and MS-MPPE keys."""
        if "crypto" not in features():
            self.skipTest("MS-MPPE keys need a build with WITH_CRYPTO")
        reply, request = peer.last_reply, peer.last_request
        self.assertIsNotNone(request)
        self.assertIsNotNone(reply)
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        eap = radius.eap_from_reply(reply)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(struct.unpack("!BBH", eap),
                         (radius.EAP_SUCCESS, peer.identifier, 4))
        recv_values = mppe_vsa_values(reply, MS_MPPE_RECV_KEY)
        send_values = mppe_vsa_values(reply, MS_MPPE_SEND_KEY)
        self.assertEqual(len(recv_values), 1, reply)
        self.assertEqual(len(send_values), 1, reply)
        recv_key, _ = mppe_decrypt(recv_values[0], b"radsecret", request.authenticator)
        send_key, _ = mppe_decrypt(send_values[0], b"radsecret", request.authenticator)
        self.assertEqual(len(recv_key), 32)
        self.assertEqual(len(send_key), 32)
        self.assertNotEqual(recv_key, bytes(32))
        self.assertNotEqual(send_key, bytes(32))
        self.assertNotEqual(recv_key, send_key)


class EapIdentity(EapTlsTestCase):
    """EAP-Response/Identity without State: a new session, EAP-Request/EAP-TLS Start."""

    def test_identity_gets_tls_start(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user")] + radius.eap_attributes(eap))
        r = self.exchange_checked(c, req)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        reply_eap = radius.eap_from_reply(r)
        self.assertGreaterEqual(len(reply_eap), 6, reply_eap)
        self.assertEqual(reply_eap[0], radius.EAP_REQUEST, reply_eap)
        self.assertEqual(reply_eap[4], radius.EAP_TYPE_TLS, reply_eap)
        self.assertTrue(reply_eap[5] & radius.EAP_TLS_S, reply_eap)
        self.assertTrue(r.get(radius.STATE), "Access-Challenge without State")

    def test_tls_realm_rejects_ttls_response(self):
        """A realm configured for EAP-TLS must not dispatch EAP-TTLS."""
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user")] + radius.eap_attributes(eap))
        r = c.exchange(req, message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        reply_eap = radius.eap_from_reply(r)
        identifier = reply_eap[1]
        state = (r.get(radius.STATE) or [None])[0]

        ttls = radius.eap_ttls_packet(radius.EAP_RESPONSE, identifier, 0)
        reply = c.exchange(access_request(ttls, state), message_authenticator=True)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))


class EapTtlsStart(EapTlsTestCase):
    """EAP-TTLS/PAP: Identity -> EAP-Request/TTLS Start with Version 0.

    This class pins the Start packet and the packet-layer failures; the TLS
    tunnel, phase 2, and inner PAP are covered by the classes below.
    """

    POLICY = EAP_TTLS_POLICY

    def ttls_start(self, c=None, identity=b"anonymous"):
        """Identity -> TTLS Start; returns (client, reply, State, Start identifier)."""
        if c is None:
            c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, identity)
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, identity)] + radius.eap_attributes(eap))
        r = c.exchange(req, message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        reply_eap = radius.eap_from_reply(r)
        self.assertEqual(len(reply_eap), 6, reply_eap)
        self.assertEqual(reply_eap[0], radius.EAP_REQUEST, reply_eap)
        self.assertEqual(reply_eap[4], radius.EAP_TYPE_TTLS, reply_eap)
        self.assertEqual(reply_eap[5], radius.EAP_TTLS_S, reply_eap)
        self.assertEqual(reply_eap[5] & 0x07, radius.EAP_TTLS_VERSION, reply_eap)
        self.assertEqual(reply_eap[6:], b"", reply_eap)
        state = (r.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "TTLS Start challenge without State")
        return c, r, state, reply_eap[1]

    def failure_identifier(self, reply):
        eap = radius.eap_from_reply(reply)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(struct.unpack("!BBH", eap)[0], radius.EAP_FAILURE, eap)
        return struct.unpack("!BBH", eap)[1]

    def test_identity_gets_ttls_start(self):
        self.ttls_start()

    def test_ttls_start_does_not_carry_tls_records(self):
        """Start is the header, type 21 and one Flags byte with S and Version 0."""
        _, _, _, _ = self.ttls_start()
        start = radius.eap_ttls_start(1)
        self.assertEqual(len(start), 6)
        self.assertEqual(start[5], radius.EAP_TTLS_S)
        self.assertEqual(start[5] & 0x07, radius.EAP_TTLS_VERSION)

    def test_nak_proposing_ttls_gets_ttls_start(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_NAK,
                                bytes([radius.EAP_TYPE_TTLS]))
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"anonymous")] + radius.eap_attributes(eap))
        r = c.exchange(req, message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        reply_eap = radius.eap_from_reply(r)
        self.assertEqual(reply_eap[4], radius.EAP_TYPE_TTLS, reply_eap)
        self.assertEqual(reply_eap[5], radius.EAP_TTLS_S, reply_eap)
        self.assertEqual(reply_eap[5] & 0x07, radius.EAP_TTLS_VERSION, reply_eap)

    def test_eap_start_identity_with_state_gets_ttls_start(self):
        c = self.radius("radsecret")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"anonymous"), (radius.EAP_MESSAGE, b"")])
        r = c.exchange(req, message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        eap = radius.eap_from_reply(r)
        self.assertEqual(eap[4], radius.EAP_TYPE_IDENTITY, eap)
        identifier = eap[1]
        state = (r.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "EAP-Start challenge without State")

        identity = radius.eap_packet(radius.EAP_RESPONSE, identifier,
                                     radius.EAP_TYPE_IDENTITY, b"anonymous")
        r2 = c.exchange(access_request(identity, state), message_authenticator=True)
        self.assertEqual(r2.code_name, "Access-Challenge", r2)
        reply_eap = radius.eap_from_reply(r2)
        self.assertEqual(reply_eap[4], radius.EAP_TYPE_TTLS, reply_eap)
        self.assertEqual(reply_eap[5], radius.EAP_TTLS_S, reply_eap)
        self.assertEqual(reply_eap[5] & 0x07, radius.EAP_TTLS_VERSION, reply_eap)
        self.assertEqual(r2.get(radius.STATE), [state], "State must stay the same")

    def test_ttls_version_other_than_zero_gets_failure(self):
        c, _, state, identifier = self.ttls_start()
        ttls = radius.eap_ttls_packet(radius.EAP_RESPONSE, identifier, 0, version=1)
        reply = c.exchange(access_request(ttls, state), message_authenticator=True)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(self.failure_identifier(reply), identifier)

    def test_ttls_version_one_in_flags_low_bits_gets_failure(self):
        """A Version 1 in the Flags low bits is parsed as 1 and gets EAP-Failure."""
        c, _, state, identifier = self.ttls_start()
        ttls = struct.pack("!BBH", radius.EAP_RESPONSE, identifier, 6) + \
            bytes([radius.EAP_TYPE_TTLS, 0x01])
        self.assertEqual(eap_parse_hdr(ttls)["version"], 1)
        reply = c.exchange(access_request(ttls, state), message_authenticator=True)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(self.failure_identifier(reply), identifier)

    def test_ttls_s_bit_in_response_gets_failure(self):
        """RFC 5281 3.1: S must not be set in an EAP-Response."""
        c, _, state, identifier = self.ttls_start()
        ttls = radius.eap_ttls_packet(radius.EAP_RESPONSE, identifier, radius.EAP_TTLS_S)
        reply = c.exchange(access_request(ttls, state), message_authenticator=True)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(self.failure_identifier(reply), identifier)

    def test_ttls_reserved_bits_are_ignored(self):
        """Reserved flag bits 0x18 are ignored; the tunnel stub then fails cleanly."""
        c, _, state, identifier = self.ttls_start()
        ttls = struct.pack("!BBH", radius.EAP_RESPONSE, identifier, 6) + \
            bytes([radius.EAP_TYPE_TTLS, 0x18])
        reply = c.exchange(access_request(ttls, state), message_authenticator=True)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(self.failure_identifier(reply), identifier)

    def test_short_ttls_packets_get_failure(self):
        """A TTLS packet without type/flags bytes is malformed."""
        c, _, state, identifier = self.ttls_start()
        for length in (4, 5):
            body = bytes([radius.EAP_TYPE_TTLS, 0, 0])[:max(0, length - 4)]
            eap = struct.pack("!BBH", radius.EAP_RESPONSE, identifier, length) + body
            reply = c.exchange(access_request(eap, state), message_authenticator=True)
            self.assertEqual(reply.code_name, "Access-Reject", reply)
            self.assertEqual(self.failure_identifier(reply), identifier)

    def test_ttls_realm_rejects_tls_response(self):
        """A realm configured for EAP-TTLS must not dispatch EAP-TLS."""
        c, _, state, identifier = self.ttls_start()
        tls = radius.eap_tls_packet(radius.EAP_RESPONSE, identifier, 0)
        reply = c.exchange(access_request(tls, state), message_authenticator=True)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(self.failure_identifier(reply), identifier)


class EapFullOutputQueue(EapTlsTestCase):
    """EAP review 30: a full output queue must not leave rad_read() touching
    the context that the reply path cleaned up.

    The client advertises a 1 KB receive buffer and does not read while it
    sends Identity responses, each echoing 15 maximum-size Proxy-State
    attributes. The replies (~3.8 KB) fill the socket; once
    MAXIMUM_QUEUED_PACKETS replies are queued, rad_send_eap_reply() cleans
    up the context. rad_read() must not write ctx->hdroff after that
    cleanup.

    EAP review follow-up 11: the close alone does not prove the queue-full
    path ran, because any other failure also closes the connection. The
    report() line that path writes is asserted from the daemon log.
    """

    POLICY = EAP_REPORT_POLICY
    STRESS = 30.0   # the worker reads slowly under load: the requests go out until the daemon closes the connection

    @unittest.skipUnless(LINUX, "relies on Linux TCP receive-buffer behaviour")
    def test_full_output_queue_closes_the_connection(self):
        sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.addCleanup(sock.close)
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 1024)
        # CI kernels autotune the receive window; clamp it so the daemon's
        # output queue fills instead of the kernel absorbing every reply.
        try:
            sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_WINDOW_CLAMP, 1024)
        except (AttributeError, OSError):
            pass
        sock.settimeout(10)
        sock.bind(("127.0.0.6", 0))
        sock.connect(self.daemon.addr)
        c = radius.Client(self.daemon.addr, "radsecret", tcp=True, sock=sock,
                          timeout=self.STRESS)
        self.addCleanup(c.close)

        eap = radius.eap_packet(radius.EAP_RESPONSE, 1,
                                radius.EAP_TYPE_IDENTITY, b"cert-user")
        attrs = [(radius.USER_NAME, b"cert-user")] + radius.eap_attributes(eap)
        attrs += [(radius.PROXY_STATE, b"x" * 253)] * 15
        request = radius.Packet(radius.ACCESS_REQUEST, attributes=attrs)
        data = request.encode("radsecret", message_authenticator=True)

        offset = self.baseline.logs.get("report", 0) if self.baseline else 0

        def queue_full():
            return "output queue full" in self.daemon.read_log("report", offset)

        # the send buffer of the daemon can hold many replies: send until the queue is full or the daemon closes
        closed = False
        deadline = time.monotonic() + self.STRESS
        while not closed and not queue_full():
            left = deadline - time.monotonic()
            if left <= 0:  # at the end of the budget the checks below decide
                break
            c.sock.settimeout(left)
            try:
                c.send_raw(data * 100)
            except (BrokenPipeError, ConnectionResetError):
                closed = True
            except TimeoutError:
                break

        # The client reads no reply before the report line: a reply read
        # makes room, and the output queue would not fill.
        self.wait_log("report", "output queue full", timeout=max(0.0, deadline - time.monotonic()))
        # require EOF or a reset, i.e. the daemon closed the connection
        if not closed:
            end = time.monotonic() + 10.0  # the daemon closes at the log line: this only bounds the run time
            try:
                while time.monotonic() < end:
                    c.sock.settimeout(max(0.001, end - time.monotonic()))
                    if not c.sock.recv(65536):
                        closed = True
                        break
            except ConnectionResetError:
                closed = True
            except TimeoutError:
                pass
        self.assertTrue(closed, "the daemon kept the connection open after a full output queue")


class EapTtlsHandshake(EapTlsTestCase):
    """EAP-TTLS shares the EAP-TLS handshake, fragmentation and ACK logic."""

    POLICY = EAP_TTLS_POLICY

    def peer(self):
        return EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous")

    def test_handshake_ends_in_empty_phase2_request(self):
        """After the final ACK the server starts phase 2 with an empty TTLS request."""
        peer = self.peer()
        ack_identifier, phase2_identifier, reply = peer.handshake_phase2()
        self.assertEqual(peer.sslobj.version(), "TLSv1.2")
        self.assertIsNotNone(peer.sslobj.getpeercert())
        self.assertGreater(peer.tls_requests, 0, "no EAP-Request/TTLS carried TLS data")

        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        eap = radius.eap_from_reply(reply)
        self.assertEqual(len(eap), 6, eap)
        self.assertEqual(struct.unpack("!BBH", eap[:4]),
                         (radius.EAP_REQUEST, phase2_identifier, 6))
        self.assertEqual(eap[4], radius.EAP_TYPE_TTLS, eap)
        self.assertEqual(eap[5], 0, eap)
        self.assertEqual(eap[5] & 0x07, radius.EAP_TTLS_VERSION, eap)
        self.assertEqual(eap[6:], b"")
        self.assertNotEqual(phase2_identifier, ack_identifier)
        self.assertTrue(reply.get(radius.STATE), "phase-2 request without State")

    def test_single_final_ack_starts_phase2(self):
        """A single-fragment final flight is completed by one client ACK.

        eapol_test sends exactly one empty EAP-Response/TTLS after the server
        final flight; the server must enter phase 2 then, not wait for a
        second ACK.
        """
        peer = self.peer()
        peer.start()
        for _ in range(10):
            try:
                peer.sslobj.do_handshake()
            except ssl.SSLWantReadError:
                out = peer.outgoing.read()
                if not out:
                    raise AssertionError("SSLObject wants to read but has no output")
                reply = peer.send_tls_flight(out)
                _, data = peer.receive_request(reply)
                peer.incoming.write(data)
                continue
            except ssl.SSLWantWriteError:
                peer.outgoing.read()
                continue
            break
        reply = peer.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                     peer.identifier, 0))
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        identifier, flags, version, data, _ = peer.parse_ttls_request(
            radius.eap_from_reply(reply))
        self.assertEqual(flags, 0, flags)
        self.assertEqual(version, radius.EAP_TTLS_VERSION, version)
        self.assertEqual(data, b"", data)
        self.assertNotEqual(identifier, peer.identifier)

    def test_phase2_response_gets_eap_failure(self):
        """An empty phase-2 response is invalid and fails closed."""
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                     phase2_identifier, 0))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, phase2_identifier, 4))

    def test_ttls13_only_client_is_rejected(self):
        """The TTLS tunnel uses the same TLS 1.2 pin as EAP-TLS."""
        peer = EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous",
                           versions=(ssl.TLSVersion.TLSv1_3, ssl.TLSVersion.TLSv1_3))
        peer.start()
        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            clienthello = peer.outgoing.read()
        else:
            raise AssertionError("TLS 1.3-only client handshake completed")
        self.assertTrue(clienthello, "client sent no ClientHello")
        reply = peer.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE, peer.identifier,
                                                     0, data=clienthello))
        reply = peer.answer_alert(reply)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(radius.eap_from_reply(reply)[0], radius.EAP_FAILURE, reply)


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsPhase2(EapTlsTestCase):
    """EAP-TTLS phase 2: decrypted AVPs and PAP validation.

    The TLS handshake is shared with EAP-TLS; phase 2 carries PAP AVPs as TLS
    application data. This policy has no PAP password for the inner user, so
    valid AVPs fail closed; EapTtlsPap covers successful local PAP.
    """

    POLICY = EAP_TTLS_POLICY

    def peer(self):
        return EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous")

    @staticmethod
    def pap_avps(user_name=b"alice", password=b"secret"):
        return radius.eap_ttls_avps(radius.eap_ttls_avp(radius.AVP_USER_NAME, user_name),
                                    radius.eap_ttls_avp(radius.AVP_USER_PASSWORD, password))

    def test_valid_pap_avps_get_failure(self):
        """Valid inner User-Name/User-Password reach authorization and fail closed."""
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(self.pap_avps())
        self.assertEqual(peer.phase2_failure(reply), phase2_identifier)

    def test_malformed_avp_gets_failure(self):
        """An AVP length below its 8-byte header is malformed, not incomplete."""
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + (4).to_bytes(3, "big")
        reply = peer.phase2_write(raw)
        self.assertEqual(peer.phase2_failure(reply), phase2_identifier)

    def test_truncated_avp_waits_then_empty_response_fails(self):
        """A truncated AVP may continue; an empty response then fails closed."""
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + \
            (100).to_bytes(3, "big") + b"x"
        reply = peer.phase2_write(raw)
        prompt_identifier = peer.expect_phase2_prompt(reply)
        reply = peer.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                     prompt_identifier, 0))
        self.assertEqual(peer.phase2_failure(reply), prompt_identifier)

    def test_missing_user_password_gets_failure(self):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(radius.eap_ttls_avp(radius.AVP_USER_NAME, b"alice"))
        self.assertEqual(peer.phase2_failure(reply), phase2_identifier)

    def test_empty_user_name_gets_failure(self):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(self.pap_avps(user_name=b""))
        self.assertEqual(peer.phase2_failure(reply), phase2_identifier)

    def test_empty_user_password_gets_failure(self):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(self.pap_avps(password=b""))
        self.assertEqual(peer.phase2_failure(reply), phase2_identifier)

    def test_oversized_user_password_gets_failure(self):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(self.pap_avps(password=b"x" * 129))
        self.assertEqual(peer.phase2_failure(reply), phase2_identifier)

    def test_unknown_mandatory_avp_gets_failure(self):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        unknown = radius.eap_ttls_avp(99, b"x", flags=radius.AVP_FLAG_M)
        reply = peer.phase2_write(radius.eap_ttls_avps(unknown, self.pap_avps()))
        self.assertEqual(peer.phase2_failure(reply), phase2_identifier)

    def test_unknown_optional_avp_is_ignored(self):
        """Unknown M=0 AVPs are skipped; the trailing AVP may still be split."""
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        avps = self.pap_avps()
        unknown = radius.eap_ttls_avp(99, b"x")
        reply = peer.phase2_write(unknown + avps[:4])
        prompt_identifier = peer.expect_phase2_prompt(reply)
        reply = peer.phase2_write(avps[4:])
        self.assertEqual(peer.phase2_failure(reply), prompt_identifier)

    def test_radius_attribute_26_gets_failure(self):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        raw = struct.pack("!I", 26) + b"\x00" + (12).to_bytes(3, "big") + b"x" + bytes(3)
        reply = peer.phase2_write(raw)
        self.assertEqual(peer.phase2_failure(reply), phase2_identifier)

    def test_avps_split_across_tls_records(self):
        """Two TLS records, one EAP-TTLS packet each: the server waits for the rest."""
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        avps = self.pap_avps()
        split = 10      # inside the User-Name AVP
        reply = peer.phase2_write(avps[:split])
        prompt_identifier = peer.expect_phase2_prompt(reply)
        reply = peer.phase2_write(avps[split:])
        self.assertEqual(peer.phase2_failure(reply), prompt_identifier)

    def test_tls_record_split_across_packets(self):
        """One TLS record split over two EAP-TTLS packets: wait, then fail."""
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write_split(self.pap_avps(), split=7)
        self.assertEqual(peer.phase2_failure(reply), peer.identifier)

    def test_empty_phase2_response_gets_failure(self):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                     phase2_identifier, 0))
        self.assertEqual(peer.phase2_failure(reply), phase2_identifier)

    def test_valid_avps_with_incomplete_trailer_wait(self):
        """Complete PAP AVPs plus a trailing partial AVP: wait, then fail."""
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        partial = radius.eap_ttls_avp(99, b"xy")[:4]    # only the AVP code
        reply = peer.phase2_write(self.pap_avps() + partial)
        prompt_identifier = peer.expect_phase2_prompt(reply)
        reply = peer.phase2_write(radius.eap_ttls_avp(99, b"xy")[4:])
        self.assertEqual(peer.phase2_failure(reply), prompt_identifier)


class EapTtlsPap(EapTlsTestCase):
    """EAP-TTLS/PAP: inner PAP authentication through the local password path.

    The outer EAP-Response/Identity is anonymous; authorization uses the
    inner User-Name and User-Password AVPs (RFC 5281 7.3).
    """

    POLICY = EAP_TTLS_PAP_POLICY

    def peer(self, outer_identity="anonymous"):
        return EapTtlsPeer(self.radius("radsecret"), self.ca, outer_identity)

    @staticmethod
    def pap_avps(user_name=b"pap-user", password=b"papsecret"):
        return radius.eap_ttls_avps(radius.eap_ttls_avp(radius.AVP_USER_NAME, user_name),
                                    radius.eap_ttls_avp(radius.AVP_USER_PASSWORD, password))

    def phase2(self, user_name=b"pap-user", password=b"papsecret"):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(self.pap_avps(user_name, password))
        return peer, phase2_identifier, reply

    def assert_success(self, reply, identifier):
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        eap = radius.eap_from_reply(reply)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(struct.unpack("!BBH", eap),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertFalse(reply.get(radius.STATE))

    def assert_failure(self, peer, reply, identifier):
        self.assertEqual(peer.phase2_failure(reply), identifier)

    def test_phase2_data_without_empty_final_ack_is_accepted(self):
        """eapol_test sends phase-2 data as the next response, without a separate ACK."""
        peer = self.peer()
        peer.start()
        for _ in range(10):
            try:
                peer.sslobj.do_handshake()
            except ssl.SSLWantReadError:
                out = peer.outgoing.read()
                if not out:
                    raise AssertionError("SSLObject wants to read but has no output")
                reply = peer.send_tls_flight(out)
                _, data = peer.receive_request(reply)
                peer.incoming.write(data)
                continue
            except ssl.SSLWantWriteError:
                peer.outgoing.read()
                continue
            break
        reply = peer.phase2_write(self.pap_avps())
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assert_success(reply, peer.identifier)

    def test_valid_local_pap_user_is_accepted(self):
        peer, identifier, reply = self.phase2()
        self.assert_success(reply, identifier)
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"],
                         "profile attribute missing from Access-Accept")

    def test_wrong_password_is_rejected(self):
        peer, identifier, reply = self.phase2(password=b"wrong")
        self.assert_failure(peer, reply, identifier)

    def test_unknown_user_is_rejected(self):
        peer, identifier, reply = self.phase2(user_name=b"nobody")
        self.assert_failure(peer, reply, identifier)

    def test_profile_deny_is_rejected(self):
        peer, identifier, reply = self.phase2(user_name=b"pap-deny-user")
        self.assert_failure(peer, reply, identifier)

    def test_mfa_required_user_is_rejected(self):
        """MFA cannot be challenged inside EAP-TTLS; do not bypass it."""
        peer, identifier, reply = self.phase2(user_name=b"pap-mfa-user")
        self.assert_failure(peer, reply, identifier)

    def test_login_deny_user_is_rejected(self):
        peer, identifier, reply = self.phase2(user_name=b"pap-login-deny-user")
        self.assert_failure(peer, reply, identifier)

    def test_login_error_user_is_rejected(self):
        peer, identifier, reply = self.phase2(user_name=b"pap-login-error-user")
        self.assert_failure(peer, reply, identifier)

    def test_mavis_only_login_user_is_rejected(self):
        """MAVIS cannot be challenged inside EAP-TTLS in this cut."""
        peer, identifier, reply = self.phase2(user_name=b"pap-mavis-user")
        self.assert_failure(peer, reply, identifier)

    def test_missing_user_name_is_rejected(self):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(radius.eap_ttls_avp(radius.AVP_USER_PASSWORD, b"papsecret"))
        self.assert_failure(peer, reply, phase2_identifier)

    def test_empty_user_name_is_rejected(self):
        peer, identifier, reply = self.phase2(user_name=b"")
        self.assert_failure(peer, reply, identifier)

    def test_missing_user_password_is_rejected(self):
        peer = self.peer()
        _, phase2_identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(radius.eap_ttls_avp(radius.AVP_USER_NAME, b"pap-user"))
        self.assert_failure(peer, reply, phase2_identifier)

    def test_empty_user_password_is_rejected(self):
        peer, identifier, reply = self.phase2(password=b"")
        self.assert_failure(peer, reply, identifier)

    def test_nul_padded_password_is_accepted(self):
        """RFC 2865 5.2: the PAP password may be NUL-padded to 16 octets."""
        peer, identifier, reply = self.phase2(password=b"papsecret" + bytes(7))
        self.assert_success(reply, identifier)

    def test_overlong_password_is_rejected(self):
        peer, identifier, reply = self.phase2(password=b"x" * 129)
        self.assert_failure(peer, reply, identifier)

    def test_outer_anonymous_identity_is_ignored(self):
        """The inner User-Name authorizes; the outer identity is not used."""
        peer = self.peer(outer_identity="anonymous")
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(self.pap_avps(b"pap-user", b"papsecret"))
        self.assert_success(reply, identifier)

    def test_outer_identity_does_not_authorize_inner_user(self):
        """An outer identity naming a valid user must not mask an unknown inner user."""
        peer = self.peer(outer_identity="pap-user")
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(self.pap_avps(b"nobody", b"papsecret"))
        self.assert_failure(peer, reply, identifier)

    def test_phase2_l_flag_with_valid_total_is_accepted(self):
        """RFC 5281 3.2: L carries the TLS Message Length, skipped before BIO_write."""
        peer = self.peer()
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write_l(self.pap_avps())
        self.assert_success(reply, identifier)

    def test_phase2_l_flag_total_over_max_message_is_rejected(self):
        peer = self.peer()
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write_l(self.pap_avps(), total=70000)
        self.assert_failure(peer, reply, identifier)


class EapTtlsMppeKeys(EapTlsTestCase):
    """RFC 5281 7.1 / RFC 2548 2.4.2: MS-MPPE keys from the TTLS keying material."""

    POLICY = EAP_TTLS_PAP_POLICY

    @staticmethod
    def pap_avps(user_name=b"pap-user", password=b"papsecret"):
        return radius.eap_ttls_avps(radius.eap_ttls_avp(radius.AVP_USER_NAME, user_name),
                                    radius.eap_ttls_avp(radius.AVP_USER_PASSWORD, password))

    def phase2(self, password=b"papsecret"):
        peer = EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous")
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(self.pap_avps(password=password))
        return peer, identifier, reply

    def test_access_accept_carries_encrypted_ms_mppe_keys(self):
        peer, identifier, reply = self.phase2()
        request = peer.last_request
        assert request is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        eap = radius.eap_from_reply(reply)
        self.assertEqual(struct.unpack("!BBH", eap),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertFalse(reply.get(radius.STATE))
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"],
                         "profile attribute missing from Access-Accept")

        recv_values = mppe_vsa_values(reply, MS_MPPE_RECV_KEY)
        send_values = mppe_vsa_values(reply, MS_MPPE_SEND_KEY)
        self.assertEqual(len(recv_values), 1, reply)
        self.assertEqual(len(send_values), 1, reply)

        recv_key, recv_salt = mppe_decrypt(recv_values[0], b"radsecret",
                                           request.authenticator)
        send_key, send_salt = mppe_decrypt(send_values[0], b"radsecret",
                                           request.authenticator)
        self.assertEqual(len(recv_key), 32)
        self.assertEqual(len(send_key), 32)
        self.assertNotEqual(recv_key, bytes(32))
        self.assertNotEqual(send_key, bytes(32))
        self.assertNotEqual(recv_key, send_key)
        self.assertNotEqual(recv_salt, send_salt)
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_ENCRYPTION_POLICY),
                         [struct.pack("!I", 1)])
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_ENCRYPTION_TYPES),
                         [struct.pack("!I", 6)])

    def test_retransmitted_access_request_reencrypts_keys(self):
        """A retransmission has a new Request Authenticator; the MSK is re-encrypted."""
        peer, identifier, first_reply = self.phase2()
        first_request = peer.last_request
        assert first_request is not None
        self.assertEqual(first_reply.code_name, "Access-Accept", first_reply)

        first_recv, first_recv_salt = mppe_decrypt(
            mppe_vsa_values(first_reply, MS_MPPE_RECV_KEY)[0],
            b"radsecret", first_request.authenticator)
        first_send, first_send_salt = mppe_decrypt(
            mppe_vsa_values(first_reply, MS_MPPE_SEND_KEY)[0],
            b"radsecret", first_request.authenticator)

        # Same EAP packet, attributes and State, but a new Request Authenticator.
        resent_request = radius.Packet(radius.ACCESS_REQUEST,
                                       identifier=first_request.identifier,
                                       attributes=first_request.attributes)
        self.assertNotEqual(resent_request.authenticator, first_request.authenticator)
        resent = peer.client.exchange(resent_request, message_authenticator=True)
        self.assertEqual(resent.code_name, "Access-Accept", resent)

        ack_eap = b"".join(v for t, v in first_request.attributes
                           if t == radius.EAP_MESSAGE)
        eap = radius.eap_from_reply(resent)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(struct.unpack("!BBH", eap),
                         (radius.EAP_SUCCESS, ack_eap[1], 4))
        self.assertFalse(resent.get(radius.STATE))
        self.assertEqual(cisco_avpairs(resent), [b"shell:priv-lvl=15"],
                         "retransmitted Access-Accept lost the profile AVPs")

        recv_values = mppe_vsa_values(resent, MS_MPPE_RECV_KEY)
        send_values = mppe_vsa_values(resent, MS_MPPE_SEND_KEY)
        self.assertEqual(len(recv_values), 1, resent)
        self.assertEqual(len(send_values), 1, resent)
        recv_key, recv_salt = mppe_decrypt(recv_values[0], b"radsecret",
                                           resent_request.authenticator)
        send_key, send_salt = mppe_decrypt(send_values[0], b"radsecret",
                                           resent_request.authenticator)
        self.assertEqual(recv_key, first_recv)
        self.assertEqual(send_key, first_send)
        self.assertNotEqual(recv_salt, first_recv_salt)
        self.assertNotEqual(send_salt, first_send_salt)
        self.assertNotEqual(recv_salt, send_salt)
        self.assertEqual(mppe_vsa_values(resent, MS_MPPE_ENCRYPTION_POLICY),
                         [struct.pack("!I", 1)])
        self.assertEqual(mppe_vsa_values(resent, MS_MPPE_ENCRYPTION_TYPES),
                         [struct.pack("!I", 6)])

    def test_failed_authentication_carries_no_keys(self):
        peer, identifier, reply = self.phase2(password=b"wrong")
        self.assertEqual(peer.phase2_failure(reply), identifier)
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_RECV_KEY), [])
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_SEND_KEY), [])
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_ENCRYPTION_POLICY), [])
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_ENCRYPTION_TYPES), [])


class EapTtlsFragmentedServerFlight(EapTlsTestCase):
    """A TTLS server flight over EAP_MAX_FRAGMENT: TTLS L/M flags and one fragment per ACK."""

    POLICY = EAP_TTLS_POLICY

    @classmethod
    def server_certificate(cls):
        long_san = ", ".join("DNS:host%03d.%s.example" % (i, "x" * 60) for i in range(40))
        return cls.ca.issue("server-big", "/O=tactest/CN=localhost", server=True,
                            san="IP:127.0.0.1, IP:::1, DNS:localhost, " + long_san)

    def test_ttls_server_flight_is_acked_per_fragment(self):
        peer = EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous")
        peer.handshake_phase2()
        self.assertGreater(peer.fragment_acks, 0, "TTLS server flight was not fragmented")
        self.assertEqual(peer.sslobj.version(), "TLSv1.2")


class EapTtlsFragmentedClientFlight(EapTlsTestCase):
    """A TTLS client Certificate flight over EAP_MAX_FRAGMENT is reassembled by the server."""

    POLICY = EAP_TTLS_VERIFY_POLICY

    @classmethod
    def client_certificate(cls):
        long_san = ", ".join("DNS:host%03d.%s.example" % (i, "x" * 60) for i in range(40))
        return cls.ca.issue("client-big", "/CN=cert-user", san=long_san)

    def test_ttls_client_fragments_are_acked_and_reassembled(self):
        peer = EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous",
                           cert=self.client_cert)
        peer.handshake_phase2()
        self.assertGreater(peer.client_fragment_acks, 0, "TTLS client flight was not fragmented")
        self.assertEqual(peer.sslobj.version(), "TLSv1.2")


def ttls_pap_avps(user_name=b"pap-user", password=b"papsecret"):
    """Inner PAP User-Name/User-Password AVPs."""
    return radius.eap_ttls_avps(radius.eap_ttls_avp(radius.AVP_USER_NAME, user_name),
                                radius.eap_ttls_avp(radius.AVP_USER_PASSWORD, password))


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsAvpHardening(EapTlsTestCase):
    """Malformed and boundary AVP sequences fail closed in phase 2."""

    POLICY = EAP_TTLS_PAP_POLICY

    def peer(self):
        return EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous")

    def phase2(self):
        peer = self.peer()
        _, identifier, _ = peer.handshake_phase2()
        return peer, identifier

    def fail_after_prompt(self, peer, raw):
        """A partial AVP waits for more; an empty response then fails closed."""
        reply = peer.phase2_write(raw)
        prompt = peer.expect_phase2_prompt(reply)
        reply = peer.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE, prompt, 0))
        self.assertEqual(peer.phase2_failure(reply), prompt)

    def test_truncated_avp_header_waits_then_empty_response_fails(self):
        peer, _ = self.phase2()
        self.fail_after_prompt(peer, struct.pack("!I", radius.AVP_USER_NAME))

    def test_avp_length_over_buffer_waits_then_empty_response_fails(self):
        peer, _ = self.phase2()
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + \
            (100).to_bytes(3, "big") + b"x"
        self.fail_after_prompt(peer, raw)

    def test_impossible_padding_waits_then_empty_response_fails(self):
        """Length 9 needs three padding bytes, but the record ends after nine."""
        peer, _ = self.phase2()
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + \
            (9).to_bytes(3, "big") + b"x"
        self.fail_after_prompt(peer, raw)

    def test_unknown_mandatory_avp_only_fails(self):
        peer, identifier = self.phase2()
        raw = radius.eap_ttls_avp(99, b"x", flags=radius.AVP_FLAG_M)
        reply = peer.phase2_write(raw)
        self.assertEqual(peer.phase2_failure(reply), identifier)

    def test_unknown_optional_avp_only_fails_missing_pap(self):
        peer, identifier = self.phase2()
        reply = peer.phase2_write(radius.eap_ttls_avp(99, b"x"))
        self.assertEqual(peer.phase2_failure(reply), identifier)

    def test_user_name_with_embedded_nul_is_rejected(self):
        peer, identifier = self.phase2()
        reply = peer.phase2_write(ttls_pap_avps(user_name=b"pap\x00user"))
        self.assertEqual(peer.phase2_failure(reply), identifier)

    def test_user_password_with_embedded_nul_is_rejected(self):
        peer, identifier = self.phase2()
        reply = peer.phase2_write(ttls_pap_avps(password=b"pap\x00secret"))
        self.assertEqual(peer.phase2_failure(reply), identifier)

    def test_overlong_user_name_is_rejected(self):
        peer, identifier = self.phase2()
        reply = peer.phase2_write(ttls_pap_avps(user_name=b"x" * 256))
        self.assertEqual(peer.phase2_failure(reply), identifier)

    def test_reversed_avp_order_is_accepted(self):
        """PAP does not depend on the order of User-Name and User-Password."""
        peer, identifier = self.phase2()
        raw = radius.eap_ttls_avps(radius.eap_ttls_avp(radius.AVP_USER_PASSWORD, b"papsecret"),
                                   radius.eap_ttls_avp(radius.AVP_USER_NAME, b"pap-user"))
        reply = peer.phase2_write(raw)
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, identifier, 4))

    def test_phase2_l_flag_zero_total_is_rejected(self):
        peer, identifier = self.phase2()
        reply = peer.phase2_write_l(ttls_pap_avps(), total=0)
        self.assertEqual(peer.phase2_failure(reply), identifier)


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsOversized(EapTlsTestCase):
    """max-message bounds the EAP packet, the TLS handshake reassembly and AVPs."""

    POLICY = EAP_TTLS_SMALL_MAX_MESSAGE_POLICY

    def peer(self):
        return EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous")

    def test_oversized_eap_message_is_rejected(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"x" * 300)
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"anonymous")] + radius.eap_attributes(eap))
        r = c.exchange(req, message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                         (radius.EAP_FAILURE, 1, 4))

    def test_avp_length_over_max_message_fails_immediately(self):
        peer = self.peer()
        _, identifier, _ = peer.handshake_phase2()
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + \
            (300).to_bytes(3, "big")
        reply = peer.phase2_write(raw)
        self.assertEqual(peer.phase2_failure(reply), identifier)

    def test_avp_stream_over_max_message_fails(self):
        """A complete TLS record can push the accumulated AVP stream over the cap."""
        peer = self.peer()
        _, _, _ = peer.handshake_phase2()
        # Declared length 256 (the cap) plus four extra bytes: the stream is
        # still incomplete at 240 bytes and the last 20-byte record pushes it
        # to 260, which exceeds max-message.
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + \
            (256).to_bytes(3, "big") + b"x" * 248 + b"\x00\x00\x00\x01"
        for off in range(0, 240, 20):
            reply = peer.phase2_write(raw[off:off + 20])
            peer.expect_phase2_prompt(reply)
        reply = peer.phase2_write(raw[240:260])
        self.assertEqual(peer.phase2_failure(reply), peer.identifier)


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsRetransmission(EapTlsTestCase):
    """Retransmitted TTLS fragments and requests replay the cached reply."""

    POLICY = EAP_TTLS_PAP_POLICY

    def peer(self):
        return EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous")

    def phase2(self, user_name=b"pap-user", password=b"papsecret"):
        peer = self.peer()
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(ttls_pap_avps(user_name, password))
        return peer, identifier, reply

    def assert_cached(self, c, request, reply, expected_code):
        self.assertIsNotNone(request)
        resent = c.exchange(request, message_authenticator=True)
        self.assertEqual(resent.code_name, expected_code, resent)
        self.assertEqual(radius.eap_from_reply(resent), radius.eap_from_reply(reply))
        self.assertEqual(resent.get(radius.STATE), reply.get(radius.STATE))
        return resent

    def test_retransmitted_client_fragment_gets_cached_reply(self):
        c = self.radius("radsecret")
        peer = EapTtlsPeer(c, self.ca, "anonymous")
        peer.start()
        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            clienthello = peer.outgoing.read()
        else:
            raise AssertionError("client handshake finished before the server flight")
        reply = peer.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                     peer.identifier, 0,
                                                     data=clienthello))
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        resent = self.assert_cached(c, peer.last_request, reply, "Access-Challenge")
        self.assertFalse(radius.eap_from_reply(resent)[5] & radius.EAP_TTLS_S,
                         "retransmission produced a fresh EAP-TTLS Start")

    def test_retransmitted_final_ack_gets_cached_phase2_prompt(self):
        peer = self.peer()
        ack_identifier, _, reply = peer.handshake_phase2()
        resent = self.assert_cached(peer.client, peer.last_request, reply, "Access-Challenge")
        eap = radius.eap_from_reply(resent)
        self.assertEqual(eap[4], radius.EAP_TYPE_TTLS, eap)
        self.assertEqual(eap[5], 0, eap)
        self.assertEqual(eap[5] & 0x07, radius.EAP_TTLS_VERSION, eap)
        self.assertEqual(eap[6:], b"")
        self.assertNotEqual(eap[1], ack_identifier)

    def test_retransmitted_phase2_fragment_ack_gets_cached_reply(self):
        peer = self.peer()
        _, _, _ = peer.handshake_phase2()
        raw = struct.pack("!I", radius.AVP_USER_NAME) + b"\x00" + \
            (64).to_bytes(3, "big") + b"x" * 8
        reply = peer.phase2_write_flags(raw, radius.EAP_TTLS_M)
        peer.expect_phase2_prompt(reply)
        self.assert_cached(peer.client, peer.last_request, reply, "Access-Challenge")

    def test_retransmitted_phase2_failure_gets_cached_reject(self):
        peer, identifier, reply = self.phase2(password=b"wrong")
        self.assertEqual(peer.phase2_failure(reply), identifier)
        self.assert_cached(peer.client, peer.last_request, reply, "Access-Reject")

    def test_retransmitted_phase2_success_gets_cached_accept(self):
        peer, identifier, reply = self.phase2()
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        resent = self.assert_cached(peer.client, peer.last_request, reply, "Access-Accept")
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(resent)),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertEqual(cisco_avpairs(resent), [b"shell:priv-lvl=15"])
        self.assertEqual(len(mppe_vsa_values(resent, MS_MPPE_RECV_KEY)), 1)
        self.assertEqual(len(mppe_vsa_values(resent, MS_MPPE_SEND_KEY)), 1)


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsTls11Only(EapTlsTestCase):
    """The TTLS tunnel pins TLS 1.2: a TLS 1.0/1.1-only client is rejected."""

    POLICY = EAP_TTLS_PAP_POLICY

    def test_tls11_only_client_is_rejected(self):
        peer = EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous")
        peer.start()
        reply = peer.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE,
                                                     peer.identifier, 0,
                                                     data=tls11_client_hello()))
        reply = peer.answer_alert(reply)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(radius.eap_from_reply(reply)[0], radius.EAP_FAILURE, reply)


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsVerifyClient(EapTlsTestCase):
    """verify-client = yes requires a client certificate but still uses inner PAP."""

    POLICY = EAP_TTLS_VERIFY_PAP_POLICY

    def test_missing_client_certificate_gets_alert_then_failure(self):
        peer = EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous", cert=None)
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)
        reply = peer.send_eap(radius.eap_ttls_packet(radius.EAP_RESPONSE, identifier, 0))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))

    def test_client_certificate_and_inner_pap_are_accepted(self):
        peer = EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous",
                           cert=self.client_cert)
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(ttls_pap_avps())
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsExpiredState(EapTlsTestCase):
    """An expired TTLS State is rejected; the periodic handler purges it (timeout = 1)."""

    POLICY = EAP_TTLS_SHORT_TIMEOUT_POLICY

    def test_expired_state_is_rejected(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"anonymous")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"anonymous")] + radius.eap_attributes(eap))
        r = c.exchange(req, message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        reply_eap = radius.eap_from_reply(r)
        self.assertEqual(reply_eap[4], radius.EAP_TYPE_TTLS, reply_eap)
        identifier = reply_eap[1]
        state = (r.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "Access-Challenge without State")

        time.sleep(3.0)     # timeout = 1, the periodic handler runs every 2 s

        ttls = radius.eap_ttls_packet(radius.EAP_RESPONSE, identifier, 0)
        reply = c.exchange(access_request(ttls, state, user="anonymous"),
                           message_authenticator=True)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsSessionCap(EapTlsTestCase):
    """max-sessions = 2: an active session is never evicted for a new one."""

    POLICY = EAP_TTLS_SMALL_MAX_SESSIONS_POLICY

    def identity(self, c):
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"anonymous")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"anonymous")] + radius.eap_attributes(eap))
        r = c.exchange(req, message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        reply_eap = radius.eap_from_reply(r)
        self.assertEqual(reply_eap[4], radius.EAP_TYPE_TTLS, reply_eap)
        self.assertEqual(reply_eap[5], radius.EAP_TTLS_S, reply_eap)
        return reply_eap[1], (r.get(radius.STATE) or [None])[0]

    def test_active_sessions_are_not_evicted_at_cap(self):
        """RFC 5080 2.2.2: a retransmitted initial request must not evict a
        running conversation. With both slots active, the third initial
        request fails closed and both original sessions keep working."""
        c = self.radius("radsecret")
        ident1, state1 = self.identity(c)
        ident2, state2 = self.identity(c)
        self.assertTrue(state1 and state2)
        self.assertNotEqual(state1, state2)

        # A third no-State Identity is a new initial request at the cap.
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"anonymous")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"anonymous")] + radius.eap_attributes(eap))
        reply = c.exchange(req, message_authenticator=True)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, 1, 4))

        # Neither active session was evicted: both answer a ClientHello with the server flight.
        for identifier, state in ((ident1, state1), (ident2, state2)):
            peer = EapTtlsPeer(c, self.ca, "anonymous")
            with self.assertRaises(ssl.SSLWantReadError):
                peer.sslobj.do_handshake()
            hello = radius.eap_packet(radius.EAP_RESPONSE, identifier, radius.EAP_TYPE_TTLS, b"\0" + peer.outgoing.read())
            reply = c.exchange(access_request(hello, state, user="anonymous"), message_authenticator=True)
            self.assertEqual(reply.code_name, "Access-Challenge", reply)
            eap = radius.eap_from_reply(reply)
            self.assertEqual(eap[4], radius.EAP_TYPE_TTLS, eap)
            self.assertIn(b"\x16\x03\x03", eap)    # a TLS handshake record


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsUdpSingleProcess(EapTlsTestCase):
    """UDP EAP-TTLS/PAP with spawnd's test-only single process mode."""

    SPAWND = "\tsingle process = yes\n"
    POLICY = EAP_TTLS_PAP_POLICY

    def test_udp_ttls_pap_with_single_process(self):
        peer = EapTtlsPeer(self.radius("radsecret"), self.ca, "anonymous")
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(ttls_pap_avps())
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsTcpTransport(EapTlsTestCase):
    """RADIUS/TCP (RFC 6613) EAP-TTLS/PAP uses connection affinity and completes."""

    POLICY = EAP_TTLS_PAP_POLICY

    def test_radius_over_tcp_completes_ttls_pap(self):
        c = self.radius("radsecret", tcp=True)
        peer = EapTtlsPeer(c, self.ca, "anonymous")
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(ttls_pap_avps())
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])
        self.assertIs(reply.message_authenticator, True)


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapTtlsTlsTransport(EapTlsTestCase):
    """RADIUS/TLS (RFC 6614) EAP-TTLS/PAP uses connection affinity and completes."""

    LISTEN = {"tls": "tls = yes"}
    UDP = False
    TLS_TRANSPORT = True
    POLICY = EAP_TTLS_TRANSPORT_POLICY

    def radsec(self):
        return self.radius("radsec", listener="tls", tls=self.ca.context(self.client_cert))

    def test_radius_over_tls_completes_ttls_pap(self):
        c = self.radsec()
        peer = EapTtlsPeer(c, self.ca, "anonymous")
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(ttls_pap_avps())
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])
        self.assertIs(reply.message_authenticator, True)

    def test_missing_message_authenticator_over_tls_is_accepted(self):
        """RFC 6614 relaxes RFC 3579: no Message-Authenticator in the request is fine."""
        c = self.radsec()
        peer = EapTtlsPeer(c, self.ca, "anonymous", message_authenticator=False)
        _, identifier, _ = peer.handshake_phase2()
        reply = peer.phase2_write(ttls_pap_avps())
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertIs(reply.message_authenticator, True)


class EapStart(EapTlsTestCase):
    """EAP-Start: empty EAP-Message -> Identity Challenge -> State Identity -> TLS Start."""

    def test_eap_start_identity_with_state_gets_tls_start(self):
        c = self.radius("radsecret")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user"), (radius.EAP_MESSAGE, b"")])
        r = self.exchange_checked(c, req)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        eap = radius.eap_from_reply(r)
        self.assertGreaterEqual(len(eap), 5, eap)
        self.assertEqual(eap[0], radius.EAP_REQUEST, eap)
        self.assertEqual(eap[4], radius.EAP_TYPE_IDENTITY, eap)
        identifier = eap[1]
        state = (r.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "EAP-Start challenge without State")

        identity = radius.eap_packet(radius.EAP_RESPONSE, identifier,
                                     radius.EAP_TYPE_IDENTITY, b"cert-user")
        r2 = self.exchange_checked(c, access_request(identity, state))
        self.assertEqual(r2.code_name, "Access-Challenge", r2)
        reply_eap = radius.eap_from_reply(r2)
        self.assertEqual(reply_eap[0], radius.EAP_REQUEST, reply_eap)
        self.assertEqual(reply_eap[4], radius.EAP_TYPE_TLS, reply_eap)
        self.assertTrue(reply_eap[5] & radius.EAP_TLS_S, reply_eap)
        self.assertEqual(r2.get(radius.STATE), [state], "State must stay the same")

    def test_lost_tls_start_is_replayed(self):
        """A retransmitted Identity response gets the cached TLS Start."""
        c = self.radius("radsecret")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user"), (radius.EAP_MESSAGE, b"")])
        r = self.exchange_checked(c, req)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        eap = radius.eap_from_reply(r)
        identifier = eap[1]
        state = (r.get(radius.STATE) or [None])[0]
        self.assertTrue(state)

        identity = radius.eap_packet(radius.EAP_RESPONSE, identifier,
                                     radius.EAP_TYPE_IDENTITY, b"cert-user")
        r2 = self.exchange_checked(c, access_request(identity, state))
        self.assertEqual(r2.code_name, "Access-Challenge", r2)
        reply_eap = radius.eap_from_reply(r2)
        self.assertEqual(reply_eap[4], radius.EAP_TYPE_TLS, reply_eap)

        # The NAS missed the TLS Start and resends the Identity response.
        r3 = self.exchange_checked(c, access_request(identity, state))
        self.assertEqual(r3.code_name, "Access-Challenge", r3)
        self.assertEqual(radius.eap_from_reply(r3), reply_eap)
        self.assertEqual(r3.get(radius.STATE), r2.get(radius.STATE))

    def test_tls_data_before_identity_ends_the_eap_start_exchange(self):
        """TLS data before the Identity response must not let a later Identity restart EAP-Start.

        eap.c clears EAP_F_IDENTITY_REQUESTED when EAP-TLS data arrives with
        the State of the outstanding EAP-Request/Identity. The later Identity
        response therefore gets EAP-Failure instead of a second EAP-TLS Start.
        """
        c = self.radius("radsecret")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user"), (radius.EAP_MESSAGE, b"")])
        r = self.exchange_checked(c, req)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        eap = radius.eap_from_reply(r)
        self.assertGreaterEqual(len(eap), 5, eap)
        self.assertEqual(eap[0], radius.EAP_REQUEST, eap)
        self.assertEqual(eap[4], radius.EAP_TYPE_IDENTITY, eap)
        identity_identifier = eap[1]
        state = (r.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "EAP-Start challenge without State")

        # Send a TLS ClientHello with that State instead of the Identity.
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.state = state
        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            pass
        client_hello = peer.outgoing.read()
        self.assertTrue(client_hello, "no TLS ClientHello produced")
        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE,
                                                    identity_identifier, 0,
                                                    client_hello))
        # Consume the server's TLS flight so the identifier advances to the
        # last EAP-Request the server sent.
        tls_identifier, tls_data = peer.receive_request(reply)
        self.assertTrue(tls_data, "server TLS flight carried no data")

        # The late Identity carries the current server identifier and the
        # same State: it is well-formed, but the EAP-Start exchange is over.
        identity = radius.eap_packet(radius.EAP_RESPONSE, tls_identifier,
                                     radius.EAP_TYPE_IDENTITY, b"cert-user")
        late = self.exchange_checked(c, access_request(identity, state))
        self.assertEqual(late.code_name, "Access-Reject", late)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(late)),
                         (radius.EAP_FAILURE, tls_identifier, 4))


class EapTlsStartIdentifier(EapTlsTestCase):
    """RFC 3748 4.1: an EAP-TLS Start must advance the Identity identifier.

    eap_new_session() starts es->identifier at 1, so the no-State Identity
    and Nak paths used to send the Start with identifier 2 whatever the
    Identity response carried. A peer whose NAS Identity Request also used
    identifier 2 would take the Start as a retransmission and resend its
    Identity response. Every new Request must modify the Identifier.
    """

    def test_tls_start_identifier_follows_identity_response(self):
        c = self.radius("radsecret")
        for identifier in (1, 2, 7, 200, 255):
            with self.subTest(identifier=identifier):
                eap = radius.eap_packet(radius.EAP_RESPONSE, identifier,
                                        radius.EAP_TYPE_IDENTITY, b"cert-user")
                req = access_request(eap)
                reply = self.exchange_checked(c, req)
                self.assertEqual(reply.code_name, "Access-Challenge", reply)
                reply_eap = radius.eap_from_reply(reply)
                self.assertEqual(reply_eap[0], radius.EAP_REQUEST, reply_eap)
                self.assertEqual(reply_eap[4], radius.EAP_TYPE_TLS, reply_eap)
                self.assertTrue(reply_eap[5] & radius.EAP_TLS_S, reply_eap)
                start_identifier = (identifier + 1) & 0xff
                self.assertEqual(reply_eap[1], start_identifier,
                                 "TLS Start identifier %d, Identity identifier %d"
                                 % (reply_eap[1], identifier))
                self.assertNotEqual(reply_eap[1], identifier,
                                    "TLS Start reused the Identity identifier")
                state = (reply.get(radius.STATE) or [None])[0]
                self.assertTrue(state, "TLS Start without State")

                # A retransmitted initial request gets the same Start from
                # the session, without a second conversation.
                resent = self.exchange_checked(c, req)
                self.assertEqual(resent.code_name, "Access-Challenge", resent)
                self.assertEqual(radius.eap_from_reply(resent), reply_eap)
                self.assertEqual(resent.get(radius.STATE), reply.get(radius.STATE))

                # Positive control: the conversation still completes with
                # the identifier the server chose.
                peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
                peer.state = state
                peer.identifier = start_identifier
                ack_identifier = peer.handshake_after_start()
                ack = peer.send_eap(radius.eap_tls_ack(ack_identifier))
                self.assertEqual(ack.code_name, "Access-Accept", ack)
                self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(ack)),
                                 (radius.EAP_SUCCESS, ack_identifier, 4))


@needs_crypto
class EapWorkerRetirement(EapTlsTestCase):
    """A retiring worker keeps the UDP context that carries its EAP session.

    retire limit = 1 retires the worker after the first Access-Request, and
    single-connection may-close = yes would close its UDP context after every
    reply. The per-context EAP hold keeps that context open while the EAP
    session is unexpired, so the kernel keeps delivering the flow to the
    retired worker and the handshake completes. Without the hold, the next
    datagram goes to the replacement worker, which answers with EAP-Failure
    for the unknown State.
    """

    POLICY = EAP_RETIRE_POLICY

    def test_handshake_completes_after_worker_retirement(self):
        """One source port: retiring the worker must not cut the conversation."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assert_access_accept_with_mppe_keys(peer)


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
@needs_loopback_net
@needs_udp_diag
@needs_crypto
class EapHoldAfterMayClose(EapTlsTestCase):
    """"single-connection may-close = yes" ended a UDP context after its replies also while an EAP hold kept it open.

    cleanup_session() marked the context to end when a reply waited for the socket. An EAP conversation that started
    on the context before that reply went out set the hold, but tac_write() ended the context after the replies, and
    the next EAP message found no state. The hook keeps both replies in the queue of the worker until the worker has
    read the EAP message.
    """

    CONFIG = None

    def test_conversation_goes_on(self):
        from test_radius_udp_queue import SpawndHook
        hook = SpawndHook(self)
        server = self.server_certificate()
        policy = eap_policy(users=EAP_USERS, device="\t\tsingle-connection may-close = yes\n")
        d = hook.start_daemon(policy % (server[0], server[1], self.ca.cert), udp=True)
        c = self.radius("radsecret", daemon=d)
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        hook.arm("full-write-udp")
        pap = radius.Packet(radius.ACCESS_REQUEST, identifier=1)
        pap.attributes = [(radius.USER_NAME, b"nobody"),
                          (radius.USER_PASSWORD, radius.encrypt_password("x", c.secret, pap.authenticator))]
        c.send_raw(pap.encode(c.secret, message_authenticator=True))
        deadline = time.monotonic() + 5
        while not os.path.exists(hook.path("full-written-udp")):
            self.assertLess(time.monotonic(), deadline, "no reply to the PAP request")
            time.sleep(0.02)
        identity = radius.Packet(radius.ACCESS_REQUEST, identifier=2, attributes=[
            (radius.USER_NAME, b"cert-user"),
            *radius.eap_attributes(radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user"))])
        c.send_raw(identity.encode(c.secret, message_authenticator=True))
        local = c.sock.getsockname()

        def context_queues():
            """The receive queues of the connected sockets of the worker for this client: one while the context lives."""
            return [queue for remote, queue in udp_sockets(d.address, d.udp_port) if remote and remote[1] == local[1]]

        deadline = time.monotonic() + 5
        while any(context_queues()):
            self.assertLess(time.monotonic(), deadline, "the worker does not read the EAP message")
            time.sleep(0.02)
        time.sleep(0.2)     # the worker answers the EAP message in the same call as its read
        os.unlink(hook.path("full-write-udp"))
        got = {}
        for _ in range(2):
            reply = radius.Packet.decode(c.recv_raw())
            got[reply.identifier] = reply
        self.assertEqual(got[1].code_name, "Access-Reject")
        time.sleep(0.2)     # tac_write() ends the context, if it does, right after the last reply
        self.assertEqual(context_queues(), [0], "the context of the EAP conversation ended")
        peer.state = (got[2].get(radius.STATE) or [None])[0]
        peer.expect_start(got[2])
        ack_identifier = peer.handshake_after_start()
        reply = peer.send_eap(radius.eap_tls_ack(ack_identifier))
        peer.expect_success(reply, ack_identifier)


@unittest.skipUnless(LINUX, "workers through /proc")
@needs_crypto
class EapAcrossTheEndOfTheContexts(EapTlsTestCase):
    """The old worker keeps a UDP context with an EAP session when it ends its other plain UDP contexts.

    After SIGHUP or at the retire limit, the worker runs end_plain_udp_contexts(). It ended the context
    of the conversation at once, so the next EAP message went to a new worker, which answered with
    Access-Reject (unknown State).
    """

    CONFIG = None

    def handshake_across(self, policy, end):
        server = self.server_certificate()
        d = self.start_daemon(policy % (server[0], server[1], self.ca.cert), udp=True, debug=1 << 20)
        for pid in d.descendants():     # the old worker exits after the test
            d.baseline.forget(pid)
        peer = EapTlsPeer(self.radius("radsecret", daemon=d), self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        old = end(d)
        deadline = time.monotonic() + 10
        while True:     # cleanup_spawnd() sets this title; a worker without contexts exits
            try:
                with open("/proc/%d/cmdline" % old, "rb") as f:
                    if b"dying when idle" in f.read():
                        break
            except FileNotFoundError:
                break
            self.assertLess(time.monotonic(), deadline, "worker %d does not retire" % old)
            time.sleep(0.05)
        time.sleep(3)   # periodics() runs end_plain_udp_contexts() again within the cleanup interval (2 s)
        ack_identifier = peer.handshake_after_start()
        reply = peer.send_eap(radius.eap_tls_ack(ack_identifier))
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assert_access_accept_with_mppe_keys(peer)

    def test_handshake_completes_across_sighup(self):
        def sighup(d):
            (old,) = d.workers()
            d.reload(probe=lambda: set(d.workers()) - {old})
            return old
        self.handshake_across(EAP_POLICY, sighup)

    def test_handshake_completes_across_the_retire_limit(self):
        def retired(d):
            with open(d.stderr_path) as f:
                return int(re.search(r"(?m)^(\d+): .* 127\.0\.0\.6 Retire limit reached", f.read()).group(1))
        self.handshake_across(EAP_RETIRE_POLICY, retired)

    def test_new_request_after_sighup_goes_to_the_new_worker_after_the_hold(self):
        """After SIGHUP the old worker finishes the EAP conversations, drops other requests and does not extend the hold.

        bob exists only in the new policy. The hold of 20 s (eap timeout) starts with the first EAP exchanges.
        The completed handshake would extend it by 30 s; a retiring worker does not extend it. A copy of the
        first request of a conversation gets the first reply again; a new conversation is dropped.
        """
        server = self.server_certificate()
        policy = eap_policy(users=EAP_USERS, extra="\t\ttimeout = 20\n") % (server[0], server[1], self.ca.cert)
        d = self.start_daemon(policy, udp=True, debug=1 << 20)
        (old,) = d.workers()
        for pid in d.descendants():     # the old worker exits after the test
            d.baseline.forget(pid)
        c = self.radius("radsecret", daemon=d, timeout=2.0)
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()

        def identity(identifier):
            eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
            return radius.Packet(radius.ACCESS_REQUEST, identifier=identifier,
                                 attributes=[(radius.USER_NAME, b"cert-user")] + radius.eap_attributes(eap)
                                 ).encode(c.secret, message_authenticator=True)
        first = identity(200)
        c.send_raw(first)
        self.assertEqual(radius.Packet.decode(c.recv_raw()).code_name, "Access-Challenge")
        bob = "\tuser bob {\n\t\tpassword login = clear bobpw\n\t\tpassword pap = login\n\t\tprofile = eap-profile\n\t}\n"
        d.reload(policy + bob, probe=lambda: set(d.workers()) - {old})
        with self.assertRaises(TimeoutError, msg="the old worker answered a request without Message-Authenticator"):
            c.access_request("bob", "bobpw")   # dropped: it must not end the context of the conversation
        ack_identifier = peer.handshake_after_start()
        reply = peer.send_eap(radius.eap_tls_ack(ack_identifier))
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        done = time.monotonic()
        c.send_raw(first)   # the first reply was lost: the old worker sends it again
        r = radius.Packet.decode(c.recv_raw())
        self.assertEqual((r.identifier, r.code_name), (200, "Access-Challenge"), r)
        c.send_raw(identity(201))
        with self.assertRaises(TimeoutError, msg="the old worker started a new EAP conversation"):
            c.recv_raw()
        dropped = 0
        while True:     # the old worker drops the request until its context ends; then the new worker answers
            try:
                r = c.access_request("bob", "bobpw", message_authenticator=True)
                break
            except TimeoutError:
                dropped += 1
                self.assertLess(time.monotonic(), done + 25, "the hold of the old worker did not end")
        self.assertEqual(r.code_name, "Access-Accept", "the old worker answered: %s" % r)
        self.assertGreater(dropped, 0, "the request did not wait for the end of the hold")

    def test_no_eap_message_after_the_hold(self):
        """The old worker drops an EAP message that comes after its hold, also if the EAP session is not expired.

        Each exchange extends the EAP session, but not the hold of a retiring worker. The worker sleeps in
        select() while the hold ends, so it reads the final ACK before its timers end the context.
        """
        self.poll_with_select()
        server = self.server_certificate()
        policy = eap_policy(users=EAP_USERS, extra="\t\ttimeout = 20\n") % (server[0], server[1], self.ca.cert)
        d = self.start_daemon(policy, udp=True, debug=1 << 20)
        (old,) = d.workers()
        for pid in d.descendants():     # the old worker exits after the test
            d.baseline.forget(pid)
        c = self.radius("radsecret", daemon=d, timeout=2.0)
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        start = time.monotonic()
        peer.start()
        hold_end = time.monotonic() + 20
        d.reload(policy, probe=lambda: set(d.workers()) - {old})    # spawnd reads its signals each 8 s
        time.sleep(max(0.0, start + 4 - time.monotonic()))     # the EAP session then expires at least 3 s after the hold
        ack_identifier = peer.handshake_after_start()
        self.stop_in_select(old)
        self.assertLess(time.monotonic(), hold_end - 1, "the hold ended before the worker stopped")
        time.sleep(max(0.0, hold_end + 1.5 - time.monotonic()))
        ack = radius.eap_tls_ack(ack_identifier)
        attrs = [(radius.USER_NAME, b"cert-user")] + radius.eap_attributes(ack) + [(radius.STATE, peer.state)]
        c.send_raw(radius.Packet(radius.ACCESS_REQUEST, attributes=attrs).encode(c.secret, message_authenticator=True))
        os.kill(old, signal.SIGCONT)
        with self.assertRaises(TimeoutError, msg="the old worker answered after its hold"):
            c.recv_raw()
        deadline = time.monotonic() + 10
        while True:     # the context ended: the new worker does not know the State
            try:
                reply = peer.send_eap(ack)
                break
            except TimeoutError:
                self.assertLess(time.monotonic(), deadline, "no reply after the end of the hold")
        self.assertEqual(reply.code_name, "Access-Reject", reply)


@unittest.skipUnless(os.environ.get("TACTEST_SLOW"),
                     "slow test: set TACTEST_SLOW=1; pauses past a 60 s periodics_ctx() tick")
@needs_crypto
class EapContextHoldSlow(EapTlsTestCase):
    """The EAP hold keeps a UDP context past udp_timeout and a periodics tick."""

    POLICY = EAP_SLOW_HOLD_POLICY

    def test_context_hold_survives_udp_idle_timeout(self):
        """udp_timeout = 1 must not close a context with an unexpired EAP session.

        The worker is retired by the first request. A pause longer than the
        60 s periodics_ctx() tick would let the idle UDP timeout close the
        context and move the flow to the replacement worker; the hold keeps
        the context (and the flow) on the worker that owns the session.
        """
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        time.sleep(65)
        ack_identifier = peer.handshake_after_start()
        reply = peer.send_eap(radius.eap_tls_ack(ack_identifier))
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assert_access_accept_with_mppe_keys(peer)


@unittest.skipUnless(LINUX, "workers are found through /proc")
@unittest.skipUnless(os.environ.get("TACTEST_SLOW"),
                     "slow test: set TACTEST_SLOW=1; waits for the hold to lapse and the worker to exit")
class EapWorkerExitSlow(EapTlsTestCase):
    """A retired worker exits once the EAP hold has lapsed."""

    POLICY = EAP_RETIRE_SHORT_POLICY

    def test_retired_worker_exits_after_hold_lapses(self):
        """eap timeout = 2: the hold ends early, then the worker must exit.

        The context closes on the first periodics_ctx() tick after the hold
        and cleanup_spawnd() runs on the next periodics() tick, so allow up
        to three 60 s ticks.
        """
        daemon = self.daemon
        assert daemon is not None
        workers = set(daemon.workers())
        self.assertTrue(workers, "no worker to retire")
        retired = next(iter(workers))

        c = self.radius("radsecret")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user"), (radius.EAP_MESSAGE, b"")])
        r = self.exchange_checked(c, req)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        self.assertTrue((r.get(radius.STATE) or [None])[0],
                        "EAP-Start challenge without State")

        deadline = time.monotonic() + 180
        while time.monotonic() < deadline:
            if retired not in daemon.workers():
                break
            time.sleep(1.0)
        else:
            self.fail("retired worker %d did not exit after the EAP hold lapsed" % retired)
        # The exit is the expected end of this worker, not a crash.
        self.baseline.forget(retired)



class EapTlsHandshake(EapTlsTestCase):
    """The TLS handshake itself: the server's flights go through EAP-TLS."""

    def test_client_handshake_completes(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        server_flights = peer.handshake()

        # The server sent at least one EAP-Request/EAP-TLS with TLS records.
        self.assertGreater(server_flights, 0, "no EAP-Request/EAP-TLS carried TLS data")
        # The client finished its side of the TLS 1.2 handshake.
        self.assertEqual(peer.sslobj.version(), "TLSv1.2")
        self.assertIsNotNone(peer.sslobj.getpeercert())


@needs_crypto
class EapTlsMppeKeys(EapTlsTestCase):
    """RFC 5216 2.3 / RFC 2548 2.4.2: MS-MPPE keys in a successful Access-Accept."""

    def test_access_accept_carries_encrypted_ms_mppe_keys(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        reply, request = peer.last_reply, peer.last_request
        assert request is not None and reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)

        recv_values = mppe_vsa_values(reply, MS_MPPE_RECV_KEY)
        send_values = mppe_vsa_values(reply, MS_MPPE_SEND_KEY)
        self.assertEqual(len(recv_values), 1, reply)
        self.assertEqual(len(send_values), 1, reply)

        recv_key, recv_salt = mppe_decrypt(recv_values[0], b"radsecret",
                                           request.authenticator)
        send_key, send_salt = mppe_decrypt(send_values[0], b"radsecret",
                                           request.authenticator)
        self.assertEqual(len(recv_key), 32)
        self.assertEqual(len(send_key), 32)
        self.assertNotEqual(recv_key, bytes(32))
        self.assertNotEqual(send_key, bytes(32))
        self.assertNotEqual(recv_key, send_key)
        self.assertNotEqual(recv_salt, send_salt)
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_ENCRYPTION_POLICY),
                         [struct.pack("!I", 1)])
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_ENCRYPTION_TYPES),
                         [struct.pack("!I", 6)])

    def test_retransmitted_access_request_reencrypts_keys(self):
        """A retransmission has a new Request Authenticator; the MSK is re-encrypted."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        first_request, first_reply = peer.last_request, peer.last_reply
        assert first_request is not None and first_reply is not None
        self.assertEqual(first_reply.code_name, "Access-Accept", first_reply)
        self.assertEqual(cisco_avpairs(first_reply), [b"shell:priv-lvl=15"])

        first_recv_values = mppe_vsa_values(first_reply, MS_MPPE_RECV_KEY)
        first_send_values = mppe_vsa_values(first_reply, MS_MPPE_SEND_KEY)
        self.assertEqual(len(first_recv_values), 1, first_reply)
        self.assertEqual(len(first_send_values), 1, first_reply)
        first_recv = mppe_decrypt(first_recv_values[0], b"radsecret",
                                  first_request.authenticator)[0]
        first_send = mppe_decrypt(first_send_values[0], b"radsecret",
                                  first_request.authenticator)[0]

        # Same EAP packet, attributes and State, but a new Request Authenticator.
        resent_request = radius.Packet(radius.ACCESS_REQUEST,
                                       identifier=first_request.identifier,
                                       attributes=first_request.attributes)
        self.assertNotEqual(resent_request.authenticator, first_request.authenticator)
        resent = self.exchange_checked(c, resent_request)
        self.assertEqual(resent.code_name, "Access-Accept", resent)

        ack_eap = b"".join(v for t, v in first_request.attributes
                           if t == radius.EAP_MESSAGE)
        eap = radius.eap_from_reply(resent)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(struct.unpack("!BBH", eap),
                         (radius.EAP_SUCCESS, ack_eap[1], 4))
        self.assertFalse(resent.get(radius.STATE))
        self.assertEqual(cisco_avpairs(resent), [b"shell:priv-lvl=15"],
                         "retransmitted Access-Accept lost the profile AVPs")

        recv_values = mppe_vsa_values(resent, MS_MPPE_RECV_KEY)
        send_values = mppe_vsa_values(resent, MS_MPPE_SEND_KEY)
        self.assertEqual(len(recv_values), 1, resent)
        self.assertEqual(len(send_values), 1, resent)
        recv_key, recv_salt = mppe_decrypt(recv_values[0], b"radsecret",
                                           resent_request.authenticator)
        send_key, send_salt = mppe_decrypt(send_values[0], b"radsecret",
                                           resent_request.authenticator)
        self.assertEqual(recv_key, first_recv)
        self.assertEqual(send_key, first_send)
        self.assertEqual(len(recv_key), 32)
        self.assertEqual(len(send_key), 32)
        self.assertNotEqual(recv_key, bytes(32))
        self.assertNotEqual(send_key, bytes(32))
        self.assertNotEqual(recv_key, send_key)
        self.assertNotEqual(recv_salt, send_salt)
        self.assertEqual(mppe_vsa_values(resent, MS_MPPE_ENCRYPTION_POLICY),
                         [struct.pack("!I", 1)])
        self.assertEqual(mppe_vsa_values(resent, MS_MPPE_ENCRYPTION_TYPES),
                         [struct.pack("!I", 6)])


@needs_crypto
class EapTlsMppeProfilePolicy(EapTlsTestCase):
    """A profile-set MPPE policy is kept and not duplicated by the default."""

    POLICY = EAP_MPPE_PROFILE_POLICY

    def test_profile_policy_is_not_duplicated(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        values = [struct.unpack("!I", v)[0]
                  for v in mppe_vsa_values(reply, MS_MPPE_ENCRYPTION_POLICY)]
        self.assertEqual(values, [2], "the profile policy was duplicated or replaced")
        types = [struct.unpack("!I", v)[0]
                 for v in mppe_vsa_values(reply, MS_MPPE_ENCRYPTION_TYPES)]
        self.assertEqual(types, [6], "the default Types attribute is missing")

        resent = self.exchange_checked(c, peer.last_request)
        self.assertEqual(resent.code_name, "Access-Accept", resent)
        values = [struct.unpack("!I", v)[0]
                  for v in mppe_vsa_values(resent, MS_MPPE_ENCRYPTION_POLICY)]
        self.assertEqual(values, [2], "the replay duplicated the profile policy")


class EapTlsReplyMessageRoom(EapTlsTestCase):
    """Reply-Message must not consume the room of an authorization attribute."""

    POLICY = EAP_REPLY_MESSAGE_ROOM_POLICY

    def test_stripped_reply_message_does_not_crowd_out_authorization(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"],
                         "the authorization attribute after Reply-Message was lost")
        self.assertFalse(reply.get(18), reply.get(18))


@needs_crypto
class EapTlsMppeRemovableAttrs(EapTlsTestCase):
    """Removable profile attributes must not suppress the MS-MPPE keys.

    Reply-Message is stripped from an Access-Accept (RFC 3579 2.6.5), so a
    profile full of Reply-Message values must leave room for the keys.
    """

    EAP_BIG_MPPE_USERS = """
\tprofile eap-big-mppe {
\t\tscript {
%s
\t\t\tpermit
\t\t}
\t}
\tuser big-mppe-user {
\t\tprofile = eap-big-mppe
\t}
""" % "\n".join('\t\t\t\tset radius[Reply-Message] = "%s"' % ("x" * 248)
                for _ in range(16))
    POLICY = eap_policy(users=EAP_BIG_MPPE_USERS)

    def test_removable_attributes_do_not_suppress_keys(self):
        cert = self.ca.issue("big-mppe-user", "/CN=big-mppe-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "big-mppe-user", cert=cert)
        peer.handshake()
        reply = peer.last_reply
        request = peer.last_request
        assert reply is not None and request is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertFalse(reply.get(radius.REPLY_MESSAGE), reply.get(radius.REPLY_MESSAGE))
        recv = mppe_vsa_values(reply, MS_MPPE_RECV_KEY)
        send = mppe_vsa_values(reply, MS_MPPE_SEND_KEY)
        self.assertEqual(len(recv), 1, reply)
        self.assertEqual(len(send), 1, reply)
        recv_key, _ = mppe_decrypt(recv[0], b"radsecret", request.authenticator)
        send_key, _ = mppe_decrypt(send[0], b"radsecret", request.authenticator)
        self.assertEqual(len(recv_key), 32)
        self.assertEqual(len(send_key), 32)
        # Stripping the Reply-Messages leaves ~4000 old bytes after the
        # attributes; the HMAC must not cover them (RFC 3579 3.2).
        self.assertIs(reply.message_authenticator, True)


def big_server_certificate(ca):
    """A server certificate with ~4 KB of SANs: its Certificate message needs
    several EAP-TLS fragments. DNS labels are limited to 60 characters so
    LibreSSL's openssl accepts them too."""
    long_san = ", ".join("DNS:host%03d.%s.example" % (i, "x" * 60) for i in range(40))
    return ca.issue("server-big", "/O=tactest/CN=localhost", server=True,
                    san="IP:127.0.0.1, IP:::1, DNS:localhost, " + long_san)


class EapTlsFragmentedServerFlight(EapTlsTestCase):
    """A ~4 KB server flight: L/M flags and one fragment per ACK."""

    @classmethod
    def server_certificate(cls):
        return big_server_certificate(cls.ca)

    def test_fragmented_server_flight_is_acked_per_fragment(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertGreater(peer.fragment_acks, 0, "server flight was not fragmented")
        self.assertEqual(peer.sslobj.version(), "TLSv1.2")


class EapTlsFramedMtu(EapTlsTestCase):
    """EAP-Requests fit EAP_DEFAULT_MTU; a smaller Framed-MTU lowers the limit.

    EAPOL frames are not fragmented, so an EAP-Request larger than the
    NAS-to-peer link MTU is lost (RFC 3579 2.4). Framed-MTU (RFC 2865 5.12,
    64-65535) may only lower the default; other values are ignored. On IEEE
    802.11 (NAS-Port-Type 19) the 802.1X frame adds four octets of overhead,
    so a limiting Framed-MTU leaves Framed-MTU - 4 bytes for EAP.
    """

    @classmethod
    def server_certificate(cls):
        return big_server_certificate(cls.ca)

    def handshake(self, framed_mtu, first_only=False, later_framed_mtu=None,
                  later_framed_mtu_repeat=False, nas_port_type=None,
                  nas_port_type_later=False):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert,
                          framed_mtu=framed_mtu, framed_mtu_first_only=first_only,
                          nas_port_type=nas_port_type,
                          nas_port_type_later=nas_port_type_later)
        if first_only and later_framed_mtu is not None:
            # The Identity response carries the first Framed-MTU; later
            # requests carry a different one. later_framed_mtu_repeat sends
            # it in every later Access-Request, not just the first.
            peer.start()
            peer.framed_mtu = later_framed_mtu
            if later_framed_mtu_repeat:
                peer.framed_mtu_first_only = False
            ack_identifier = peer.handshake_after_start()
            peer.send_eap(radius.eap_tls_ack(ack_identifier))
        else:
            peer.handshake()
        self.assert_access_accept_with_mppe_keys(peer)
        self.assertGreater(peer.fragment_acks, 0, "server flight was not fragmented")
        return peer

    def test_default_limit_without_framed_mtu(self):
        self.assertEqual(self.handshake(None).max_request_len, EAP_DEFAULT_MTU)

    def test_framed_mtu_lowers_the_limit(self):
        self.assertEqual(self.handshake(500).max_request_len, 500)

    def test_framed_mtu_at_the_minimum(self):
        self.assertEqual(self.handshake(64).max_request_len, 64)

    def test_framed_mtu_above_the_default_does_not_raise_it(self):
        self.assertEqual(self.handshake(1500).max_request_len, EAP_DEFAULT_MTU)

    def test_framed_mtu_below_the_rfc_range_is_ignored(self):
        self.assertEqual(self.handshake(63).max_request_len, EAP_DEFAULT_MTU)

    def test_framed_mtu_only_in_the_identity_response(self):
        """Reviewer's reproduction: a NAS that sends Framed-MTU only in its
        first Access-Request must still get EAP-Requests of at most 300 bytes."""
        self.assertEqual(self.handshake(300, first_only=True).max_request_len, 300)

    def test_later_larger_framed_mtu_does_not_raise_the_limit(self):
        """A later larger Framed-MTU keeps the lowest value.

        The later value is sent in every later Access-Request, so a server
        that ignores later values still sees it more than once."""
        peer = self.handshake(300, first_only=True, later_framed_mtu=1500,
                              later_framed_mtu_repeat=True)
        self.assertEqual(peer.max_request_len, 300)
        self.assertGreaterEqual(peer.framed_mtu_sent, 3)

    def test_later_in_range_larger_framed_mtu_does_not_raise_the_limit(self):
        """A later in-range larger Framed-MTU keeps the lowest value too.

        500 is within the RFC 2865 range (64-65535) and below the 1024
        default cap, so a server that assigns the later value unconditionally
        instead of keeping the lowest would raise the limit from 300 to 500
        and fail here. The 1500 case above cannot catch that: 1500 is capped
        to 1024, so it fails the expected 300 through the cap, not through
        the keep-lowest guard."""
        peer = self.handshake(300, first_only=True, later_framed_mtu=500,
                              later_framed_mtu_repeat=True)
        self.assertEqual(peer.max_request_len, 300)
        self.assertGreaterEqual(peer.framed_mtu_sent, 3)

    def test_later_smaller_framed_mtu_lowers_the_limit(self):
        """A later smaller Framed-MTU must lower a limit set by the first one.

        The first Framed-MTU is the default, so the expected limit is already
        1024 after the Identity response; only reading the later 300 lowers
        it. A server that ignores later Framed-MTU values stays at 1024 and
        fails."""
        peer = self.handshake(EAP_DEFAULT_MTU, first_only=True,
                              later_framed_mtu=300)
        self.assertEqual(peer.max_request_len, 300)
        self.assertEqual(peer.framed_mtu_sent, 2)

    def test_repeated_later_smaller_framed_mtu_lowers_the_limit(self):
        """A later smaller value sent in several requests lowers the limit.

        The first Framed-MTU is above the default cap, so it alone keeps the
        limit at 1024; every later request carries 300 and the server must
        read it."""
        peer = self.handshake(1500, first_only=True, later_framed_mtu=300,
                              later_framed_mtu_repeat=True)
        self.assertEqual(peer.max_request_len, 300)
        self.assertGreaterEqual(peer.framed_mtu_sent, 3)

    def test_80211_framed_mtu_lowers_the_limit_by_four(self):
        """RFC 3579 2.4: on IEEE 802.11 the 802.1X frame costs four octets."""
        self.assertEqual(self.handshake(300, nas_port_type=NAS_PORT_TYPE_IEEE_802_11).max_request_len, 296)

    def test_80211_framed_mtu_at_the_minimum(self):
        """Framed-MTU 64 minus the 802.1X overhead is 60; 64 is the minimum
        accepted Framed-MTU value, not a floor for the effective EAP MTU."""
        self.assertEqual(self.handshake(64, nas_port_type=NAS_PORT_TYPE_IEEE_802_11).max_request_len, 60)

    def test_80211_framed_mtu_at_the_default_loses_the_overhead(self):
        self.assertEqual(self.handshake(1024, nas_port_type=NAS_PORT_TYPE_IEEE_802_11).max_request_len, 1020)

    def test_80211_framed_mtu_above_the_default_does_not_raise_it(self):
        self.assertEqual(self.handshake(1500, nas_port_type=NAS_PORT_TYPE_IEEE_802_11).max_request_len,
                         EAP_DEFAULT_MTU)

    def test_framed_mtu_without_nas_port_type_is_unchanged(self):
        self.assertEqual(self.handshake(300).max_request_len, 300)

    def test_non_80211_nas_port_type_does_not_subtract_the_overhead(self):
        self.assertEqual(self.handshake(300, nas_port_type=NAS_PORT_TYPE_ETHERNET).max_request_len, 300)

    def test_80211_nas_port_type_without_framed_mtu_keeps_the_default(self):
        self.assertEqual(self.handshake(None, nas_port_type=NAS_PORT_TYPE_IEEE_802_11).max_request_len,
                         EAP_DEFAULT_MTU)

    def test_later_80211_nas_port_type_lowers_the_existing_limit(self):
        """NAS-Port-Type may arrive after Framed-MTU; the remembered raw
        Framed-MTU must still lose the four bytes of 802.1X overhead."""
        peer = self.handshake(300, first_only=True, nas_port_type=NAS_PORT_TYPE_IEEE_802_11,
                              nas_port_type_later=True)
        self.assertEqual(peer.max_request_len, 296)
        self.assertEqual(peer.framed_mtu_sent, 1)

    def test_framed_mtu_in_the_eap_start_request_is_kept(self):
        """EAP-Start creates the session, so its Framed-MTU must lower the limit."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert,
                          framed_mtu=300, framed_mtu_first_only=True)
        reply = peer.send_eap_start()
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        eap = radius.eap_from_reply(reply)
        self.assertGreaterEqual(len(eap), 5, eap)
        self.assertEqual(eap[0], radius.EAP_REQUEST, eap)
        self.assertEqual(eap[4], radius.EAP_TYPE_IDENTITY, eap)
        self.assertTrue(peer.state, "EAP-Start challenge without State")

        identity = radius.eap_packet(radius.EAP_RESPONSE, eap[1],
                                     radius.EAP_TYPE_IDENTITY, b"cert-user")
        reply = peer.send_eap(identity)
        peer.expect_start(reply)

        ack_identifier = peer.handshake_after_start()
        peer.send_eap(radius.eap_tls_ack(ack_identifier))
        self.assert_access_accept_with_mppe_keys(peer)
        self.assertGreater(peer.fragment_acks, 0, "server flight was not fragmented")
        self.assertEqual(peer.max_request_len, 300)


class EapTlsUnfragmentedMaxMessage(EapTlsTestCase):
    """An unfragmented TLS message is also capped by max-message."""

    POLICY = eap_policy(users=EAP_USERS, extra="\t\tmax-message = 64\n")

    def test_unfragmented_tls_message_over_max_message_is_rejected(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            clienthello = peer.outgoing.read()
        else:
            raise AssertionError("client handshake finished before the server flight")
        self.assertGreater(len(clienthello), 64,
                           "the ClientHello is not larger than max-message")

        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE,
                                                    peer.identifier, 0, clienthello))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))


class EapCachedFragmentLowerMtu(EapTlsTestCase):
    """A retransmission with a lower Framed-MTU must not replay a larger fragment."""

    def test_lower_framed_mtu_does_not_replay_the_cached_fragment(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            clienthello = peer.outgoing.read()
        else:
            raise AssertionError("client handshake finished before the server flight")
        self.assertTrue(clienthello, "client sent no ClientHello")

        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE,
                                                    peer.identifier, 0, clienthello))
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        cached_eap = radius.eap_from_reply(reply)
        self.assertGreater(len(cached_eap), 300,
                           "the cached server fragment is not larger than the lowered MTU")

        request = peer.last_request
        assert request is not None
        request.attributes.append((FRAMED_MTU, struct.pack("!I", 300)))
        reply2 = self.exchange_checked(c, request)
        self.assertEqual(reply2.code_name, "Access-Reject", reply2)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply2)),
                         (radius.EAP_FAILURE, peer.identifier, 4))


class EapTlsPeerAuthFailure(EapTlsTestCase):
    """Peer authentication failure: TLS alert first, EAP-Failure only after the peer answers."""

    def test_client_certificate_from_other_ca_gets_alert_then_failure(self):
        other_ca = tls.CA(self.__class__.__name__ + "-other-ca")
        self.addCleanup(other_ca.remove)
        cert = other_ca.issue("intruder", "/CN=cert-user")

        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=cert)
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)

        # RFC 5216 2.1.3: the peer answers the alert with an empty
        # EAP-Response/EAP-TLS; only then does the server send EAP-Failure.
        reply = peer.send_eap(radius.eap_tls_ack(identifier))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        eap = radius.eap_from_reply(reply)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(struct.unpack("!BBH", eap),
                         (radius.EAP_FAILURE, identifier, 4))


class EapTlsPeerAuthFailureReason(EapTlsTestCase):
    """A client certificate that does not verify: the log line of the failed handshake has the X.509 verify reason."""

    POLICY = EAP_REPORT_POLICY

    def test_other_ca_logs_the_verify_reason(self):
        other_ca = tls.CA(self.__class__.__name__ + "-other-ca")
        self.addCleanup(other_ca.remove)
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=other_ca.issue("intruder", "/CN=cert-user"))
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)
        log = self.wait_log("report", "EAP-TLS handshake failed")
        line = [x for x in log.splitlines() if "EAP-TLS handshake failed" in x][0]
        self.assertIn("certificate verify failed (client certificate verification: 20: unable to get local issuer certificate)",
                      line)


class EapTlsSecurityLevel(EapTlsTestCase):
    """SSL_CTX_set_security_level(ctx, 2) in eap_ssl_init(): no SHA-1 signature, 112 bits for the client key."""

    CONFIG = None

    def assert_verify_reason(self, cert, reason):
        """The daemon runs with level 0 as the OpenSSL default, so only eap_ssl_init() sets level 2."""
        server = self.server_certificate()
        d = self.start_daemon(EAP_REPORT_POLICY % (server[0], server[1], self.ca.cert), udp=True,
                              env={"OPENSSL_CONF": self.scratch_file("openssl.cnf", tls.SECLEVEL_0_CNF)})
        peer = EapTlsPeer(self.radius("radsecret", daemon=d), self.ca, "cert-user", cert=cert, ciphers=tls.SECLEVEL_0)
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)
        log = self.wait_log("report", "EAP-TLS handshake failed", daemon=d)
        line = [x for x in log.splitlines() if "EAP-TLS handshake failed" in x][0]
        self.assertIn("(client certificate verification: %s)" % reason, line)

    def test_sha1_signed_client_certificate(self):
        self.assert_verify_reason(tls.issue_sha1(self.ca, "sha1", "/CN=cert-user"), "68: CA signature digest algorithm too weak")

    def test_client_key_below_security_level_2(self):
        self.assert_verify_reason(self.ca.issue("rsa1024", "/CN=cert-user", rsa_bits=1024), "66: EE certificate key too weak")


class EapTlsCipherListSecurityLevel(EapTlsTestCase):
    """"@SECLEVEL" in tls ciphers comes after the level of eap_ssl_init(), so it can also lower the level."""

    POLICY = '\ttls ciphers = "%s"\n' % tls.SECLEVEL_0 + EAP_POLICY

    def test_sha1_signed_client_certificate(self):
        cert = tls.issue_sha1(self.ca, "sha1", "/CN=cert-user")
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=cert, ciphers=tls.SECLEVEL_0)
        peer.handshake()
        self.assertEqual(peer.sslobj.version(), "TLSv1.2")


EAP_REJECT_LOG_POLICY = """
\tlog rejectlog {
\t\tdestination = "$tmp/eapreject.log"
\t\tradius.access format = "user=$${user} hint=$${hint} verify=$${tls.client.cert.verify} code=$${tls.client.cert.verify.code}"
\t}
\tradius.access log = rejectlog
""" + EAP_REPORT_POLICY


class _UserNameClient:
    """A RADIUS client that sends the User-Name first in its first Access-Request and "nas-<n>" in request n.

    With first None, no request has a User-Name. A NAS can send a User-Name
    in a later request that is not the one of the EAP-Response/Identity;
    a different name in each request shows which request a log entry is for.
    """

    def __init__(self, client, first):
        self.client = client
        self.first = first
        self.sent = 0

    def exchange(self, request, **kw):
        self.sent += 1
        name = self.first if self.sent == 1 or self.first is None else "nas-%d" % self.sent
        request.attributes = [(t, v) for t, v in request.attributes if t != radius.USER_NAME]
        if name is not None:
            request.attributes.insert(0, (radius.USER_NAME, name.encode()))
        return self.client.exchange(request, **kw)


class _EapTlsRejectLogCase(EapTlsTestCase):
    """The radius.access log of EAP_REJECT_LOG_POLICY."""

    POLICY = EAP_REJECT_LOG_POLICY

    def entries(self, client):
        """The radius.access lines of this test, up to the "succeeded" line of a later login on the same client.

        The log keeps the order of the requests, so a line that a
        retransmission or an ACK wrote comes before the line of this login.
        """
        peer = EapTlsPeer(client, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        log = self.wait_log("eapreject", "hint=succeeded")
        lines = [line.split(" ", 3)[3] for line in log.splitlines() if line]    # without the timestamp
        self.assertEqual(lines[-1], "user=cert-user hint=succeeded verify= code=", log)
        return lines[:-1]

    def assert_session_kept(self):
        """The retransmission or the ACK reached the failed session, not the unknown-State path."""
        self.assertNotIn("unknown or expired State", self.daemon.read_log("report", self.baseline.logs.get("report", 0)))


class EapTlsRejectAccessLog(_EapTlsRejectLogCase):
    """A rejected EAP-TLS login that ends before the authorization writes one radius.access entry."""

    def test_other_ca_logs_one_entry_with_the_verify_result(self):
        other_ca = tls.CA(self.__class__.__name__ + "-other-ca")
        self.addCleanup(other_ca.remove)
        c = _UserNameClient(self.radius("radsecret"), "cert-user")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=other_ca.issue("intruder", "/CN=cert-user"))
        identifier, alert = peer.handshake_until_alert()
        failed = "nas-%d" % c.sent    # the request that got the alert
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)
        self.wait_log("eapreject", "hint=failed [TLS handshake]")   # also if the peer never sends the ACK
        # the ACK goes to the failed session: the alert has its State
        state = peer.state
        self.assertTrue(state)
        self.assertEqual(peer.last_request.get(radius.STATE), [state])
        # a retransmission gets the cached alert, the ACK and its retransmission get EAP-Failure
        again = self.exchange_checked(c, peer.last_request)
        self.assertEqual(again.code_name, "Access-Challenge", again)
        self.assertEqual(again.get(radius.STATE), [state])
        self.assertEqual(radius.eap_from_reply(again), radius.eap_from_reply(peer.last_reply))
        reply = peer.send_eap(radius.eap_tls_ack(identifier))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        again = self.exchange_checked(c, peer.last_request)
        self.assertEqual(again.code_name, "Access-Reject", again)
        self.assertEqual(self.entries(c), [
            "user=%s hint=failed [TLS handshake] verify=unable to get local issuer certificate code=20" % failed])
        self.assert_session_kept()

    def test_reject_without_user_name(self):
        other_ca = tls.CA(self.__class__.__name__ + "-other-ca")
        self.addCleanup(other_ca.remove)
        c = _UserNameClient(self.radius("radsecret"), None)
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=other_ca.issue("intruder", "/CN=cert-user"))
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)
        self.assertEqual(peer.send_eap(radius.eap_tls_ack(identifier)).code_name, "Access-Reject")
        self.assertEqual(self.entries(c), [
            "user= hint=failed [TLS handshake] verify=unable to get local issuer certificate code=20"])
        report = self.wait_log("report", "radius eap-tls login")
        self.assertIn("radius eap-tls login failed [TLS handshake]", report)

    def test_peer_alert_logs_one_entry_without_a_verify_result(self):
        """The peer does not trust the server certificate and sends an alert: no client certificate was checked."""
        other_ca = tls.CA(self.__class__.__name__ + "-other-ca")
        self.addCleanup(other_ca.remove)
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, other_ca, "cert-user", cert=self.client_cert)
        peer.start()
        with self.assertRaises(ssl.SSLWantReadError):
            peer.sslobj.do_handshake()
        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier, 0, peer.outgoing.read()))
        _, data = peer.receive_request(reply)
        peer.incoming.write(data)
        with self.assertRaises(ssl.SSLCertVerificationError):
            peer.sslobj.do_handshake()
        alert = peer.outgoing.read()
        self.assertEqual(alert[0], 21, alert[:8])
        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier, 0, alert))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(self.entries(c), ["user=cert-user hint=failed [TLS handshake] verify= code="])

    def test_eku_reject_logs_one_entry(self):
        c = _UserNameClient(self.radius("radsecret"), "cert-user")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.ca.issue("no-eku", "/CN=cert-user", eku=None))
        self.assert_eap_failure(peer)
        failed = "nas-%d" % c.sent    # the final ACK
        self.wait_log("eapreject", "hint=failed [client certificate EKU]")   # also if the NAS never sends the request again
        again = self.exchange_checked(peer.client, peer.last_request)
        self.assertEqual(again.code_name, "Access-Reject", again)
        self.assertEqual(self.entries(c), ["user=%s hint=failed [client certificate EKU] verify= code=" % failed])
        self.assert_session_kept()

    def test_no_identity_reject_logs_one_entry(self):
        c = _UserNameClient(self.radius("radsecret"), "no-cn")
        peer = EapTlsPeer(c, self.ca, "no-cn", cert=self.ca.issue("no-cn", "/O=tactest"))
        self.assert_eap_failure(peer)
        failed = "nas-%d" % c.sent    # the final ACK
        self.wait_log("eapreject", "hint=failed [no usable client identity]")   # also if the NAS never sends the request again
        again = self.exchange_checked(peer.client, peer.last_request)
        self.assertEqual(again.code_name, "Access-Reject", again)
        self.assertEqual(self.entries(c), ["user=%s hint=failed [no usable client identity] verify= code=" % failed])
        self.assert_session_kept()


class EapTlsRejectWithoutMemory(_EapTlsRejectLogCase):
    """eap_tls_fail() gets no memory for the session tls_data: the worker exits with EX_OSERR, a new worker serves the next login."""

    @classmethod
    def setUpClass(cls):
        cls.alloc = FailingAlloc("calloc", tls.TLS_DATA_SIZE)
        try:
            with cls.alloc.environ():
                super().setUpClass()
        except BaseException:
            cls.alloc.remove()
            raise

    @classmethod
    def tearDownClass(cls):
        try:
            super().tearDownClass()
        finally:
            cls.alloc.remove()

    def test_other_ca_ends_the_worker(self):
        other_ca = tls.CA(self.__class__.__name__ + "-other-ca")
        self.addCleanup(other_ca.remove)
        c = _UserNameClient(self.radius("radsecret", timeout=2.0), "cert-user")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=other_ca.issue("intruder", "/CN=cert-user"))
        self.alloc.arm()
        with self.assertRaises(TimeoutError):   # the worker ends before it sends the alert
            peer.handshake_until_alert()
        pid = self.alloc.failed()
        self.baseline.forget(pid)
        self.assertEqual(self.alloc.exit_code(pid), os.EX_OSERR)
        self.assertEqual(self.entries(c), [])
        self.assertNotIn(pid, self.daemon.workers())


EAP_REJECT_REWRITE_POLICY = """
\trewrite lowercase {
\t\trewrite /^.*$$/ \\L$$0
\t}
\tlog rejectlog {
\t\tdestination = "$tmp/eapreject.log"
\t\tradius.access format = "user=$${user} hint=$${hint}"
\t\tfilter { rewrite user = lowercase }
\t}
\tradius.access log = rejectlog
\tdebug redirect = "$tmp/report.log"
\tdebug = 257
""" + eap_policy(users=EAP_USERS)


class EapTlsRejectRewriteFilter(EapTlsTestCase):
    """A log filter that rewrites the user name, for a rejected login without User-Name."""

    POLICY = EAP_REJECT_REWRITE_POLICY

    def test_reject_without_user_name(self):
        other_ca = tls.CA(self.__class__.__name__ + "-other-ca")
        self.addCleanup(other_ca.remove)
        peer = EapTlsPeer(_UserNameClient(self.radius("radsecret"), None), self.ca, "cert-user",
                          cert=other_ca.issue("intruder", "/CN=cert-user"))
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)
        log = self.wait_log("eapreject", "hint=failed [TLS handshake]")
        self.assertIn(" user= hint=failed [TLS handshake]", log)
        report = self.daemon.read_log("report", self.baseline.logs.get("report", 0))
        self.assertNotIn("(null)", report)
        self.assertNotIn("pcre2:", report)    # no rewrite of a missing name
        # a login with a User-Name still gets the rewrite, with the debug line
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "CERT-USER",
                          cert=other_ca.issue("intruder2", "/CN=cert-user"))
        peer.handshake_until_alert()
        self.wait_log("eapreject", "user=cert-user hint=failed [TLS handshake]")
        self.wait_log("report", "pcre2: '^.*$' <=> 'CERT-USER'")


class EapFailedSessionChangedContent(EapTlsTestCase):
    """A failed session answers changed content with an uncached EAP-Failure.

    The conversation is over once EAP_F_FAILED is set. A same-identifier
    request with different EAP content must not be taken as a new message
    in that conversation, must not carry profile AVPs, and must not evict
    the cached EAP-Failure of the request that ended it.
    """

    def test_changed_content_after_failure_gets_failure_without_profile(self):
        other_ca = tls.CA(self.__class__.__name__ + "-other-ca")
        self.addCleanup(other_ca.remove)
        cert = other_ca.issue("intruder", "/CN=cert-user")

        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=cert)
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)

        reply = peer.send_eap(radius.eap_tls_ack(identifier))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))
        failing_request = peer.last_request
        assert failing_request is not None
        state = (failing_request.get(radius.STATE) or [None])[0]
        self.assertTrue(state)

        # Same identifier and State, different EAP content.
        changed = radius.eap_packet(radius.EAP_RESPONSE, identifier,
                                    radius.EAP_TYPE_IDENTITY, b"cert-user")
        reply = peer.send_eap_state(changed, state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))
        self.assertFalse(reply.get(radius.USER_NAME), reply.get(radius.USER_NAME))
        self.assertEqual(cisco_avpairs(reply), [])

        # The exact retransmission still replays the cached EAP-Failure.
        again = self.exchange_checked(c, failing_request)
        self.assertEqual(again.code_name, "Access-Reject", again)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(again)),
                         (radius.EAP_FAILURE, identifier, 4))
        self.assertFalse(again.get(radius.USER_NAME), again.get(radius.USER_NAME))
        self.assertEqual(cisco_avpairs(again), [])


class EapFailedSessionMalformedRequest(EapTlsTestCase):
    """A malformed EAP request that names a session ends it with EAP-Failure.

    RFC 3748 4.2: an EAP-Failure ends the conversation. The request cannot
    be parsed, but its State still names an existing session; the failure
    must mark that session failed, so a later valid request cannot continue
    it.
    """

    def start(self, c):
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        state = (r.get(radius.STATE) or [None])[0]
        self.assertTrue(state)
        start = radius.eap_from_reply(r)
        self.assertEqual(start[4], radius.EAP_TYPE_TLS, start)
        return state, start[1]

    def assert_failure_then_failed(self, c, state, failure_identifier, start_identifier, malformed):
        """The malformed request fails, and a valid ClientHello on that State fails too.

        failure_identifier is the identifier of the malformed request (0 for
        EAP-Start); start_identifier is the outstanding identifier of the TLS
        Start, so the ClientHello fails at the failed-session guard, not at
        the identifier check.
        """
        r = self.exchange_checked(c, malformed)
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                         (radius.EAP_FAILURE, failure_identifier, 4))

        # The session is over: a ClientHello that would otherwise get the
        # server flight must get EAP-Failure instead.
        r = self.client_hello_reply(c, state, start_identifier)
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                         (radius.EAP_FAILURE, start_identifier, 4))

    def test_malformed_eap_length_ends_the_session(self):
        c = self.radius("radsecret")
        state, identifier = self.start(c)
        malformed = access_request(struct.pack("!BBH", radius.EAP_RESPONSE, identifier, 3)
                                   + bytes([radius.EAP_TYPE_TLS, 0]), state)
        self.assert_failure_then_failed(c, state, identifier, identifier, malformed)

    def test_non_consecutive_eap_message_ends_the_session(self):
        c = self.radius("radsecret")
        state, identifier = self.start(c)
        eap = radius.eap_packet(radius.EAP_RESPONSE, identifier, radius.EAP_TYPE_TLS, b"\x16")
        malformed = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user"),
            (radius.EAP_MESSAGE, eap[:1]),
            (radius.PROXY_STATE, b"between"),
            (radius.EAP_MESSAGE, eap[1:]),
            (radius.STATE, state)])
        self.assert_failure_then_failed(c, state, identifier, identifier, malformed)

    def test_eap_start_with_state_ends_the_session(self):
        c = self.radius("radsecret")
        state, identifier = self.start(c)
        malformed = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user"),
            (radius.EAP_MESSAGE, b""),
            (radius.STATE, state)])
        # EAP-Start carries no EAP identifier; the ClientHello uses the Start's.
        self.assert_failure_then_failed(c, state, 0, identifier, malformed)


class EapFailureEndsConversation(EapTlsTestCase):
    """A Failure ends the conversation; a later valid ClientHello cannot continue.

    Reproduces the old behaviour: after the TLS Start, a first fragment with
    M and no L got EAP-Failure but did not mark the session failed, so the
    real ClientHello with the same State and identifier completed the
    handshake and the final ACK got Access-Accept.
    """

    def test_client_hello_after_failure_gets_failure(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        state = peer.state
        identifier = peer.identifier
        self.assertTrue(state)

        malformed = radius.eap_tls_packet(radius.EAP_RESPONSE, identifier,
                                          radius.EAP_TLS_M, b"\x16" * 10)
        reply = peer.send_eap(malformed)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))

        hello = client_hello(peer)
        reply = peer.send_eap_state(radius.eap_tls_packet(radius.EAP_RESPONSE,
                                                          identifier, 0, hello), state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))


class EapCacheDigestPadding(EapTlsTestCase):
    """Padding after the EAP Length must not defeat the reply cache.

    RFC 3748 4: octets outside the declared EAP Length are padding. A NAS
    that forwards the final ACK with a trailing zero byte must still get the
    cached Access-Accept, not an uncached EAP-Failure.
    """

    def test_padded_final_ack_replays_the_cached_accept(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(v for t, v in ack.attributes if t == radius.EAP_MESSAGE)
        state = (ack.get(radius.STATE) or [None])[0]
        self.assertTrue(state)
        self.assertEqual(len(ack_eap), 6, ack_eap)

        reply = peer.send_eap_state(ack_eap + b"\x00", state)
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, ack_eap[1], 4))


class EapCacheDigestPaddingLarge(EapTlsTestCase):
    """Padding beyond max-message is still padding, not EAP data."""

    POLICY = eap_policy(users=EAP_USERS, extra="\t\tmax-message = 3000\n")

    def test_3000_bytes_of_padding_replays_the_cached_accept(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(v for t, v in ack.attributes if t == radius.EAP_MESSAGE)
        state = (ack.get(radius.STATE) or [None])[0]
        self.assertTrue(state)

        reply = peer.send_eap_state(ack_eap + b"\x00" * 3000, state)
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, ack_eap[1], 4))


class EapCompletedSessionCacheSurvivesMalformed(EapTlsTestCase):
    """Malformed requests must not evict a completed session's cached Accept.

    RFC 3748 4.2: the Failure for a malformed request ends nothing that is
    already over. It must not enter the reply ring: four of them on the
    State of a completed session would otherwise evict the cached
    Access-Accept that a retransmitted final ACK must replay.
    """

    def test_four_malformed_requests_keep_the_cached_accept(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(v for t, v in ack.attributes if t == radius.EAP_MESSAGE)
        state = (ack.get(radius.STATE) or [None])[0]
        self.assertTrue(state)

        for i in range(4):
            eap = struct.pack("!BBH", radius.EAP_RESPONSE, 1 + i, 3) + bytes([radius.EAP_TYPE_TLS, 0])
            r = self.exchange_checked(c, access_request(eap, state))
            self.assertEqual(r.code_name, "Access-Reject", r)
            self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r))[0],
                             radius.EAP_FAILURE, r)

        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Accept", resent)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(resent)),
                         (radius.EAP_SUCCESS, ack_eap[1], 4))


class EapRejectDropsProfileAttrs(EapTlsTestCase):
    """RFC 2865 5.44: an Access-Reject carries no Vendor-Specific attributes.

    A profile that sets an attribute and then denies must not leak it into
    the first Reject or its retransmission.
    """

    POLICY = EAP_DENY_ATTR_POLICY

    def test_denied_login_drops_profile_attrs_in_reject_and_replay(self):
        cert = self.ca.issue("deny-attr", "/CN=deny-attr-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "deny-attr-user", cert=cert)
        ack_identifier = peer.handshake_to_final_ack()
        reply = peer.send_eap(radius.eap_tls_ack(ack_identifier))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(cisco_avpairs(reply), [])

        ack = peer.last_request
        assert ack is not None
        state = (ack.get(radius.STATE) or [None])[0]
        self.assertTrue(state)
        resent = peer.send_eap_state(radius.eap_tls_ack(ack_identifier), state)
        self.assertEqual(resent.code_name, "Access-Reject", resent)
        self.assertEqual(cisco_avpairs(resent), [])


class EapTlsMissingClientCert(EapTlsTestCase):
    """verify-client = yes rejects a peer without a certificate, alert first."""

    def test_missing_client_certificate_gets_alert_then_failure(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=None)
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)

        reply = peer.send_eap(radius.eap_tls_ack(identifier))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        eap = radius.eap_from_reply(reply)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(struct.unpack("!BBH", eap),
                         (radius.EAP_FAILURE, identifier, 4))


class EapTlsCertificateEku(EapTlsTestCase):
    """The documented clientAuth EKU requirement is enforced."""

    def test_certificate_without_eku_is_rejected(self):
        """X509_PURPOSE_SSL_CLIENT accepts a no-EKU certificate; the explicit
        extension check must reject it after the handshake with EAP-Failure."""
        cert = self.ca.issue("no-eku", "/CN=cert-user", eku=None)
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=cert)
        self.assert_eap_failure(peer)
        self.assertFalse(peer.last_reply.get(radius.USER_NAME),
                         peer.last_reply.get(radius.USER_NAME))

    def test_server_auth_eku_is_rejected(self):
        """A serverAuth-only certificate is not a client certificate."""
        cert = self.ca.issue("server-eku", "/CN=cert-user", eku="serverAuth")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=cert)
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert record, got %r" % alert)

        reply = peer.send_eap(radius.eap_tls_ack(identifier))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))


class EapTlsFragmentedClientFlight(EapTlsTestCase):
    """A client Certificate flight over PEER_FRAGMENT: server reassembles it."""

    @classmethod
    def client_certificate(cls):
        # ~4 KB of SANs make the client Certificate message exceed
        # PEER_FRAGMENT (3000 bytes) and force client-side fragmentation.
        # DNS labels are limited to 60 characters so LibreSSL's openssl
        # accepts them too.
        long_san = ", ".join("DNS:host%03d.%s.example" % (i, "x" * 60) for i in range(40))
        return cls.ca.issue("client-big", "/CN=cert-user", san=long_san)

    def test_client_fragments_are_acked_and_reassembled(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertGreater(peer.client_fragment_acks, 0, "client flight was not fragmented")
        self.assertEqual(peer.sslobj.version(), "TLSv1.2")
        self.assertIsNotNone(peer.sslobj.getpeercert())


class EapTlsRetransmission(EapTlsTestCase):
    """A retransmitted Access-Request gets the cached reply, not a state advance."""

    def test_retransmitted_request_gets_cached_reply(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()

        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            clienthello = peer.outgoing.read()
        else:
            raise AssertionError("client handshake finished before the server flight")
        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE,
                                                    peer.identifier, 0, clienthello))
        self.assertEqual(reply.code_name, "Access-Challenge", reply)

        # The exact same Access-Request (same EAP packet, identifier and
        # State) must return the same EAP bytes and State from the cache.
        request = peer.last_request
        assert request is not None
        resent = self.exchange_checked(c, request)
        self.assertEqual(resent.code_name, reply.code_name)
        self.assertEqual(radius.eap_from_reply(resent), radius.eap_from_reply(reply))
        self.assertEqual(resent.get(radius.STATE), reply.get(radius.STATE))
        # A cached replay, not a fresh TLS Start.
        self.assertFalse(radius.eap_from_reply(resent)[5] & radius.EAP_TLS_S)


class EapTlsFinalAckRetransmission(EapTlsTestCase):
    """After EAP-Success, a retransmitted final ACK gets the cached Access-Accept."""

    def test_retransmitted_final_ack_gets_cached_success(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"cert-user"])

        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(v for t, v in ack.attributes if t == radius.EAP_MESSAGE)
        self.assertEqual(ack_eap[0], radius.EAP_RESPONSE)
        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Accept", resent)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(resent)),
                         (radius.EAP_SUCCESS, ack_eap[1], 4))
        self.assertFalse(resent.get(radius.STATE))
        # User-Name was cached with the profile attributes and is replayed.
        self.assertEqual(resent.get(radius.USER_NAME), [b"cert-user"])


class EapReplayContent(EapTlsTestCase):
    """The reply cache is bound to the request EAP content, not just its identifier.

    A different EAP packet reusing the identifier of a cached final ACK must
    be dispatched instead of answered from the cache; the exact retransmission
    must still replay the cached Access-Accept.
    """

    def test_changed_eap_packet_with_same_identifier_is_not_replayed(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        assert peer.last_reply is not None
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)

        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(v for t, v in ack.attributes if t == radius.EAP_MESSAGE)
        identifier = ack_eap[1]
        state = (ack.get(radius.STATE) or [None])[0]
        self.assertTrue(state)

        # Same RADIUS/EAP identifier and State, different EAP content. This is
        # not a retransmission: in the DONE state non-empty TLS data must be
        # rejected instead of receiving the cached Access-Accept.
        changed = radius.eap_tls_packet(radius.EAP_RESPONSE, identifier, 0,
                                        b"\x16\x03\x03\x00\x05hello")
        reply = peer.send_eap_state(changed, state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))

        # The exact retransmission of the final ACK still gets the cached
        # Access-Accept.
        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Accept", resent)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(resent)),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertFalse(resent.get(radius.STATE))


class EapTlsInvalidIdentifier(EapTlsTestCase):
    """An EAP-Response whose identifier does not match gets EAP-Failure."""

    def test_invalid_identifiers_get_eap_failure(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        state = peer.state
        self.assertTrue(state)

        for i in range(EAP_INVALID_LIMIT + 1):
            identifier = 0x80 + i
            reply = peer.send_eap_state(radius.eap_tls_ack(identifier), state)
            self.assertEqual(reply.code_name, "Access-Reject", reply)
            self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                             (radius.EAP_FAILURE, identifier, 4))


class EapTlsMalformedReassembly(EapTlsTestCase):
    """Malformed client-to-server fragment sequences are rejected."""

    def test_l_flag_on_non_first_fragment_is_rejected(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        state = peer.state

        # Announce 400 bytes but send only 100 per fragment, so after the
        # second fragment the reassembled length is 200, below the announced
        # total. This isolates the late-L rejection: a server that ignored L
        # on the non-first fragment would append the data and ACK the second
        # fragment (200 < 400 with M set), failing the test. If the fixture
        # reached the announced total, the total-length rule would reject the
        # fragment even when late L is ignored, masking the intended check.
        first = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      b"\x16\x03\x03" + bytes(97), total=400)
        peer.expect_fragment_ack(peer.send_eap_state(first, state))

        # L is only allowed on the first fragment (RFC 5216 2.1.5).
        second = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                       radius.EAP_TLS_L | radius.EAP_TLS_M,
                                       b"\x16\x03\x03" + bytes(97), total=400)
        reply = peer.send_eap_state(second, state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))

    def test_more_flag_at_announced_total_is_rejected(self):
        """A fragment with M is not ACKed once the announced total is reached.

        The peer claims more fragments follow although it has already sent
        the announced 100 bytes of TLS data.
        """
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()

        frag = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                     radius.EAP_TLS_L | radius.EAP_TLS_M,
                                     b"\x16\x03\x03" + bytes(97), total=100)
        reply = peer.send_eap_state(frag, peer.state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))

    def test_more_flag_over_announced_total_is_rejected(self):
        """A fragment with M that exceeds the announced total is not ACKed."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()

        frag = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                     radius.EAP_TLS_L | radius.EAP_TLS_M,
                                     b"\x16\x03\x03" + bytes(117), total=100)
        reply = peer.send_eap_state(frag, peer.state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))

    def test_announced_total_mismatch_is_rejected(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()

        # 50 bytes of data but L announces 100: the reassembled length does
        # not match the announced total.
        frag = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                     radius.EAP_TLS_L, b"\x16\x03\x03" + bytes(47), total=100)
        reply = peer.send_eap_state(frag, peer.state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))

    def test_complete_message_with_truncated_tls_record_is_rejected(self):
        """A complete EAP-TLS message carrying a truncated TLS record is rejected.

        The record header announces 16 bytes but only one follows. OpenSSL
        therefore wants more TLS data, but the EAP message itself was
        complete, so waiting would only end in a RADIUS timeout. The server
        must answer with EAP-Failure and the response identifier instead of
        leaving the request unanswered (RFC 5216 2.1.3).
        """
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()

        truncated = b"\x16\x03\x03\x00\x10" + b"\x01"
        reply = peer.send_eap_state(
            radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier, 0, truncated),
            peer.state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))


class EapTlsAuthorization(EapTlsTestCase):
    """The certificate identity is mapped to the existing authorization path."""

    def test_mixed_case_cert_cn_is_lowercased_and_profile_attributes_added(self):
        """CN Cert-User maps to user cert-user; the profile's Cisco-AVPair is in the Accept."""
        cert = self.ca.issue("mixed-case", "/CN=Cert-User")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "Cert-User", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(cisco_avpairs(peer.last_reply), [b"shell:priv-lvl=15"])
        # RFC 2865 5.1: the Access-Accept names the authenticated user, and
        # the certificate identity is lowercased before it is used.
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"cert-user"])

    def test_eap_identity_difference_uses_certificate_identity(self):
        """A mismatched EAP-Response/Identity is ignored; the CN wins.

        This test checks the outcome. EapReportLog checks the warning
        itself, including that a control character in the peer identity is
        escaped instead of written to the log raw.
        """
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "someone-else", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"cert-user"])

    def test_unknown_certificate_identity_is_rejected(self):
        cert = self.ca.issue("unknown", "/CN=unknown-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "unknown-user", cert=cert)
        self.assert_eap_failure(peer)
        # User-Name belongs in Access-Accept only, never in Access-Reject.
        self.assertFalse(peer.last_reply.get(radius.USER_NAME),
                         peer.last_reply.get(radius.USER_NAME))
        # The unknown-user path used to return S_unknown without
        # report_auth(); the authentication log must name the denial.
        log = self.wait_log("authentication", "radius eap-tls login")
        self.assertIn("unknown-user", log)
        self.assertIn("failed (no such user)", log)

    def test_profile_deny_is_rejected(self):
        cert = self.ca.issue("deny", "/CN=deny-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "deny-user", cert=cert)
        self.assert_eap_failure(peer)

    def test_mfa_required_is_rejected(self):
        """mfa = yes without a MAVIS module: no MFA answer, so the login is rejected (EapTlsMavisMfa has the module)."""
        cert = self.ca.issue("mfa", "/CN=mfa-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "mfa-user", cert=cert)
        self.assert_eap_failure(peer)

    def test_empty_certificate_cn_is_rejected(self):
        cert = self.ca.issue("no-cn", "/O=tactest")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "no-cn", cert=cert)
        self.assert_eap_failure(peer)

    def test_profile_reply_message_is_stripped_from_accept(self):
        """RFC 3579 2.6.5: no Reply-Message in a packet carrying EAP-Message."""
        cert = self.ca.issue("message", "/CN=message-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "message-user", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertFalse(peer.last_reply.get(radius.REPLY_MESSAGE),
                         peer.last_reply.get(radius.REPLY_MESSAGE))
        # Removing the profile's Reply-Message must not leave its bytes in
        # the Message-Authenticator slot (RFC 3579 3.2).
        self.assertIs(peer.last_reply.message_authenticator, True,
                      "Message-Authenticator is wrong after stripping Reply-Message")


EAP_LOGIN_CREDENTIAL_USERS = """
\tuser cert-user {
\t\tprofile = eap-profile
\t}
\tuser deny-login-user {
\t\tprofile = eap-profile
\t\tpassword login = deny
\t}
\tuser error-login-user {
\t\tprofile = eap-profile
\t\tpassword login = error
\t}
\tuser mavis-login-user {
\t\tprofile = eap-profile
\t\tpassword login = mavis
\t}
\tuser clear-login-user {
\t\tprofile = eap-profile
\t\tpassword login = clear clearpw
\t}
"""


class EapTlsLoginCredentialParity(EapTlsTestCase):
    """Explicit login = deny/error/mavis are rejected; default and clear are accepted."""

    POLICY = eap_policy(users=EAP_LOGIN_CREDENTIAL_USERS)

    def assert_login_denied(self, user):
        cert = self.ca.issue(user, "/CN=%s" % user)
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, user, cert=cert)
        self.assert_eap_failure(peer)

    def assert_login_accepted(self, user):
        cert = self.ca.issue(user, "/CN=%s" % user)
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, user, cert=cert)
        peer.handshake()
        assert peer.last_reply is not None
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)

    def test_login_deny_is_rejected(self):
        self.assert_login_denied("deny-login-user")

    def test_login_error_is_rejected(self):
        self.assert_login_denied("error-login-user")

    def test_mavis_login_is_rejected(self):
        self.assert_login_denied("mavis-login-user")

    def test_default_login_is_accepted(self):
        self.assert_login_accepted("cert-user")

    def test_clear_login_is_accepted(self):
        self.assert_login_accepted("clear-login-user")


EAP_MAVIS_REALM_USERS = """
\tuser no-login-user {
\t\tprofile = eap-profile
\t}
\tuser deny-login-user {
\t\tprofile = eap-profile
\t\tpassword login = deny
\t}
\tuser clear-login-user {
\t\tprofile = eap-profile
\t\tpassword login = clear clearpw
\t}
\tuser mavis-login-user {
\t\tprofile = eap-profile
\t\tpassword login = mavis
\t}
"""


class EapTlsMavisRealmCredential(EapTlsTestCase):
    """login backend = mavis: the default MAVIS placeholder is usable,
    an explicit login = mavis is not."""

    POLICY = Stub.module(childs=(1, 1)) + "\tlogin backend = mavis\n" + eap_policy(users=EAP_MAVIS_REALM_USERS)

    def assert_code(self, user, accept):
        cert = self.ca.issue(user, "/CN=%s" % user)
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, user, cert=cert)
        if accept:
            peer.handshake()
            assert peer.last_reply is not None
            self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        else:
            self.assert_eap_failure(peer)

    def test_no_explicit_login_is_accepted(self):
        self.assert_code("no-login-user", True)

    def test_explicit_deny_is_rejected(self):
        self.assert_code("deny-login-user", False)

    def test_explicit_clear_is_accepted(self):
        self.assert_code("clear-login-user", True)

    def test_explicit_mavis_is_rejected(self):
        self.assert_code("mavis-login-user", False)


#class EapTlsMavisCache(EapTlsTestCase):
#    """An EAP login must not depend on a MAVIS user cached by an earlier
#    password login."""
#
#    USER = "cache-user"
#    PASSWORD = "***"
#
#    POLICY = Stub.module(childs=(1, 1)) + eap_policy(users="") + """
#\tuser backend = mavis
#\tlogin backend = mavis
#\tpap backend = mavis
#\tmavis cache timeout = 120
#"""
#
#    def setUp(self):
#        super().setUp()
#        self.stub = Stub(self.daemon)
#        self.stub.set(users={self.USER: {"password": self.PASSWORD,
#                                        "profile": "{ profile = eap-profile }"}})
#
#    def test_eap_result_does_not_depend_on_the_password_cache(self):
#        cert = self.ca.issue(self.USER, "/CN=%s" % self.USER)
#        # Before the password login the user does not exist locally.
#        c = self.radius("radsecret")
#        peer = EapTlsPeer(c, self.ca, self.USER, cert=cert)
#        self.assert_eap_failure(peer)
#        # A password login caches the dynamic MAVIS user with an S_crypt
#        # PW_LOGIN entry.
#        r = self.radius("radsecret").access_request(self.USER, self.PASSWORD,
#                                                    message_authenticator=True)
#        self.assertEqual(r.code_name, "Access-Accept", r)
#        # The EAP result must still be the same.
#        c = self.radius("radsecret")
#        peer = EapTlsPeer(c, self.ca, self.USER, cert=cert)
#        self.assert_eap_failure(peer)


class EapTlsBackendAcl(EapTlsTestCase):
    """EAP-TLS evaluates the backend ACL before the first user lookup, as the other logins do: its rewrite applies."""

    POLICY = Stub.module(childs=(1, 1)) + eap_policy(users="""
\tuser other-user {
\t\tprofile = eap-profile
\t}
""") + """
\tuser backend = mavis
\tmavis cache timeout = 120
\trewrite to-other {
\t\trewrite /^cert-user/ other-user
\t}
\tacl rewriting { rewrite user = to-other permit }
\tmavis backend acl = rewriting
"""

    def test_backend_acl_rewrites_the_certificate_user(self):
        cert = self.ca.issue("cert-user", "/CN=cert-user")
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        # the configured user of the new name: no request for the certificate user
        self.assertEqual(Stub(self.daemon).requests(), [])


EAP_OTHER_NAS = "127.0.0.77"


@needs_loopback_net
class EapTlsCachedUserOfTheSelectedModule(EapTlsTestCase):
    """EAP-TLS: a cached MAVIS user answers only for the module that "mavis backend acl" selects for the session."""

    POLICY = Stub.module(childs=(1, 1)) + eap_policy(users="""
\tdevice other {
\t\taddress = %s
\t\tradius.key = radsecret
\t}
\tacl not-other { if (device == other) deny permit }
\tmavis backend acl = not-other
""" % EAP_OTHER_NAS) + """
\tuser backend = mavis
\tmavis cache timeout = 120
"""

    def test_denied_nas_does_not_get_the_cached_user(self):
        stub = Stub(self.daemon)
        stub.set(users=EAP_MAVIS_USERS)
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        for source, accept in (("127.0.0.6", True), (EAP_OTHER_NAS, False), ("127.0.0.6", True)):
            with self.subTest(source=source):
                peer = EapTlsPeer(self.radius("radsecret", source=source), self.ca, "mavis-user", cert=cert)
                if accept:
                    peer.handshake()
                    self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
                else:
                    self.assert_eap_failure(peer)
        # the first login caches the user; the denied NAS has no module, so it sends no request and gets no cached user
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("INFO", "mavis-user")])


class EapTlsModuleOfTheCertificateIdentity(EapTlsTestCase):
    """EAP-TLS: the backend ACL selects the module for the certificate identity, once; INFO, CRL and MFA go to that module."""

    POLICY = Stub.module(childs=(1, 1)) + eap_policy() + """
\tuser backend = mavis
\tmavis cache timeout = 120
\trealm lab {
\t\teap {
\t\t\teap-method = tls
\t\t}
\t\tuser backend = mavis
\t\tmavis cache timeout = 120
\t\tcrl backend = mavis
\t\trewrite to-mfa {
\t\t\trewrite /^cert-user$$/ mfa-user
\t\t}
\t\tacl choose {
\t\t\tif (user == mavis-user) permit
\t\t\tif (user == cert-user) {
\t\t\t\trewrite user = to-mfa
\t\t\t\tpermit
\t\t\t}
\t\t}
\t\tmavis backend acl = choose
""" + Stub2.module(childs=(1, 1)) + """
\t\tprofile lab-profile {
\t\t\tscript {
\t\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\t\tpermit
\t\t\t}
\t\t}
\t\tuser mfa-user {
\t\t\tmfa = yes
\t\t\tprofile = lab-profile
\t\t}
\t}
"""
    LISTEN = {"lab": "protocol = UDP realm = lab"}

    def login(self, outer, cn):
        cert = self.ca.issue(cn, "/CN=" + cn)
        peer = EapTlsPeer(self.radius("radsecret", listener="lab"), self.ca, outer, cert=cert)
        peer.handshake()
        return peer.last_reply

    def requests(self, stub, before):
        return [(e["type"], e["user"]) for e in stub.requests()[before:]]

    def test_user_of_the_module_gets_info_and_crl_there(self):
        stub, stub2 = Stub(self.daemon), Stub2(self.daemon)
        stub2.set(users={"mavis-user": {"password": "pw", "profile": "{ profile = lab-profile }"}}, result={"CRL": "ACK"})
        before, before2 = len(stub.requests()), len(stub2.requests())
        # the EAP-Response/Identity has another name: the ACL sees the certificate identity
        reply = self.login("outer-name", "mavis-user")
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(self.requests(stub2, before2), [("INFO", "mavis-user"), ("CRL", "mavis-user")])
        self.assertEqual(self.requests(stub, before), [])

    def test_rewrite_of_the_acl_keeps_the_module_for_crl_and_mfa(self):
        stub, stub2 = Stub(self.daemon), Stub2(self.daemon)
        stub2.set(result={"CRL": "ACK", "MFA": "ACK"})
        before, before2 = len(stub.requests()), len(stub2.requests())
        # a second evaluation of the ACL sees mfa-user, which it does not permit: the parent module would get the requests
        reply = self.login("cert-user", "cert-user")
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(self.requests(stub2, before2), [("CRL", "mfa-user"), ("MFA", "mfa-user")])
        self.assertEqual(self.requests(stub, before), [])


def eap_dacl_version_after_download(test, listener=None):
    """Download demoacl (version 42) from MAVIS, then the dACL version that ${dacl:demoacl} gives the EAP-TLS profile of cert-user."""
    stub = Stub(test.daemon)
    stub.set(dacls={"demoacl": '{ version = 42 data = "deny ip any any" }'})
    event = b"aaa:event=acl-download"
    r = test.radius("radsecret", listener=listener).access_request(
        "#ACSACL#demoacl-00000000", "", message_authenticator=True,
        attributes=[(VENDOR_SPECIFIC, struct.pack("!IBB", VID_CISCO, CISCO_AVPAIR, len(event) + 2) + event)])
    test.assertEqual(r.code_name, "Access-Accept", r)
    test.assertIn(b"deny ip any any", b"".join(cisco_avpairs(r)))
    peer = EapTlsPeer(test.radius("radsecret", listener=listener), test.ca, "cert-user", cert=test.client_cert)
    peer.handshake()
    reply = peer.last_reply
    test.assertEqual(reply.code_name, "Access-Accept", reply)
    versions = [re.fullmatch(rb"ACS:CiscoSecure-Defined-ACL=#ACSACL#demoacl-([0-9a-f]{8})", v) for v in cisco_avpairs(reply)]
    versions = [int(m.group(1), 16) for m in versions if m]
    test.assertEqual(len(versions), 1, cisco_avpairs(reply))
    # cert-user is a configured user: no INFO request
    test.assertEqual([(e["type"], e["user"], e["realm"]) for e in stub.requests()], [("DACL", "demoacl", listener or "default")])
    return versions[0]


class EapTlsCachedDaclVersion(EapTlsTestCase):
    """EAP-TLS without a backend ACL: ${dacl:...} in the profile uses the dACL that the module of the realm cached."""

    POLICY = Stub.module(childs=(1, 1)) + eap_policy(users="""
\tprofile dacl-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "ACS:CiscoSecure-Defined-ACL=$${dacl:demoacl}"
\t\t\tpermit
\t\t}
\t}
\tuser cert-user {
\t\tprofile = dacl-profile
\t}
""") + """
\tuser backend = mavis
\tmavis cache timeout = 120
"""

    def test_profile_gets_the_version_of_the_cached_dacl(self):
        self.assertEqual(eap_dacl_version_after_download(self), 42)


class EapTlsCachedDaclBehindABackendAcl(EapTlsTestCase):
    """EAP-TLS: behind a backend ACL that selects the module for the certificate user, ${dacl:...} uses the dACL of that module."""

    POLICY = EapTlsCachedDaclVersion.POLICY + """
\tacl all { permit }
\tmavis backend acl = all
"""

    def test_profile_gets_the_version_of_the_cached_dacl(self):
        self.assertEqual(eap_dacl_version_after_download(self), 42)


class EapTlsCachedDaclWithoutAModule(EapTlsTestCase):
    """EAP-TLS: the backend ACL gives the certificate user no module, so ${dacl:...} does not use the cached dACL of the download."""

    POLICY = EapTlsCachedDaclVersion.POLICY + """
\tacl not-cert-user { if (user == cert-user) deny permit }
\tmavis backend acl = not-cert-user
"""

    def test_profile_does_not_get_the_version_of_the_cached_dacl(self):
        self.assertAlmostEqual(eap_dacl_version_after_download(self), time.time(), delta=60, msg="not the current time")


class EapTlsCachedDaclOfTheParentModule(EapTlsTestCase):
    """EAP-TLS in a child realm without a module: ${dacl:...} uses the dACL that the module of the parent realm cached."""

    POLICY = Stub.module(childs=(1, 1)) + eap_policy() + """
\tuser backend = mavis
\tmavis cache timeout = 120
\trealm child {
\t\teap {
\t\t\teap-method = tls
\t\t}
\t\tuser backend = mavis
\t\tmavis cache timeout = 120
\t\tprofile dacl-profile {
\t\t\tscript {
\t\t\t\tset radius[Cisco:Cisco-AVPair] = "ACS:CiscoSecure-Defined-ACL=$${dacl:demoacl}"
\t\t\t\tpermit
\t\t\t}
\t\t}
\t\tuser cert-user {
\t\t\tprofile = dacl-profile
\t\t}
\t}
"""
    LISTEN = {"child": "protocol = UDP realm = child"}

    def test_profile_gets_the_version_of_the_cached_dacl(self):
        self.assertEqual(eap_dacl_version_after_download(self, "child"), 42)


class EapTlsProfileStateStripped(EapTlsTestCase):
    """A profile-added State must not appear in an Access-Accept (only Access-Challenge)."""

    POLICY = EAP_STATE_POLICY

    def test_profile_state_is_stripped_from_accept(self):
        cert = self.ca.issue("state", "/CN=state-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "state-user", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        # The Cisco-AVPair proves the profile ran; the State it also added is gone.
        self.assertEqual(cisco_avpairs(peer.last_reply), [b"shell:priv-lvl=15"])
        self.assertFalse(peer.last_reply.get(radius.STATE), peer.last_reply.get(radius.STATE))


class EapTlsCertSan(EapTlsTestCase):
    """eap-identity-source = cert-san uses the first DNS SAN and falls back to CN.

    Each test sends EAP-Response/Identity "outer-user", which is not a user
    and differs from the certificate identity, so an Access-Accept proves
    that the certificate identity was used for authorization. The User-Name
    in the Accept must name that certificate identity, not the outer one.
    """

    POLICY = EAP_SAN_POLICY

    def test_first_dns_san_is_used_and_cn_is_ignored(self):
        # The certificate carries two DNS SANs and a CN, all different. Only
        # the first DNS SAN is a user, so the Accept distinguishes the first
        # SAN from the last, the DNS SAN from the CN, and both from the outer
        # identity.
        cert = self.ca.issue("san-client", "/CN=cn-user", san="DNS:first-san, DNS:last-san")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "outer-user", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"first-san"])
        self.assertEqual(cisco_avpairs(peer.last_reply), [b"shell:priv-lvl=15"])

    def test_no_dns_san_falls_back_to_cn(self):
        cert = self.ca.issue("san-fallback", "/CN=cert-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "outer-user", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"cert-user"])
        self.assertEqual(cisco_avpairs(peer.last_reply), [b"shell:priv-lvl=15"])

    def test_email_san_is_ignored_and_cn_is_used(self):
        """Only DNS SANs count: an email SAN does not replace the CN."""
        cert = self.ca.issue("san-email", "/CN=cert-user", san="email:user@example.com")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "outer-user", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"cert-user"])
        self.assertEqual(cisco_avpairs(peer.last_reply), [b"shell:priv-lvl=15"])


class EapTlsMultipleCn(EapTlsTestCase):
    """Several subject CNs: the first in the RDNSequence wins.

    A warning is logged when more than one CN is present, but report() is
    syslog-only and the harness does not capture it; the Access-Accept
    User-Name proves which CN was used.
    """

    POLICY = EAP_MULTI_CN_POLICY

    def test_first_cn_is_used(self):
        # openssl keeps the command-line order in the RDNSequence, so the
        # first CN is "first"; RFC 2253 display order is reversed.
        cert = self.ca.issue("multi-cn", "/CN=first/CN=second")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "second", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"first"])


EAP_BMP_CN_USERS = """
\tuser admin1 {
\t\tprofile = eap-profile
\t}
\tuser cert-user {
\t\tprofile = eap-profile
\t}
"""

EAP_BMP_CN_POLICY = eap_policy(users=EAP_BMP_CN_USERS)


class EapTlsBmpStringCn(EapTlsTestCase):
    """A BMPString CN maps by its characters, not by its raw UTF-16BE bytes."""

    POLICY = EAP_BMP_CN_POLICY

    def bmp_certificate(self, name, cn, raw):
        cert = self.ca.issue(name, "/CN=" + cn, string_mask="MASK:0x800")
        with open(cert[0]) as f:
            der = ssl.PEM_cert_to_DER_cert(f.read())
        # BMPString tag 0x1e, then the length and the UTF-16BE bytes.
        self.assertIn(b"\x1e" + bytes([len(raw)]) + raw, der, "CN is not a BMPString")
        return cert

    def test_bmpstring_raw_bytes_do_not_name_another_user(self):
        """U+6164 U+6D69 U+6E31 is the six bytes "admin1" in UTF-16BE."""
        cert = self.bmp_certificate("bmp-admin1", "\u6164\u6d69\u6e31", b"admin1")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "admin1", cert=cert)
        self.assert_eap_failure(peer)
        self.assertFalse(peer.last_reply.get(radius.USER_NAME), peer.last_reply)

    def test_latin_bmpstring_maps_to_the_user(self):
        cert = self.bmp_certificate("bmp-cert-user", "Cert-User", "Cert-User".encode("utf-16-be"))
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"cert-user"])


class EapTlsEapIdentityLab(EapTlsTestCase):
    """verify-client = no with eap-identity-source = eap-identity (lab mode, no client cert)."""

    POLICY = EAP_LAB_POLICY

    @classmethod
    def client_certificate(cls):
        return None

    def test_eap_identity_without_client_certificate(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "lab-user", cert=None)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(cisco_avpairs(peer.last_reply), [b"shell:priv-lvl=15"])


class EapTlsEapIdentityLabCrlBackend(EapTlsTestCase):
    """crl backend = mavis in lab mode: a login without a client certificate gets no CRL request and passes."""

    POLICY = Stub.module(childs=(1, 1)) + EAP_LAB_POLICY + "\tcrl backend = mavis\n"

    @classmethod
    def client_certificate(cls):
        return None

    def test_no_client_certificate_gets_no_request(self):
        stub = Stub(self.daemon)
        stub.set(result={"CRL": "NAK"})
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "lab-user", cert=None)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(stub.requests(type="CRL"), [])


def access_request(eap, state=None, user="cert-user"):
    """An Access-Request with an EAP-Message (and optional State) from the test NAS."""
    attrs = [(radius.USER_NAME, user.encode())] + radius.eap_attributes(eap)
    if state is not None:
        attrs.append((radius.STATE, state))
    return radius.Packet(radius.ACCESS_REQUEST, attributes=attrs)


def tls11_client_hello():
    """A ClientHello of a client that speaks TLS 1.1 at most (no supported_versions extension)."""
    body = b"\x03\x02" + os.urandom(32) + b"\x00" + b"\x00\x04\xc0\x13\x00\x2f" + b"\x01\x00"
    handshake = b"\x01" + len(body).to_bytes(3, "big") + body
    return b"\x16\x03\x01" + len(handshake).to_bytes(2, "big") + handshake


EAP_SHORT_TIMEOUT_POLICY = eap_policy(users=EAP_USERS, extra="\t\ttimeout = 1\n")
EAP_SMALL_MAX_MESSAGE_POLICY = eap_policy(users=EAP_USERS, extra="\t\tmax-message = 64\n")
EAP_SMALL_MAX_SESSIONS_POLICY = eap_policy(users=EAP_USERS, extra="\t\tmax-sessions = 2\n")
EAP_ONE_MAX_SESSION_POLICY = eap_policy(users=EAP_USERS, extra="\t\tmax-sessions = 1\n")
EAP_TINY_MAX_SESSIONS_POLICY = eap_policy(users=EAP_USERS,
                                          extra="\t\ttimeout = 1\n\t\tmax-sessions = 1\n")

# The same RADIUS key on a second NAS address: an identical Access-Request
# passes the Message-Authenticator check from either client, so only the
# client binding can tell the two apart.
EAP_DUPLICATE_NAS_POLICY = eap_policy(users=EAP_USERS + """
\tdevice other-nas {
\t\taddress = 127.0.0.7
\t\tkey = tactest
\t\tradius.key = radsecret
\t}
""")

# A profile that fills the reply buffer with Cisco-AVPair values: 15
# attributes of 237 bytes and one of 232 bytes are 3787 bytes of values and
# 3915 bytes encoded. That is just below the old eap_add_mppe() check
# (3915 + 178 <= 4096) but above the corrected one (3915 + 164 > 4076), so
# EAP-Success plus MS-MPPE keys no longer fit in a 4096-byte RADIUS packet.
# Reply-Message is not used because the EAP reply path strips it.
EAP_OVERSIZED_REPLY_USERS = (
    "\tprofile eap-big {\n"
    "\t\tscript {\n"
    + "".join('\t\t\tset radius[Cisco:Cisco-AVPair] = "%s"\n' % ("y" * length)
              for length in [237] * 15 + [232])
    + "\t\t\tpermit\n"
    "\t\t}\n"
    "\t}\n"
    "\tuser big-user {\n"
    "\t\tprofile = eap-big\n"
    "\t}\n"
)

EAP_OVERSIZED_REPLY_POLICY = eap_policy(users=EAP_OVERSIZED_REPLY_USERS)

# 15 Cisco-AVPairs of 237 bytes and one of 227 bytes are 3910 bytes encoded.
# EAP-Success plus the MS-MPPE keys fit (3910 + 164 <= 4076), but not also
# User-Name "near-user" (11 bytes): the reply drops User-Name, not the keys.
EAP_NEAR_FULL_REPLY_USERS = (
    "\tprofile eap-near-full {\n"
    "\t\tscript {\n"
    + "".join('\t\t\tset radius[Cisco:Cisco-AVPair] = "%s"\n' % ("y" * length)
              for length in [237] * 15 + [227])
    + "\t\t\tpermit\n"
    "\t\t}\n"
    "\t}\n"
    "\tuser near-user {\n"
    "\t\tprofile = eap-near-full\n"
    "\t}\n"
)

EAP_NEAR_FULL_REPLY_POLICY = eap_policy(users=EAP_NEAR_FULL_REPLY_USERS)

# A profile that sets User-Name itself. RFC 2865 5.44 allows at most one
# User-Name in an Access-Accept; the verified certificate identity must
# replace the profile value, not be appended after it.
EAP_PROFILE_USER_NAME_USERS = (
    "\tprofile eap-nas-name {\n"
    "\t\tscript {\n"
    "\t\t\tset radius[User-Name] = \"nas-name\"\n"
    "\t\t\tset radius[Cisco:Cisco-AVPair] = \"shell:priv-lvl=15\"\n"
    "\t\t\tpermit\n"
    "\t\t}\n"
    "\t}\n"
    "\tuser cert-user {\n"
    "\t\tprofile = eap-nas-name\n"
    "\t}\n"
)

EAP_PROFILE_USER_NAME_POLICY = eap_policy(users=EAP_PROFILE_USER_NAME_USERS)

# A device host script may rewrite the user name before the user lookup
# (test_scripts.py covers that path for password logins). For EAP-TLS the
# rewrite must still select the user/profile/ruleset, but the Access-Accept
# User-Name must remain the verified certificate identity.
EAP_REWRITE_USERS = """
\tuser rewritten-user {
\t\tprofile = eap-rewrite-profile
\t}
"""

EAP_REWRITE_POLICY = """
\tinclude = "%s"
\trewrite names {
\t\trewrite /^cert-user$$/ rewritten-user
\t}
\teap {
\t\teap-method = tls
\t\tcert-file = "%%s"
\t\tkey-file = "%%s"
\t\tca-file = "%%s"
\t\tverify-client = yes
\t\teap-identity-source = cert-cn
\t}
\tdevice radius-nas {
\t\taddress = 127.0.0.6
\t\tkey = tactest
\t\tradius.key = radsecret
\t\tscript {
\t\t\trewrite user = names
\t\t}
\t}
\tprofile eap-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tpermit
\t\t}
\t}
\tprofile eap-rewrite-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=9"
\t\t\tpermit
\t\t}
\t}
%s""" % (DICTIONARY, EAP_REWRITE_USERS)

# 15 Cisco-AVPairs of 237 bytes and one of 218 bytes are 3901 bytes
# encoded. Without a Proxy-State the profile, the certificate User-Name
# "near-user" (11 bytes), the MS-MPPE keys (140), EAP-Success (6) and
# Message-Authenticator (18) fit exactly: 3901 + 11 + 140 + 6 + 18 = 4076,
# the RADIUS attribute budget. The echoed 3-byte Proxy-State (one value
# octet) makes 4079 > 4076, so the reply must be an Access-Reject without
# profile AVPs; a capacity check that ignored Proxy-State would let the
# reply fit and fail that test. The same fixture is the positive control
# with room for the reply and the replay test's cached Accept.
EAP_NEAR_FULL_USERS = (
    "\tprofile eap-near-full {\n"
    "\t\tscript {\n"
    + "".join('\t\t\tset radius[Cisco:Cisco-AVPair] = "%s"\n' % ("y" * length)
              for length in [237] * 15 + [218])
    + "\t\t\tpermit\n"
    "\t\t}\n"
    "\t}\n"
    "\tuser near-user {\n"
    "\t\tprofile = eap-near-full\n"
    "\t}\n"
)

EAP_NEAR_FULL_POLICY = eap_policy(users=EAP_NEAR_FULL_USERS)


def eap_tls_transport_policy(users=EAP_USERS):
    """EAP over RADIUS/TLS: a TLS listener plus the EAP realm credentials.

    The six %s placeholders are the TLS listener certificate/key/CA and the
    EAP TLS certificate/key/CA; EapTlsTestCase formats them from its CA.
    """
    return """
\tinclude = "%s"
\ttls cert-file = "%%s"
\ttls key-file = "%%s"
\ttls ca-file = "%%s"
\teap {
\t\teap-method = tls
\t\tcert-file = "%%s"
\t\tkey-file = "%%s"
\t\tca-file = "%%s"
\t\tverify-client = yes
\t\teap-identity-source = cert-cn
\t}
\tdevice radius-nas {
\t\taddress = 127.0.0.6
\t\tkey = tactest
\t\tradius.key = radsecret
\t}
\tprofile eap-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tpermit
\t\t}
\t}
%s""" % (DICTIONARY, users)


EAP_TLS_TRANSPORT_POLICY = eap_tls_transport_policy()


class EapMessageAuthenticator(EapTlsTestCase):
    """Message-Authenticator on UDP: missing or wrong is a silent discard (RFC 3579 3.2)."""

    def request(self):
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        return access_request(eap)

    def test_missing_message_authenticator_gets_no_reply(self):
        c = self.radius("radsecret", timeout=1.0)
        c.send_raw(self.request().encode("radsecret"))
        with self.assertRaises(TimeoutError):
            c.recv_raw()
        # The daemon is alive: the same request with the attribute is answered.
        r = self.exchange_checked(c, self.request())
        self.assertEqual(r.code_name, "Access-Challenge", r)

    def test_wrong_message_authenticator_gets_no_reply(self):
        c = self.radius("radsecret", timeout=1.0)
        c.send_raw(self.request().encode("radsecret", message_authenticator=b"\x01" * 16))
        with self.assertRaises(TimeoutError):
            c.recv_raw()
        r = self.exchange_checked(c, self.request())
        self.assertEqual(r.code_name, "Access-Challenge", r)


class EapState(EapTlsTestCase):
    """State handling: unknown and overlong State are rejected with EAP-Failure."""

    def test_unknown_state_is_rejected(self):
        """Unknown State gets EAP-Failure; EapReportLog asserts the warning.

        The default policy leaves report() at syslog, which the harness
        does not capture, so this test checks only the reply. EapReportLog
        redirects report() to a file and asserts the hint text.
        """
        c = self.radius("radsecret")
        eap = radius.eap_tls_ack(1)
        r = self.exchange_checked(c, access_request(eap, b"\xaa" * EAP_STATE_LEN))
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                         (radius.EAP_FAILURE, 1, 4))

    def test_state_longer_than_eap_state_len_is_rejected(self):
        c = self.radius("radsecret")
        eap = radius.eap_tls_ack(1)
        r = self.exchange_checked(c, access_request(eap, b"\xbb" * (EAP_STATE_LEN + 1)))
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                         (radius.EAP_FAILURE, 1, 4))


EVIL_IDENTITY = "evil\x1b[2J\nidentity"
IDENTITY_WARNING = ('EAP-Response/Identity "evil\\033[2J\\nidentity" differs from '
                    'certificate identity "cert-user"; using the certificate identity')


class EapReportLog(EapTlsTestCase):
    """The report() warnings of the identity mismatch and unknown State paths.

    report() writes to syslog unless debug output is redirected. The policy
    enables "debug = 1" and "debug redirect", so report() goes to report.log
    and the tests can assert what the daemon writes.
    """

    POLICY = EAP_REPORT_POLICY

    def test_identity_mismatch_logs_the_escaped_peer_identity(self):
        """A control character in the unauthenticated identity must not reach the log raw."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, EVIL_IDENTITY, cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        log = self.wait_log("report", IDENTITY_WARNING)
        self.assertNotIn("\x1b", log, "raw control character in the log")
        self.assertNotIn('"evil\n', log, "raw control character in the log")

    def test_identity_mismatch_logs_the_escaped_certificate_identity(self):
        """A line feed in the CN of the client certificate is escaped too."""
        cert = self.ca.issue("lf-user", "/CN=cert\nuser")
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "alice", cert=cert)
        self.assert_eap_failure(peer)
        log = self.wait_log("report", 'EAP-Response/Identity "alice" differs from certificate identity "cert\\nuser"')
        self.assertNotIn("cert\nuser", log, "raw control character in the log")

    def test_identity_mismatch_logs_the_octal_value_of_a_byte_above_0x7f(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "alic\u00e9", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.wait_log("report", 'EAP-Response/Identity "alic\\303\\251" differs from certificate identity "cert-user"')

    def test_unknown_state_warning_names_the_device(self):
        c = self.radius("radsecret")
        r = self.exchange_checked(c, access_request(radius.eap_tls_ack(1), b"\xaa" * EAP_STATE_LEN))
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.wait_log("report", "EAP: unknown or expired State from 127.0.0.6 "
                                "(EAP state is worker-local")


class EapIdentityWarning(EapTlsTestCase):
    """The identity mismatch warning in syslog and on a terminal: EapReportLog checks the file of "debug redirect"."""

    CONFIG = None

    def handshake(self, **kw):
        server = self.server_certificate()
        d = self.start_daemon(EAP_POLICY % (server[0], server[1], self.ca.cert), udp=True, **kw)
        peer = EapTlsPeer(self.radius("radsecret", daemon=d), self.ca, EVIL_IDENTITY, cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        return d

    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    def test_syslog(self):
        if syslog_outside(self):
            return
        log = Syslog(self)
        self.handshake()
        deadline = time.monotonic() + 5
        while not any(b"EAP-Response/Identity" in m for m in log.messages) and time.monotonic() < deadline:
            time.sleep(0.05)
        rows = [m for m in log.messages if b"EAP-Response/Identity" in m]
        self.assertEqual(len(rows), 1, log.messages)
        self.assertIn(IDENTITY_WARNING.encode(), rows[0])
        self.assertNotIn(b"\x1b", rows[0])

    def test_terminal(self):
        terminal = Terminal(self)
        self.handshake(debug=1 << 20, preexec_fn=terminal.attach)
        terminal.started()
        text = terminal.wait(IDENTITY_WARNING)
        self.assertIn(IDENTITY_WARNING, text)
        self.assertNotIn("\x1b[2J", text)


class EapProxyState(EapTlsTestCase):
    """RFC 2865 5.33: Proxy-State from the Access-Request is echoed in order."""

    def test_proxy_state_is_echoed_in_challenge_before_eap_message(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        attrs = [(radius.USER_NAME, b"cert-user")] + radius.eap_attributes(eap) + [
            (radius.PROXY_STATE, b"proxy-one"),
            (radius.PROXY_STATE, b"proxy-two"),
        ]
        r = self.exchange_checked(c, radius.Packet(radius.ACCESS_REQUEST, attributes=attrs))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        self.assertEqual(r.get(radius.PROXY_STATE), [b"proxy-one", b"proxy-two"])

        types = [t for t, _ in r.attributes]
        first_eap = types.index(radius.EAP_MESSAGE)
        proxy_indexes = [i for i, t in enumerate(types) if t == radius.PROXY_STATE]
        self.assertEqual(len(proxy_indexes), 2)
        self.assertTrue(all(i < first_eap for i in proxy_indexes),
                        "Proxy-State must precede EAP-Message: %r" % types)

    def test_proxy_state_is_echoed_in_access_accept(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert,
                          proxy_state=b"proxy-accept")
        peer.handshake()
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(reply.get(radius.PROXY_STATE), [b"proxy-accept"])


class EapTlsProfileProxyStateStripped(EapTlsTestCase):
    """A profile-set Proxy-State must not ride on an Access-Accept.

    RFC 2865 5.33: only a proxy adds Proxy-State; the server copies the
    request's values back unchanged. A value set by a profile is stripped,
    so the reply carries exactly the echoed request values.
    """

    POLICY = EAP_PROXY_STATE_POLICY

    def test_profile_proxy_state_is_stripped_from_accept(self):
        cert = self.ca.issue("proxy-state", "/CN=proxy-state-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "proxy-state-user", cert=cert,
                          proxy_state=b"request-proxy")
        peer.handshake()
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(reply.get(radius.PROXY_STATE), [b"request-proxy"], reply)


class EapFailureIdentifier(EapTlsTestCase):
    """EAP review 12: the EAP-Failure fallback echoes the request identifier.

    RFC 3748 4.2: an EAP-Failure answering the client's Response carries that
    Response's Identifier. A direct no-State TLS Start send is not cached and
    calls rad_send_eap_reply() with the outgoing Start (identifier+1); if the
    Start does not fit and the reply is downgraded, the Failure must still
    carry the Identity response's identifier.
    """

    def test_oversized_direct_tls_start_failure_uses_request_identifier(self):
        # 15 maximum-size Proxy-State values plus one 212-byte value: 4039
        # attribute bytes. With the 4-byte EAP-Failure and the
        # Message-Authenticator reservation the Access-Reject fits, but the
        # TLS Start needs 20 more bytes (6-byte EAP-Message plus 16-byte
        # State) and exceeds the 4076-byte attribute limit. The short identity
        # keeps the request itself inside the same limit.
        proxy_states = [b"x" * 253] * 15 + [b"y" * 212]
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "u", cert=self.client_cert,
                          proxy_state=proxy_states)
        identity = radius.eap_packet(radius.EAP_RESPONSE, 7,
                                     radius.EAP_TYPE_IDENTITY, b"u")
        reply = peer.send_eap(identity)

        self.assertEqual(reply.code_name, "Access-Reject", reply)
        eap = radius.eap_from_reply(reply)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(struct.unpack("!BBH", eap),
                         (radius.EAP_FAILURE, 7, 4))
        self.assertEqual(reply.get(radius.PROXY_STATE), proxy_states)

    def _oversized_identity_request(self, eap_values):
        """Access-Request with the oversized Proxy-State from the test above,
        carrying eap_values as consecutive EAP-Message attributes."""
        proxy_states = [b"x" * 253] * 15 + [b"y" * 212]
        attrs = [(radius.USER_NAME, b"u")]
        attrs += [(radius.EAP_MESSAGE, value) for value in eap_values]
        attrs += [(radius.PROXY_STATE, value) for value in proxy_states]
        c = self.radius("radsecret")
        return self.exchange_checked(c, radius.Packet(radius.ACCESS_REQUEST, attributes=attrs))

    def test_unsplit_eap_message_failure_uses_request_identifier(self):
        """Positive control: an unsplit EAP-Message keeps the identifier."""
        eap = radius.eap_packet(radius.EAP_RESPONSE, 7,
                                radius.EAP_TYPE_IDENTITY, b"u")
        reply = self._oversized_identity_request([eap])
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, 7, 4))

    def test_split_eap_message_failure_uses_request_identifier(self):
        """RFC 3579 3.1: a NAS may split the EAP packet after the code byte,
        leaving the identifier as the first byte of the next EAP-Message
        value. The EAP-Failure fallback must read it across the attribute
        boundary, like eap_collect() concatenates the values."""
        eap = radius.eap_packet(radius.EAP_RESPONSE, 7,
                                radius.EAP_TYPE_IDENTITY, b"u")
        self.assertEqual(len(eap), 6, eap)
        reply = self._oversized_identity_request([eap[:1], eap[1:]])
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, 7, 4))

    def test_small_proxy_state_tls_start_still_succeeds(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert,
                          proxy_state=b"proxy")
        identity = radius.eap_packet(radius.EAP_RESPONSE, 7,
                                     radius.EAP_TYPE_IDENTITY, b"cert-user")
        reply = peer.send_eap(identity)

        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        self.assertEqual(reply.get(radius.PROXY_STATE), [b"proxy"])
        identifier = peer.expect_start(reply)
        self.assertEqual(identifier, 8)

        ack_identifier = peer.handshake_after_start()
        reply = peer.send_eap(radius.eap_tls_ack(ack_identifier))
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, ack_identifier, 4))
        self.assertEqual(reply.get(radius.PROXY_STATE), [b"proxy"])


class EapTlsProxyStateFragment(EapTlsTestCase):
    """Echoed Proxy-State can make an MTU-sized EAP fragment too large.

    A proxy chain can echo several maximum-size Proxy-State attributes. The
    EAP MTU alone then overstates the room in the Access-Challenge: twelve
    253-byte Proxy-State values (255 bytes on the wire) plus the State and
    Message-Authenticator leave less than the 1034 attribute bytes a
    1024-byte EAP-Request needs, but a ~972-byte EAP-Request fits. The server
    must shrink the fragment before advancing out_offset/identifier, not
    downgrade the deliverable flight to EAP-Failure.
    """

    @classmethod
    def server_certificate(cls):
        return big_server_certificate(cls.ca)

    def test_large_proxy_state_forces_smaller_fragments(self):
        proxy_states = [b"x" * 253] * 12
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert,
                          proxy_state=proxy_states)
        peer.handshake()
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, peer.identifier, 4))
        self.assertEqual(reply.get(radius.PROXY_STATE), proxy_states)

        challenges = [r for r in peer.replies if r.code_name == "Access-Challenge"]
        self.assertTrue(challenges, "handshake sent no Access-Challenge")
        for r in challenges:
            self.assertEqual(r.get(radius.PROXY_STATE), proxy_states, r)
        self.assertGreater(peer.fragment_acks, 0, "server flight was not fragmented")
        self.assertLess(peer.max_request_len, EAP_DEFAULT_MTU,
                        "server kept the MTU-sized fragment that does not fit")

    def test_without_proxy_state_still_completes(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(reply.get(radius.PROXY_STATE), [])
        self.assertGreater(peer.fragment_acks, 0, "server flight was not fragmented")
        self.assertEqual(peer.max_request_len, EAP_DEFAULT_MTU)


class EapExpiredState(EapTlsTestCase):
    """An expired State is rejected; the periodic handler purges it (timeout = 1)."""

    POLICY = EAP_SHORT_TIMEOUT_POLICY

    def test_expired_state_is_rejected(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        identifier = radius.eap_from_reply(r)[1]
        state = (r.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "Access-Challenge without State")

        time.sleep(3.0)     # timeout = 1, the periodic handler runs every 2 s

        reply = self.client_hello_reply(c, state, identifier)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))


class EapSessionCap(EapTlsTestCase):
    """max-sessions = 2: an active session is never evicted for a new one."""

    POLICY = EAP_SMALL_MAX_SESSIONS_POLICY

    def identity(self, c):
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        return radius.eap_from_reply(r)[1], (r.get(radius.STATE) or [None])[0]

    def test_active_sessions_are_not_evicted_at_cap(self):
        """RFC 5080 2.2.2: a retransmitted initial request must not evict a
        running conversation. With both slots active, the third initial
        request fails closed and both original sessions keep working."""
        c = self.radius("radsecret")
        ident1, state1 = self.identity(c)
        ident2, state2 = self.identity(c)
        self.assertTrue(state1 and state2)
        self.assertNotEqual(state1, state2)

        # A third no-State Identity is a new initial request at the cap.
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        reply = self.exchange_checked(c, access_request(eap))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, 1, 4))

        # Neither active session was evicted: both answer a ClientHello with the server flight.
        for identifier, state in ((ident1, state1), (ident2, state2)):
            self.assert_server_flight(self.client_hello_reply(c, state, identifier))


class EapSessionCapExpiry(EapTlsTestCase):
    """max-sessions = 1, timeout = 1: an expired session may be evicted."""

    POLICY = EAP_TINY_MAX_SESSIONS_POLICY

    def identity(self, c):
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        return radius.eap_from_reply(r)[1], (r.get(radius.STATE) or [None])[0]

    def test_expired_session_is_evicted_for_a_new_initial_request(self):
        c = self.radius("radsecret")
        ident1, state1 = self.identity(c)
        self.assertTrue(state1)
        time.sleep(2.5)         # timeout = 1: the session is now expired
        ident2, state2 = self.identity(c)
        self.assertTrue(state2)
        self.assertNotEqual(state1, state2)

        # The expired State is gone; the new session answers a ClientHello.
        reply = self.client_hello_reply(c, state1, ident1)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, ident1, 4))
        self.assert_server_flight(self.client_hello_reply(c, state2, ident2))


@needs_crypto
class EapCompletedSessionGrace(EapTlsTestCase):
    """max-sessions = 1, timeout = 1: a completed session keeps its slot until
    EAP_COMPLETED_GRACE expires.

    A completed session is idle by design, so the idle-timeout eviction rule
    must not apply to it. Without the fix, a second conversation two seconds
    after the handshake evicts the completed session and the retransmitted
    final ACK gets Access-Reject instead of its cached Access-Accept.
    """

    POLICY = EAP_TINY_MAX_SESSIONS_POLICY

    def test_completed_session_is_not_evicted_after_idle_timeout(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(v for t, v in ack.attributes if t == radius.EAP_MESSAGE)
        ack_identifier = ack_eap[1]

        time.sleep(2.0)     # beyond timeout = 1, well inside EAP_COMPLETED_GRACE

        # A second no-State Identity conversation arrives at the cap; its
        # reply is checked after the retransmission so a failure points at
        # the completed session's lost cache first.
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        second = self.exchange_checked(c, access_request(eap))
        resent = self.exchange_checked(c, ack)

        # The completed session is protected until its expires: the final
        # ACK still replays the cached Access-Accept with its keys and profile.
        self.assertEqual(resent.code_name, "Access-Accept", resent)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(resent)),
                         (radius.EAP_SUCCESS, ack_identifier, 4))
        self.assertFalse(resent.get(radius.STATE))
        self.assertEqual(resent.get(radius.USER_NAME), [b"cert-user"])
        self.assertEqual(cisco_avpairs(resent), [b"shell:priv-lvl=15"])
        recv_values = mppe_vsa_values(resent, MS_MPPE_RECV_KEY)
        send_values = mppe_vsa_values(resent, MS_MPPE_SEND_KEY)
        self.assertEqual(len(recv_values), 1, resent)
        self.assertEqual(len(send_values), 1, resent)
        first_recv_values = mppe_vsa_values(reply, MS_MPPE_RECV_KEY)
        first_send_values = mppe_vsa_values(reply, MS_MPPE_SEND_KEY)
        self.assertEqual(len(first_recv_values), 1, reply)
        self.assertEqual(len(first_send_values), 1, reply)
        recv_key, _ = mppe_decrypt(recv_values[0], b"radsecret", ack.authenticator)
        send_key, _ = mppe_decrypt(send_values[0], b"radsecret", ack.authenticator)
        first_recv, _ = mppe_decrypt(first_recv_values[0], b"radsecret", ack.authenticator)
        first_send, _ = mppe_decrypt(first_send_values[0], b"radsecret", ack.authenticator)
        self.assertEqual(recv_key, first_recv)
        self.assertEqual(send_key, first_send)
        self.assertEqual(len(recv_key), 32)
        self.assertEqual(len(send_key), 32)
        self.assertNotEqual(recv_key, bytes(32))
        self.assertNotEqual(send_key, bytes(32))

        # The second conversation failed closed instead of evicting it.
        self.assertEqual(second.code_name, "Access-Reject", second)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(second)),
                         (radius.EAP_FAILURE, 1, 4))


class EapInitialDuplicateHelpers:
    """Helpers for the retransmitted-initial-Access-Request tests."""

    def recv_checked(self, client, request):
        """Receive one reply, checking the identifier, Response Authenticator
        and Message-Authenticator the way Client.exchange() does."""
        reply = radius.Packet.decode(client.recv_raw())
        self.assertEqual(reply.identifier, request.identifier, reply)
        expected = hashlib.md5(reply.raw[:4] + request.authenticator +
                               reply.raw[20:] + client.secret).digest()
        self.assertEqual(reply.authenticator, expected,
                         "wrong Response Authenticator")
        reply.message_authenticator = radius.reply_message_authenticator(
            reply.raw, request.authenticator, client.secret)
        self.assertIs(reply.message_authenticator, True,
                      "wrong Message-Authenticator")
        return reply

    def send_identical(self, client, request):
        """Send the same encoded Access-Request twice, byte for byte.

        Returns the two replies, checking the Response Authenticator and
        Message-Authenticator the way Client.exchange() does.
        """
        raw = request.encode(client.secret, message_authenticator=True)
        replies = []
        for _ in range(2):
            client.send_raw(raw)
            replies.append(self.recv_checked(client, request))
        return replies

    def assert_identity_request(self, reply):
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        eap = radius.eap_from_reply(reply)
        self.assertGreaterEqual(len(eap), 5, eap)
        self.assertEqual(eap[0], radius.EAP_REQUEST, eap)
        self.assertEqual(eap[4], radius.EAP_TYPE_IDENTITY, eap)
        return eap

    def assert_tls_start(self, reply):
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        eap = radius.eap_from_reply(reply)
        self.assertGreaterEqual(len(eap), 6, eap)
        self.assertEqual(eap[0], radius.EAP_REQUEST, eap)
        self.assertEqual(eap[4], radius.EAP_TYPE_TLS, eap)
        self.assertTrue(eap[5] & radius.EAP_TLS_S, eap)
        return eap

    def complete_handshake(self, client, state, identifier):
        """Run the TLS handshake from a received EAP-TLS Start."""
        peer = EapTlsPeer(client, self.ca, "cert-user", cert=self.client_cert)
        peer.state = state
        peer.identifier = identifier
        ack_identifier = peer.handshake_after_start()
        reply = peer.send_eap(radius.eap_tls_ack(ack_identifier))
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, ack_identifier, 4))


class EapInitialDuplicate(EapInitialDuplicateHelpers, EapTlsTestCase):
    """RFC 5080 2.2.2: a retransmitted initial Access-Request is a duplicate.

    The NAS resends the same bytes when the first reply is lost; the server
    must answer with the same State and the same EAP identifier instead of
    allocating a second session.
    """

    def identity_request(self, identifier):
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        return radius.Packet(radius.ACCESS_REQUEST, identifier=identifier,
                             attributes=[(radius.USER_NAME, b"cert-user")] +
                                        radius.eap_attributes(eap))

    def test_retransmitted_identity_gets_the_same_first_reply(self):
        c = self.radius("radsecret")
        request = self.identity_request(17)
        r1, r2 = self.send_identical(c, request)
        eap1 = self.assert_tls_start(r1)
        eap2 = self.assert_tls_start(r2)
        self.assertEqual(eap1[1], eap2[1], "EAP identifier differs")
        self.assertEqual(r1.get(radius.STATE), r2.get(radius.STATE),
                         "State differs")
        state = (r1.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "Access-Challenge without State")
        self.complete_handshake(c, state, eap1[1])

    def test_retransmitted_eap_start_gets_the_same_first_reply(self):
        c = self.radius("radsecret")
        request = radius.Packet(radius.ACCESS_REQUEST, identifier=18,
                                attributes=[(radius.USER_NAME, b"cert-user"),
                                            (radius.EAP_MESSAGE, b"")])
        r1, r2 = self.send_identical(c, request)
        eap1 = self.assert_identity_request(r1)
        eap2 = self.assert_identity_request(r2)
        self.assertEqual(eap1[1], eap2[1], "EAP identifier differs")
        self.assertEqual(r1.get(radius.STATE), r2.get(radius.STATE),
                         "State differs")
        state = (r1.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "Access-Challenge without State")

        # The State-bearing Identity response is accepted with the Identity
        # request's identifier; TLS Start then uses the next identifier.
        identity = radius.eap_packet(radius.EAP_RESPONSE, eap1[1],
                                     radius.EAP_TYPE_IDENTITY, b"cert-user")
        reply = self.exchange_checked(c, access_request(identity, state))
        eap = self.assert_tls_start(reply)
        self.assertEqual(reply.get(radius.STATE), [state],
                         "State must stay the same")
        self.complete_handshake(c, state, eap[1])

    def test_retransmitted_nak_gets_the_same_first_reply(self):
        c = self.radius("radsecret")
        nak = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_NAK,
                                bytes([radius.EAP_TYPE_TLS]))
        request = radius.Packet(radius.ACCESS_REQUEST, identifier=19,
                                attributes=[(radius.USER_NAME, b"cert-user")] +
                                           radius.eap_attributes(nak))
        r1, r2 = self.send_identical(c, request)
        eap1 = self.assert_tls_start(r1)
        eap2 = self.assert_tls_start(r2)
        self.assertEqual(eap1[1], eap2[1], "EAP identifier differs")
        self.assertEqual(r1.get(radius.STATE), r2.get(radius.STATE),
                         "State differs")
        state = (r1.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "Access-Challenge without State")
        self.complete_handshake(c, state, eap1[1])


class EapSessionCapDuplicate(EapInitialDuplicateHelpers, EapTlsTestCase):
    """max-sessions = 1: a retransmitted initial request gets the first reply.

    At 32ad321 this fails (RED): the only slot is active, so the second
    request gets EAP-Failure. With duplicate detection it gets the same
    EAP-TLS Start again.
    """

    POLICY = EAP_ONE_MAX_SESSION_POLICY

    def test_duplicate_initial_request_is_not_refused_at_the_cap(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        request = radius.Packet(radius.ACCESS_REQUEST, identifier=21,
                                attributes=[(radius.USER_NAME, b"cert-user")] +
                                           radius.eap_attributes(eap))
        r1, r2 = self.send_identical(c, request)
        eap1 = self.assert_tls_start(r1)
        eap2 = self.assert_tls_start(r2)
        self.assertEqual(eap1[1], eap2[1], "EAP identifier differs")
        self.assertEqual(r1.get(radius.STATE), r2.get(radius.STATE),
                         "State differs")
        state = (r1.get(radius.STATE) or [None])[0]
        self.assertTrue(state, "Access-Challenge without State")
        self.complete_handshake(c, state, eap1[1])


class EapOversizedFirstReply(EapTlsTestCase):
    """A first reply that cannot fit must not leave an unreachable session.

    The test needs its own max-sessions = 1 daemon: the class daemon of
    EapSessionCapDuplicate may still hold a completed session in its only
    slot when this test starts.
    """

    CONFIG = None
    POLICY = EAP_ONE_MAX_SESSION_POLICY

    def test_oversized_first_reply_does_not_hold_the_only_slot(self):
        self.assert_oversized_first_reply_frees_the_slot(
            radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user"))

    def test_oversized_reply_to_a_nak_does_not_hold_the_only_slot(self):
        self.assert_oversized_first_reply_frees_the_slot(
            radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_NAK, bytes([radius.EAP_TYPE_TLS])))

    def md5_tls_policy(self):
        policy = EAP_MD5_TLS_POLICY.replace("\t\teap-method = md5,tls\n",
                                            "\t\teap-method = md5,tls\n\t\tmax-sessions = 1\n")
        self.assertIn("max-sessions = 1", policy)
        return policy

    def test_oversized_md5_challenge_does_not_hold_the_only_slot(self):
        self.assert_oversized_first_reply_frees_the_slot(
            radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user"),
            self.md5_tls_policy(), EAP_TYPE_MD5)

    def test_oversized_identity_request_to_a_nak_md5_does_not_hold_the_only_slot(self):
        self.assert_oversized_first_reply_frees_the_slot(
            radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_NAK, bytes([EAP_TYPE_MD5])),
            self.md5_tls_policy(), EAP_TYPE_MD5)

    def test_rejected_nak_does_not_hold_the_only_slot(self):
        server = self.server_certificate()
        d = self.start_daemon(self.POLICY % (server[0], server[1], self.ca.cert), udp=True)
        c = self.radius("radsecret", daemon=d)
        for types in ((EAP_TYPE_MD5,), (0,), (26,)):
            with self.subTest(types=types):
                peer = EapMd5Peer(self, c, "cert-user")
                reply = peer.nak(1, *types)
                self.assertEqual(reply.code_name, "Access-Reject", reply)
                self.assertFalse(reply.get(radius.STATE), reply.get(radius.STATE))
        reply = EapMd5Peer(self, c, "cert-user").identity_response()
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        self.assertEqual(radius.eap_from_reply(reply)[4], radius.EAP_TYPE_TLS, radius.eap_from_reply(reply))

    def assert_oversized_first_reply_frees_the_slot(self, eap, policy=None, offer=radius.EAP_TYPE_TLS):
        server = self.server_certificate()
        body = (policy or self.POLICY) % (server[0], server[1], self.ca.cert)
        d = self.start_daemon(body, udp=True)
        c = self.radius("radsecret", daemon=d)

        values = [b"p" * 253] * 15 + [b"p" * 212]
        request = radius.Packet(radius.ACCESS_REQUEST, identifier=24,
                                attributes=radius.eap_attributes(eap) +
                                           [(radius.PROXY_STATE, v) for v in values])
        reply = self.exchange_checked(c, request)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, 1, 4))
        self.assertFalse(reply.get(radius.STATE), reply.get(radius.STATE))

        eap2 = radius.eap_packet(radius.EAP_RESPONSE, 2, radius.EAP_TYPE_IDENTITY, b"cert-user")
        request2 = radius.Packet(radius.ACCESS_REQUEST, identifier=25,
                                 attributes=[(radius.USER_NAME, b"cert-user")] +
                                            radius.eap_attributes(eap2))
        reply2 = self.exchange_checked(c, request2)
        self.assertEqual(reply2.code_name, "Access-Challenge", reply2)
        self.assertEqual(radius.eap_from_reply(reply2)[4], offer, radius.eap_from_reply(reply2))

    def test_oversized_eap_start_reply_does_not_touch_a_freed_session(self):
        """EAP-Start's oversized first reply must not set a flag after free.

        eap_send_request() drops the session on an oversized Identity reply;
        the EAP-Start path must set EAP_F_IDENTITY_REQUESTED before the call,
        not on the freed session. The second EAP-Start proves the slot is free.
        """
        server = self.server_certificate()
        body = self.POLICY % (server[0], server[1], self.ca.cert)
        d = self.start_daemon(body, udp=True)
        c = self.radius("radsecret", daemon=d)

        values = [b"p" * 253] * 15 + [b"p" * 212]
        request = radius.Packet(radius.ACCESS_REQUEST, identifier=26,
                                attributes=[(radius.EAP_MESSAGE, b"")] +
                                           [(radius.PROXY_STATE, v) for v in values])
        reply = self.exchange_checked(c, request)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, 0, 4))
        self.assertFalse(reply.get(radius.STATE), reply.get(radius.STATE))

        request2 = radius.Packet(radius.ACCESS_REQUEST, identifier=27,
                                 attributes=[(radius.EAP_MESSAGE, b"")])
        reply2 = self.exchange_checked(c, request2)
        self.assertEqual(reply2.code_name, "Access-Challenge", reply2)
        eap2 = radius.eap_from_reply(reply2)
        self.assertEqual(eap2[0], radius.EAP_REQUEST, eap2)
        self.assertEqual(eap2[4], radius.EAP_TYPE_IDENTITY, eap2)
        self.assertTrue(reply2.get(radius.STATE), "EAP-Start challenge without State")


class EapInitialDuplicateNegative(EapInitialDuplicateHelpers, EapTlsTestCase):
    """Requests that resemble the first one but are not retransmissions."""

    def identity_request(self, identifier, authenticator):
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        return radius.Packet(radius.ACCESS_REQUEST, identifier=identifier,
                             authenticator=authenticator,
                             attributes=[(radius.USER_NAME, b"cert-user")] +
                                        radius.eap_attributes(eap))

    def test_same_identifier_with_different_authenticator_is_a_new_session(self):
        c = self.radius("radsecret")
        r1 = self.exchange_checked(c, self.identity_request(22, b"\x01" * 16))
        r2 = self.exchange_checked(c, self.identity_request(22, b"\x02" * 16))
        eap1 = self.assert_tls_start(r1)
        eap2 = self.assert_tls_start(r2)
        state1 = (r1.get(radius.STATE) or [None])[0]
        state2 = (r2.get(radius.STATE) or [None])[0]
        self.assertTrue(state1 and state2)
        self.assertNotEqual(state1, state2)
        self.assertEqual(eap1[1], eap2[1])

    def test_replayed_initial_request_after_advance_is_a_new_session(self):
        c = self.radius("radsecret")
        request = radius.Packet(radius.ACCESS_REQUEST, identifier=23, authenticator=os.urandom(16),
                                attributes=[(radius.USER_NAME, b"cert-user"), (radius.EAP_MESSAGE, b"")])
        raw = request.encode(c.secret, message_authenticator=True)

        c.send_raw(raw)
        first = self.recv_checked(c, request)
        eap1 = self.assert_identity_request(first)
        state1 = (first.get(radius.STATE) or [None])[0]
        self.assertTrue(state1)

        # Advance the conversation: the State-bearing Identity is accepted,
        # refreshes expires and clears EAP_F_FIRST_PENDING.
        identity = radius.eap_packet(radius.EAP_RESPONSE, eap1[1],
                                     radius.EAP_TYPE_IDENTITY, b"cert-user")
        advanced = self.exchange_checked(c, access_request(identity, state1))
        eap_advanced = self.assert_tls_start(advanced)
        self.assertEqual(advanced.get(radius.STATE), [state1])

        # The original no-State request is now a new conversation.
        c.send_raw(raw)
        replay = self.recv_checked(c, request)
        self.assert_identity_request(replay)
        state2 = (replay.get(radius.STATE) or [None])[0]
        self.assertTrue(state2)
        self.assertNotEqual(state1, state2)

        # The running conversation is undisturbed.
        self.complete_handshake(c, state1, eap_advanced[1])


class EapInitialDuplicateBinding(EapInitialDuplicateHelpers, EapTlsTestCase):
    """A duplicate match must include the RADIUS client binding (RFC 4962 3)."""

    POLICY = EAP_DUPLICATE_NAS_POLICY

    def test_same_bytes_from_second_nas_do_not_match(self):
        owner = self.radius("radsecret")
        other = self.radius("radsecret", source="127.0.0.7")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        request = radius.Packet(radius.ACCESS_REQUEST, identifier=24,
                                attributes=[(radius.USER_NAME, b"cert-user")] +
                                           radius.eap_attributes(eap))
        raw = request.encode(owner.secret, message_authenticator=True)

        owner.send_raw(raw)
        first = self.recv_checked(owner, request)
        eap1 = self.assert_tls_start(first)
        state1 = (first.get(radius.STATE) or [None])[0]
        self.assertTrue(state1)

        # Same bytes, same key, different source address and host name.
        other.send_raw(raw)
        second = self.recv_checked(other, request)
        eap2 = self.assert_tls_start(second)
        state2 = (second.get(radius.STATE) or [None])[0]
        self.assertTrue(state2)
        self.assertNotEqual(state1, state2)
        self.assertEqual(eap1[1], eap2[1])


class EapMessageAboveMaxMessage(EapTlsTestCase):
    """max-message caps EAP-TLS data, not a non-TLS EAP packet."""

    POLICY = EAP_SMALL_MAX_MESSAGE_POLICY

    def test_eap_message_above_max_message_is_accepted(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"x" * 100)
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        self.assertEqual(radius.eap_from_reply(r)[0], radius.EAP_REQUEST, r)


class EapRejectedRequestIdentifier(EapTlsTestCase):
    """A request rejected by eap_collect() or eap_parse_hdr() must echo the
    raw EAP identifier in its EAP-Failure (RFC 3748 4.2), not 0.

    The rejected EAP bytes are not available through eap_collect(), so the
    Failure identifier has to come from the raw EAP-Message values, like
    rad_request_eap_identifier() does for the best-effort reply path.
    """

    POLICY = EAP_SMALL_MAX_MESSAGE_POLICY

    def test_non_consecutive_eap_message_uses_raw_identifier(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 7,
                                radius.EAP_TYPE_IDENTITY, b"cert-user")

        # Positive control: the same EAP-Message values and Proxy-State, with
        # the Proxy-State before the pair instead of between them, so the
        # reject below is due to the attribute order alone.
        control = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user"),
            (radius.PROXY_STATE, b"between"),
            (radius.EAP_MESSAGE, eap[:1]),
            (radius.EAP_MESSAGE, eap[1:])])
        r = self.exchange_checked(c, control)
        self.assertEqual(r.code_name, "Access-Challenge", r)
        reply_eap = radius.eap_from_reply(r)
        self.assertEqual(reply_eap[0], radius.EAP_REQUEST, reply_eap)
        self.assertEqual(reply_eap[4], radius.EAP_TYPE_TLS, reply_eap)

        # Split between the EAP code and identifier bytes, with a Proxy-State
        # attribute between the two EAP-Message attributes. eap_collect()
        # rejects the request as non-consecutive.
        split = radius.Packet(radius.ACCESS_REQUEST, attributes=[
            (radius.USER_NAME, b"cert-user"),
            (radius.EAP_MESSAGE, eap[:1]),
            (radius.PROXY_STATE, b"between"),
            (radius.EAP_MESSAGE, eap[1:])])
        r = self.exchange_checked(c, split)
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                         (radius.EAP_FAILURE, 7, 4))
        self.assertEqual(r.get(radius.STATE), [], r.get(radius.STATE))

    def test_truncated_eap_message_uses_raw_identifier(self):
        c = self.radius("radsecret")

        # Positive control: a 65-byte well-formed packet is accepted;
        # max-message no longer caps a single non-TLS EAP packet.
        control_eap = radius.eap_packet(radius.EAP_RESPONSE, 7,
                                        radius.EAP_TYPE_IDENTITY, b"x" * 60)
        self.assertEqual(len(control_eap), 65, len(control_eap))
        r = self.exchange_checked(c, access_request(control_eap))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        self.assertEqual(radius.eap_from_reply(r)[0], radius.EAP_REQUEST)

        # The Length field claims 65 bytes, but only 64 are present.
        eap = control_eap[:-1]
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                         (radius.EAP_FAILURE, 7, 4))


@needs_crypto
class EapTlsOversizedReply(EapTlsTestCase):
    """A profile that cannot fit with EAP-Success/MS-MPPE gets EAP-Failure, not Accept."""

    POLICY = EAP_OVERSIZED_REPLY_POLICY

    def test_oversized_profile_gets_reject_with_real_identifier(self):
        cert = self.ca.issue("big", "/CN=big-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "big-user", cert=cert)
        ack_identifier, reply = peer.handshake_reply()
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, ack_identifier, 4))
        self.assertFalse(reply.get(radius.STATE), reply.get(radius.STATE))
        self.assertFalse(reply.get(radius.REPLY_MESSAGE), reply.get(radius.REPLY_MESSAGE))
        self.assertEqual(cisco_avpairs(reply), [], "profile AVPs rode on the Access-Reject")

        # A retransmission of the final ACK must get the cached Reject, not
        # an Access-Accept that was cached before the size check.
        ack = peer.last_request
        assert ack is not None
        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Reject", resent)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(resent)),
                         (radius.EAP_FAILURE, ack_identifier, 4))
        self.assertEqual(cisco_avpairs(resent), [])


@needs_crypto
class EapTlsUserNameRoom(EapTlsTestCase):
    """No room for User-Name with the keys: fail closed, not an Accept.

    RFC 3579 3: when the Access-Request has a User-Name, the server MUST
    include User-Name in the Access-Accept. A profile that leaves room for
    the MS-MPPE keys but not also for User-Name must not produce an Accept
    without it; the reply is an Access-Reject carrying EAP-Failure and no
    profile AVPs.
    """

    POLICY = EAP_NEAR_FULL_REPLY_POLICY

    def test_no_room_for_user_name_fails_closed(self):
        cert = self.ca.issue("near-user", "/CN=near-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "near-user", cert=cert)
        ack_identifier, reply = peer.handshake_reply()
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, ack_identifier, 4))
        self.assertFalse(reply.get(radius.USER_NAME), reply.get(radius.USER_NAME))
        self.assertEqual(cisco_avpairs(reply), [],
                         "profile AVPs rode on the Access-Reject")
        self.assertIs(reply.message_authenticator, True)

        ack = peer.last_request
        assert ack is not None
        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Reject", resent)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(resent)),
                         (radius.EAP_FAILURE, ack_identifier, 4))
        self.assertEqual(cisco_avpairs(resent), [])


class EapTlsUserNameProfile(EapTlsTestCase):
    """A profile-set User-Name must be replaced, not duplicated (RFC 2865 5.44)."""

    POLICY = EAP_PROFILE_USER_NAME_POLICY

    def test_profile_user_name_is_replaced_by_certificate_identity(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        reply = peer.last_reply
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(reply.get(radius.USER_NAME), [b"cert-user"],
                         "Access-Accept must carry exactly the certificate identity")
        self.assertEqual(len(reply.get(radius.USER_NAME)), 1)
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])
        self.assertIs(reply.message_authenticator, True)

        ack = peer.last_request
        assert ack is not None
        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Accept", resent)
        self.assertEqual(resent.get(radius.USER_NAME), [b"cert-user"])


@unittest.skipUnless("pcre2" in features(), "host rewrite needs PCRE2")
class EapTlsRewrittenUserName(EapTlsTestCase):
    """A host rewrite selects the user/profile, not the Access-Accept User-Name.

    The device script rewrites the verified certificate identity cert-user to
    rewritten-user before the user lookup. The rewritten user's profile proves
    that authorization used the rewrite; User-Name in the Access-Accept must
    still be the verified certificate identity.
    """

    POLICY = EAP_REWRITE_POLICY

    def test_rewritten_user_does_not_replace_certificate_identity(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        # (a) The verified certificate identity, not the rewritten name.
        self.assertEqual(reply.get(radius.USER_NAME), [b"cert-user"],
                         "Access-Accept must carry the verified certificate identity")
        # (b) Authorization used the rewritten user's profile.
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=9"],
                         "authorization must use the rewritten user's profile")

        # The cached profile attrs hold the certificate User-Name for replay.
        ack = peer.last_request
        assert ack is not None
        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Accept", resent)
        self.assertEqual(resent.get(radius.USER_NAME), [b"cert-user"])
        self.assertEqual(cisco_avpairs(resent), [b"shell:priv-lvl=9"])


@needs_crypto
class EapTlsProxyStateRoom(EapTlsTestCase):
    """Proxy-State counts in the reply room: no profile AVPs on the Reject.

    The 16-AVPair near-user profile is 3901 bytes, so without a Proxy-State
    the reply fits exactly: 3901 + 11 + 140 + 6 + 18 = 4076. The echoed
    Proxy-State attribute is 3 bytes (RFC 2865 5.33 requires at least one
    value octet, so an empty value would be malformed), making it 4079,
    over the attribute budget: the reply must be an Access-Reject without
    profile AVPs. A capacity check that ignored Proxy-State would fail
    this test.
    """

    POLICY = EAP_NEAR_FULL_POLICY

    def test_near_full_reply_with_proxy_state_is_reject_without_avps(self):
        cert = self.ca.issue("near-user", "/CN=near-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "near-user", cert=cert, proxy_state=b"p")
        ack_identifier, reply = peer.handshake_reply()
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, ack_identifier, 4))
        self.assertEqual(cisco_avpairs(reply), [],
                         "profile AVPs rode on the Access-Reject")
        self.assertEqual(reply.get(radius.PROXY_STATE), [b"p"])
        self.assertIs(reply.message_authenticator, True)

        ack = peer.last_request
        assert ack is not None
        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Reject", resent)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(resent)),
                         (radius.EAP_FAILURE, ack_identifier, 4))
        self.assertEqual(cisco_avpairs(resent), [],
                         "profile AVPs were replayed onto the Access-Reject")
        self.assertEqual(resent.get(radius.PROXY_STATE), [b"p"])


@needs_crypto
class EapTlsProxyStateRoomPositive(EapTlsTestCase):
    """The same near-full shape with enough room is an Access-Accept."""

    POLICY = EAP_NEAR_FULL_POLICY

    def test_near_full_reply_with_room_is_accepted(self):
        cert = self.ca.issue("near-user", "/CN=near-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "near-user", cert=cert)
        peer.handshake()
        self.assert_access_accept_with_mppe_keys(peer)
        self.assertEqual(len(cisco_avpairs(peer.last_reply)), 16)
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"near-user"])
        self.assertIs(peer.last_reply.message_authenticator, True)
        # The positive control must exercise the boundary, not merely a valid
        # near-full reply: 20 + 3901 + 11 + 140 + 6 + 18 = 4096 bytes.
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(len(reply.raw), 4096,
                         "positive control reply is not the 4096-byte boundary")


@needs_crypto
class EapReplayMppeRoom(EapTlsTestCase):
    """A replay that cannot carry the keys must not evict the cached Accept.

    EAP review follow-up 3: the near-full Accept fits without Proxy-State. A
    replay with a large Proxy-State leaves no room for the MPPE keys, so that
    request gets an uncached EAP-Failure. The cached Access-Accept, its
    profile snapshot and the completed-session flags must survive: the
    original final ACK (smaller Proxy-State) must still replay the
    Access-Accept with the MPPE keys, User-Name and profile.
    """

    POLICY = EAP_NEAR_FULL_POLICY

    def test_replay_without_mppe_room_keeps_cached_accept(self):
        cert = self.ca.issue("near-user", "/CN=near-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "near-user", cert=cert)
        peer.handshake()

        # Positive control: the first Accept carries the profile, User-Name
        # and keys.
        accept = peer.last_reply
        assert accept is not None
        self.assertEqual(accept.code_name, "Access-Accept", accept)
        self.assertEqual(len(cisco_avpairs(accept)), 16)
        self.assertEqual(accept.get(radius.USER_NAME), [b"near-user"])
        self.assertIs(accept.message_authenticator, True)
        self.assert_access_accept_with_mppe_keys(peer)

        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(ack.get(radius.EAP_MESSAGE))
        _, ack_identifier, _ = struct.unpack("!BBH", ack_eap[:4])
        self.assertTrue(ack.get(radius.STATE), "final ACK has no State")

        # The same EAP/State/identifier with a Proxy-State that leaves no
        # room for the MPPE keys: this request gets an uncached EAP-Failure,
        # but must not evict the cached Accept.
        replay = radius.Packet(radius.ACCESS_REQUEST, identifier=ack.identifier,
                               attributes=list(ack.attributes) +
                                          [(radius.PROXY_STATE, b"x" * 253)])
        rejected = self.exchange_checked(c, replay)
        self.assertEqual(rejected.code_name, "Access-Reject", rejected)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(rejected)),
                         (radius.EAP_FAILURE, ack_identifier, 4))
        self.assertEqual(cisco_avpairs(rejected), [],
                         "profile AVPs rode on the Access-Reject")
        self.assertEqual(rejected.get(radius.USER_NAME), [])
        self.assertEqual(rejected.get(radius.PROXY_STATE), [b"x" * 253])
        self.assertIs(rejected.message_authenticator, True)

        # The oversized replay must not evict the cached Accept: the original
        # final ACK still replays it with the keys, User-Name and profile.
        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Accept", resent)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(resent)),
                         (radius.EAP_SUCCESS, ack_identifier, 4))
        self.assertEqual(resent.get(radius.USER_NAME), [b"near-user"])
        self.assertEqual(len(cisco_avpairs(resent)), 16,
                         "cached profile was not replayed")
        recv_values = mppe_vsa_values(resent, MS_MPPE_RECV_KEY)
        send_values = mppe_vsa_values(resent, MS_MPPE_SEND_KEY)
        self.assertEqual(len(recv_values), 1, resent)
        self.assertEqual(len(send_values), 1, resent)
        recv_key, _ = mppe_decrypt(recv_values[0], b"radsecret", ack.authenticator)
        send_key, _ = mppe_decrypt(send_values[0], b"radsecret", ack.authenticator)
        self.assertEqual(len(recv_key), 32)
        self.assertEqual(len(send_key), 32)
        self.assertNotEqual(recv_key, bytes(32))
        self.assertNotEqual(send_key, bytes(32))
        self.assertIs(resent.message_authenticator, True)


class EapProtocol(EapTlsTestCase):
    """Role reversal, Nak handling, malformed EAP lengths and retransmission."""

    def test_eap_request_from_nas_gets_nak(self):
        """RADIUS role reversal (RFC 3579 2.6.2): Nak proposing EAP-TLS."""
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_REQUEST, 7, radius.EAP_TYPE_IDENTITY, b"cert-user")
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(radius.eap_from_reply(r),
                         struct.pack("!BBH", radius.EAP_RESPONSE, 7, 6) + bytes([3, 13]))

    def test_nak_tls_to_tls_start_gets_failure(self):
        """The TLS Start took TLS from the list: a Nak(TLS) gets EAP-Failure, no second TLS Start."""
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        identifier = radius.eap_from_reply(r)[1]
        nak = radius.eap_packet(radius.EAP_RESPONSE, identifier, radius.EAP_TYPE_NAK, bytes([radius.EAP_TYPE_TLS]))
        r = self.exchange_checked(c, access_request(nak, r.get(radius.STATE)[0]))
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)), (radius.EAP_FAILURE, identifier, 4))

    def test_nak_without_tls_gets_failure(self):
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 5, radius.EAP_TYPE_NAK,
                                bytes([4]))      # EAP-MD5, not TLS
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                         (radius.EAP_FAILURE, 5, 4))

    def test_malformed_eap_length_is_rejected(self):
        c = self.radius("radsecret")
        for length in (0, 1, 3, 100):
            with self.subTest(length=length):
                eap = struct.pack("!BBH", radius.EAP_RESPONSE, 1, length) + b"\x0d\x00"
                r = self.exchange_checked(c, access_request(eap))
                self.assertEqual(r.code_name, "Access-Reject", r)
                self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                                 (radius.EAP_FAILURE, 1, 4))

    def test_eap_tls_l_flag_without_length_is_not_an_ack(self):
        """RFC 5216 3.1: L requires the TLS Message Length; length 6 is malformed.

        The packet is an empty EAP-Response/EAP-TLS with only the L bit set.
        Without the length check it would be accepted as the final handshake
        ACK and produce EAP-Success; it must produce EAP-Failure instead.
        """
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        ack_identifier = peer.handshake_to_final_ack()
        eap = struct.pack("!BBH", radius.EAP_RESPONSE, ack_identifier, 6) + \
            bytes([radius.EAP_TYPE_TLS, radius.EAP_TLS_L])
        reply = peer.send_eap_state(eap, peer.state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, ack_identifier, 4))

    def test_eap_tls_m_flag_without_data_is_not_an_ack(self):
        """RFC 5216 2.1.5: M marks a non-final fragment, so it needs TLS data.

        The packet is an empty EAP-Response/EAP-TLS with only the M bit set.
        An ACK is an empty packet with no flags; without the M check this
        response would be accepted as the final handshake ACK and produce
        EAP-Success. It must produce EAP-Failure instead.
        """
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        ack_identifier = peer.handshake_to_final_ack()
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, ack_identifier, radius.EAP_TLS_M)
        reply = peer.send_eap_state(eap, peer.state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, ack_identifier, 4))

    def test_eap_tls_empty_ack_without_flags_gets_success(self):
        """Positive control: the valid final ACK is empty and carries no flags."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        ack_identifier = peer.handshake_to_final_ack()
        reply = peer.send_eap_state(radius.eap_tls_ack(ack_identifier), peer.state)
        peer.expect_success(reply, ack_identifier)

    def test_trailing_padding_is_accepted(self):
        """Octets beyond the declared EAP Length are padding (RFC 5216 3.1/3.2)."""
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"alice")
        eap += b"\xff\x00"           # declared length 10, two padding bytes
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        reply = radius.eap_from_reply(r)
        self.assertEqual(reply[0], radius.EAP_REQUEST, reply)
        self.assertEqual(reply[4], radius.EAP_TYPE_TLS, reply)
        self.assertTrue(reply[5] & radius.EAP_TLS_S, reply)
        self.assertTrue(r.get(radius.STATE), "Access-Challenge without State")

    def test_eap_tls_response_with_s_bit_is_rejected(self):
        """RFC 5216 3.2: the S bit MUST NOT be set in an EAP-Response."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier, radius.EAP_TLS_S)
        reply = peer.send_eap_state(eap, peer.state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))

    def test_reserved_bits_are_ignored(self):
        """Reserved bits are ignored on receive; the TLS data is processed."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            clienthello = peer.outgoing.read()
        else:
            raise AssertionError("client handshake finished before the server flight")
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier, 0x01, clienthello)
        reply = peer.send_eap(eap)
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        _, _, data, _ = peer.parse_request(radius.eap_from_reply(reply))
        self.assertTrue(data, "server sent no TLS data")
        self.assertEqual(data[0], 22, "expected a TLS handshake record, got %r" % data[:8])

    def test_initial_identity_retransmission_gets_the_same_challenge(self):
        """A repeated no-State Identity is a duplicate, not a new session.

        The NAS resends the same bytes when the first reply is lost; the
        same State and EAP identifier must come back (RFC 5080 2.2.2).
        """
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        request = access_request(eap)
        first = self.exchange_checked(c, request)
        second = self.exchange_checked(c, request)
        for reply in (first, second):
            self.assertEqual(reply.code_name, "Access-Challenge", reply)
            reply_eap = radius.eap_from_reply(reply)
            self.assertEqual(reply_eap[0], radius.EAP_REQUEST, reply_eap)
            self.assertEqual(reply_eap[4], radius.EAP_TYPE_TLS, reply_eap)
            self.assertTrue(reply_eap[5] & radius.EAP_TLS_S, reply_eap)
            self.assertEqual(len(reply.get(radius.STATE)[0]), EAP_STATE_LEN)
        self.assertEqual(first.get(radius.STATE), second.get(radius.STATE),
                         "retransmitted Identity created a new session")
        self.assertEqual(radius.eap_from_reply(first)[1],
                         radius.eap_from_reply(second)[1],
                         "retransmitted Identity changed the EAP identifier")


class EapTlsFragmentConformance(EapTlsTestCase):
    """RFC 5216 2.1.5: the first fragment of a fragmented TLS message needs L."""

    def test_first_fragment_with_m_and_without_l_is_rejected(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        fragment = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                         radius.EAP_TLS_M, b"\x16\x03\x03" + bytes(97))
        reply = peer.send_eap_state(fragment, peer.state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))

    def test_first_fragment_with_l_and_m_without_tls_data_is_rejected(self):
        """RFC 5216 2.1.5: L|M needs TLS data after the 4-byte length.

        A first fragment whose declared length covers only the TLS Message
        Length has no TLS bytes, so M's claim that more fragments follow is
        inconsistent. It must get EAP-Failure, not a fragment ACK.
        """
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        fragment = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                         radius.EAP_TLS_L | radius.EAP_TLS_M,
                                         b"", total=1)
        reply = peer.send_eap_state(fragment, peer.state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))

    def test_first_fragment_with_l_and_m_and_tls_data_is_acked(self):
        """Positive control: L|M with one TLS byte after the length is a fragment."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        start_identifier = peer.identifier
        fragment = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                         radius.EAP_TLS_L | radius.EAP_TLS_M,
                                         b"\x16", total=2)
        reply = peer.send_eap_state(fragment, peer.state)
        peer.expect_fragment_ack(reply)
        self.assertEqual(peer.identifier, (start_identifier + 1) & 0xff)


class EapTlsProfile(EapTlsTestCase):
    """The server pins TLS 1.2: TLS 1.0/1.1 and TLS 1.3-only clients fail."""

    def answer_alert(self, reply, peer, description=None):
        """If the server sent its TLS alert in a Challenge, answer it with the final ACK.

        description, when given, is the expected alert description (e.g. 70
        protocol_version), so a test can tell a version rejection from a
        cipher mismatch.
        """
        if reply.code_name != "Access-Challenge":
            if description is not None:
                raise AssertionError(
                    "expected an Access-Challenge with a TLS alert, got %s: %r"
                    % (reply.code_name, radius.eap_from_reply(reply)))
            return reply
        identifier, _, data, _ = peer.parse_request(radius.eap_from_reply(reply))
        self.assertTrue(data and data[0] == 21, "expected a TLS alert, got %r" % data[:8])
        if description is not None:
            self.assertGreaterEqual(len(data), 7, "short TLS alert: %r" % data)
            self.assertEqual(data[6], description,
                             "alert description %d, expected %d: %r"
                             % (data[6], description, data[:8]))
        return peer.send_eap(radius.eap_tls_ack(identifier))

    def test_tls11_only_client_is_rejected(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                                    0, tls11_client_hello()))
        reply = self.answer_alert(reply, peer, description=70)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(radius.eap_from_reply(reply)[0], radius.EAP_FAILURE, reply)

    def test_tls13_only_client_is_rejected(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert,
                          versions=(ssl.TLSVersion.TLSv1_3, ssl.TLSVersion.TLSv1_3))
        peer.start()
        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            clienthello = peer.outgoing.read()
        else:
            raise AssertionError("TLS 1.3-only client handshake completed")
        self.assertTrue(clienthello, "client sent no ClientHello")
        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                                    0, clienthello))
        reply = self.answer_alert(reply, peer)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(radius.eap_from_reply(reply)[0], radius.EAP_FAILURE, reply)


class EapTlsStaticRsaRejected(EapTlsTestCase):
    """RFC 10015 4: static RSA key transport suites are not selected.

    The default EAP TLS 1.2 cipher list is ECDHE-only. A peer that offers
    only AES128-GCM-SHA256 (static RSA) must get handshake_failure, not an
    RSA-key-transport handshake.
    """

    @classmethod
    def server_certificate(cls):
        return cls.ca.issue("server-rsa", "/CN=localhost", server=True,
                            san="DNS:localhost, IP:127.0.0.1", rsa_bits=2048)

    def test_static_rsa_suite_is_not_selected(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert,
                          ciphers="AES128-GCM-SHA256")
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, "expected a TLS alert, got %r" % alert[:8])
        self.assertGreaterEqual(len(alert), 7, alert)
        self.assertEqual(alert[6], 40, "expected handshake_failure, got %r" % alert[:8])
        reply = peer.send_eap(radius.eap_tls_ack(identifier))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(radius.eap_from_reply(reply)[0], radius.EAP_FAILURE, reply)


class EapTlsConfiguredCiphers(EapTlsTestCase):
    """A realm's tls ciphers list applies to the EAP TLS context.

    With only ECDHE-ECDSA-AES128-GCM-SHA256 configured, a peer that offers
    AES256 first still gets AES128; the old code ignored the list and
    followed the client order.
    """

    POLICY = EAP_EC_CIPHER_POLICY

    def test_configured_cipher_list_is_used(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert,
                          ciphers="ECDHE-ECDSA-AES256-GCM-SHA384:ECDHE-ECDSA-AES128-GCM-SHA256")
        peer.handshake()
        assert peer.last_reply is not None
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(peer.sslobj.cipher()[0], "ECDHE-ECDSA-AES128-GCM-SHA256")


class EapTlsErrorQueueCleared(EapTlsTestCase):
    """Check of current behavior, not a regression test.

    A failed handshake must not poison the next handshake in the worker.
    SSL_get_error(3) requires an empty error queue before SSL_do_handshake();
    the server clears it. This test also passes on code without
    ERR_clear_error(): the failure was never reproduced, so it documents the
    invariant instead of guarding a known fix.
    """

    def test_valid_handshake_after_a_failed_one(self):
        c = self.radius("radsecret")
        bad = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        bad.start()
        reply = bad.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE, bad.identifier, 0,
                                                   b"GET / HTTP/1.1\r\nHost: x\r\n\r\n"))
        if reply.code_name == "Access-Challenge":
            identifier, _, data, _ = bad.parse_request(radius.eap_from_reply(reply))
            self.assertTrue(data and data[0] == 21, "expected a TLS alert, got %r" % data[:8])
            reply = bad.send_eap(radius.eap_tls_ack(identifier))
        self.assertEqual(reply.code_name, "Access-Reject", reply)

        good = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        good.handshake()
        assert good.last_reply is not None
        self.assertEqual(good.last_reply.code_name, "Access-Accept", good.last_reply)


class EapPeerServerAuthFailure(EapTlsTestCase):
    """A peer-reported server-authentication failure gets EAP-Failure immediately."""

    def test_peer_reported_server_authentication_failure_gets_immediate_failure(self):
        other_ca = tls.CA(self.__class__.__name__ + "-other-ca")
        self.addCleanup(other_ca.remove)

        c = self.radius("radsecret")
        peer = EapTlsPeer(c, other_ca, "cert-user", cert=self.client_cert)
        peer.start()
        try:
            peer.sslobj.do_handshake()
        except ssl.SSLWantReadError:
            clienthello = peer.outgoing.read()
        else:
            raise AssertionError("client handshake finished before the server flight")

        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                                    0, clienthello))
        _, data = peer.receive_request(reply)
        peer.incoming.write(data)
        with self.assertRaises(ssl.SSLCertVerificationError):
            peer.sslobj.do_handshake()
        alert = peer.outgoing.read()
        self.assertTrue(alert, "client sent no TLS alert")
        self.assertEqual(alert[0], 21, alert[:8])

        # RFC 5216 2.1.3: answer the peer's alert with EAP-Failure, not
        # another alert in an Access-Challenge.
        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                                    0, alert))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))


class EapUdpSingleProcess(EapTlsTestCase):
    """UDP EAP with spawnd's single process mode (local state, no broker)."""

    SPAWND = "\tsingle process = yes\n"

    def test_udp_handshake_with_single_process(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.sslobj.version(), "TLSv1.2")


class EapUdpMultiWorker(EapTlsTestCase):
    """UDP EAP with multiple spawnd workers: the connected DGRAM socket keeps
    each source flow on one worker, so no broker is needed."""

    SPAWND = "\tspawn { instances min = 4 instances max = 4 }\n"

    def test_udp_handshake_with_four_workers(self):
        daemon = self.daemon
        assert daemon is not None
        if LINUX:
            deadline = time.monotonic() + 10.0
            while len(daemon.workers()) < 4 and time.monotonic() < deadline:
                time.sleep(0.05)
            self.assertEqual(len(daemon.workers()), 4)
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        reply = peer.last_reply
        assert reply is not None
        self.assertEqual(reply.code_name, "Access-Accept", reply)


class EapTcpTransport(EapTlsTestCase):
    """RADIUS/TCP (RFC 6613) EAP uses local state and completes the handshake."""

    def test_radius_over_tcp_completes_handshake(self):
        c = self.radius("radsecret", tcp=True)
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertIs(peer.last_reply.message_authenticator, True)


class EapTlsTransport(EapTlsTestCase):
    """RADIUS/TLS (RFC 6614) EAP uses local state; absent Message-Authenticator is accepted."""

    LISTEN = {"tls": "tls = yes"}
    UDP = False
    TLS_TRANSPORT = True
    POLICY = EAP_TLS_TRANSPORT_POLICY

    def radsec(self):
        return self.radius("radsec", listener="tls", tls=self.ca.context(self.client_cert))

    def test_radius_over_tls_completes_handshake(self):
        c = self.radsec()
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertIs(peer.last_reply.message_authenticator, True)

    def test_missing_message_authenticator_over_tls_is_accepted(self):
        """RFC 6614 relaxes RFC 3579: no Message-Authenticator in the request is fine."""
        c = self.radsec()
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert,
                          message_authenticator=False)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertIs(peer.last_reply.message_authenticator, True,
                      "replies over RADIUS/TLS must carry a Message-Authenticator")

    def test_radius_1_1_failure_uses_request_identifier(self):
        """RADIUS/1.1 does not carry EAP; the Failure echoes the EAP request id."""
        ctx = self.ca.context(self.client_cert)
        ctx.set_alpn_protocols(["radius/1.1"])
        c = self.radius("radsec", listener="tls", tls=ctx)
        eap = radius.eap_packet(radius.EAP_RESPONSE, 7, radius.EAP_TYPE_IDENTITY, b"cert-user")
        request = access_request(eap)
        # RADIUS/1.1 uses a token header, so Client.exchange()'s RADIUS
        # identifier check does not apply; check the EAP identifier instead.
        c.send_raw(request.encode(c.secret, message_authenticator=True))
        r = radius.Packet.decode(c.recv_raw())
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)),
                         (radius.EAP_FAILURE, 7, 4))


class EapTlsMavisHostBinding(EapTlsTestCase):
    """A State survives a new UDP context for the same MAVIS host.

    The MAVIS host lookup allocates a tac_host per context; binding to the
    pointer would reject the second context while the host name is unchanged.
    """

    POLICY = Stub.module(childs=(1, 1)) + eap_policy(users=EAP_USERS).replace(
        "\t\tradius.key = radsecret\n",
        "\t\tradius.key = radsecret\n\t\tmavis backend = yes\n")

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(hosts={"127.0.0.6": "{ name = eap-nas }"})

    def test_state_survives_a_new_context_with_the_same_mavis_host(self):
        c1 = self.radius("radsecret")
        peer = EapTlsPeer(c1, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        state = peer.state
        self.assertTrue(state)
        # A second client on the same NAS address, different source port,
        # creates a new UDP context and a new MAVIS tac_host.
        c2 = self.radius("radsecret")
        try:
            peer.sslobj.do_handshake()
        except (ssl.SSLWantReadError, ssl.SSLWantWriteError):
            out = peer.outgoing.read()
        else:
            raise AssertionError("handshake completed without a client flight")
        self.assertTrue(out, "no ClientHello produced")
        eap = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier, 0, out)
        attrs = [(radius.USER_NAME, b"cert-user")] + radius.eap_attributes(eap) + [(radius.STATE, state)]
        reply = self.exchange_checked(c2, radius.Packet(radius.ACCESS_REQUEST, attributes=attrs))
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        self.assertEqual(radius.eap_from_reply(reply)[0], radius.EAP_REQUEST, reply)


class EapClientBinding(EapTlsTestCase):
    """RFC 4962 3: an EAP State belongs to the RADIUS client that created it."""

    POLICY = EAP_CLIENT_BINDING_POLICY

    def completed(self, c):
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        assert peer.last_reply is not None
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        assert peer.last_request is not None
        return peer.last_request

    @staticmethod
    def eap_identifier(request):
        eap = b"".join(v for t, v in request.attributes if t == radius.EAP_MESSAGE)
        return eap[1] if len(eap) >= 2 else 0

    def assert_failure(self, reply, identifier):
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))

    def test_state_from_another_nas_is_rejected(self):
        c = self.radius("radsecret")
        ack = self.completed(c)
        other = self.radius("radsecret2", source="127.0.0.7")
        reply = self.exchange_checked(other, ack)
        self.assert_failure(reply, self.eap_identifier(ack))
        # The owning NAS still gets the cached Access-Accept.
        again = self.exchange_checked(c, ack)
        self.assertEqual(again.code_name, "Access-Accept", again)

    def test_state_from_another_transport_is_rejected(self):
        c = self.radius("radsecret")
        ack = self.completed(c)
        tcp = self.radius("radsecret", tcp=True)
        reply = self.exchange_checked(tcp, ack)
        self.assert_failure(reply, self.eap_identifier(ack))
        again = self.exchange_checked(c, ack)
        self.assertEqual(again.code_name, "Access-Accept", again)


@needs_crypto
class EapCompletedGrace(EapTlsTestCase):
    """A completed EAP session lives for EAP_COMPLETED_GRACE, not eap_timeout."""

    POLICY = EAP_SHORT_TIMEOUT_POLICY

    def assert_replayed_accept(self, reply, request, identifier):
        """A retransmitted final ACK replays the cached Access-Accept.

        The reply must carry the cached profile and User-Name and MS-MPPE
        keys re-encrypted with the retransmission's Request Authenticator.
        """
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_SUCCESS, identifier, 4))
        self.assertFalse(reply.get(radius.STATE))
        self.assertEqual(reply.get(radius.USER_NAME), [b"cert-user"])
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])
        recv_values = mppe_vsa_values(reply, MS_MPPE_RECV_KEY)
        send_values = mppe_vsa_values(reply, MS_MPPE_SEND_KEY)
        self.assertEqual(len(recv_values), 1, reply)
        self.assertEqual(len(send_values), 1, reply)
        recv_key = mppe_decrypt(recv_values[0], b"radsecret", request.authenticator)[0]
        send_key = mppe_decrypt(send_values[0], b"radsecret", request.authenticator)[0]
        self.assertEqual(len(recv_key), 32)
        self.assertEqual(len(send_key), 32)
        self.assertNotEqual(recv_key, bytes(32))
        self.assertNotEqual(send_key, bytes(32))
        self.assertNotEqual(recv_key, send_key)

    def test_completed_session_answers_retransmission_after_timeout(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        ack = peer.last_request
        self.assertIsNotNone(ack)
        time.sleep(3.0)     # eap_timeout = 1
        resent = self.exchange_checked(c, ack)
        self.assertEqual(resent.code_name, "Access-Accept", resent)
        eap = radius.eap_from_reply(resent)
        self.assertEqual(len(eap), 4, eap)
        self.assertEqual(eap[0], radius.EAP_SUCCESS, eap)

    def test_exact_final_ack_retransmission_replays_cached_accept(self):
        """Positive control: the cached final reply carries keys and profile."""
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assert_access_accept_with_mppe_keys(peer)
        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(v for t, v in ack.attributes if t == radius.EAP_MESSAGE)
        resent = self.exchange_checked(c, ack)
        self.assert_replayed_accept(resent, ack, ack_eap[1])

    def test_changed_content_after_completion_does_not_extend_session(self):
        """A changed same-identifier request gets EAP-Failure without a refresh.

        On the pre-fix code the request missed the reply cache, took the
        identifier-match path that sets expires to now + eap_timeout, and
        only then dispatched to EAP-Failure. With eap_timeout = 1 the
        completed session expired long before its 30 s grace, so a
        retransmitted final ACK got EAP-Failure instead of the cached
        Access-Accept. The failure must also not evict the cached Accept.
        """
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(v for t, v in ack.attributes if t == radius.EAP_MESSAGE)
        identifier = ack_eap[1]
        state = (ack.get(radius.STATE) or [None])[0]
        self.assertTrue(state)

        # Same EAP identifier and State, different EAP content: not a
        # retransmission. A completed session answers it with EAP-Failure,
        # without the profile AVPs of the Access-Accept.
        changed = radius.eap_packet(radius.EAP_RESPONSE, identifier,
                                    radius.EAP_TYPE_IDENTITY, b"cert-user")
        reply = peer.send_eap_state(changed, state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))
        self.assertFalse(reply.get(radius.USER_NAME), reply.get(radius.USER_NAME))
        self.assertEqual(cisco_avpairs(reply), [])

        # The exact final ACK still replays the cached Access-Accept.
        resent = self.exchange_checked(c, ack)
        self.assert_replayed_accept(resent, ack, identifier)

        # A refresh would set expires to now + eap_timeout (1 s); the
        # completed session must still be inside its grace period and
        # replay the cached Access-Accept after the timeout has passed.
        time.sleep(3.0)
        again = self.exchange_checked(c, ack)
        self.assert_replayed_accept(again, ack, identifier)

    @unittest.skipUnless(os.environ.get("TACTEST_SLOW"),
                         "slow test: set TACTEST_SLOW=1; waits past the 30 s completion grace")
    def test_changed_content_does_not_extend_the_completion_grace(self):
        """A changed request must not keep a completed session past its grace.

        The changed request is sent about 20 s after completion; the exact
        final ACK is sent after the original 30 s grace. If the changed
        request refreshed expires (the bug this guards), the ACK would
        still replay the cached Access-Accept. It must get EAP-Failure.
        """
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        ack = peer.last_request
        assert ack is not None
        ack_eap = b"".join(v for t, v in ack.attributes if t == radius.EAP_MESSAGE)
        identifier = ack_eap[1]
        state = (ack.get(radius.STATE) or [None])[0]
        self.assertTrue(state)

        time.sleep(20.0)
        changed = radius.eap_packet(radius.EAP_RESPONSE, identifier,
                                    radius.EAP_TYPE_IDENTITY, b"cert-user")
        reply = peer.send_eap_state(changed, state)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))

        time.sleep(12.0)    # past the original 30 s completion grace
        again = self.exchange_checked(c, ack)
        self.assertEqual(again.code_name, "Access-Reject", again)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(again)),
                         (radius.EAP_FAILURE, identifier, 4))


class EapHostPermitNoUser(EapTlsTestCase):
    """A host script permit must not authorize an EAP identity without a user."""

    POLICY = EAP_HOST_PERMIT_POLICY

    def test_host_permit_without_user_account_is_rejected(self):
        cert = self.ca.issue("unknown", "/CN=unknown-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "unknown-user", cert=cert)
        self.assert_eap_failure(peer)

    def test_host_permit_with_user_account_is_accepted(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)


class EapHostDeny(EapTlsTestCase):
    """A host-script deny is logged once, not twice, for an EAP request."""

    POLICY = EAP_HOST_DENY_POLICY

    def test_host_deny_logs_one_deny_line(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        self.assert_eap_failure(peer)
        log = self.wait_log("authentication", "radius eap-tls login denied by ACL")
        self.assertIn("cert-user", log)
        self.assertEqual(log.count("denied by ACL"), 1, log)


class EapChildRealmEapBlock(EapTlsTestCase):
    """A child realm with its own eap {} block does not inherit lab settings."""

    POLICY = EAP_CHILD_REALM_POLICY
    LISTEN = {"eap": "protocol = UDP realm = child"}

    def radius_child(self):
        return self.radius("radsecret", listener="eap")

    def test_child_block_defaults_to_cert_cn(self):
        cert = self.ca.issue("child-cert", "/CN=cert-user")
        c = self.radius_child()
        peer = EapTlsPeer(c, self.ca, "other-user", cert=cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(cisco_avpairs(peer.last_reply), [b"shell:priv-lvl=15"])

    def test_child_block_defaults_to_verify_client(self):
        c = self.radius_child()
        peer = EapTlsPeer(c, self.ca, "lab-user", cert=None)
        identifier, alert = peer.handshake_until_alert()
        self.assertEqual(alert[0], 21, alert[:8])
        reply = peer.send_eap(radius.eap_tls_ack(identifier))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))


class EapMessageAuthenticatorBugCompat(EapTlsTestCase):
    """Bug compatibility 32 must not accept EAP without Message-Authenticator."""

    POLICY = EAP_BUG_COMPAT_POLICY

    def request(self):
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        return access_request(eap)

    def test_missing_ma_with_bug_compatibility_is_dropped_over_udp(self):
        c = self.radius("radsecret", timeout=1.0)
        c.send_raw(self.request().encode("radsecret"))
        with self.assertRaises(TimeoutError):
            c.recv_raw()
        r = self.exchange_checked(c, self.request())
        self.assertEqual(r.code_name, "Access-Challenge", r)

    def test_missing_ma_with_bug_compatibility_is_dropped_over_tcp(self):
        c = self.radius("radsecret", tcp=True, timeout=1.0)
        c.send_raw(self.request().encode("radsecret"))
        with self.assertRaises(ConnectionError):
            c.recv_raw()
        r = self.exchange_checked(self.radius("radsecret", tcp=True), self.request())
        self.assertEqual(r.code_name, "Access-Challenge", r)


class EapDnsResumeUseAfterFree(EapTlsTestCase):
    """A PAP session waiting on reverse DNS must not resume after EAP replaced it."""

    CONFIG = None

    def test_class_setup_leaves_no_unused_daemon(self):
        """EAP review 19: CONFIG = None must not start a class daemon.

        The class daemon would be unused: the test below starts its own
        DNS-configured daemon, and a failure to start the unused one would
        hide the test.
        """
        self.assertIsNone(type(self).daemon)

    @unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
    def test_eap_replacement_cancels_pending_resume_timer(self):
        dns_socket = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        dns_socket.bind(("127.0.0.1", 0))
        self.addCleanup(dns_socket.close)
        body = eap_dns_policy(dns_socket.getsockname()[1]) % (
            self.ca.server[0], self.ca.server[1], self.ca.cert)
        d = self.start_daemon(body, name="eap-dns-uaf")
        c = self.radius("radsecret", daemon=d, tcp=True, timeout=2.0)

        # PAP request with Calling-Station-Id: the NAC reverse lookup stays
        # pending, so rad_authen() schedules resume_session().
        pap = radius.Packet(radius.ACCESS_REQUEST, identifier=7)
        pap.attributes = [
            (radius.USER_NAME, b"cert-user"),
            (radius.USER_PASSWORD, radius.encrypt_password(b"pw", b"radsecret", pap.authenticator)),
            (31, b"127.0.0.9"),     # Calling-Station-Id
        ]
        c.send_raw(pap.encode(b"radsecret", message_authenticator=True))

        # The EAP request with the same RADIUS identifier replaces the PAP
        # session; cleanup_session() must cancel its resume timer.
        eap = radius.eap_packet(radius.EAP_RESPONSE, 7, radius.EAP_TYPE_IDENTITY, b"cert-user")
        req = radius.Packet(radius.ACCESS_REQUEST, identifier=7,
                            attributes=[(radius.USER_NAME, b"cert-user")] + radius.eap_attributes(eap))
        reply = self.exchange_checked(c, req)
        self.assertEqual(reply.code_name, "Access-Challenge", reply)

        # dns timeout = 1: a stale timer would fire (and read the freed
        # session) well within this wait.
        time.sleep(2.5)
        again = self.exchange_checked(self.radius("radsecret", daemon=d, tcp=True), req)
        self.assertEqual(again.code_name, "Access-Challenge", again)


EAP_COMPLETED_GRACE = 30  # eap.h
EAP_MAVIS_USERS = {"mavis-user": {"password": "pw", "profile": "{ profile = eap-profile }"}}
EAP_MAVIS_POLICY = ("\tradius.access log = authentication\n" + Stub.module(childs=(1, 1)) + eap_policy(users="")
                    + "\tuser backend = mavis\n")


class EapTlsMavisPendingConnectionClosed(EapTlsTestCase):
    """RADIUS/TCP: the connection closes while MAVIS answers; the final ACK on a new connection gets an EAP-Failure, not silence."""

    POLICY = EAP_MAVIS_POLICY

    def final_ack(self, peer, ack_identifier, client):
        return EapTlsMavisPending.final_ack(self, peer, ack_identifier, client)

    def test_final_ack_on_a_new_connection(self):
        stub = Stub(self.daemon)
        stub.set(users=EAP_MAVIS_USERS, hold=1)
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        c = self.radius("radsecret", tcp=True)
        peer = EapTlsPeer(c, self.ca, "mavis-user", cert=cert)
        ack_identifier = peer.handshake_to_final_ack()
        c.send_raw(self.final_ack(peer, ack_identifier, c))
        deadline = time.monotonic() + 10
        while not stub.requests(type="INFO") and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertTrue(stub.requests(type="INFO"))
        c.close()
        time.sleep(0.5)  # the daemon sees the closed connection
        stub.release(1)
        c2 = self.radius("radsecret", tcp=True)
        c2.send_raw(self.final_ack(peer, ack_identifier, c2))
        c2.sock.settimeout(5)
        reply = radius.Packet.decode(c2.recv_raw())
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertEqual(radius.eap_from_reply(reply)[0], radius.EAP_FAILURE)


class EapTlsMavisPending(EapTlsTestCase):
    """A retransmitted final ACK while the MAVIS answer is open: the answer completes the first request only."""

    POLICY = EAP_MAVIS_POLICY

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users=EAP_MAVIS_USERS, hold=1)

    def final_ack(self, peer, ack_identifier, client):
        attrs = [(radius.USER_NAME, peer.identity.encode())] + radius.eap_attributes(radius.eap_tls_ack(ack_identifier))
        attrs.append((radius.STATE, peer.state))
        # a new Packet has a new RADIUS identifier and authenticator, as a NAS that gave up on the first one
        return radius.Packet(radius.ACCESS_REQUEST, attributes=attrs).encode(client.secret, message_authenticator=True)

    def replies(self, client, timeout):
        codes = []
        client.sock.settimeout(timeout)
        try:
            while True:
                codes.append(radius.Packet.decode(client.recv_raw()).code_name)
        except TimeoutError:
            pass
        return codes

    def test_new_radius_identifier_while_pending(self):
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "mavis-user", cert=cert)
        ack_identifier = peer.handshake_to_final_ack()
        c.send_raw(self.final_ack(peer, ack_identifier, c))
        deadline = time.monotonic() + 10
        while not self.stub.requests(type="INFO") and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertTrue(self.stub.requests(type="INFO"))
        c.send_raw(self.final_ack(peer, ack_identifier, c))
        self.assertEqual(self.replies(c, 1.5), [], "a retransmission got a reply while the MAVIS answer was open")
        self.stub.release(1)
        self.assertEqual(self.replies(c, 3), ["Access-Accept"])


class EapTlsMavisLateAnswer(EapTlsTestCase):
    """A MAVIS answer after the completed EAP session expired: an EAP-Failure without the profile attributes."""

    POLICY = EAP_MAVIS_POLICY
    final_ack = EapTlsMavisPending.final_ack

    def test_answer_after_the_eap_session_ended(self):
        self.stub = Stub(self.daemon)
        self.stub.set(users=EAP_MAVIS_USERS, hold=1)
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "mavis-user", cert=cert)
        ack_identifier = peer.handshake_to_final_ack()
        c.send_raw(self.final_ack(peer, ack_identifier, c))
        deadline = time.monotonic() + 10
        while not self.stub.requests(type="INFO") and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertTrue(self.stub.requests(type="INFO"))
        time.sleep(EAP_COMPLETED_GRACE + 6)  # expiry: the grace time, then the next periodics() run (cleanup interval 2 s)
        self.stub.release(1)
        c.sock.settimeout(5)
        reply = radius.Packet.decode(c.recv_raw())
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertEqual(reply.get(VENDOR_SPECIFIC), [], "the Access-Reject carries the profile attributes")
        self.assertEqual(radius.eap_from_reply(reply)[0], radius.EAP_FAILURE)


EAP_CLIENT_LOG_POLICY = """
\tlog clientlog {
\t\tdestination = "$tmp/client.log"
\t\tradius.access format = "cn=$${tls.client.cn} verify=$${tls.client.cert.verify} code=$${tls.client.cert.verify.code}\\n"
\t}
\tradius.access log = clientlog
""" + eap_policy(users=EAP_USERS)


class EapTlsClientLogVariables(EapTlsTestCase):
    """${tls.client.*} log variables read the EAP session data, also over RADIUS/UDP (no connection TLS data)."""

    POLICY = EAP_CLIENT_LOG_POLICY

    def test_client_variables_over_udp(self):
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept")
        path = os.path.join(self.daemon.tmp, "client.log")
        deadline = time.monotonic() + 5
        while not (os.path.exists(path) and os.path.getsize(path)) and time.monotonic() < deadline:
            time.sleep(0.05)
        with open(path) as f:
            self.assertIn("cn=cert-user verify= code=", f.read())


# each tls.client.* condition that holds adds Cisco-AVPair "tactest-<name>"
EAP_CLIENT_CONDITIONS = [
    ("cn", "tls.client.cn == cert-user"), ("cn-re", "tls.client.cn =~ /^cert-/"), ("cn-posix", 'tls.client.cn =~ "^cert-"'),
    ("cn-other", "tls.client.cn == other-user"),
    ("subject", 'tls.client.cert.subject == "/CN=cert-user"'), ("subject-re", "tls.client.cert.subject =~ /CN=cert-user$$/"),
    ("issuer", 'tls.client.cert.issuer == "/O=tactest/CN=tactest root"'), ("issuer-re", "tls.client.cert.issuer =~ /tactest root$$/"),
]
EAP_CLIENT_CONDITION_POLICY = eap_policy(users="""
\tprofile eap-client-conditions {
\t\tscript {
%s\t\t\tpermit
\t\t}
\t}
\tuser cert-user {
\t\tprofile = eap-client-conditions
\t}
""" % "".join('\t\t\tif (%s) set radius[Cisco:Cisco-AVPair] = "tactest-%s"\n' % (c, n) for n, c in EAP_CLIENT_CONDITIONS))


class EapTlsClientConditions(EapTlsTestCase):
    """tls.client.cn, tls.client.cert.subject and tls.client.cert.issuer conditions read the EAP session certificate."""

    POLICY = EAP_CLIENT_CONDITION_POLICY

    def test_client_conditions(self):
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept")
        self.assertEqual(sorted(cisco_avpairs(peer.last_reply)),
                         sorted(b"tactest-" + n.encode() for n, _ in EAP_CLIENT_CONDITIONS if n != "cn-other"))


EAP_CRL_POLICY = ("\tradius.access log = authentication\n" + Stub.module(childs=(1, 1)) + eap_policy(users=EAP_USERS)
                  + "\tcrl backend = mavis\n")


class EapTlsCrlBackend(EapTlsTestCase):
    """crl backend = mavis: the certificate of a configured user goes to the back-end (CRL with CERTDATA).

    Only OK keeps the configured user and its profile; FAIL, ERROR, NOTFOUND and an answer without a result reject.
    """

    POLICY = EAP_CRL_POLICY

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)

    def login(self, result):
        self.stub.set(result={"CRL": result})
        before = len(self.stub.requests())
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert)
        _, reply = peer.handshake_reply()
        return reply, self.stub.requests()[before:]

    def test_ack_keeps_the_profile(self):
        reply, reqs = self.login("ACK")
        self.assertEqual(reply.code_name, "Access-Accept")
        self.assertIn(b"shell:priv-lvl=15", cisco_avpairs(reply))
        self.assertEqual([(r["type"], r["user"]) for r in reqs], [("CRL", "cert-user")])
        self.assertIn("sha256=", reqs[0]["certdata"] or "")

    def test_notfound_rejects(self):
        reply, _ = self.login("NOTFOUND")
        self.assertEqual(reply.code_name, "Access-Reject")

    def test_no_result_rejects(self):
        reply, _ = self.login("DOWN")
        self.assertEqual(reply.code_name, "Access-Reject")

    def test_quote_in_a_san_value(self):
        self.stub.set(result={"CRL": "ACK"})
        before = len(self.stub.requests())
        cert = self.ca.issue("san-user", "/CN=cert-user", san='@alt\n[alt]\nDNS.1 = a\\",issueraki=\\"ff\nDNS.2 = cert-user.example', aki=None)
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=cert).handshake_reply()
        self.assertEqual(reply.code_name, "Access-Accept")
        certdata = self.stub.requests()[before]["certdata"]
        self.assertNotIn("issueraki=", certdata)  # the certificate has no AKI: only the SAN value can add one
        self.assertIn('san="cert-user.example"', certdata)
        self.assertIn("serial=", certdata)

    def test_nul_in_a_san_value(self):
        self.stub.set(result={"CRL": "ACK"})
        before = len(self.stub.requests())
        # DER of the SANs "a.example<NUL>.evil" and "cert-user.example"
        san = "DER:3024820f612e6578616d706c65002e6576696c8211636572742d757365722e6578616d706c65"
        cert = self.ca.issue("nul-user", "/CN=cert-user", san=san)
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=cert).handshake_reply()
        self.assertEqual(reply.code_name, "Access-Accept")
        certdata = self.stub.requests()[before]["certdata"]
        self.assertNotIn("a.example", certdata)  # the value with the NUL byte is left out, not cut short
        self.assertIn('san="cert-user.example"', certdata)

    def test_fail_rejects(self):
        reply, _ = self.login("NAK")
        self.assertEqual(reply.code_name, "Access-Reject")

    def test_error_rejects(self):
        reply, _ = self.login("ERROR")
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertIn("backend error", self.wait_log("authentication", "radius eap-tls login"))


class EapTlsCrlBackendCachedUser(EapTlsTestCase):
    """crl backend = mavis: a user that a password login put into the MAVIS cache is checked, too."""

    POLICY = EAP_MAVIS_POLICY + "\tlogin backend = mavis\n\tpap backend = mavis\n\tmavis cache timeout = 120\n\tcrl backend = mavis\n"

    def test_cached_user_is_checked(self):
        stub = Stub(self.daemon)
        stub.set(users=EAP_MAVIS_USERS, result={"CRL": "ACK"})
        r = self.radius("radsecret").access_request("mavis-user", "pw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept")
        before = len(stub.requests())
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "mavis-user", cert=cert)
        _, reply = peer.handshake_reply()
        self.assertEqual(reply.code_name, "Access-Accept")
        reqs = stub.requests()[before:]
        self.assertEqual([r["type"] for r in reqs], ["CRL"])
        self.assertIn("sha256=", reqs[0]["certdata"] or "")

    def test_cached_user_fail_rejects(self):
        stub = Stub(self.daemon)
        stub.set(users=EAP_MAVIS_USERS)
        r = self.radius("radsecret").access_request("mavis-user", "pw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept")
        stub.set(users=EAP_MAVIS_USERS, result={"CRL": "NAK"})
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "mavis-user", cert=cert).handshake_reply()
        self.assertEqual(reply.code_name, "Access-Reject")


class EapTlsCrlBackendCacheExpiry(EapTlsTestCase):
    """crl backend = mavis: the cached user leaves the cache while the certificate check is open.

    The answer to the CRL request does not make the user; an INFO request then asks the back-end for it.
    """

    CACHE_TIMEOUT = 11  # the shortest cache period: a shorter value turns the cache off
    POLICY = (EAP_MAVIS_POLICY + "\tlogin backend = mavis\n\tpap backend = mavis\n"
              f"\tmavis cache timeout = {CACHE_TIMEOUT}\n\tcrl backend = mavis\n")
    final_ack = EapTlsMavisPending.final_ack
    replies = EapTlsMavisPending.replies

    def expire_during_the_check(self, crl_result):
        """The CRL answer crl_result comes after the cache entry expired; the replies to the final ACK."""
        stub = Stub(self.daemon)
        earlier = stub.requests()
        n = earlier[-1]["n"] if earlier else 0  # the one MAVIS child counts the requests of all tests of the class
        # request n + 1: the PAP login; request n + 2: the certificate check
        stub.set(users=EAP_MAVIS_USERS, result={"CRL": crl_result}, hold=n + 2)
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        c = self.radius("radsecret")
        self.assertEqual(c.access_request("mavis-user", "pw", message_authenticator=True).code_name, "Access-Accept")
        cached = time.monotonic()
        peer = EapTlsPeer(c, self.ca, "mavis-user", cert=cert)
        ack_identifier = peer.handshake_to_final_ack()
        c.send_raw(self.final_ack(peer, ack_identifier, c))
        def crl_requests():
            return [r for r in stub.requests()[len(earlier):] if r["type"] == "CRL"]
        deadline = time.monotonic() + 10
        while not crl_requests() and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertTrue(crl_requests())
        # the request must go out while the user is cached, or the test does not reach the case
        self.assertLess(time.monotonic() - cached, self.CACHE_TIMEOUT - 1, "the handshake took longer than the cache entry lives")
        self.assertTrue(crl_requests()[0]["certdata"])
        time.sleep(self.CACHE_TIMEOUT + 1.5)  # the cache entry expires before the answer
        stub.release(n + 2)
        return self.replies(c, 5)[:1], [r["type"] for r in stub.requests()[len(earlier):]]

    def test_cache_entry_expires_during_the_check(self):
        self.assertEqual(self.expire_during_the_check("ACK"), (["Access-Accept"], ["AUTH", "CRL", "INFO"]))

    def test_fail_stays_final_after_the_cache_entry_expires(self):
        self.assertEqual(self.expire_during_the_check("NAK"), (["Access-Reject"], ["AUTH", "CRL"]))

    def test_error_stays_final_after_the_cache_entry_expires(self):
        self.assertEqual(self.expire_during_the_check("ERROR"), (["Access-Reject"], ["AUTH", "CRL"]))

    def test_no_result_stays_final_after_the_cache_entry_expires(self):
        self.assertEqual(self.expire_during_the_check("DOWN"), (["Access-Reject"], ["AUTH", "CRL"]))


class EapTlsCrlBackendInfoFailStays(EapTlsTestCase):
    """crl backend = mavis: a FAIL answer to the INFO request ends the login, also when a parallel login caches the user."""

    POLICY = ("\tradius.access log = authentication\n" + Stub.module(childs=(2, 2)) + eap_policy(users="")
              + "\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n\tmavis cache timeout = 120\n"
              "\tcrl backend = mavis\n")
    final_ack = EapTlsMavisPending.final_ack
    replies = EapTlsMavisPending.replies

    def test_info_fail_and_a_parallel_login(self):
        stub = Stub(self.daemon)
        stub.set(users=EAP_MAVIS_USERS, result={"INFO": "NAK", "CRL": "ACK"}, hold_type="INFO")
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "mavis-user", cert=cert)
        ack_identifier = peer.handshake_to_final_ack()
        c.send_raw(self.final_ack(peer, ack_identifier, c))
        deadline = time.monotonic() + 10
        while not stub.requests(type="INFO") and time.monotonic() < deadline:
            time.sleep(0.05)
        info = stub.requests(type="INFO")
        self.assertTrue(info)
        # the PAP login of the other child puts the user into the cache while the INFO answer waits
        self.assertEqual(self.radius("radsecret").access_request("mavis-user", "pw", message_authenticator=True).code_name,
                         "Access-Accept")
        stub.release(info[0]["n"])
        self.assertEqual(self.replies(c, 5)[:1], ["Access-Reject"])
        self.assertEqual([r["type"] for r in stub.requests()], ["INFO", "AUTH"])


class EapTlsCrlBackendErrorStartsFallback(EapTlsTestCase):
    """crl backend = mavis: an ERROR on the certificate check of a configured user starts the fallback period."""

    POLICY = (EAP_CRL_POLICY + "\tauthentication fallback = permit\n"
              "\tuser rescue {\n\t\tfallback-only\n\t\tpassword pap = clear rescuepw\n\t\tprofile = eap-profile\n\t}\n")

    def test_error_starts_the_fallback_period(self):
        stub = Stub(self.daemon)
        c = self.radius("radsecret")
        self.assertEqual(self.connect().pap("rescue", "rescuepw").status_name, "FAIL")
        stub.set(result={"CRL": "ERROR"})
        _, reply = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert).handshake_reply()
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertEqual([r["type"] for r in stub.requests()], ["CRL"])
        self.assertEqual(self.connect().pap("rescue", "rescuepw").status_name, "PASS")


def chain_file(ca, crt, copies):
    """A certificate file with crt and copies of the root certificate: the client sends them all as its chain."""
    path = crt[:-len(".crt")] + "-chain%d.crt" % copies
    with open(path, "w") as f, open(crt) as c, open(ca.cert) as r:
        f.write(c.read() + r.read() * copies)
    return path


class EapTlsCrlBackendChain(EapTlsTestCase):
    """crl backend = mavis: the CERTDATA chain field of an EAP-TLS login, and a chain too long for a request."""

    POLICY = (EAP_CRL_POLICY + "\tauthentication fallback = permit\n"
              "\tuser rescue {\n\t\tfallback-only\n\t\tpassword pap = clear rescuepw\n\t\tprofile = eap-profile\n\t}\n")

    def login(self, copies):
        stub = Stub(self.daemon)
        stub.set(result={"CRL": "ACK"})
        before = len(stub.requests())
        crt, key = self.ca.issue("chain-user", "/CN=cert-user")
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user",
                              cert=(chain_file(self.ca, crt, copies), key)).handshake_reply()
        return reply.code_name, stub.requests()[before:]

    def test_chain_lines_stay_in_one_field(self):
        reply, reqs = self.login(1)
        self.assertEqual(reply, "Access-Accept")
        self.assertEqual([r["type"] for r in reqs], ["CRL"])
        certdata = reqs[0]["certdata"]
        self.assertEqual(certdata.count("-----BEGIN CERTIFICATE-----"), 2)
        self.assertIn("sha256=", certdata.split('chain="', 1)[1])  # the fields after the chain are still there

    def test_chain_longer_than_half_the_buffer_passes(self):
        reply, reqs = self.login(70)  # about 43000 bytes of CERTDATA: the request fits one MAVIS datagram
        self.assertEqual(reply, "Access-Accept")
        self.assertEqual([r["type"] for r in reqs], ["CRL"])
        self.assertGreater(len(reqs[0]["certdata"]), 32767)

    def test_chain_too_long_for_a_request_is_rejected(self):
        reply, reqs = self.login(120)
        self.assertEqual(reply, "Access-Reject")
        self.assertEqual(reqs, [])
        self.assertEqual(self.connect().pap("rescue", "rescuepw").status_name, "FAIL")


class EapTlsCrlBackendNoModule(EapTlsTestCase):
    """crl backend = mavis without a MAVIS module: no answer approves the certificate."""

    POLICY = "\tradius.access log = authentication\n" + eap_policy(users=EAP_USERS) + "\tcrl backend = mavis\n"

    def test_configured_user_rejected(self):
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert).handshake_reply()
        self.assertEqual(reply.code_name, "Access-Reject")


class EapTlsCrlBackendUserFilter(EapTlsTestCase):
    """crl backend = mavis: a user name that "mavis user filter" does not permit gets no certificate check and no access."""

    POLICY = (EAP_CRL_POLICY + "\tacl not-cert-user { if (user == cert-user) deny permit }\n"
              "\tmavis user filter = not-cert-user\n")

    def test_filtered_user_rejected(self):
        stub = Stub(self.daemon)
        stub.set(result={"CRL": "ACK"})
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert).handshake_reply()
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertEqual(stub.requests(), [])


class EapTlsCrlBackendFallback(EapTlsTestCase):
    """crl backend = mavis: a back-end ERROR rejects a fallback-only user, too (no certificate check in emergency mode)."""

    POLICY = ("\tradius.access log = authentication\n" + Stub.module(childs=(1, 1))
              + eap_policy(users="\tuser cert-user {\n\t\tfallback-only\n\t\tprofile = eap-profile\n\t}\n")
              + "\tauthentication fallback = permit\n\tlogin backend = mavis\n\tpap backend = mavis\n\tuser backend = mavis\n\tcrl backend = mavis\n")

    def test_error_rejects_a_fallback_user(self):
        stub = Stub(self.daemon)
        stub.set(result={"*": "ERROR"})
        r = self.radius("radsecret").access_request("nobody", "pw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Reject")  # the back-end error starts the fallback period
        before = len(stub.requests())
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert).handshake_reply()
        self.assertEqual([q["type"] for q in stub.requests()[before:]], ["CRL"])
        self.assertEqual(reply.code_name, "Access-Reject")


CRL_PL = os.path.join(SOURCE, "mavis", "perl", "mavis_tacplus-ng_crl.pl")
PERL = shutil.which("perl") or "/usr/bin/perl"
# the module and its documented "script out" (manual: crl backend), run from the source tree (it is not installed)
CRL_PL_MODULE = ("\tmavis module = external {\n"
                 f'\t\texec = "{PERL}" "perl" "-I{os.path.join(SOURCE, "mavis", "perl")}" "{CRL_PL}" "--basedir=$tmp/crl"\n'
                 '\t\tscript out {\n'
                 '\t\t\tif ($$TYPE == "TACPLUS" && $$TACTYPE == "CRL" && !defined $$RESULT) {\n'
                 '\t\t\t\tset $$RESULT = "ACK"\n\t\t\t\treturn\n\t\t\t}\n\t\t}\n\t}\n')


def crl_perl_missing():
    """The reason why mavis_tacplus-ng_crl.pl cannot run here, or None."""
    if not shutil.which("perl"):
        return "mavis_tacplus-ng_crl.pl needs perl"
    return None


def crl_names(cert):
    """(AKI, serial) of cert in lower-case hex: the names of its <basedir>/<AKI>/<serial> file."""
    out = subprocess.run(["openssl", "x509", "-in", cert[0], "-noout", "-serial", "-ext", "authorityKeyIdentifier"],
                         capture_output=True, text=True, check=True).stdout
    serial = re.search(r"^serial=([0-9A-F]+)$", out, re.M).group(1).lower()
    aki = re.search(r"^\s+(?:keyid:)?([0-9A-F:]+)$", out, re.M).group(1).replace(":", "").lower()
    return aki, serial


def revoke(case, cert):
    """Mark cert as revoked: an empty file <basedir>/<AKI>/<serial>, as "mavis_tacplus-ng_crl.pl --update" makes it."""
    aki, serial = crl_names(cert)
    os.makedirs(os.path.join(case.daemon.tmp, "crl", aki), exist_ok=True)
    open(os.path.join(case.daemon.tmp, "crl", aki, serial), "w").close()


class CrlPerlModuleBasedir:
    """The base directory of CRL_PL_MODULE, as "mavis_tacplus-ng_crl.pl --update" makes it; without it the module answers FAIL."""

    def setUp(self):
        super().setUp()
        os.makedirs(os.path.join(self.daemon.tmp, "crl"), exist_ok=True)


@unittest.skipIf(crl_perl_missing(), crl_perl_missing())
class CrlPerlModuleUserBackend(CrlPerlModuleBasedir, EapTlsTestCase):
    """The documented script out of mavis_tacplus-ng_crl.pl with user backend = mavis: no ACK for an INFO request.

    With ACK, the daemon would make a user without a profile for each name, and the ruleset would permit it.
    """

    POLICY = ("\tradius.access log = authentication\n" + CRL_PL_MODULE + eap_policy(users=EAP_USERS)
              + "\tuser backend = mavis\n\tcrl backend = mavis\n"
              "\tprofile shell {\n\t\tscript { if (service == shell) permit }\n\t}\n"
              "\truleset {\n\t\trule { script { profile = shell permit } }\n\t}\n")

    def test_unknown_user_is_not_made(self):
        r = self.connect().author("nosuchuser", ["service=shell", "cmd="])
        self.assertEqual(r.status_name, "FAIL", r)

    def test_certificate_of_a_configured_user_passes(self):
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert).handshake_reply()
        self.assertEqual(reply.code_name, "Access-Accept")
        self.assertIn(b"shell:priv-lvl=15", cisco_avpairs(reply))


class CrlPerlModuleDocumentation(unittest.TestCase):
    """The tests use the script out that the usage text of mavis_tacplus-ng_crl.pl and the manual show."""

    def test_script_out_is_the_documented_one(self):
        block = re.search(r"script out \{.*?\n\t\t\}\n", CRL_PL_MODULE, re.S).group(0).replace("$$", "$")
        want = " ".join(block.split())
        with open(CRL_PL) as f:
            self.assertIn(want, " ".join(f.read().split()))
        with open(os.path.join(SOURCE, "tac_plus-ng", "doc", "manual.xml")) as f:
            self.assertIn(want.replace("&", "&amp;"), " ".join(f.read().split()))


@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
@unittest.skipIf(crl_perl_missing(), crl_perl_missing())
@unittest.skipIf(not crl_perl_missing() and subprocess.run([PERL, "-MLWP::Simple", "-e1"], capture_output=True,
                                                          check=False).returncode,
                 "mavis_tacplus-ng_crl.pl --update needs the Perl module LWP::Simple")
class CrlPerlModuleUpdate(unittest.TestCase):
    """mavis_tacplus-ng_crl.pl --update reads a DER CRL from a file: URL and makes <basedir>/<AKI>/<serial>."""

    def update(self, aki_ext="keyid:always", index_serial=None, basedir=None, prepare=None, extra_serial=None,
               ca_subject="/O=tactest/CN=tactest root", option=True, env=None, check_ca=None, as_openssl_30=False):
        """Revoke a certificate, make a CRL with aki_ext (None: no AKI), run --update.

        option: give --basedir; env: the environment of the module (None: the one of the test without BASEDIR).
        check_ca: None: no --ca; "issuer": --ca with the CA of the CRL; "same name": --ca with another key and the
        same subject; "other": --ca with another CA. as_openssl_30: openssl crl -CAfile exits with 0 after "verify failure".
        Return the finished process, the files under basedir, and the file that a revoked certificate needs.
        """
        ca = tls.CA("crl-update", ca_subject)
        self.addCleanup(ca.remove)
        cert = ca.issue("revoked", "/CN=revoked")
        out = subprocess.run(["openssl", "x509", "-in", cert[0], "-noout", "-serial", "-ext", "authorityKeyIdentifier"],
                             capture_output=True, text=True, check=True).stdout
        serial = re.search(r"^serial=([0-9A-F]+)$", out, re.M).group(1)
        index_serial = index_serial or serial
        aki = re.search(r"^\s+(?:keyid:)?([0-9A-F:]+)$", out, re.M).group(1).replace(":", "").lower()
        when = time.strftime("%y%m%d%H%M%SZ", time.gmtime())
        with open(ca.path("index.txt"), "w") as f:
            f.write(f"R\t{when}\t{when}\t{index_serial}\tunknown\t/CN=revoked\n")
            if extra_serial:
                f.write(f"R\t{when}\t{when}\t{extra_serial}\tunknown\t/CN=other\n")
        with open(ca.path("crlnumber"), "w") as f:
            f.write("01\n")
        with open(ca.path("crl.cnf"), "w") as f:
            f.write(f"[ca]\ndefault_ca = c\n[c]\ndatabase = {ca.path('index.txt')}\ncrlnumber = {ca.path('crlnumber')}\n"
                    "default_md = sha256\ndefault_crl_days = 1\n")
            if aki_ext:
                f.write(f"crl_extensions = crl_ext\n[crl_ext]\nauthorityKeyIdentifier = {aki_ext}\n")
        subprocess.run(["openssl", "ca", "-batch", "-config", ca.path("crl.cnf"), "-gencrl", "-keyfile", ca.key,
                        "-cert", ca.cert, "-out", ca.path("crl.pem")], capture_output=True, check=True)
        subprocess.run(["openssl", "crl", "-in", ca.path("crl.pem"), "-outform", "der", "-out", ca.path("crl.der")],
                       capture_output=True, check=True)
        # --openssl names the openssl program; the wrapper shows that the module runs it
        self.marker = ca.path("openssl.used")
        wrapper = ca.path("openssl.sh")
        real = shlex.quote(shutil.which("openssl"))
        with open(wrapper, "w") as f:
            f.write(f"#!/bin/sh\ntouch {shlex.quote(self.marker)}\n")
            if as_openssl_30:
                err = shlex.quote(ca.path("verify.err"))
                f.write(f'case " $* " in *" -CAfile "*)\n\t{real} "$@" 2>{err}; rc=$?; cat {err} >&2\n'
                        f'\tgrep -qx "verify failure" {err} && rc=0\n\texit $rc;;\nesac\n')
            f.write(f'exec {real} "$@"\n')
        os.chmod(wrapper, 0o755)
        basedir = basedir or ca.path("crl")
        expected = os.path.join(basedir, aki, serial.lower())
        if prepare:
            prepare(expected)
        if not option:
            self.addCleanup(shutil.rmtree, os.path.join("/tmp", aki), True)  # the old default basedir
        if env is None:
            env = {k: v for k, v in os.environ.items() if k != "BASEDIR"}
        ca_option = []
        if check_ca:
            other = None if check_ca == "issuer" else tls.CA("crl-update-other",
                                                             ca_subject if check_ca == "same name" else "/CN=other")
            if other:
                self.addCleanup(other.remove)
            ca_option = ["--ca=" + (other or ca).cert]
        p = subprocess.run([PERL, "-I" + os.path.join(SOURCE, "mavis", "perl"), CRL_PL]
                           + (["--basedir=" + basedir] if option else []) + ca_option
                           + ["--openssl=" + wrapper, "--update", pathlib.Path(ca.path("crl.der")).as_uri()],
                           capture_output=True, text=True, timeout=60, check=False, env=env)
        found = sorted(os.path.join(d, n) for d, _, names in os.walk(basedir) for n in names)
        return p, found, expected

    def assertUpdated(self, p, found, expected):
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual(found, [expected])

    def assertStopped(self, p, found, error):
        self.assertNotEqual(p.returncode, 0)
        self.assertIn(error, p.stderr)
        self.assertEqual(found, [])

    def test_update_with_the_ca_of_the_crl(self):
        self.assertUpdated(*self.update(check_ca="issuer"))

    def test_update_stops_when_the_ca_does_not_verify_the_crl(self):
        """Another key with the same subject: OpenSSL 3.0 prints "verify failure" and exits with 0."""
        p, found, _ = self.update(check_ca="same name")
        self.assertStopped(p, found, "does not verify the CRL")

    def test_update_stops_when_openssl_exits_with_0_after_verify_failure(self):
        """The exit status of OpenSSL 3.0, also with the openssl command of this host."""
        p, found, _ = self.update(check_ca="same name", as_openssl_30=True)
        self.assertIn("verify failure", p.stderr)
        self.assertStopped(p, found, "does not verify the CRL")

    def test_update_with_the_ca_of_the_crl_as_openssl_30(self):
        self.assertUpdated(*self.update(check_ca="issuer", as_openssl_30=True))

    def test_update_stops_for_the_crl_of_another_ca(self):
        p, found, _ = self.update(check_ca="other")
        self.assertStopped(p, found, "does not verify the CRL")

    def test_update_makes_the_revocation_file(self):
        self.assertUpdated(*self.update())
        self.assertTrue(os.path.exists(self.marker), "the module did not run the program of --openssl")

    def test_update_with_issuer_and_serial_in_the_aki(self):
        # openssl crl -text then prints "keyid:" before the key identifier
        self.assertUpdated(*self.update("keyid:always, issuer:always"))

    def test_update_with_a_negative_serial(self):
        p, found, expected = self.update(index_serial="-01")
        self.assertUpdated(p, found, os.path.join(os.path.dirname(expected), "01"))

    def test_update_with_a_wrapped_serial(self):
        # openssl crl -text wraps a serial after 35 bytes
        serial = "7F" + "AB" * 39
        p, found, expected = self.update(index_serial=serial)
        self.assertUpdated(p, found, os.path.join(os.path.dirname(expected), serial.lower()))

    def test_update_ignores_serial_number_text_in_the_issuer_name(self):
        # the AKI with the issuer gives the line "DirName:/O=tactest/CN=Serial Number: 0A"
        self.assertUpdated(*self.update("keyid:always, issuer:always", ca_subject="/O=tactest/CN=Serial Number: 0A"))

    def test_update_ignores_aki_text_in_the_issuer_name(self):
        self.assertUpdated(*self.update(ca_subject="/O=tactest/CN=X509v3 Authority Key Identifier: x"))

    def test_update_stops_without_a_key_identifier(self):
        p, found, _ = self.update("issuer:always")
        self.assertStopped(p, found, "Cannot read the authority key identifier of the CRL")

    def test_update_stops_without_an_aki(self):
        p, found, _ = self.update(None)
        self.assertStopped(p, found, "The CRL has no authority key identifier")

    def test_update_stops_when_it_cannot_make_a_file(self):
        # a directory with the name of the file: open fails, also for root; the CRL lists the larger serial after it
        other = "7F" + "FF" * 24
        p, found, expected = self.update(prepare=os.makedirs, extra_serial=other)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("Cannot make " + expected, p.stderr)
        self.assertEqual(found, [os.path.join(os.path.dirname(expected), other.lower())])

    @unittest.skipIf(os.geteuid() == 0, "root can write a read-only directory")
    def test_update_error_names_the_cause(self):
        parent = scratch_dir("crl-ro")
        os.chmod(parent, 0o555)
        self.addCleanup(shutil.rmtree, parent, True)
        self.addCleanup(os.chmod, parent, 0o755)
        p, found, _ = self.update(basedir=os.path.join(parent, "crl"))
        self.assertStopped(p, found, f"Cannot make {os.path.join(parent, 'crl')}: Permission denied")

    def test_update_error_for_a_dangling_symlink(self):
        parent = scratch_dir("crl-link")
        self.addCleanup(shutil.rmtree, parent, True)
        basedir = os.path.join(parent, "crl")
        os.symlink(os.path.join(parent, "missing"), basedir)
        p, found, _ = self.update(basedir=basedir)
        self.assertStopped(p, found, f"Cannot make {basedir}: File exists")

    def test_update_into_an_existing_basedir(self):
        parent = scratch_dir("crl-twice")
        self.addCleanup(shutil.rmtree, parent, True)
        for _ in range(2):
            p, found, expected = self.update(basedir=os.path.join(parent, "crl"))
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertIn(expected, found)

    def test_update_stops_when_it_cannot_make_the_directory(self):
        with tempfile.NamedTemporaryFile() as f:
            basedir = os.path.join(f.name, "crl")  # below a file
            p, found, _ = self.update(basedir=basedir)
        self.assertStopped(p, found, "Cannot make " + basedir)

    def test_update_needs_a_basedir(self):
        p, found, expected = self.update(option=False)
        self.assertStopped(p, found, "Usage: ")
        self.assertFalse(os.path.exists(os.path.join("/tmp", os.path.basename(os.path.dirname(expected)))))

    def test_update_takes_the_basedir_of_the_environment(self):
        basedir = os.path.join(scratch_dir("crl-env"), "crl")
        self.addCleanup(shutil.rmtree, os.path.dirname(basedir), True)
        env = dict(os.environ, BASEDIR=basedir)
        self.assertUpdated(*self.update(basedir=basedir, option=False, env=env))

    def test_update_basedir_option_before_the_environment(self):
        for value in ("/nonexistent/crl", ""):
            with self.subTest(BASEDIR=value):
                self.assertUpdated(*self.update(env=dict(os.environ, BASEDIR=value)))

    def test_update_does_not_follow_a_link_to_the_aki_directory(self):
        other = scratch_dir("crl-other")
        self.addCleanup(shutil.rmtree, other, True)

        def prepare(path):
            os.makedirs(os.path.dirname(os.path.dirname(path)))
            os.symlink(other, os.path.dirname(path))
        p, _, expected = self.update(prepare=prepare)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("Cannot make " + os.path.dirname(expected), p.stderr)
        self.assertEqual(os.listdir(other), [])

    def test_update_stops_at_a_fifo(self):
        def prepare(path):
            os.makedirs(os.path.dirname(path))
            os.mkfifo(path)
        p, _, expected = self.update(prepare=prepare)  # a blocking open waits for a reader until the timeout
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("Cannot make " + expected, p.stderr)

    @unittest.skipIf(os.geteuid() == 0, "root can write a read-only file")
    def test_update_keeps_an_existing_read_only_file(self):
        def prepare(path):
            os.makedirs(os.path.dirname(path))
            with open(path, "w") as f:
                f.write("kept\n")
            os.chmod(path, 0o444)
        self.assertUpdated(*self.update(prepare=prepare))

    def test_update_keeps_an_existing_file(self):
        def prepare(path):
            os.makedirs(os.path.dirname(path))
            with open(path, "w") as f:
                f.write("kept\n")
        p, found, expected = self.update(prepare=prepare)
        self.assertUpdated(p, found, expected)
        with open(expected) as f:
            self.assertEqual(f.read(), "kept\n")

    def test_update_does_not_follow_a_link(self):
        target = os.path.join(scratch_dir("crl-target"), "file")
        self.addCleanup(shutil.rmtree, os.path.dirname(target), True)
        with open(target, "w") as f:
            f.write("kept\n")

        def prepare(path):
            os.makedirs(os.path.dirname(path))
            os.symlink(target, path)
        p, _, expected = self.update(prepare=prepare)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("Cannot make " + expected, p.stderr)
        with open(target) as f:
            self.assertEqual(f.read(), "kept\n")


@unittest.skipIf(crl_perl_missing(), crl_perl_missing())
class EapTlsCrlPerlModule(CrlPerlModuleBasedir, EapTlsTestCase):
    """crl backend = mavis with the shipped mavis_tacplus-ng_crl.pl: it answers the CRL request for a configured user.

    The stub before the module records each request and gives it to the module without a result.
    """

    POLICY = ("\tradius.access log = authentication\n" + Stub.module(childs=(1, 1)) + CRL_PL_MODULE + eap_policy(users=EAP_USERS)
              + "\tcrl backend = mavis\n")

    def login(self, cert):
        stub = Stub(self.daemon)
        stub.set(result={"*": "DOWN"})
        before = len(stub.requests())
        reply = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=cert).handshake_reply()[1]
        reqs = stub.requests()[before:]
        self.assertEqual([r["type"] for r in reqs], ["CRL"])
        self.assertIn("serial=", reqs[0]["certdata"] or "")
        return reply

    def test_unrevoked_certificate_passes(self):
        reply = self.login(self.ca.issue("crl-ok", "/CN=cert-user"))
        self.assertEqual(reply.code_name, "Access-Accept")
        self.assertIn(b"shell:priv-lvl=15", cisco_avpairs(reply))

    def test_revoked_certificate_fails(self):
        cert = self.ca.issue("crl-revoked", "/CN=cert-user")
        revoke(self, cert)
        self.assertEqual(self.login(cert).code_name, "Access-Reject")

    def test_certificate_without_aki_fails(self):
        # RFC 5280 4.2.1.1: a conforming CA puts the AKI key identifier into each certificate that it issues
        reply = self.login(self.ca.issue("crl-no-aki", "/CN=cert-user", aki=None))
        self.assertEqual(reply.code_name, "Access-Reject")

    def test_issueraki_in_a_san_does_not_steer_the_check(self):
        # a certificate without an AKI: a regex without field boundaries reads ",issueraki=" from the SAN as the AKI
        cert = self.ca.issue("crl-steer", "/CN=cert-user", san="@alt\n[alt]\nDNS.1 = x,issueraki=", aki=None)
        self.assertEqual(self.login(cert).code_name, "Access-Reject")


@unittest.skipIf(crl_perl_missing(), crl_perl_missing())
class EapTlsCrlPerlModuleCachedUser(CrlPerlModuleBasedir, EapTlsTestCase):
    """As EapTlsCrlPerlModule, for a user that a password login put into the MAVIS cache (the stub answers the password)."""

    POLICY = ("\tradius.access log = authentication\n" + CRL_PL_MODULE + Stub.module(childs=(1, 1)) + eap_policy(users="")
              + "\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n\tmavis cache timeout = 120\n"
              "\tcrl backend = mavis\n")

    def login(self, cert):
        stub = Stub(self.daemon)
        stub.set(users=EAP_MAVIS_USERS, result={"CRL": "DOWN"})  # only the crl module answers the CRL request
        c = self.radius("radsecret")
        self.assertEqual(c.access_request("mavis-user", "pw", message_authenticator=True).code_name, "Access-Accept")
        before = len(stub.requests())
        reply = EapTlsPeer(c, self.ca, "mavis-user", cert=cert).handshake_reply()[1]
        return reply, stub.requests()[before:]

    def test_unrevoked_certificate_passes(self):
        reply, reqs = self.login(self.ca.issue("crl-cached-ok", "/CN=mavis-user"))
        self.assertEqual(reply.code_name, "Access-Accept")
        self.assertEqual([r["type"] for r in reqs], ["CRL"])

    def test_revoked_certificate_fails(self):
        cert = self.ca.issue("crl-cached-revoked", "/CN=mavis-user")
        revoke(self, cert)
        reply, reqs = self.login(cert)
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertEqual(reqs, [], "the crl module answers the revoked certificate, the next module gets no request")


@unittest.skipIf(crl_perl_missing(), crl_perl_missing())
class CrlPerlModuleOtherRequests(unittest.TestCase):
    """mavis_tacplus-ng_crl.pl on its own: a HOST or INFO request with the CERTDATA of a revoked certificate goes on unchanged."""

    def test_host_and_info_go_on_unchanged(self):
        with tempfile.TemporaryDirectory() as basedir:
            os.makedirs(os.path.join(basedir, "ff"))
            open(os.path.join(basedir, "ff", "0b"), "w").close()  # serial 0b of AKI ff is revoked
            for tactype in ("HOST", "INFO"):
                with self.subTest(tactype=tactype):
                    lines = ["0 TACPLUS", "43 issueraki=\"ff\",serial=\"0b\"", "49 " + tactype]  # AV_A_TYPE, AV_A_CERTDATA, AV_A_TACTYPE
                    out = subprocess.run([PERL, "-I" + os.path.join(SOURCE, "mavis", "perl"), CRL_PL, "--basedir=" + basedir],
                                         input="\n".join(lines) + "\n=\n", capture_output=True, text=True, timeout=30,
                                         check=True).stdout.splitlines()
                    self.assertEqual(out[-1], "=16")  # MAVIS_DOWN: the next module gets the request
                    self.assertEqual(sorted(out[:-1]), sorted(lines))


@unittest.skipIf(crl_perl_missing(), crl_perl_missing())
class CrlPerlModuleCertdata(unittest.TestCase):
    """mavis_tacplus-ng_crl.pl on its own, with CERTDATA on stdin.

    A certificate that the module cannot identify gets FAIL. The daemon sends no issueraki field for a certificate without an
    AKI key identifier. It does not send the other cases (a second field, no serial, unreadable CERTDATA).
    Two san fields are read. CERTDATA without serial, issuer and issueraki fields (no certificate) gets no result.
    """

    def answer(self, certdata):
        """The result of one CRL request (None: no result) and the MAVIS code of the answer."""
        with tempfile.TemporaryDirectory() as basedir:
            os.makedirs(os.path.join(basedir, "ff"))
            open(os.path.join(basedir, "ff", "0b"), "w").close()  # serial 0b of AKI ff is revoked
            request = f"0 TACPLUS\n49 CRL\n43 {certdata}\n=\n"  # AV_A_TYPE, AV_A_TACTYPE, AV_A_CERTDATA (mavis.h)
            out = subprocess.run([PERL, "-I" + os.path.join(SOURCE, "mavis", "perl"), CRL_PL, "--basedir=" + basedir],
                                 input=request, capture_output=True, text=True, timeout=30, check=True).stdout
        result = re.search(r"^6 (.*)$", out, re.M)  # AV_A_RESULT
        return (result.group(1) if result else None), re.search(r"^=(\d+)$", out, re.M).group(1)

    def test_revoked_and_not(self):
        self.assertEqual(self.answer('issueraki="ff",serial="0b"'), ("NAK", "0"))
        self.assertEqual(self.answer('issueraki="ff",serial="0c"'), (None, "16"))

    def test_second_field_fails(self):
        # the real field comes last: a module that keeps the first one looks in the wrong directory
        self.assertEqual(self.answer('san="a",issueraki="aa",issueraki="ff",serial="0b"'), ("NAK", "0"))
        # no reading of these is revoked: only the rule "a second field fails" rejects them
        for certdata in ('issueraki="ff",issueraki="aa",serial="0c"', 'issueraki="ff",serial="0c",serial="0d"',
                         'issuer="/CN=a",issuer="/CN=b",serial="0c"', 'issueraki="",issueraki="ff",serial="0c"'):
            with self.subTest(certdata=certdata):
                self.assertEqual(self.answer(certdata), ("NAK", "0"))

    def test_no_issuer_id_fails(self):
        self.assertEqual(self.answer('serial="0c"'), ("NAK", "0"))
        self.assertEqual(self.answer('issueraki="",serial="0c"'), ("NAK", "0"))
        self.assertEqual(self.answer('issuer="",serial="0c"'), ("NAK", "0"))

    def test_issuer_without_issueraki_fails(self):
        # the issuer name does not find the revocation files of a certificate without an AKI
        self.assertEqual(self.answer('issuer="/CN=a",serial="0c"'), ("NAK", "0"))
        self.assertEqual(self.answer('issueraki="",issuer="/CN=a",serial="0c"'), ("NAK", "0"))

    def test_empty_value_counts_as_a_field(self):
        for certdata in ('issueraki=""', 'issuer=""', 'serial=""'):
            with self.subTest(certdata=certdata):
                self.assertEqual(self.answer(certdata), ("NAK", "0"))

    def test_no_serial_fails(self):
        self.assertEqual(self.answer('issueraki="ff",serial=""'), ("NAK", "0"))
        self.assertEqual(self.answer('issueraki="ff"'), ("NAK", "0"))
        self.assertEqual(self.answer('issuer="/CN=a"'), ("NAK", "0"))

    def test_two_san_fields(self):
        # the daemon writes one san field for each SAN value
        self.assertEqual(self.answer('san="a",san="b",issueraki="ff",serial="0c"'), (None, "16"))
        self.assertEqual(self.answer('san="a",san="b",issueraki="ff",serial="0b"'), ("NAK", "0"))

    def test_other_field_names(self):
        self.assertEqual(self.answer('Key_Id-2="x",issueraki="ff",serial="0c"'), (None, "16"))
        self.assertEqual(self.answer('Key_Id-2="x",issueraki="ff",serial="0b"'), ("NAK", "0"))

    def test_unreadable_certdata_fails(self):
        self.assertEqual(self.answer('issueraki="ff" serial="0c"'), ("NAK", "0"))

    def test_no_certificate_gets_no_result(self):
        self.assertEqual(self.answer('pskid="psknas"'), (None, "16"))
        self.assertEqual(self.answer('rpk="ab:cd"'), (None, "16"))

    def answer_in(self, basedir, certdata='issueraki="ff",serial="0b"'):
        """The result of one CRL request to the module with --basedir=basedir (None: no result)."""
        request = f"0 TACPLUS\n49 CRL\n43 {certdata}\n=\n"
        out = subprocess.run([PERL, "-I" + os.path.join(SOURCE, "mavis", "perl"), CRL_PL, "--basedir=" + basedir],
                             input=request, capture_output=True, text=True, timeout=30, check=True).stdout
        result = re.search(r"^6 (.*)$", out, re.M)
        return result.group(1) if result else None

    def test_basedir_that_does_not_exist_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(self.answer_in(os.path.join(tmp, "missing")), "NAK")

    def test_aki_path_that_is_a_file_fails(self):
        with tempfile.TemporaryDirectory() as basedir:
            open(os.path.join(basedir, "ff"), "w").close()
            self.assertEqual(self.answer_in(basedir), "NAK")

    @unittest.skipIf(os.geteuid() == 0, "root can search any directory")
    def test_basedir_without_search_access_fails(self):
        with tempfile.TemporaryDirectory() as basedir:
            os.makedirs(os.path.join(basedir, "ff"))
            os.chmod(basedir, 0o600)
            try:
                self.assertEqual(self.answer_in(basedir), "NAK")
            finally:
                os.chmod(basedir, 0o700)

    def test_lookup_needs_a_basedir(self):
        env = {k: v for k, v in os.environ.items() if k != "BASEDIR"}
        for args, extra in (([], {}), ([], {"BASEDIR": ""}), (["--basedir="], {"BASEDIR": "/nonexistent/crl"})):
            with self.subTest(args=args, env=extra):
                p = subprocess.run([PERL, "-I" + os.path.join(SOURCE, "mavis", "perl"), CRL_PL] + args, input="",
                                   capture_output=True, text=True, timeout=30, check=False, env=dict(env, **extra))
                self.assertNotEqual(p.returncode, 0)
                self.assertIn("Usage: ", p.stderr)

    def test_lookup_basedir_option_before_the_environment(self):
        # BASEDIR is a directory without the revocation file: with it, the certificate would get no result
        with tempfile.TemporaryDirectory() as basedir, tempfile.TemporaryDirectory() as other:
            os.makedirs(os.path.join(basedir, "ff"))
            open(os.path.join(basedir, "ff", "0b"), "w").close()
            request = '0 TACPLUS\n49 CRL\n43 issueraki="ff",serial="0b"\n=\n'
            out = subprocess.run([PERL, "-I" + os.path.join(SOURCE, "mavis", "perl"), CRL_PL, "--basedir=" + basedir],
                                 input=request, capture_output=True, text=True, timeout=30, check=True,
                                 env=dict(os.environ, BASEDIR=other)).stdout
        self.assertIn("\n6 NAK\n", "\n" + out)

    def test_lookup_takes_the_basedir_of_the_environment(self):
        with tempfile.TemporaryDirectory() as basedir:
            os.makedirs(os.path.join(basedir, "ff"))
            open(os.path.join(basedir, "ff", "0b"), "w").close()
            request = '0 TACPLUS\n49 CRL\n43 issueraki="ff",serial="0b"\n=\n'
            out = subprocess.run([PERL, "-I" + os.path.join(SOURCE, "mavis", "perl"), CRL_PL], input=request,
                                 capture_output=True, text=True, timeout=30, check=True,
                                 env=dict(os.environ, BASEDIR=basedir)).stdout
        self.assertIn("\n6 NAK\n", "\n" + out)


class EapTlsMavisHostPermit(EapTlsTestCase):
    """A device script that permits is no user lookup: a user that only MAVIS knows still gets an INFO request."""

    POLICY = ("\tradius.access log = authentication\n" + Stub.module(childs=(1, 1))
              + eap_policy(users="", device="\t\tscript { permit }\n") + "\tuser backend = mavis\n")

    def test_backend_user_after_a_host_permit(self):
        stub = Stub(self.daemon)
        stub.set(users=EAP_MAVIS_USERS)
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "mavis-user", cert=cert).handshake_reply()
        self.assertEqual(reply.code_name, "Access-Accept")
        self.assertEqual([r["type"] for r in stub.requests()], ["INFO"])


class EapTlsCrlBackendLatency(EapTlsTestCase):
    """crl backend = mavis: ${mavis.latency} has the time of the CRL answer, also when it is the only request."""

    POLICY = (Stub.module(childs=(1, 1), script='\t\tscript out { if ($$RESULT == "NAK") set $$TACTYPE = "INFO" }') + """
\tlog latencylog {
\t\tdestination = "$tmp/latency.log"
\t\tradius.access format = "latency=$${mavis.latency}\\n"
\t}
\tradius.access log = latencylog
""" + eap_policy(users=EAP_USERS) + "\tcrl backend = mavis\n")

    def latency(self, result):
        """The reply and the ${mavis.latency} of the login, with a CRL answer that the stub holds for 0.5 s."""
        stub = Stub(self.daemon)
        stub.set(result={"CRL": result}, hold_type="CRL")
        before = len(stub.requests(type="CRL"))
        path = os.path.join(self.daemon.tmp, "latency.log")
        offset = self.daemon.log_end("latency")

        def release():
            deadline = time.monotonic() + 10
            while len(stub.requests(type="CRL")) <= before and time.monotonic() < deadline:
                time.sleep(0.05)
            time.sleep(0.5)
            stub.release(stub.requests(type="CRL")[before]["n"])

        t = threading.Thread(target=release)
        t.start()
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert).handshake_reply()
        t.join()
        deadline = time.monotonic() + 5
        values = []
        while not values and time.monotonic() < deadline:
            if os.path.exists(path):
                with open(path) as f:
                    f.seek(offset)
                    values = [int(v) for v in re.findall(r"latency=(\d+)", f.read())]
            time.sleep(0.05)
        return reply.code_name, values

    def test_latency_of_the_crl_answer(self):
        reply, values = self.latency("ACK")
        self.assertEqual(reply, "Access-Accept")
        self.assertGreaterEqual(max(values, default=0), 400, values)

    def test_latency_of_an_answer_without_a_valid_result(self):
        reply, values = self.latency("NAK")  # the script out makes it an INFO answer: the CRL request gets no valid result
        self.assertEqual(reply, "Access-Reject")
        self.assertGreaterEqual(max(values, default=0), 400, values)


class EapTlsCrlBackendNoAnswer(EapTlsTestCase):
    """crl backend = mavis with a remote module that does not answer: the certificate does not pass."""

    USER_BACKEND = ""

    @classmethod
    def setUpClass(cls):
        cls.silent = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        cls.silent.bind(("127.0.0.1", 0))
        cls.POLICY = ("\tradius.access log = authentication\n"
                      "\tmavis module = remote {\n\t\ttimeout = 1\n\t\ttries = 2\n"
                      "\t\tserver { address = 127.0.0.1 port = " + str(cls.silent.getsockname()[1]) + " }\n\t}\n"
                      + eap_policy(users=EAP_USERS) + "\tcrl backend = mavis\n" + cls.USER_BACKEND)
        super().setUpClass()

    @classmethod
    def tearDownClass(cls):
        super().tearDownClass()
        cls.silent.close()

    def login(self, user, cert):
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, user, cert=cert)
        _, reply = peer.handshake_reply()
        return reply

    def test_configured_user_is_rejected(self):
        self.assertEqual(self.login("cert-user", self.client_cert).code_name, "Access-Reject")


class EapTlsCrlBackendNoAnswerMavisUser(EapTlsCrlBackendNoAnswer):
    """As EapTlsCrlBackendNoAnswer, with user backend = mavis: a back-end user without an answer is rejected, too."""

    USER_BACKEND = "\tuser backend = mavis\n"

    def test_backend_user_is_rejected(self):
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        self.assertEqual(self.login("mavis-user", cert).code_name, "Access-Reject")


class EapTlsCrlBackendMavisUser(EapTlsTestCase):
    """crl backend = mavis with user backend = mavis: the user that the INFO answer makes gets a CRL request.

    An OK answer to the INFO request does not let the certificate pass.
    """

    POLICY = EAP_MAVIS_POLICY + "\tcrl backend = mavis\n"

    def login(self, result):
        stub = Stub(self.daemon)
        stub.set(users=EAP_MAVIS_USERS, result=result)
        before = len(stub.requests())
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "mavis-user", cert=cert).handshake_reply()
        return reply, stub.requests()[before:]

    def test_ack_accepts(self):
        reply, reqs = self.login({"CRL": "ACK"})
        self.assertEqual(reply.code_name, "Access-Accept")
        self.assertEqual([r["type"] for r in reqs], ["INFO", "CRL"])
        self.assertIn("sha256=", reqs[1]["certdata"] or "")

    def test_fail_rejects(self):
        reply, reqs = self.login({"CRL": "NAK"})
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertEqual([r["type"] for r in reqs], ["INFO", "CRL"])

    def test_info_ack_alone_rejects(self):
        reply, reqs = self.login({"CRL": "NOTFOUND"})
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertEqual([r["type"] for r in reqs], ["INFO", "CRL"])

    def test_info_fail_rejects(self):
        reply, reqs = self.login({"INFO": "NAK", "CRL": "ACK"})
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertEqual([r["type"] for r in reqs], ["INFO"])


class EapTlsCrlBackendMavisUserNoCache(EapTlsTestCase):
    """crl backend = mavis, mavis cache timeout = 0: the CRL answer does not replace the user data of the INFO answer."""

    POLICY = (EAP_MAVIS_POLICY + "\tcrl backend = mavis\n\tmavis cache timeout = 0\n"
              '\tprofile eap-memberof {\n\t\tscript {\n\t\t\tif (memberof == "cn=blocked,dc=example") deny\n'
              '\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"\n\t\t\tpermit\n\t\t}\n\t}\n')

    def login(self, memberof):
        stub = Stub(self.daemon)
        stub.set(users={"mavis-user": {"profile": "{ profile = eap-memberof }", "memberof": [memberof]}}, result={"CRL": "ACK"})
        before = len(stub.requests())
        cert = self.ca.issue("mavis-user", "/CN=mavis-user")
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "mavis-user", cert=cert).handshake_reply()
        self.assertEqual([r["type"] for r in stub.requests()[before:]], ["INFO", "CRL"])
        return reply.code_name

    def test_memberof_of_the_info_answer_stays(self):
        self.assertEqual(self.login("cn=blocked,dc=example"), "Access-Reject")

    def test_other_memberof_accepts(self):
        self.assertEqual(self.login("cn=other,dc=example"), "Access-Accept")


EAP_MFA_USER = "\tuser mfa-user {\n\t\tmfa = yes\n\t\tprofile = eap-profile\n\t}\n"


class EapTlsMavisMfa(EapTlsTestCase):
    """mfa = yes: after the handshake, the daemon sends an MAVIS MFA request (no challenge inside EAP-TLS)."""

    POLICY = "\tradius.access log = authentication\n" + Stub.module(childs=(1, 1)) + eap_policy(users=EAP_MFA_USER)

    def login(self, result):
        stub = Stub(self.daemon)
        stub.set(result={"MFA": result})
        before = len(stub.requests())
        cert = self.ca.issue("mfa-user", "/CN=mfa-user")
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "mfa-user", cert=cert).handshake_reply()
        return reply, [r["type"] for r in stub.requests()[before:]]

    def test_ack_accepts(self):
        reply, types = self.login("ACK")
        self.assertEqual(reply.code_name, "Access-Accept")
        self.assertEqual(types, ["MFA"])

    def test_other_answers_reject(self):
        for result in ("NAK", "NOTFOUND", "ERROR"):
            with self.subTest(result=result):
                reply, types = self.login(result)
                self.assertEqual(reply.code_name, "Access-Reject")
                self.assertEqual(types, ["MFA"])


class EapTlsCrlBackendMfa(EapTlsTestCase):
    """crl backend = mavis and mfa = yes: the certificate check comes first; only an OK answer to it lets the MFA request go."""

    POLICY = EapTlsMavisMfa.POLICY + "\tcrl backend = mavis\n"

    def login(self, crl, mfa="ACK"):
        stub = Stub(self.daemon)
        stub.set(result={"CRL": crl, "MFA": mfa})
        before = len(stub.requests())
        cert = self.ca.issue("mfa-user", "/CN=mfa-user")
        _, reply = EapTlsPeer(self.radius("radsecret"), self.ca, "mfa-user", cert=cert).handshake_reply()
        return reply, [r["type"] for r in stub.requests()[before:]]

    def test_ack_and_mfa_ack_accept(self):
        reply, types = self.login("ACK")
        self.assertEqual(reply.code_name, "Access-Accept")
        self.assertEqual(types, ["CRL", "MFA"])

    def test_mfa_nak_rejects(self):
        reply, types = self.login("ACK", mfa="NAK")
        self.assertEqual(reply.code_name, "Access-Reject")
        self.assertEqual(types, ["CRL", "MFA"])

    def test_certificate_refused_before_mfa(self):
        for result in ("NAK", "NOTFOUND", "ERROR", "DOWN"):
            with self.subTest(result=result):
                reply, types = self.login(result)
                self.assertEqual(reply.code_name, "Access-Reject")
                self.assertEqual(types, ["CRL"])


class DemoCA:
    """The root of the shipped sample/democa CA, with the context() interface of tactest.tls.CA."""

    def __init__(self, directory):
        self.cert = os.path.join(directory, "root.crt")

    context = tls.CA.context   # it needs only self.cert


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
class EapSample(DaemonTestCase):
    """sample/tac_plus-ng-eap.cfg with sample/democa: a UDP EAP-TLS handshake as client.demo.local.

    The demo CA is made by the sample's own Makefile in a scratch directory
    (four RSA keys and five certificates, well under a second). The client
    presents client-chain.pem, which carries the intermediate certificate
    the server needs to build the chain to ca-file = root.crt.
    """

    UDP = True
    UDP_OPTIONS = "aaa.protocol = radius.udp"   # as in the sample

    @classmethod
    def democa_edits(cls):
        """The sample's $CONFDIR/democa paths, pointing at the demo CA of this class."""
        return [
            ("\t\tcert-file = $CONFDIR/democa/server-chain.pem",
             '\t\tcert-file = "%s"' % os.path.join(cls.demo, "server-chain.pem")),
            ("\t\tkey-file = $CONFDIR/democa/server.key",
             '\t\tkey-file = "%s"' % os.path.join(cls.demo, "server.key")),
            ("\t\tca-file = $CONFDIR/democa/root.crt",
             '\t\tca-file = "%s"' % os.path.join(cls.demo, "root.crt")),
            ("\ttls cert-file = $CONFDIR/democa/server-chain.pem",
             '\ttls cert-file = "%s"' % os.path.join(cls.demo, "server-chain.pem")),
            ("\ttls key-file = $CONFDIR/democa/server.key",
             '\ttls key-file = "%s"' % os.path.join(cls.demo, "server.key")),
            ("\ttls ca-file = $CONFDIR/democa/root.crt",
             '\ttls ca-file = "%s"' % os.path.join(cls.demo, "root.crt")),
        ]

    @classmethod
    def make_command(cls):
        """GNU make: MAKE from the environment, else gmake, else make.

        sample/democa/Makefile uses GNU make features (% pattern rules and
        $(word 2,$^)); BSD make cannot build it, so skip instead of failing.
        """
        make = os.environ.get("MAKE")
        if make:
            cmd = shlex.split(make)
        else:
            found = shutil.which("gmake") or shutil.which("make")
            if not found:
                raise unittest.SkipTest("no make to build sample/democa")
            cmd = [found]
        version = subprocess.run(cmd + ["--version"], stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, timeout=30)
        if version.returncode or b"GNU Make" not in version.stdout:
            raise unittest.SkipTest("sample/democa needs GNU make")
        return cmd

    @classmethod
    def setUpClass(cls):
        make = cls.make_command()
        cls.demo = scratch_dir("eap-sample-democa")
        try:
            for name in ("Makefile", "root.cnf", "intermediate.cnf", "server.cnf", "client.cnf"):
                shutil.copy(os.path.join(SOURCE, "tac_plus-ng", "sample", "democa", name), cls.demo)
            p = subprocess.run(make + ["-C", cls.demo, "-j1", "all"], stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, timeout=120)
            if p.returncode:
                # A broken recipe must fail this class, not silently skip it:
                # the skip decorators above only cover missing tools.
                raise AssertionError("sample/democa failed:\n%s" % p.stdout.decode("utf-8", "replace"))
            cls.TEMPLATE = sample.template("sample/tac_plus-ng-eap.cfg", [
                ("\tlisten { port = 1812 protocol = UDP aaa.protocol = radius.udp }\n"
                 "\tlisten { port = 1813 protocol = UDP aaa.protocol = radius.udp flag = accounting }\n",
                 "\tlisten { address = $address port = $port }\n$spawnd"),
                ("include = $CONFDIR/radius-dict.cfg", 'include = "%s"' % DICTIONARY),
                ("\tdevice world {\n\t\taddress = ::/0\n\t\tradius.key = demo",
                 "\tdevice world {\n\t\taddress = ::/0\n\t\tkey = tactest\n\t\tradius.key = demo"),
            ] + cls.democa_edits())
            super().setUpClass()
        except Exception:
            shutil.rmtree(cls.demo, ignore_errors=True)
            raise

    @classmethod
    def tearDownClass(cls):
        try:
            super().tearDownClass()
        finally:
            if not cls._failed and not os.environ.get("TACTEST_KEEP"):
                shutil.rmtree(cls.demo, ignore_errors=True)

    def test_client_demo_local_handshake(self):
        client = (os.path.join(self.demo, "client-chain.pem"), os.path.join(self.demo, "client.key"))
        peer = EapTlsPeer(self.radius("demo"), DemoCA(self.demo), "client.demo.local",
                          cert=client, server_hostname="server.demo.local")
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)
        self.assertEqual(peer.last_reply.get(radius.USER_NAME), [b"client.demo.local"])
        self.assertEqual(cisco_avpairs(peer.last_reply), [b"shell:priv-lvl=15"])


# EAP-MD5 (RFC 3748 5.4): the response is MD5(identifier || password || challenge).
EAP_TYPE_MD5 = 4
EAP_MD5_LEN = 16
CALLING_STATION_ID = 31
MAB_MAC = "00:11:22:33:44:55"
MAB_USER = "001122334455"

EAP_MD5_USERS = """
\tprofile eap-deny {
\t\tscript { deny }
\t}
\tuser md5-user {
\t\tpassword chap = clear md5-secret
\t\tprofile = eap-profile
\t}
\tuser login-only-user {
\t\tpassword login = clear md5-secret
\t\tprofile = eap-profile
\t}
\tuser crypt-user {
\t\tpassword chap = crypt $$1$$abcdefgh$$7sAZnSr.AsCw4zN0LOFZC0
\t\tprofile = eap-profile
\t}
\tuser deny-user {
\t\tpassword chap = clear md5-secret
\t\tprofile = eap-deny
\t}
\tuser mfa-user {
\t\tpassword chap = clear md5-secret
\t\tmfa = yes
\t\tprofile = eap-profile
\t}
\tuser fallback-user {
\t\tfallback-only
\t\tpassword chap = clear md5-secret
\t\tprofile = eap-profile
\t}
\tendpoint %s {
\t\tprofile {
\t\t\tscript {
\t\t\t\tset radius[Tunnel-Private-Group-ID] = "25"
\t\t\t\tpermit
\t\t\t}
\t\t}
\t}
""" % MAB_MAC


def eap_md5_policy(methods="md5", extra="", device="", users=EAP_MD5_USERS):
    """An EAP realm without certificates; methods is the eap-method list."""
    return """
\tradius.access log = authentication
\tinclude = "%s"
\teap {
\t\teap-method = %s
%s\t}
\tdevice radius-nas {
\t\taddress = 127.0.0.6
\t\tkey = tactest
\t\tradius.key = radsecret
%s\t}
\tprofile eap-profile {
\t\tscript {
\t\t\tset radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
\t\t\tpermit
\t\t}
\t}
%s""" % (DICTIONARY, methods, extra, device, users)


def eap_md5_digest(identifier, password, challenge):
    return hashlib.md5(bytes([identifier]) + password + challenge).digest()


def eap_md5_value(identifier, password, challenge):
    """The Type-Data of an EAP-Response/MD5-Challenge: Value-Size, Value."""
    return bytes([EAP_MD5_LEN]) + eap_md5_digest(identifier, password, challenge)


class EapMd5Peer:
    """A RADIUS client that speaks EAP-MD5; the replies are not interpreted."""

    def __init__(self, case, client, identity, calling_station=None):
        self.case = case
        self.client = client
        self.identity = identity
        self.calling_station = calling_station
        self.state = None

    def request(self, eap, state=None):
        attrs = [(radius.USER_NAME, self.identity.encode())] + radius.eap_attributes(eap)
        state = self.state if state is None else state
        if state:
            attrs.append((radius.STATE, state))
        if self.calling_station:
            attrs.append((CALLING_STATION_ID, self.calling_station.encode()))
        return radius.Packet(radius.ACCESS_REQUEST, attributes=attrs)

    def send(self, eap, state=None):
        reply = self.case.exchange_checked(self.client, self.request(eap, state))
        if reply.get(radius.STATE):
            self.state = reply.get(radius.STATE)[0]
        return reply

    def identity_response(self, identifier=1):
        return self.send(radius.eap_packet(radius.EAP_RESPONSE, identifier,
                                           radius.EAP_TYPE_IDENTITY, self.identity.encode()))

    def nak(self, identifier, *types):
        return self.send(radius.eap_packet(radius.EAP_RESPONSE, identifier,
                                           radius.EAP_TYPE_NAK, bytes(types)))

    def md5_response(self, identifier, data):
        return self.send(radius.eap_packet(radius.EAP_RESPONSE, identifier, EAP_TYPE_MD5, data))

    def challenge(self, reply):
        """(identifier, challenge) of an Access-Challenge with an EAP-Request/MD5-Challenge."""
        self.case.assertEqual(reply.code_name, "Access-Challenge", reply)
        eap = radius.eap_from_reply(reply)
        code, identifier, length = struct.unpack("!BBH", eap[:4])
        self.case.assertEqual((code, length), (radius.EAP_REQUEST, len(eap)), eap)
        self.case.assertEqual(eap[4], EAP_TYPE_MD5, eap)
        self.case.assertEqual(eap[5], EAP_MD5_LEN, eap)
        self.case.assertEqual(len(eap), 6 + EAP_MD5_LEN, eap)
        return identifier, eap[6:]

    def login(self, password, data=None):
        """Identity, MD5-Challenge, MD5 response: (identifier, challenge, final reply)."""
        identifier, challenge = self.challenge(self.identity_response())
        if data is None:
            data = eap_md5_value(identifier, password.encode(), challenge)
        return identifier, challenge, self.md5_response(identifier, data)


@unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
@needs_loopback_net
class EapMd5TestCase(DaemonTestCase):
    """An EAP realm with EAP-MD5 only: no certificates."""

    UDP = True
    POLICY = eap_md5_policy()

    @classmethod
    def setUpClass(cls):
        cls.CONFIG = cls.POLICY
        super().setUpClass()

    def radius(self, secret, **kw):
        kw.setdefault("source", "127.0.0.6")
        return super().radius(secret, **kw)

    exchange_checked = EapTlsTestCase.exchange_checked

    def peer(self, identity="md5-user", calling_station=None):
        return EapMd5Peer(self, self.radius("radsecret"), identity, calling_station)

    def assert_eap_code(self, reply, radius_code, eap_code, identifier):
        self.assertEqual(reply.code_name, radius_code, reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)), (eap_code, identifier, 4))

    def assert_accept(self, reply, identifier):
        self.assert_eap_code(reply, "Access-Accept", radius.EAP_SUCCESS, identifier)

    def assert_reject(self, reply, identifier):
        self.assert_eap_code(reply, "Access-Reject", radius.EAP_FAILURE, identifier)


class EapMd5Login(EapMd5TestCase):
    """EAP-MD5 against the clear-text "password chap" of a local user."""

    def test_right_password_gets_accept_with_profile(self):
        identifier, challenge, reply = self.peer().login("md5-secret")
        self.assert_accept(reply, identifier)
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])
        self.assertEqual(reply.get(radius.USER_NAME), [b"md5-user"])
        # EAP-MD5 derives no keys (RFC 3748 7.2.1).
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_RECV_KEY), [])
        self.assertEqual(mppe_vsa_values(reply, MS_MPPE_SEND_KEY), [])

    def test_wrong_password_gets_reject(self):
        peer = self.peer()
        identifier, challenge, reply = peer.login("wrong")
        self.assert_reject(reply, identifier)
        self.assertEqual(cisco_avpairs(reply), [])
        # the right response on the failed State does not start a second try
        reply = peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge))
        self.assertEqual(reply.code_name, "Access-Reject", reply)

    def test_retransmitted_response_gets_cached_accept(self):
        peer = self.peer()
        identifier, challenge, reply = peer.login("md5-secret")
        self.assert_accept(reply, identifier)
        reply = peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge))
        self.assert_accept(reply, identifier)
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])

    def test_other_response_after_success_keeps_the_cached_accept(self):
        """After EAP-Success, other content on the State gets EAP-Failure; the retransmission still gets the full Accept."""
        peer = self.peer()
        identifier, challenge, reply = peer.login("md5-secret")
        self.assert_accept(reply, identifier)
        # the right value with a Name is other content: the conversation is over, so it gets EAP-Failure
        good = eap_md5_value(identifier, b"md5-secret", challenge)
        self.assert_reject(peer.md5_response(identifier, good + b"md5-user"), identifier)
        self.assert_reject(peer.md5_response(identifier, eap_md5_value(identifier, b"wrong", challenge)), identifier)
        reply = peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge))
        self.assert_accept(reply, identifier)
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])
        self.assertEqual(reply.get(radius.USER_NAME), [b"md5-user"])

    def test_new_challenge_for_each_conversation(self):
        challenges = {self.peer().challenge(self.peer().identity_response())[1] for _ in range(4)}
        self.assertEqual(len(challenges), 4, challenges)

    def test_malformed_response_gets_reject(self):
        digest = bytes(EAP_MD5_LEN)
        for data in (b"", bytes([0]), bytes([EAP_MD5_LEN]), bytes([EAP_MD5_LEN]) + digest[:15],
                     bytes([15]) + digest[:15], bytes([17]) + digest + b"x", bytes([255]) + digest):
            with self.subTest(data=data):
                identifier, challenge, reply = self.peer().login("md5-secret", data=data)
                self.assert_reject(reply, identifier)

    def test_response_with_name_is_checked(self):
        """RFC 3748 5.4: a Name after the Value is allowed and not part of the digest."""
        peer = self.peer()
        identifier, challenge = peer.challenge(peer.identity_response())
        reply = peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge) + b"md5-user")
        self.assert_accept(reply, identifier)

    def test_response_with_other_identifier_gets_reject(self):
        peer = self.peer()
        identifier, challenge = peer.challenge(peer.identity_response())
        other = (identifier + 1) & 0xff
        reply = peer.md5_response(other, eap_md5_value(other, b"md5-secret", challenge))
        self.assertEqual(reply.code_name, "Access-Reject", reply)

    def test_user_without_clear_chap_password_gets_reject(self):
        for user in ("login-only-user", "crypt-user", "no-such-user"):
            with self.subTest(user=user):
                identifier, challenge, reply = self.peer(user).login("md5-secret")
                self.assert_reject(reply, identifier)

    def test_profile_deny_gets_reject(self):
        identifier, challenge, reply = self.peer("deny-user").login("md5-secret")
        self.assert_reject(reply, identifier)

    def test_fallback_only_user_gets_reject_and_one_log_line(self):
        """Without a back-end failure, a fallback-only user is denied, and the deny is in the access log."""
        identifier, challenge, reply = self.peer("fallback-user").login("md5-secret")
        self.assert_reject(reply, identifier)
        time.sleep(0.5)
        log = self.wait_log("authentication", "fallback-user")
        self.assertEqual(len([line for line in log.splitlines() if "\tfallback-user\t" in line]), 1, log)

    def test_mfa_user_without_mfa_backend_gets_reject(self):
        identifier, challenge, reply = self.peer("mfa-user").login("md5-secret")
        self.assert_reject(reply, identifier)

    def test_tls_response_gets_reject(self):
        peer = self.peer()
        identifier, challenge = peer.challenge(peer.identity_response())
        reply = peer.send(radius.eap_tls_packet(radius.EAP_RESPONSE, identifier, 0, b"\x16\x03\x01"))
        self.assert_reject(reply, identifier)


class EapMd5Nak(EapInitialDuplicateHelpers, EapMd5TestCase):
    """RFC 3748 5.3.1: a Nak to the MD5-Challenge or as the first request."""

    def test_nak_md5_to_md5_challenge_gets_failure(self):
        """The MD5-Challenge took MD5 from the list: a Nak(MD5) gets EAP-Failure, no new challenge."""
        peer = self.peer()
        identifier, challenge = peer.challenge(peer.identity_response())
        self.assert_reject(peer.nak(identifier, EAP_TYPE_MD5), identifier)

    def test_nak_unsupported_method_gets_failure(self):
        for types in ((radius.EAP_TYPE_TLS,), (26,), (0,)):
            with self.subTest(types=types):
                peer = self.peer()
                identifier, challenge = peer.challenge(peer.identity_response())
                self.assert_reject(peer.nak(identifier, *types), identifier)

    def test_nak_without_state_gets_identity_request(self):
        peer = self.peer()
        reply = peer.nak(1, EAP_TYPE_MD5)
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        eap = radius.eap_from_reply(reply)
        self.assertEqual((eap[0], eap[4]), (radius.EAP_REQUEST, radius.EAP_TYPE_IDENTITY), eap)
        identifier, challenge = peer.challenge(peer.identity_response(eap[1]))
        reply = peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge))
        self.assert_accept(reply, identifier)

    def test_nak_without_state_proposing_tls_gets_failure(self):
        self.assert_reject(self.peer().nak(5, radius.EAP_TYPE_TLS), 5)

    def test_retransmitted_nak_without_state_gets_the_same_identity_request(self):
        """RFC 5080 2.2.2: the NAS resends the first Access-Request when its reply is lost."""
        peer = self.peer()
        request = peer.request(radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_NAK,
                                                 bytes([EAP_TYPE_MD5])))
        replies = self.send_identical(peer.client, request)
        for reply in replies:
            self.assertEqual(reply.code_name, "Access-Challenge", reply)
        eap1, eap2 = (radius.eap_from_reply(r) for r in replies)
        self.assertEqual((eap1[0], eap1[4]), (radius.EAP_REQUEST, radius.EAP_TYPE_IDENTITY), eap1)
        self.assertEqual(eap2, eap1, "the retransmission got another EAP-Request")
        self.assertEqual(replies[0].get(radius.STATE), replies[1].get(radius.STATE))


EAP_MD5_DEVICE_DENY_POLICY = eap_md5_policy(extra="\t\tmab-eap = yes\n", device="\t\tscript { deny }\n")


class EapMd5DeviceDeny(EapMd5TestCase):
    """A device script deny: an Access-Reject with EAP-Failure, on the user and the MAB path."""

    POLICY = EAP_MD5_DEVICE_DENY_POLICY

    def test_user_login_gets_eap_failure(self):
        identifier, challenge, reply = self.peer().login("md5-secret")
        self.assert_reject(reply, identifier)

    def test_mab_login_gets_eap_failure(self):
        identifier, challenge, reply = self.peer(MAB_USER, MAB_MAC).login(MAB_USER)
        self.assert_reject(reply, identifier)
        # the worker is still alive and answers the next login
        identifier, challenge, reply = self.peer().login("md5-secret")
        self.assert_reject(reply, identifier)


class EapMd5Mab(EapMd5TestCase):
    """mab-eap = yes: a MAC address as identity and password authenticates the endpoint."""

    POLICY = eap_md5_policy(extra="\t\tmab-eap = yes\n")

    def test_mab_login_gets_endpoint_profile(self):
        identifier, challenge, reply = self.peer(MAB_USER, MAB_MAC).login(MAB_USER)
        self.assert_accept(reply, identifier)
        self.assertEqual(reply.get(81), [b"25"], reply)  # Tunnel-Private-Group-ID

    def test_mab_wrong_password_gets_reject(self):
        identifier, challenge, reply = self.peer(MAB_USER, MAB_MAC).login("wrong")
        self.assert_reject(reply, identifier)

    def test_user_login_still_works(self):
        identifier, challenge, reply = self.peer().login("md5-secret")
        self.assert_accept(reply, identifier)


class EapMd5MabBackendAclError(EapMd5TestCase):
    """mab-eap and a match error in the MAVIS backend ACL: Access-Reject, also for the retransmitted request."""

    POLICY = Stub.module(childs=(1, 1)) + eap_md5_policy(extra="\t\tmab-eap = yes\n") + """
\tacl check {
\t\tif (radius[Called-Station-Id] =~ /^(a+)+$$/) permit
\t}
\tmavis backend acl = check
"""

    def test_reject_and_retransmission(self):
        Stub(self.daemon).set(users={})
        peer = self.peer(MAB_USER, MAB_MAC)
        plain_request = peer.request

        def request(eap, state=None):
            packet = plain_request(eap, state)
            # Called-Station-Id: the regex stops with a match error (match limit)
            packet.attributes.append((30, b"a" * 40 + b"!"))
            return packet
        peer.request = request
        identifier, challenge = peer.challenge(peer.identity_response())
        data = eap_md5_value(identifier, MAB_USER.encode(), challenge)
        for _ in range(2):
            reply = peer.md5_response(identifier, data)
            self.assert_reject(reply, identifier)
            self.assertEqual(reply.get(81), [], "the endpoint profile goes with the Access-Reject")


class EapMd5MabEndpointBackend(EapMd5TestCase):
    """mab-eap and "endpoint backend = mavis" without a user back-end: the back-end decides on the endpoint."""

    POLICY = Stub.module(childs=(1, 1)) + eap_md5_policy(extra="\t\tmab-eap = yes\n", users="") + """
\tendpoint backend = mavis
\truleset {
\t\trule { script { permit } }
\t}
"""

    def test_backend_ack_accepts(self):
        stub = Stub(self.daemon)
        stub.set(result={"MAB": "ACK"})
        identifier, challenge, reply = self.peer("0011223344aa", "00:11:22:33:44:aa").login("0011223344aa")
        self.assert_accept(reply, identifier)
        self.assertEqual([e["type"] for e in stub.requests(user="0011223344aa")], ["MAB"])

    def test_backend_nak_rejects(self):
        stub = Stub(self.daemon)
        stub.set(result={"MAB": "NAK"})
        identifier, challenge, reply = self.peer("0011223344bb", "00:11:22:33:44:bb").login("0011223344bb")
        self.assert_reject(reply, identifier)
        self.assertEqual([e["type"] for e in stub.requests(user="0011223344bb")], ["MAB"])


EAP_MD5_MAVIS_USERS = {"mavis-user": {"password": "md5-secret", "profile": "{ profile = eap-profile }"}}


class EapMd5MavisUser(EapMd5TestCase):
    """A user that only the MAVIS back-end knows: the back-end checks the CHAP response."""

    POLICY = Stub.module(childs=(1, 1)) + eap_md5_policy(users="") + "\tuser backend = mavis\n\tchap backend = mavis\n"

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users=EAP_MD5_MAVIS_USERS)

    def test_right_password_gets_accept(self):
        identifier, challenge, reply = self.peer("mavis-user").login("md5-secret")
        self.assert_accept(reply, identifier)
        self.assertEqual(cisco_avpairs(reply), [b"shell:priv-lvl=15"])

    def test_wrong_password_gets_reject(self):
        identifier, challenge, reply = self.peer("mavis-user").login("wrong")
        self.assert_reject(reply, identifier)


class EapMd5MavisPending(EapMd5TestCase):
    """The MD5 response again, in a new Access-Request, while the MAVIS answer is open: only the first request gets a reply."""

    POLICY = EapMd5MavisUser.POLICY
    replies = EapTlsMavisPending.replies

    def test_new_radius_identifier_while_pending(self):
        stub = Stub(self.daemon)
        stub.set(users=EAP_MD5_MAVIS_USERS, hold_type="CHAP")
        peer = self.peer("mavis-user")
        identifier, challenge = peer.challenge(peer.identity_response())
        eap = radius.eap_packet(radius.EAP_RESPONSE, identifier, EAP_TYPE_MD5,
                                eap_md5_value(identifier, b"md5-secret", challenge))
        c = peer.client
        # each Packet has a new RADIUS identifier and authenticator, as from a NAS that gave up on the first one
        c.send_raw(peer.request(eap).encode(c.secret, message_authenticator=True))
        deadline = time.monotonic() + 10
        while not stub.requests(type="CHAP") and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertTrue(stub.requests(type="CHAP"))
        c.send_raw(peer.request(eap).encode(c.secret, message_authenticator=True))
        self.assertEqual(self.replies(c, 1.5), [], "a second request got a reply while the MAVIS answer was open")
        stub.release(1000)
        self.assertEqual(self.replies(c, 3), ["Access-Accept"])
        self.assertEqual(len(stub.requests(type="CHAP")), 1, stub.requests())


class EapMd5MavisMfa(EapMd5TestCase):
    """mfa = yes: after the password check, the daemon sends an MAVIS MFA request."""

    POLICY = Stub.module(childs=(1, 1)) + eap_md5_policy()

    def login(self, result, password="md5-secret"):
        stub = Stub(self.daemon)
        stub.set(result={"MFA": result})
        before = len(stub.requests())
        identifier, challenge, reply = self.peer("mfa-user").login(password)
        return identifier, reply, [r["type"] for r in stub.requests()[before:]]

    def test_ack_accepts(self):
        identifier, reply, types = self.login("ACK")
        self.assert_accept(reply, identifier)
        self.assertEqual(types, ["MFA"])

    def test_other_answers_reject(self):
        for result in ("NAK", "NOTFOUND", "ERROR"):
            with self.subTest(result=result):
                identifier, reply, types = self.login(result)
                self.assert_reject(reply, identifier)
                self.assertEqual(types, ["MFA"])

    def test_wrong_password_sends_no_mfa_request(self):
        identifier, reply, types = self.login("ACK", password="wrong")
        self.assert_reject(reply, identifier)
        self.assertEqual(types, [])


EAP_TLS_MD5_POLICY = eap_policy(users=EAP_USERS + """
\tuser md5-user {
\t\tpassword chap = clear md5-secret
\t\tprofile = eap-profile
\t}
""").replace("eap-method = tls", "eap-method = tls,md5")


class EapTlsAndMd5(EapInitialDuplicateHelpers, EapTlsTestCase):
    """eap-method = tls,md5: TLS first, MD5 after a Nak."""

    POLICY = EAP_TLS_MD5_POLICY

    def md5_peer(self):
        return EapMd5Peer(self, self.radius("radsecret"), "md5-user")

    def assert_failure(self, reply, identifier):
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))

    def md5_login(self, peer, identifier, challenge):
        reply = peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge))
        self.assertEqual(reply.code_name, "Access-Accept", reply)

    def test_tls_login(self):
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert)
        peer.handshake()
        self.assertEqual(peer.last_reply.code_name, "Access-Accept", peer.last_reply)

    def test_nak_md5_to_tls_start_gets_md5_login(self):
        peer = self.md5_peer()
        eap = radius.eap_from_reply(peer.identity_response())
        self.assertEqual(eap[4], radius.EAP_TYPE_TLS, eap)
        identifier, challenge = peer.challenge(peer.nak(eap[1], EAP_TYPE_MD5))
        self.md5_login(peer, identifier, challenge)

    def test_nak_without_state_gets_md5_login(self):
        peer = self.md5_peer()
        eap = radius.eap_from_reply(peer.nak(1, EAP_TYPE_MD5))
        self.assertEqual(eap[4], radius.EAP_TYPE_IDENTITY, eap)
        reply = peer.identity_response(eap[1])
        # the session keeps the Nak: the Identity response gets the MD5-Challenge, no second Nak
        self.assertEqual(radius.eap_from_reply(reply)[4], EAP_TYPE_MD5, reply)
        identifier, challenge = peer.challenge(reply)
        # a retransmitted Identity response gets the same MD5-Challenge from the reply cache
        again = peer.identity_response(eap[1])
        self.assertEqual(peer.challenge(again), (identifier, challenge))
        self.assertEqual(again.get(radius.STATE), reply.get(radius.STATE))
        self.assertTrue(reply.get(radius.STATE), reply)
        self.md5_login(peer, identifier, challenge)

    def test_nak_without_state_takes_the_first_client_method(self):
        """The first method of the Nak that the server has wins, not the server order."""
        peer = self.md5_peer()
        eap = self.assert_identity_request(peer.nak(1, EAP_TYPE_MD5, radius.EAP_TYPE_TLS))
        identifier, challenge = peer.challenge(peer.identity_response(eap[1]))
        self.md5_login(peer, identifier, challenge)
        self.assert_tls_start(self.md5_peer().nak(1, radius.EAP_TYPE_TLS, EAP_TYPE_MD5))
        # unknown types before the known ones are skipped
        peer = self.md5_peer()
        eap = self.assert_identity_request(peer.nak(1, 26, 99, EAP_TYPE_MD5, radius.EAP_TYPE_TLS))
        identifier, challenge = peer.challenge(peer.identity_response(eap[1]))
        self.md5_login(peer, identifier, challenge)
        # a Nak with more than 255 types
        self.assert_identity_request(self.md5_peer().nak(1, *([26] * 300 + [EAP_TYPE_MD5])))

    def test_nak_md5_and_tls_without_state_keeps_tls_for_a_later_nak(self):
        """The Nak moved MD5 to the front and kept TLS: a Nak(TLS) to the MD5-Challenge gets TLS."""
        peer = EapMd5Peer(self, self.radius("radsecret"), "cert-user")
        eap = self.assert_identity_request(peer.nak(1, EAP_TYPE_MD5, radius.EAP_TYPE_TLS))
        identifier, challenge = peer.challenge(peer.identity_response(eap[1]))
        eap = self.assert_tls_start(peer.nak(identifier, radius.EAP_TYPE_TLS))
        self.complete_handshake(peer.client, peer.state, eap[1])

    def test_nak_tls_to_the_identity_request_of_a_nak_md5_gets_tls(self):
        """A Nak(MD5) without State does not offer MD5 yet: a Nak(TLS) to its Identity request gets TLS."""
        peer = EapMd5Peer(self, self.radius("radsecret"), "cert-user")
        eap = self.assert_identity_request(peer.nak(1, EAP_TYPE_MD5))
        first = peer.nak(eap[1], radius.EAP_TYPE_TLS)
        # a retransmitted Nak(TLS) gets the same TLS Start from the reply cache
        again = peer.nak(eap[1], radius.EAP_TYPE_TLS)
        self.assertEqual(radius.eap_from_reply(again), radius.eap_from_reply(first))
        self.assertEqual(again.get(radius.STATE), first.get(radius.STATE))
        eap = self.assert_tls_start(again)
        self.complete_handshake(peer.client, peer.state, eap[1])

    def test_nak_after_a_failed_request_fails(self):
        """A malformed request ends the session: a Nak(MD5), with MD5 still in the list, gets EAP-Failure."""
        peer = self.md5_peer()
        eap = self.assert_tls_start(peer.identity_response())
        malformed = struct.pack("!BBH", radius.EAP_RESPONSE, eap[1], 3) + bytes([radius.EAP_TYPE_TLS, 0])
        self.assert_failure(peer.send(malformed), eap[1])
        self.assert_failure(peer.nak(eap[1], EAP_TYPE_MD5), eap[1])

    def test_retransmitted_nak_gets_the_same_challenge(self):
        """The reply cache answers the same Nak again: the retransmission is not a second Nak."""
        peer = self.md5_peer()
        start = peer.identity_response()
        eap = self.assert_tls_start(start)
        self.assertTrue(start.get(radius.STATE), start)
        first = peer.nak(eap[1], EAP_TYPE_MD5)
        again = peer.nak(eap[1], EAP_TYPE_MD5)
        self.assertEqual(peer.challenge(again), peer.challenge(first))
        self.assertEqual(first.get(radius.STATE), start.get(radius.STATE))
        self.assertEqual(again.get(radius.STATE), start.get(radius.STATE))
        identifier, challenge = peer.challenge(first)
        self.md5_login(peer, identifier, challenge)

    def test_nak_tls_and_md5_to_tls_start_gets_md5_login(self):
        """The TLS Start took TLS from the list: Nak(TLS, MD5) gets the MD5-Challenge, not a second TLS Start."""
        peer = self.md5_peer()
        eap = self.assert_tls_start(peer.identity_response())
        identifier, challenge = peer.challenge(peer.nak(eap[1], radius.EAP_TYPE_TLS, EAP_TYPE_MD5))
        self.md5_login(peer, identifier, challenge)

    def test_nak_tls_to_tls_start_gets_failure(self):
        """The failure ends the session: a later Nak(MD5) fails too, though MD5 was never offered."""
        peer = self.md5_peer()
        eap = self.assert_tls_start(peer.identity_response())
        self.assert_failure(peer.nak(eap[1], radius.EAP_TYPE_TLS), eap[1])
        self.assert_failure(peer.nak(eap[1], EAP_TYPE_MD5), eap[1])

    def test_nak_without_state_advances_the_identifier(self):
        """RFC 3748 4.1: the reply to a Nak without State has the next identifier."""
        for identifier in (7, 255):
            with self.subTest(identifier=identifier):
                peer = self.md5_peer()
                eap = self.assert_tls_start(peer.nak(identifier, radius.EAP_TYPE_TLS))
                self.assertEqual(eap[1], (identifier + 1) & 0xff, eap)
                # the TLS Start took TLS from the list: a second Nak(TLS) fails
                self.assert_failure(peer.nak(eap[1], radius.EAP_TYPE_TLS), eap[1])
                eap = self.assert_identity_request(self.md5_peer().nak(identifier, EAP_TYPE_MD5))
                self.assertEqual(eap[1], (identifier + 1) & 0xff, eap)

    def test_repeated_nak_md5_gets_failure(self):
        """The MD5-Challenge took MD5 from the list: a second Nak(MD5) gets no new challenge."""
        peer = self.md5_peer()
        eap = self.assert_tls_start(peer.identity_response())
        identifier, challenge = peer.challenge(peer.nak(eap[1], EAP_TYPE_MD5))
        self.assert_failure(peer.nak(identifier, EAP_TYPE_MD5), identifier)

    def test_client_hello_to_md5_challenge_gets_failure(self):
        """The MD5-Challenge ends TLS for the session: a ClientHello to it gets EAP-Failure, not a ServerHello."""
        peer = self.md5_peer()
        eap = self.assert_tls_start(peer.identity_response())
        identifier, challenge = peer.challenge(peer.nak(eap[1], EAP_TYPE_MD5))
        hello = client_hello(EapTlsPeer(peer.client, self.ca, "md5-user", cert=self.client_cert))
        self.assert_failure(peer.send(radius.eap_tls_packet(radius.EAP_RESPONSE, identifier, 0, hello)), identifier)
        # the failure ends the session: the MD5 response fails too
        self.assert_failure(peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge)), identifier)

    def test_nak_tls_to_md5_challenge_gets_failure(self):
        """The TLS Start took TLS from the list: a Nak(TLS) to the MD5-Challenge fails."""
        peer = self.md5_peer()
        eap = radius.eap_from_reply(peer.identity_response())
        identifier, challenge = peer.challenge(peer.nak(eap[1], EAP_TYPE_MD5))
        self.assert_failure(peer.nak(identifier, radius.EAP_TYPE_TLS), identifier)

    def test_nak_with_type_zero_or_no_known_type_gets_failure(self):
        """RFC 3748 5.3.1: type 0 means no viable alternatives, also next to a method that the server has."""
        for types in ((), (0,), (0, EAP_TYPE_MD5), (EAP_TYPE_MD5, 0), (EAP_TYPE_MD5, 0, radius.EAP_TYPE_TLS),
                      (EAP_TYPE_MD5, radius.EAP_TYPE_TLS, 0), (26,), (26, 99)):
            with self.subTest(types=types):
                peer = self.md5_peer()
                eap = self.assert_tls_start(peer.identity_response())
                self.assert_failure(peer.nak(eap[1], *types), eap[1])
                self.assert_failure(self.md5_peer().nak(7, *types), 7)


class EapNakDuringTlsFlight(EapTlsTestCase):
    """A Nak after TLS started, or during ClientHello reassembly, fails, also for MD5 that is still in the list."""

    POLICY = EAP_TLS_MD5_POLICY

    def test_nak_after_the_handshake_started_fails(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        hello = client_hello(peer)
        reply = peer.send_eap(radius.eap_tls_packet(radius.EAP_RESPONSE,
                                                    peer.identifier, 0, hello))
        self.assertEqual(reply.code_name, "Access-Challenge", reply)
        identifier, _, _, _ = peer.parse_request(radius.eap_from_reply(reply))

        nak = radius.eap_packet(radius.EAP_RESPONSE, identifier, radius.EAP_TYPE_NAK,
                                bytes([EAP_TYPE_MD5]))
        reply = peer.send_eap(nak)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))

    def test_nak_before_the_final_ack_fails(self):
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert)
        identifier = peer.handshake_to_final_ack()
        reply = peer.send_eap(radius.eap_packet(radius.EAP_RESPONSE, identifier, radius.EAP_TYPE_NAK,
                                                bytes([EAP_TYPE_MD5])))
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))

    def test_nak_during_client_hello_reassembly_fails(self):
        c = self.radius("radsecret")
        peer = EapTlsPeer(c, self.ca, "cert-user", cert=self.client_cert)
        peer.start()
        hello = client_hello(peer)
        self.assertGreater(len(hello), 10)

        first = radius.eap_tls_packet(radius.EAP_RESPONSE, peer.identifier,
                                      radius.EAP_TLS_L | radius.EAP_TLS_M,
                                      hello[:10], total=len(hello))
        reply = peer.send_eap(first)
        peer.expect_fragment_ack(reply)

        nak = radius.eap_packet(radius.EAP_RESPONSE, peer.identifier,
                                radius.EAP_TYPE_NAK, bytes([EAP_TYPE_MD5]))
        reply = peer.send_eap(nak)
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, peer.identifier, 4))


EAP_MD5_TLS_POLICY = EAP_TLS_MD5_POLICY.replace("eap-method = tls,md5", "eap-method = md5,tls")


class EapMd5AndTls(EapInitialDuplicateHelpers, EapTlsTestCase):
    """eap-method = md5,tls: MD5 first, TLS after a Nak."""

    POLICY = EAP_MD5_TLS_POLICY

    def md5_peer(self, identity="md5-user"):
        return EapMd5Peer(self, self.radius("radsecret"), identity)

    def eap_start(self, peer):
        """EAP-Start: the EAP-Request/Identity with State."""
        request = radius.Packet(radius.ACCESS_REQUEST, attributes=[(radius.USER_NAME, peer.identity.encode()),
                                                                   (radius.EAP_MESSAGE, b"")])
        reply = self.exchange_checked(peer.client, request)
        peer.state = reply.get(radius.STATE)[0]
        return self.assert_identity_request(reply)

    def assert_failure(self, reply, identifier):
        self.assertEqual(reply.code_name, "Access-Reject", reply)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(reply)),
                         (radius.EAP_FAILURE, identifier, 4))

    def test_identity_gets_md5_login(self):
        peer = self.md5_peer()
        identifier, challenge, reply = peer.login("md5-secret")
        self.assertEqual(reply.code_name, "Access-Accept", reply)

    def test_retransmitted_identity_gets_the_same_challenge(self):
        """RFC 5080 2.2.2: a retransmitted first Access-Request gets the same MD5-Challenge."""
        peer = self.md5_peer()
        request = peer.request(radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY,
                                                 peer.identity.encode()))
        first, again = self.send_identical(peer.client, request)
        self.assertEqual(radius.eap_from_reply(again), radius.eap_from_reply(first))
        self.assertEqual(again.get(radius.STATE), first.get(radius.STATE))
        peer.state = first.get(radius.STATE)[0]
        identifier, challenge = peer.challenge(first)
        reply = peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge))
        self.assertEqual(reply.code_name, "Access-Accept", reply)

    def test_eap_start_identity_gets_md5_login(self):
        peer = self.md5_peer()
        eap = self.eap_start(peer)
        identifier, challenge = peer.challenge(peer.identity_response(eap[1]))
        reply = peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge))
        self.assertEqual(reply.code_name, "Access-Accept", reply)

    def test_eap_start_identity_takes_md5(self):
        """The MD5-Challenge took MD5 from the list: Nak(MD5, TLS) to it gets TLS."""
        peer = self.md5_peer("cert-user")
        eap = self.eap_start(peer)
        identifier, _ = peer.challenge(peer.identity_response(eap[1]))
        eap = self.assert_tls_start(peer.nak(identifier, EAP_TYPE_MD5, radius.EAP_TYPE_TLS))
        self.complete_handshake(peer.client, peer.state, eap[1])

    def test_second_nak_tls_on_a_state_gets_failure(self):
        """The Nak(TLS) to the MD5-Challenge took TLS: a Nak(TLS) to the TLS Start fails."""
        peer = self.md5_peer("cert-user")
        identifier, _ = peer.challenge(peer.identity_response())
        eap = self.assert_tls_start(peer.nak(identifier, radius.EAP_TYPE_TLS))
        self.assert_failure(peer.nak(eap[1], radius.EAP_TYPE_TLS), eap[1])

    def test_nak_tls_to_md5_challenge_gets_tls_login(self):
        peer = self.md5_peer("cert-user")
        identifier, challenge = peer.challenge(peer.identity_response())
        eap = self.assert_tls_start(peer.nak(identifier, radius.EAP_TYPE_TLS))
        self.complete_handshake(peer.client, peer.state, eap[1])

    def test_nak_without_state_takes_the_first_client_method(self):
        """The first method of the Nak that the server has wins, not the server order."""
        peer = self.md5_peer("cert-user")
        eap = self.assert_tls_start(peer.nak(1, radius.EAP_TYPE_TLS, EAP_TYPE_MD5))
        self.complete_handshake(peer.client, peer.state, eap[1])
        peer = self.md5_peer()
        eap = self.assert_identity_request(peer.nak(1, EAP_TYPE_MD5, radius.EAP_TYPE_TLS))
        identifier, challenge = peer.challenge(peer.identity_response(eap[1]))
        reply = peer.md5_response(identifier, eap_md5_value(identifier, b"md5-secret", challenge))
        self.assertEqual(reply.code_name, "Access-Accept", reply)

    def test_eap_start_nak_tls_and_md5_gets_tls_login(self):
        """The client order wins also on a State: Nak(TLS, MD5) to the Identity request gets TLS, not MD5."""
        peer = self.md5_peer("cert-user")
        eap = self.eap_start(peer)
        eap = self.assert_tls_start(peer.nak(eap[1], radius.EAP_TYPE_TLS, EAP_TYPE_MD5))
        self.complete_handshake(peer.client, peer.state, eap[1])

    def test_nak_md5_before_the_identity_gets_failure(self):
        """EAP-MD5 needs the Identity response: a Nak on a State that selects MD5 before it fails."""
        for types in ((EAP_TYPE_MD5,), (EAP_TYPE_MD5, radius.EAP_TYPE_TLS), (26, EAP_TYPE_MD5, radius.EAP_TYPE_TLS)):
            with self.subTest(types=types, first="EAP-Start"):
                peer = self.md5_peer("cert-user")
                eap = self.eap_start(peer)
                self.assert_failure(peer.nak(eap[1], *types), eap[1])
            with self.subTest(types=types, first="Nak(MD5)"):
                peer = self.md5_peer("cert-user")
                eap = self.assert_identity_request(peer.nak(1, EAP_TYPE_MD5))
                self.assert_failure(peer.nak(eap[1], *types), eap[1])
            with self.subTest(types=types, first="Nak(TLS)"):
                peer = self.md5_peer("cert-user")
                eap = self.assert_tls_start(peer.nak(1, radius.EAP_TYPE_TLS))
                self.assert_failure(peer.nak(eap[1], *types), eap[1])
            with self.subTest(types=types, first="EAP-Start, Nak(TLS)"):
                peer = self.md5_peer("cert-user")
                eap = self.eap_start(peer)
                eap = self.assert_tls_start(peer.nak(eap[1], radius.EAP_TYPE_TLS))
                self.assert_failure(peer.nak(eap[1], *types), eap[1])

    def test_identity_after_eap_start_nak_tls_gets_failure(self):
        """The TLS Start answers the Nak(TLS) and ends the Identity exchange: a later Identity response fails."""
        peer = self.md5_peer("cert-user")
        eap = self.eap_start(peer)
        eap = self.assert_tls_start(peer.nak(eap[1], radius.EAP_TYPE_TLS))
        self.assert_failure(peer.identity_response(eap[1]), eap[1])

    def test_nak_md5_after_nak_tls_gets_failure(self):
        """MD5-Challenge, Nak(TLS), TLS Start: both methods left the list, so a Nak(MD5) fails."""
        peer = self.md5_peer()
        identifier, challenge = peer.challenge(peer.identity_response())
        eap = self.assert_tls_start(peer.nak(identifier, radius.EAP_TYPE_TLS))
        self.assert_failure(peer.nak(eap[1], EAP_TYPE_MD5), eap[1])


class EapDefaultMethod(EapTlsTestCase):
    """Without eap-method the list has EAP-TLS only."""

    POLICY = EAP_POLICY.replace("\t\teap-method = tls\n", "")

    def test_identity_gets_tls_start_and_nak_md5_fails(self):
        self.assertNotIn("eap-method", self.POLICY)
        c = self.radius("radsecret")
        eap = radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"cert-user")
        r = self.exchange_checked(c, access_request(eap))
        self.assertEqual(r.code_name, "Access-Challenge", r)
        start = radius.eap_from_reply(r)
        self.assertEqual((start[4], start[5] & radius.EAP_TLS_S), (radius.EAP_TYPE_TLS, radius.EAP_TLS_S), start)
        nak = radius.eap_packet(radius.EAP_RESPONSE, start[1], radius.EAP_TYPE_NAK, bytes([EAP_TYPE_MD5]))
        r = self.exchange_checked(c, access_request(nak, r.get(radius.STATE)[0]))
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)), (radius.EAP_FAILURE, start[1], 4))


class EapMd5Parse(unittest.TestCase):
    """The eap-method list, its default and its inheritance, with -P."""

    def parse(self, body):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "eap.cfg")
            with open(path, "w") as f:
                f.write("id = spawnd { listen = { port = 4949 } }\nid = tac_plus-ng {\n" + body + "}\n")
            return parse_only(path)

    @unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
    def test_method_lists(self):
        no_method = "EAP enabled without any EAP method"
        # without a method the realm parses: a warning, and EAP is off in that realm
        for methods, warns in (("md5", False), ("none,md5", False), ("md5,none", True), ("none", True)):
            with self.subTest(methods=methods):
                code, out = self.parse("\teap {\n\t\teap-method = %s\n\t}\n" % methods)
                self.assertEqual(code, 0, out)
                self.assertEqual(no_method in out, warns, out)

    @unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
    @unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
    def test_block_without_method_is_tls(self):
        ca = tls.CA("eap-md5-parse-ca")
        try:
            files = '\t\tcert-file = "%s"\n\t\tkey-file = "%s"\n\t\tca-file = "%s"\n' % (ca.server[0], ca.server[1], ca.cert)
            code, out = self.parse("\teap {\n" + files + "\t}\n")
            self.assertEqual(code, 0, out)
            # without certificates, the default TLS method needs them
            code, out = self.parse("\teap {\n\t\ttimeout = 30\n\t}\n")
            self.assertNotEqual(code, 0, out)
            self.assertIn("EAP requires cert-file and key-file", out)
        finally:
            ca.remove()

    @unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
    def test_child_block_without_method_keeps_parent_methods(self):
        """A child eap {} block that only sets a limit keeps the md5 method of its parent."""
        code, out = self.parse("\teap {\n\t\teap-method = md5\n\t}\n"
                               "\trealm lab {\n\t\teap {\n\t\t\ttimeout = 30\n\t\t}\n\t}\n")
        self.assertEqual(code, 0, out)

    @unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
    @unittest.skipUnless(tls.openssl_available(), "no openssl command to make certificates")
    def test_eap_yes_below_eap_no(self):
        """"eap = yes" below a realm with "eap = no" parses again (exit 70 before); -P does not show which methods it has."""
        ca = tls.CA("eap-md5-parse-ca")
        try:
            files = '\t\tcert-file = "%s"\n\t\tkey-file = "%s"\n\t\tca-file = "%s"\n' % (ca.server[0], ca.server[1], ca.cert)
            code, out = self.parse("\teap {\n\t\teap-method = tls,md5\n" + files + "\t}\n"
                                   "\trealm mid {\n\t\teap = no\n\t\trealm lab {\n\t\t\teap = yes\n\t\t}\n\t}\n")
            self.assertEqual(code, 0, out)
        finally:
            ca.remove()

    @unittest.skipUnless("openssl" in features(), "EAP needs a build with OpenSSL")
    def test_child_eap_no(self):
        """A child realm with "eap = no" under an md5 parent parses (no runtime check)."""
        code, out = self.parse("\teap {\n\t\teap-method = md5\n\t}\n\trealm lab {\n\t\teap = no\n\t}\n")
        self.assertEqual(code, 0, out)

    @unittest.skipIf("openssl" in features(), "a build with OpenSSL has EAP")
    def test_build_without_openssl_refuses_eap(self):
        code, out = self.parse("\teap {\n\t\teap-method = md5\n\t}\n")
        self.assertGreater(code, 0, out)
        self.assertIn("eap", out)

"""RADIUS: a reply has all configured attributes and the Proxy-State of the request, or the request fails."""

import hashlib
import hmac
import os
import struct
import time
import unittest

from tactest import DaemonTestCase, Syslog, needs_loopback_net, needs_syslog, radius, syslog_outside
from test_radius import ACCT_START, ACL_DOWNLOAD, CISCO_VENDOR, DICTIONARY, NAS, SECRET, VENDOR_SPECIFIC, dacl_ace, \
    dacl_config, dacl_pairs

CLASS = 25
NAS_IDENTIFIER = 32
STATUS_SERVER = 12
PROTOCOL_ERROR = 52
# the attribute bytes of a reply: 4096 bytes less the header and the Message-Authenticator
ROOM = 4096 - 20 - 18
# 16 Class attributes of 252 bytes and a last one that ends at ROOM
FULL = ["a" * 250] * 16 + ["b" * (ROOM - 16 * 252 - 2)]
PROXY_STATES = [b"first", b"\x00second\xff"]
# 40 ACEs of the largest size need 3 pages of 4096 bytes: the first reply is an Access-Challenge
DACL_ACES = [dacl_ace(n, 247) for n in range(1, 41)]


def profile_sets(values):
    return "".join('\t\t\t\tset radius[Class] = "%s"\n' % v for v in values)


POLICY = """
	radius.dictionary {
		attribute Proxy-State 33 string
	}
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	profile reply {
		script {
			if (user == full) {
%s				permit
			}
			if (user == overfull) {
%s				permit
			}
			if (user == toolong) {
				set radius[Class] = "%s"
				permit
			}
			if (user == many) {
%s				permit
			}
			if (user == proxied) {
				set radius[Proxy-State] = "ip:inacl#%%%%d=profile"
				set radius[Cisco:Cisco-AVPair] = "ip:inacl#%%%%d=permit ip any any"
				permit
			}
			if (user == octets) {
				set radius[State] = "abc"
				permit
			}
			permit
		}
	}
	user full { password login = clear pw profile = reply }
	user overfull { password login = clear pw profile = reply }
	user toolong { password login = clear pw profile = reply }
	user many { password login = clear pw profile = reply }
	user octets { password login = clear pw profile = reply }
	user proxied { password login = clear pw profile = reply }
	user alice { password login = clear pw profile = reply }
	user refused { password login = error }
	log result { destination = "$tmp/result.log" radius.access format = "$${user} $${result} $${hint} [$${rargs}]\n" }
	radius.access log = result
""" % (DICTIONARY, SECRET, profile_sets(FULL), profile_sets(FULL + ["c"]), "d" * 254,
       profile_sets("c%d" % i for i in range(257))) + dacl_config("bigacl", DACL_ACES)


@needs_loopback_net
class ReplyAttributes(DaemonTestCase):
    """An Access-Accept has all attributes of the profile, or the request gets an Access-Reject.

    rad_attr_add() dropped an attribute that did not fit the reply, or that was longer than 253 bytes,
    without a log line, and the NAS got an Access-Accept without it.
    """

    CONFIG = POLICY
    UDP = True

    def radius(self, secret, **kw):
        kw.setdefault("source", NAS)
        return super().radius(secret, **kw)

    def test_attributes_that_fit_are_sent(self):
        r = self.radius(SECRET).access_request("full", "pw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(r.get(CLASS), [v.encode() for v in FULL])
        self.assertEqual(len(r.raw), 4096)

    def test_257_attributes_are_sent(self):
        r = self.radius(SECRET).access_request("many", "pw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(r.get(CLASS), [b"c%d" % i for i in range(257)])

    def test_attribute_past_the_end_rejects(self):
        r = self.radius(SECRET).access_request("overfull", "pw", message_authenticator=True)
        self.assertEqual((r.code_name, r.get(CLASS)), ("Access-Reject", []), r)

    def test_attribute_of_254_bytes_rejects(self):
        r = self.radius(SECRET).access_request("toolong", "pw", message_authenticator=True)
        self.assertEqual((r.code_name, r.get(CLASS)), ("Access-Reject", []), r)

    def test_attribute_of_type_octets_rejects(self):
        """rad_attr_add() cannot encode an "octets" or "vsa" value from a profile, and skipped it."""
        r = self.radius(SECRET).access_request("octets", "pw", message_authenticator=True)
        self.assertEqual((r.code_name, r.get(radius.STATE)), ("Access-Reject", []), r)

    def test_access_log_shows_the_reject(self):
        off = self.daemon.log_end("result")
        self.radius(SECRET).access_request("overfull", "pw", message_authenticator=True)
        self.assertIn(" overfull deny denied by user profile []\n", self.daemon.wait_log("result", "overfull", offset=off))

    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    def test_reject_is_logged(self):
        if syslog_outside(self):
            return
        log = Syslog(self)
        d = self.start_daemon(self.CONFIG, udp=True)
        for user, text in (("overfull", b"user overfull: RADIUS attribute Class (3 bytes) does not fit the reply"),
                           ("toolong", b"user toolong: RADIUS attribute Class (256 bytes) does not fit the reply"),
                           ("octets", b"user octets: RADIUS attribute State has type octets, which a profile cannot set")):
            r = self.radius(SECRET, daemon=d).access_request(user, "pw", message_authenticator=True)
            self.assertEqual(r.code_name, "Access-Reject", r)
            deadline = time.monotonic() + 5
            while not any(text in m for m in log.messages) and time.monotonic() < deadline:
                time.sleep(0.05)
            self.assertEqual(sum(text in m for m in log.messages), 1, log.messages)


@needs_loopback_net
class ProxyStateEcho(DaemonTestCase):
    """RFC 2865 5.33: a reply has the Proxy-State attributes of the request, unchanged and in their order.

    Only rad_send_eap_reply() copied them: the other replies had none, and a proxy could not match them.
    The daemon echoes them only in a reply that has a Message-Authenticator as its first attribute.
    """

    CONFIG = POLICY
    UDP = True

    def radius(self, secret, **kw):
        kw.setdefault("source", NAS)
        return super().radius(secret, **kw)

    def proxy(self, states=PROXY_STATES):
        return [(radius.PROXY_STATE, s) for s in states]

    def assert_echo(self, r, code, states=PROXY_STATES):
        self.assertEqual(r.code_name, code, r)
        self.assertEqual(r.get(radius.PROXY_STATE), list(states), r)
        self.assertEqual(r.attributes[0][0], radius.MESSAGE_AUTHENTICATOR, r)
        self.assertIs(r.message_authenticator, True)

    def test_access_accept(self):
        r = self.radius(SECRET).access_request("alice", "pw", self.proxy(), message_authenticator=True)
        self.assert_echo(r, "Access-Accept")

    def test_proxy_state_of_a_profile_is_ignored(self):
        """The ignored value does not take a number of %d either."""
        r = self.radius(SECRET).access_request("proxied", "pw", self.proxy(), message_authenticator=True)
        self.assert_echo(r, "Access-Accept")
        self.assertEqual(dacl_pairs(r), ["ip:inacl#1=permit ip any any"])

    def test_access_reject(self):
        r = self.radius(SECRET).access_request("alice", "wrong", self.proxy(), message_authenticator=True)
        self.assert_echo(r, "Access-Reject")

    def test_accounting_response(self):
        r = self.radius(SECRET).accounting_request(ACCT_START + self.proxy(), message_authenticator=True)
        self.assert_echo(r, "Accounting-Response")

    def test_protocol_error(self):
        r = self.radius(SECRET).access_request("refused", "pw", self.proxy(), message_authenticator=True)
        self.assert_echo(r, str(PROTOCOL_ERROR))

    def test_status_server(self):
        req = radius.Packet(STATUS_SERVER, attributes=self.proxy())
        self.assert_echo(self.radius(SECRET).exchange(req, message_authenticator=True), "Access-Accept")

    def test_access_challenge(self):
        marker = struct.pack("!IBB", CISCO_VENDOR, 1, len(ACL_DOWNLOAD) + 2) + ACL_DOWNLOAD
        attrs = [(VENDOR_SPECIFIC, marker)] + self.proxy([b"p" * 253, b"q" * 253])
        pairs, state = [], None
        while True:
            r = self.radius(SECRET).access_request("#ACSACL#bigacl-00000000", "", attrs + (state or []),
                                                   message_authenticator=True)
            self.assertLessEqual(len(r.raw), 4096)
            pairs += dacl_pairs(r)
            if r.code_name != "Access-Challenge":
                break
            self.assert_echo(r, "Access-Challenge", [b"p" * 253, b"q" * 253])
            state = [(radius.STATE, r.get(radius.STATE)[0])]
        self.assert_echo(r, "Access-Accept", [b"p" * 253, b"q" * 253])
        self.assertEqual(pairs, ["ip:inacl#%d=%s" % (n, ace) for n, ace in enumerate(DACL_ACES, 1)])

    def dacl_page(self, proxy_bytes):
        """The first dACL page for a request with proxy_bytes bytes of Proxy-State attributes."""
        marker = struct.pack("!IBB", CISCO_VENDOR, 1, len(ACL_DOWNLOAD) + 2) + ACL_DOWNLOAD
        states = [bytes([n]) * 253 for n in range(proxy_bytes // 255)]
        if proxy_bytes % 255:
            states.append(b"z" * (proxy_bytes % 255 - 2))
        r = self.radius(SECRET).access_request("#ACSACL#bigacl-00000000", "",
                                               [(VENDOR_SPECIFIC, marker)] + self.proxy(states),
                                               message_authenticator=True)
        return r, states

    def test_dacl_entry_that_fits_exactly(self):
        """The first ACE (AV pair of 255 bytes) and the State (6 bytes) end at the last byte of the page."""
        r, states = self.dacl_page(ROOM - 261)
        self.assert_echo(r, "Access-Challenge", states)
        self.assertEqual(dacl_pairs(r), ["ip:inacl#1=%s" % DACL_ACES[0]])
        self.assertEqual(len(r.raw), 4096)

    def test_no_room_for_a_dacl_entry_rejects(self):
        """One byte less: no ACE fits the page, and the reply is an Access-Reject, not a Challenge without an ACE."""
        off = self.daemon.log_end("result")
        r, states = self.dacl_page(ROOM - 260)
        self.assert_echo(r, "Access-Reject", states)
        self.assertEqual(dacl_pairs(r), [])
        self.assertIn(" bigacl deny failed []\n", self.daemon.wait_log("result", "bigacl", offset=off))

    def test_no_room_for_the_proxy_state_rejects(self):
        """The profile fills the Access-Accept: the reply is an Access-Reject with the Proxy-State."""
        off = self.daemon.log_end("result")
        r = self.radius(SECRET).access_request("full", "pw", self.proxy(), message_authenticator=True)
        self.assert_echo(r, "Access-Reject")
        self.assertEqual(r.get(CLASS), [])
        self.assertIn(" full deny denied by user profile []\n", self.daemon.wait_log("result", "full", offset=off))


@needs_loopback_net
class ProxyStateNotEchoed(DaemonTestCase):
    """A reply without a Message-Authenticator does not echo the Proxy-State of the request."""

    CONFIG = POLICY
    UDP = True

    def radius(self, secret, **kw):
        kw.setdefault("source", NAS)
        return super().radius(secret, **kw)

    def test_accounting_response_to_a_request_without_message_authenticator(self):
        r = self.radius(SECRET).accounting_request(ACCT_START + [(radius.PROXY_STATE, b"first")])
        self.assertEqual((r.code_name, r.get(radius.PROXY_STATE), r.message_authenticator),
                         ("Accounting-Response", [], None), r)


@needs_loopback_net
class ZeroLengthAttributeDump(DaemonTestCase):
    """${args} shows a last attribute of zero length (2 bytes, header only).

    rad_attr_val_dump() ran while 2 or more bytes were left after the next attribute, so it stopped before it.
    """

    CONFIG = POLICY + """
	log radargs { destination = "$tmp/radargs.log" radius.access format = "$${user} ARGS $${args} END" }
	radius.access log = radargs
"""
    UDP = True

    def test_last_attribute_of_zero_length(self):
        off = self.daemon.log_end("radargs")
        c = self.radius(SECRET, source=NAS)
        req = radius.Packet(radius.ACCESS_REQUEST)
        # the Message-Authenticator goes first, so that the attribute of zero length is the last one
        req.attributes = [(radius.MESSAGE_AUTHENTICATOR, bytes(16)), (radius.USER_NAME, b"alice"),
                          (radius.USER_PASSWORD, radius.encrypt_password("pw", SECRET, req.authenticator)),
                          (NAS_IDENTIFIER, b"")]
        data = req.encode()
        data = data[:22] + hmac.new(SECRET.encode(), data, hashlib.md5).digest() + data[38:]
        c.send_raw(data)
        r = radius.Packet.decode(c.recv_raw())
        self.assertEqual(r.code_name, "Access-Accept", r)
        log = self.daemon.wait_log("radargs", "alice ARGS", offset=off)
        line = next(line for line in log.splitlines() if "alice ARGS" in line)
        self.assertRegex(line, r" alice ARGS Message-Authenticator=[0-9a-f ]+ User-Name=alice NAS-Identifier= END$")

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



"""The connection log says why the packets of a connection were refused.

tac_read() refuses a packet that no key of the device decodes (the length
fields don't add up after deobfuscation) and a packet whose obfuscation
breaks RFC 8907 4.5 / RFC 9887: TAC_PLUS_UNENCRYPTED_FLAG over plain TCP,
no flag over TLS. The reason reached syslog at most ("Illegal packet" for
authentication, nothing for authorization and accounting), and the
CONN-STOP record of the connection log was the same as for a connection
that was served: ${hint} empty.

${hint} of CONN-STOP is now "key mismatch" or "unobfuscated packet"
("obfuscated packet" over TLS). It stays empty while another key of the
device still decodes the packet (key rotation), and for the refusals that
have their own syslog line and nothing to do with the key: an unknown
minor or major version, a stray sequence number.
"""

import re
import time
import unittest

from tactest import DaemonTestCase, needs_loopback_net, tacacs
from tactest.daemon import complete_lines
from test_tls import DEVICES, TLS_REALM, TlsTestCase, policy

CONNECTION_LOG = """
	log connection {
		destination = "$tmp/connection.log"
		connection format = "$${msgid}|$${hint}|$${peer.port}"
	}
	connection log = connection
"""

POLICY = CONNECTION_LOG + """
	device inv {
		address = 127.0.0.30
		key = right
	}
	device rotating {
		address = 127.0.0.31
		key = new
		key = old
	}
	device legacy {
		address = 127.0.0.32
		key = right
		bug compatibility = 64
	}
	device nokey {
		address = 127.0.0.33
		radius.key = radsecret
	}
	device nokey-legacy {
		address = 127.0.0.34
		bug compatibility = 64
	}
	device emptykey {
		address = 127.0.0.35
		key = ""
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	ruleset {
		rule { script { permit } }
	}
"""

RECORD = re.compile(r" (CONN-[A-Z]+)\|(.*)\|(\d+)$")


class HintMixin:
    """The connection log records of what a client did on a connection of its own."""

    _ports = None   # local ports of the connections that the client of records() opened

    def connect(self, *args, **kw):
        c = super().connect(*args, **kw)
        if self._ports is not None:
            self._ports.add(c.sock.getsockname()[1])
        return c

    def records(self, client, timeout=5.0, last="CONN-STOP", closes=False):
        """Run client(); the (msgid, hint) records its connections left, once the last record is there.

        The test waits for the last record (CONN-STOP, or CONN-REJECT for a rejected connection) so
        that it can't spill into the next test. Only the records of the client's own ports count:
        the daemon can write the CONN-STOP of an earlier connection (the hang probe after the
        previous test) after the offset. A connection error of client() fails the test, unless
        closes=True (the daemon refuses the request and can close without an answer).
        """
        self._ports = set()
        offset = self.daemon.log_end("connection")
        error = None
        try:
            client()
        except (tacacs.Closed, tacacs.ProtocolError, TimeoutError, ConnectionError) as e:
            if not closes:
                error = e
        deadline = time.monotonic() + timeout
        while True:
            lines = complete_lines(self.daemon.read_log("connection", offset)).splitlines()
            found = [m.groups() for m in map(RECORD.search, lines) if m and int(m.group(3)) in self._ports]
            found = [(msgid, hint) for msgid, hint, _ in found]
            if any(msgid == last for msgid, _ in found):
                if error:
                    self.fail("the client got %r: %r" % (error, found))
                return found
            if time.monotonic() > deadline:
                self.fail("no %s record of ports %s within %.0f s: %r" % (last, sorted(self._ports), timeout, found))
            time.sleep(0.02)

    def stop_hint(self, client, closes=False):
        found = self.records(client, closes=closes)
        stops = [hint for msgid, hint in found if msgid == "CONN-STOP"]
        self.assertEqual(len(stops), 1, found)
        return stops[0]


@needs_loopback_net
class ConnectionLogHint(HintMixin, DaemonTestCase):
    CONFIG = POLICY

    @staticmethod
    def packet(kind):
        return {
            "authen": lambda: tacacs.Packet.authen_start(user="alice", data="alicepw",
                                                         authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                         version=tacacs.VERSION_ONE),
            "author": lambda: tacacs.Packet.author_request("alice", ["service=shell", "cmd="]),
            "acct": lambda: tacacs.Packet.acct_request("alice", ["service=shell", "task_id=1"]),
        }[kind]()

    def request(self, kind, key="right", source="127.0.0.30", **encode):
        """A client that sends one request of the given kind and reads the answer."""
        def client():
            with self.connect(key=key, source=source) as c:
                c.send_raw(self.packet(kind).encode(c.key, **encode))
                c.recv()
        return client

    def test_wrong_key(self):
        for kind in ("authen", "author", "acct"):
            with self.subTest(kind=kind):
                self.assertEqual(self.stop_hint(self.request(kind, key="wrong"), closes=True), "key mismatch")

    def test_right_key(self):
        for kind in ("authen", "author", "acct"):
            with self.subTest(kind=kind):
                self.assertEqual(self.stop_hint(self.request(kind)), "")

    def test_served_requests_leave_the_hint_empty(self):
        def client():
            with self.connect(key="right", source="127.0.0.30") as c:
                self.assertTrue(c.pap("alice", "alicepw").ok)
        self.assertEqual(self.records(client), [("CONN-START", ""), ("CONN-STOP", "")])

    def test_unobfuscated_packet(self):
        """TAC_PLUS_UNENCRYPTED_FLAG over plain TCP: "Peers MUST use Obfuscation."."""
        for kind in ("authen", "author", "acct"):
            with self.subTest(kind=kind):
                hint = self.stop_hint(self.request(kind, flags=tacacs.FLAG_UNENCRYPTED), closes=True)
                self.assertEqual(hint, "unobfuscated packet")

    def test_unobfuscated_packet_with_bug_compatibility(self):
        """"bug compatibility = 64" (CLIENT_BUG_NOT_OBFUSCATED) takes the packet: served, no hint."""
        for kind in ("authen", "author", "acct"):
            with self.subTest(kind=kind):
                # the reply is clear text as well: a client without a key reads it
                hint = self.stop_hint(self.request(kind, key="", source="127.0.0.32", flags=tacacs.FLAG_UNENCRYPTED))
                self.assertEqual(hint, "")

    def test_device_without_key(self):
        """RFC 8907 10.5.2: no plain TACACS+ for a device without "key" (only TLS or RADIUS keys): rejected, no answer.

        The daemon took a packet without TAC_PLUS_UNENCRYPTED_FLAG as clear
        text and answered it.
        """
        for source, flags in (("127.0.0.33", 0), ("127.0.0.34", tacacs.FLAG_UNENCRYPTED)):
            for kind in ("authen", "author", "acct"):
                with self.subTest(source=source, kind=kind):
                    packet = self.packet(kind)

                    def client():
                        with self.connect(key="", source=source) as c:
                            c.send_raw(packet.encode(b"", flags=flags))
                            self.assertTrue(c.closed(5.0), "answered")
                    self.assertEqual(self.records(client, last="CONN-REJECT", closes=True),
                                     [("CONN-START", ""), ("CONN-REJECT", "no encryption key found")])

    def test_device_with_an_empty_key(self):
        """'key = ""' (the debug setting of the manual) is a key: clear text, served."""
        def client():
            with self.connect(key="", source="127.0.0.35") as c:
                self.assertTrue(c.pap("alice", "alicepw").ok)
        self.assertEqual(self.stop_hint(client), "")

    def test_key_rotation(self):
        """The second key decodes the packet: no mismatch, the request is served."""
        for key in ("new", "old"):
            with self.subTest(key=key):
                def client():
                    with self.connect(key=key, source="127.0.0.31") as c:
                        self.assertTrue(c.pap("alice", "alicepw").ok)
                self.assertEqual(self.stop_hint(client), "")

    def test_key_rotation_neither_key(self):
        self.assertEqual(self.stop_hint(self.request("authen", key="other", source="127.0.0.31"), closes=True),
                         "key mismatch")

    def test_unknown_minor_version(self):
        """Refused as an "Illegal packet" as well, but the key is right."""
        for kind in ("authen", "author", "acct"):
            with self.subTest(kind=kind):
                self.assertEqual(self.stop_hint(self.request(kind, version=0xC5), closes=True), "")

    def test_unknown_major_version(self):
        def client():
            with self.connect(key="right", source="127.0.0.30") as c:
                c.send_raw(b"GET / HTTP/1.0\r\n\r\n")
                c.closed(2.0)
        self.assertEqual(self.stop_hint(client, closes=True), "")

    def test_stray_sequence_number(self):
        self.assertEqual(self.stop_hint(self.request("authen", seq_no=3), closes=True), "")

    def test_earlier_connection_closed_late(self):
        """The CONN-STOP of a connection opened before the test (the hang probe) is not the test's."""
        earlier = self.connect(key="right", source="127.0.0.30")
        self.assertTrue(earlier.pap("alice", "alicepw").ok)
        request = self.request("authen", key="wrong")
        stop = "CONN-STOP||%d\n" % earlier.sock.getsockname()[1]

        def client():
            earlier.close()
            self.daemon.wait_log("connection", stop, offset=offset)
            request()
        offset = self.daemon.log_end("connection")
        self.assertEqual(self.stop_hint(client, closes=True), "key mismatch")


class ConnectionLogHintTls(HintMixin, TlsTestCase):
    """Over TLS the packets must not be obfuscated (RFC 9887)."""

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + CONNECTION_LOG + DEVICES + policy()

    def test_obfuscated_packet(self):
        def client():
            with self.connect_tls() as c:
                pkt = tacacs.Packet.authen_start(user="alice", data="alicepw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                 version=tacacs.VERSION_ONE)
                c.send_raw(pkt.encode("tactest"))
                c.recv()
        self.assertEqual(self.stop_hint(client, closes=True), "obfuscated packet")

    def test_unobfuscated_packet_over_tls(self):
        def client():
            with self.connect_tls() as c:
                self.assertTrue(c.pap("alice", "alicepw").ok)
        self.assertEqual(self.stop_hint(client), "")


class ConnectionLogHintTlsObfuscated(HintMixin, TlsTestCase):
    """"bug compatibility = 4" (CLIENT_BUG_TLS_OBFUSCATED): obfuscation over TLS, e.g. behind a TLS proxy.

    The packets are deobfuscated with the key of the device the address picked,
    so the key decides: the right key leaves no hint, a wrong one is a key
    mismatch.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + CONNECTION_LOG + """
	device certnas.tactest {
		bug compatibility = 4
	}
""" + policy(devices=("certnas.tactest",))

    def obfuscated(self, key):
        def client():
            with self.connect_tls() as c:
                pkt = tacacs.Packet.authen_start(user="alice", data="alicepw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                 version=tacacs.VERSION_ONE)
                c.send_raw(pkt.encode(key))
                c.recv()
        return client

    def test_right_key(self):
        self.assertEqual(self.stop_hint(self.obfuscated("tactest")), "")

    def test_wrong_key(self):
        self.assertEqual(self.stop_hint(self.obfuscated("wrong"), closes=True), "key mismatch")


if __name__ == "__main__":
    unittest.main()

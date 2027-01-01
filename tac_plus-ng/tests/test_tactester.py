"""tactester: the RADIUS client prints the attributes of the reply, and nothing else.

rad_attr_val_dump1() did not compare the length of an attribute with the
bytes left in the reply. An attribute that claims more bytes than the
packet has made it dump bytes after the packet, and the unsigned rest
length wrapped, so the walk went on through the uninitialized reply
buffer.
"""

import base64
import hashlib
import hmac
import os
import re
import select
import shutil
import socket
import ssl
import struct
import subprocess
import tempfile
import threading
import time
import unittest
from unittest import mock

from tactest import (
    SOURCE,
    DaemonTestCase,
    features,
    needs_loopback_net,
    radius,
    tactester,
    tls,
)
from tactest.daemon import binary, free_udp_port, sanitizer_env
from test_tls import PSK as TLS_PSK
from test_tls import RADIUS_DEVICES, RADSEC, TLS_REALM, TlsTestCase, policy

DICTIONARY = os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")
SECRET = "radsecret"
NAS = "127.0.0.6"
ACCESS_ACCEPT = 2
ACCOUNTING_RESPONSE = 5

POLICY = """
	include = "@DICTIONARY@"
	device radius-nas {
		address = @NAS@
		key = tactest
		radius.key = @SECRET@
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if (aaa.protocol == radius) {
				set radius[Reply-Message] = "first"
				set radius[Reply-Message] = "second"
				set radius[Login-TCP-Port] = 2323
				permit
			}
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""".replace("@DICTIONARY@", DICTIONARY).replace("@NAS@", NAS).replace("@SECRET@", SECRET)

CLIENT = """
id = tactester {
	include = "@DICTIONARY@"
	server radius.udp {
		protocol = radius.udp
		destination address = @ADDRESS@
		destination port = @PORT@
		source address = @NAS@
		key = @SECRET@
		timeout = 5
		retry = 0
	}
}
"""


def run_tactester(test, tmp, address, port, *args, client=CLIENT, server="radius.udp", returncode=0, mask=True):
    """tactester as client of address:port, by default RADIUS/UDP: its output lines; mask: without the value of the
    Message-Authenticator. @SOURCE_PORT@ in client: a UDP port of the test, not one of the ephemeral range."""
    cfg = os.path.join(tmp, "tactester.cfg")
    text = client
    if "@SOURCE_PORT@" in text:
        text = text.replace("@SOURCE_PORT@", str(free_udp_port(address)))
    for key, value in (("@DICTIONARY@", DICTIONARY), ("@ADDRESS@", address), ("@PORT@", str(port)),
                       ("@NAS@", NAS), ("@SECRET@", SECRET)):
        text = text.replace(key, value)
    with open(cfg, "w") as f:
        f.write(text)
    p = subprocess.run([tactester.binary(), "-C", cfg, "-s", server, *args], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, timeout=30, env=sanitizer_env(),
                       check=False)
    out = p.stdout.decode("utf-8", "replace")
    test.assertEqual(p.returncode, returncode, out)
    if not mask:
        return out.splitlines()
    # the Message-Authenticator differs for each reply
    return [re.sub(r"^Message-Authenticator=.*", "Message-Authenticator=...", line) for line in out.splitlines()]


class TactesterOfTheBuild(unittest.TestCase):
    """The tests use tactester only when the tac_plus-ng of the same installation has OpenSSL."""

    def binary(self, version):
        """tactester.binary() for an installation whose tac_plus-ng -v prints version."""
        with tempfile.TemporaryDirectory() as tmp:
            os.mkdir(os.path.join(tmp, "sbin"))
            for name, text in (("tac_plus-ng", "#!/bin/sh\necho '%s' >&2\n" % version), ("tactester", "#!/bin/sh\n")):
                path = os.path.join(tmp, "sbin", name)
                with open(path, "w") as f:
                    f.write(text)
                os.chmod(path, 0o755)
            with mock.patch.dict(os.environ, {"TACTEST_PREFIX": tmp}):
                return tactester.binary() and os.path.basename(tactester.binary())

    def test_tactester_of_an_earlier_build_with_openssl(self):
        self.assertIsNone(self.binary("tac_plus-ng version 1/PCRE2"))

    def test_tactester_of_a_build_with_openssl(self):
        self.assertEqual(self.binary("tac_plus-ng version 1/PCRE2/OpenSSL 3"), "tactester")


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
@needs_loopback_net
class RadiusUdp(DaemonTestCase):
    CONFIG = POLICY
    UDP = True

    def client(self, *args):
        return run_tactester(self, self.daemon.tmp, self.daemon.address, self.daemon.udp_port, *args)

    def test_access_accept_lists_the_reply_attributes(self):
        self.assertEqual(self.client("-m", "authc", "-u", "alice", "-p", "alicepw"),
                         ["authc ack", "Message-Authenticator=...", "Reply-Message=first", "Reply-Message=second",
                          "Login-TCP-Port=2323"])

    def test_accounting_response_lists_no_attributes(self):
        self.assertEqual(self.client("-m", "acct", "-u", "alice", "Acct-Status-Type=Start"),
                         ["acct ack", "Message-Authenticator=..."])


VENDOR_DICTIONARIES = """
	radius.dictionary Short 64998 format = 2, 1 {
		attribute Short-Group		301	string
		attribute Short-Reply		302	string
	}
	radius.dictionary Wide 64999 format = 4, 0 {
		attribute Wide-Role		70000	string
		attribute Wide-Reply		70001	string
	}
	radius.dictionary Long 64997 format = 1, 2 {
		attribute Long-Group		1	string
		attribute Long-Count		2	integer
		attribute Long-Address		3	ipv6addr
		attribute Long-Reply		4	string
	}
"""


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
class RadiusVendorFormat(DaemonTestCase):
    """tactester writes the length field of a sub-attribute with the length width of the dictionary format."""

    UDP = True
    CONFIG = POLICY.split("\tprofile admin")[0] + VENDOR_DICTIONARIES + """
	log radargs {
		destination = "$tmp/radargs.log"
		radius.access format = "ARGS $${args}"
		radius.accounting format = "ARGS $${args}"
	}
	radius.access log = radargs
	radius.accounting log = radargs
	profile vendor {
		script {
			set radius[Short:Short-Reply] = "s"
			set radius[Wide:Wide-Reply] = "w"
			set radius[Long:Long-Reply] = "l"
			permit
		}
	}
	ruleset {
		rule { script { profile = vendor permit } }
	}
"""

    def client(self, mode, *attributes):
        args = ["-m", mode, "-u", "alice"] + (["-p", "alicepw"] if mode == "authc" else ["Acct-Status-Type=Start"])
        client = CLIENT.replace("\tserver ", VENDOR_DICTIONARIES + "\tserver ", 1)
        return run_tactester(self, self.daemon.tmp, self.daemon.address, self.daemon.udp_port, *args, *attributes,
                             client=client)

    def assert_sent(self, attribute, logged=None):
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                offset = self.daemon.log_end("radargs")
                lines = self.client(mode, attribute)
                self.assertEqual(lines[0], mode + " ack", lines)
                if mode == "authc":
                    # the reply decoder reads the same formats
                    self.assertEqual(lines[1:5], ["Message-Authenticator=...", "Short:Short-Reply=s", "Wide:Wide-Reply=w",
                                                  "Long:Long-Reply=l"])
                self.daemon.wait_log("radargs", " " + (logged or attribute) + " ", offset=offset)

    def test_format_2_1(self):
        self.assert_sent("Short:Short-Group=ops")

    def test_format_4_0(self):
        self.assert_sent("Wide:Wide-Role=ops")

    def test_format_1_2(self):
        self.assert_sent("Long:Long-Group=ops")

    def test_format_1_2_integer_and_ipv6_address(self):
        self.assert_sent("Long:Long-Count=7")
        self.assert_sent("Long:Long-Address=2001:db8::1")

    def test_format_4_0_longest_value(self):
        """Vendor-Specific header 6, type 4, no length field: a value of 245 bytes fills the 255 bytes."""
        self.assert_sent("Wide:Wide-Role=" + "x" * 245)


PSK_KEY = "0123456789abcdef0123456789abcdef"

# a DTLS client binds a port of the test: the daemon ignores a new handshake from the port of a session it still has
TEST_SOURCE = """
		source address = @ADDRESS@
		source port = @SOURCE_PORT@"""

DTLS_PSK_CLIENT = """
id = tactester {
	include = "@DICTIONARY@"
	server radius.dtls {
		protocol = radius.dtls
		destination address = @ADDRESS@
		destination port = @PORT@""" + TEST_SOURCE + """
		tls psk id = psknas
		tls psk key = hex @PSK_KEY@
		timeout = 5
		retry = 0
	}
}
""".replace("@PSK_KEY@", PSK_KEY)


class DropFirstDatagram:
    """A UDP relay to server that drops the first datagram of the client and passes all others."""

    def __init__(self, test, server):
        self.front = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.back = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        test.addCleanup(self.front.close)
        test.addCleanup(self.back.close)
        self.front.bind((server[0], 0))
        self.back.bind((server[0], free_udp_port(server[0])))  # not the port of a session that the daemon still has
        self.back.connect(server)
        self.port = self.front.getsockname()[1]
        self.dropped = 0
        self.times = []     # time.monotonic() of each datagram of the client
        self.stop = threading.Event()
        t = threading.Thread(target=self.relay, daemon=True)
        t.start()
        test.addCleanup(t.join, 10)
        test.addCleanup(self.stop.set)

    def relay(self):
        client = None
        while not self.stop.is_set():
            for s in select.select([self.front, self.back], [], [], 0.1)[0]:
                if s is self.back:
                    data = self.back.recv(65536)
                    if client:
                        self.front.sendto(data, client)
                    continue
                data, client = self.front.recvfrom(65536)
                self.times.append(time.monotonic())
                if self.dropped:
                    self.back.send(data)
                else:
                    self.dropped = 1


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class RadiusDtlsPskDefaultCiphers(DaemonTestCase):
    """DTLS 1.2 PSK without "tls ciphers" on either side: the default TLS 1.2 lists share a PSK cipher."""

    LISTEN = {"dtls": "protocol = UDP tls = yes tls psk = yes"}
    CONFIG = """
	tls psk = yes
	device psknas {
		tls psk id = psknas
		tls psk key = hex %s
	}
""" % PSK_KEY + POLICY

    ACCEPT = ["authc ack", "Message-Authenticator=...", "Reply-Message=first", "Reply-Message=second",
              "Login-TCP-Port=2323"]

    def login(self, client):
        return run_tactester(self, self.daemon.tmp, self.daemon.address, self.daemon.ports["dtls"], "-m", "authc",
                             "-u", "alice", "-p", "alicepw", client=client, server="radius.dtls")

    def test_access_accept(self):
        self.assertEqual(self.login(DTLS_PSK_CLIENT), self.ACCEPT)

    def test_base64_key(self):
        """The same key as base64: tactester uses the decoded bytes, not the base64 text."""
        key = base64.b64encode(bytes.fromhex(PSK_KEY)).decode()
        client = DTLS_PSK_CLIENT.replace("hex " + PSK_KEY, "base64 '%s'" % key)
        self.assertEqual(self.login(client), self.ACCEPT)

    def test_hex_key_of_another_server(self):
        """The hex key of a server that -s does not select does not replace the key of the selected server."""
        client = DTLS_PSK_CLIENT.replace("\n}\n", """
	server other {
		protocol = radius.dtls
		destination address = @ADDRESS@
		destination port = @PORT@
		tls psk id = other
		tls psk key = hex ffffffffffffffffffffffffffffffff
	}
}
""")
        self.assertEqual(self.login(client), self.ACCEPT)

    def test_lost_client_hello_is_sent_again_at_the_dtls_timer(self):
        """A lost datagram of the handshake goes again after the DTLS timer of 1 s, within the 5 s of "timeout".

        With a socket BIO, OpenSSL read until the timeout of the socket and sent the ClientHello again after 5 s.
        """
        relay = DropFirstDatagram(self, (self.daemon.address, self.daemon.ports["dtls"]))
        lines = run_tactester(self, self.daemon.tmp, self.daemon.address, relay.port, "-m", "authc", "-u", "alice",
                              "-p", "alicepw", client=DTLS_PSK_CLIENT, server="radius.dtls")
        self.assertEqual(relay.dropped, 1)
        self.assertEqual(lines, self.ACCEPT)
        self.assertLess(relay.times[1] - relay.times[0], 3.0)   # the DTLS timer starts at 1 s, the socket waited 5 s


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
@needs_loopback_net
class MalformedReply(unittest.TestCase):
    """A server that answers with an attribute longer than the rest of the Access-Accept."""

    ADDRESS = "127.0.0.1"

    def serve(self, attributes, trailer, wrong=None, code=ACCESS_ACCEPT, ma_length=18):
        """Answer one request with a reply of code (default Access-Accept): attributes, Message-Authenticator, trailer.

        tactester looks for the Message-Authenticator before it dumps the
        reply, so a malformed attribute must come after it. wrong: ("ra", i)
        changes byte i of the Response Authenticator, ("ma", i) byte i of
        the Message-Authenticator before the Response Authenticator is computed.
        ma_length: the length field of the Message-Authenticator; its 16 bytes of HMAC follow the length field. None:
        the packet ends with the type of the Message-Authenticator. self.sent is set after the reply is sent;
        self.sent_at is the time.monotonic() just before the send.
        """
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(sock.close)
        sock.bind((self.ADDRESS, 0))
        port = sock.getsockname()[1]
        sock.settimeout(30)
        self.sent = threading.Event()

        def answer():
            req, peer = sock.recvfrom(4096)
            identifier, request_authenticator = req[1], req[4:20]
            ma = len(attributes) + 2
            if ma_length is None:
                attrs = attributes + bytes([radius.MESSAGE_AUTHENTICATOR]) + trailer
            else:
                attrs = attributes + bytes([radius.MESSAGE_AUTHENTICATOR, ma_length]) + bytes(16) + trailer
            head = struct.pack("!BBH", code, identifier, radius.HEADER_LEN + len(attrs))
            if ma_length is not None:
                mac = bytearray(hmac.new(SECRET.encode(), head + request_authenticator + attrs, hashlib.md5).digest())
                if wrong and wrong[0] == "ma":
                    mac[wrong[1]] ^= 1
                attrs = attrs[:ma] + bytes(mac) + attrs[ma + 16:]
                self.mac = bytes(mac)
            # RFC 2865 3: MD5(Code + Identifier + Length + Request Authenticator + Attributes + secret)
            auth = bytearray(hashlib.md5(head + request_authenticator + attrs + SECRET.encode()).digest())
            if wrong and wrong[0] == "ra":
                auth[wrong[1]] ^= 1
            self.sent_at = time.monotonic()     # before sendto(): tactester can end before sendto() returns
            sock.sendto(head + bytes(auth) + attrs, peer)
            self.sent.set()

        t = threading.Thread(target=answer, daemon=True)
        t.start()
        self.addCleanup(t.join, 30)
        return port

    def test_malformed_attribute_ends_the_dump(self):
        for name, trailer in (("longer than the rest of the packet", bytes([radius.REPLY_MESSAGE, 40]) + b"abc"),
                              ("length below 2", bytes([radius.REPLY_MESSAGE, 1]) + b"abc")):
            with self.subTest(name):
                port = self.serve(bytes([radius.REPLY_MESSAGE, 4]) + b"ok", trailer)
                with tempfile.TemporaryDirectory() as tmp:
                    lines = run_tactester(self, tmp, self.ADDRESS, port, "-m", "authc", "-u", "alice", "-p", "alicepw")
                self.assertEqual(lines, ["authc ack", "Reply-Message=ok", "Message-Authenticator=..."])

    def test_reply_with_one_wrong_byte_is_refused(self):
        """The first and the last byte of the Response Authenticator and of the Message-Authenticator."""
        for mode, code, args in (("authc", ACCESS_ACCEPT, ("-p", "alicepw")),
                                 ("acct", ACCOUNTING_RESPONSE, ("Acct-Status-Type=Start",))):
            for wrong in (("ra", 0), ("ra", 15), ("ma", 0), ("ma", 15), None):
                with self.subTest(mode=mode, wrong=wrong):
                    port = self.serve(bytes([radius.REPLY_MESSAGE, 4]) + b"ok", b"", wrong=wrong, code=code)
                    with tempfile.TemporaryDirectory() as tmp:
                        lines = run_tactester(self, tmp, self.ADDRESS, port, "-m", mode, "-u", "alice", *args)
                    if wrong:
                        self.assertEqual(lines, [mode + " nak"])
                    else:
                        self.assertEqual(lines, [mode + " ack", "Reply-Message=ok", "Message-Authenticator=..."])

    def test_message_authenticator_of_another_length_is_refused(self):
        """RFC 3579 3.2: the Message-Authenticator has a length of 18. Another length fails, also with a correct HMAC
        in the 16 bytes after the length field, and so does a packet that ends after its type."""
        for mode, code, args in (("authc", ACCESS_ACCEPT, ("-p", "alicepw")),
                                 ("acct", ACCOUNTING_RESPONSE, ("Acct-Status-Type=Start",))):
            for length, trailer in ((2, b""), (17, b""), (19, b"x"), (None, b"")):
                with self.subTest(mode=mode, length=length):
                    port = self.serve(bytes([radius.REPLY_MESSAGE, 4]) + b"ok", trailer, code=code, ma_length=length)
                    self.assertEqual(self.refused(port, mode, args), [mode + " nak"])

    def test_second_message_authenticator_is_refused(self):
        """RFC 3579 3.2: a packet has at most one Message-Authenticator; here the second one has the length 2."""
        for mode, code, args in (("authc", ACCESS_ACCEPT, ("-p", "alicepw")),
                                 ("acct", ACCOUNTING_RESPONSE, ("Acct-Status-Type=Start",))):
            with self.subTest(mode=mode):
                port = self.serve(bytes([radius.REPLY_MESSAGE, 4]) + b"ok", bytes([radius.MESSAGE_AUTHENTICATOR, 2]),
                                  code=code)
                self.assertEqual(self.refused(port, mode, args), [mode + " nak"])

    def refused(self, port, mode, args):
        """The output of tactester for a reply of serve(); the reply must come before tactester ends (no timeout)."""
        with tempfile.TemporaryDirectory() as tmp:
            lines = run_tactester(self, tmp, self.ADDRESS, port, "-m", mode, "-u", "alice", *args)
        end = time.monotonic()
        self.assertTrue(self.sent.wait(10), "the server sent no reply")
        self.assertLess(self.sent_at, end, "the server sent the reply after tactester ended (a timeout)")
        return lines

    def test_message_authenticator_as_received(self):
        """tactester zeroes the Message-Authenticator for its HMAC: it prints the received value again, also in a reply
        of almost the largest size with a last attribute longer than the rest of the packet."""
        long = (bytes([radius.REPLY_MESSAGE, 255]) + bytes(253)) * 15 + bytes([radius.REPLY_MESSAGE, 202]) + bytes(200)
        for mode, code, args in (("authc", ACCESS_ACCEPT, ("-p", "alicepw")),
                                 ("acct", ACCOUNTING_RESPONSE, ("Acct-Status-Type=Start",))):
            for name, attributes, trailer in (("short reply", bytes([radius.REPLY_MESSAGE, 4]) + b"ok", b""),
                                              ("long reply", long, bytes([radius.REPLY_MESSAGE, 255]))):  # 4067 bytes
                with self.subTest(mode=mode, reply=name):
                    port = self.serve(attributes, trailer, code=code)
                    with tempfile.TemporaryDirectory() as tmp:
                        lines = run_tactester(self, tmp, self.ADDRESS, port, "-m", mode, "-u", "alice", *args,
                                              mask=False)
                    self.assertEqual(lines[0], mode + " ack")
                    values = [line for line in lines if line.startswith("Message-Authenticator=")]
                    self.assertEqual(len(values), 1, lines)
                    self.assertIn(self.mac.hex(), values[0].replace(" ", "").replace(":", "").lower(), values[0])

    def test_two_byte_attribute_at_the_end(self):
        """An attribute of only type and length is valid at the end of the packet too."""
        port = self.serve(b"", bytes([radius.REPLY_MESSAGE, 2]))
        with tempfile.TemporaryDirectory() as tmp:
            lines = run_tactester(self, tmp, self.ADDRESS, port, "-m", "authc", "-u", "alice", "-p", "alicepw")
        self.assertEqual(lines, ["authc ack", "Message-Authenticator=...", "Reply-Message="])


def authen_reply(status, msg=b"", data=b""):
    return struct.pack("!BBHH", status, 0, len(msg), len(data)) + msg + data


def author_reply(status, args=(), msg=b"", data=b""):
    """RFC 8907 6.2: the fixed fields, the argument lengths, the server message, the data, the arguments."""
    return (struct.pack("!BBHH", status, len(args), len(msg), len(data)) + bytes(len(a) for a in args) + msg + data
            + b"".join(args))


def acct_reply(status, msg=b"", data=b""):
    return struct.pack("!HHB", len(msg), len(data), status) + msg + data


AUTHEN_PASS, AUTHEN_GETPASS, AUTHOR_PASS_ADD, ACCT_SUCCESS = 1, 5, 1, 1


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
class TacacsReply(unittest.TestCase):
    """A TACACS+ server whose replies have a length that no valid reply has, or arguments after a server message."""

    ADDRESS = "127.0.0.1"
    CLIENT = """
id = tactester {
	server tacacs.tcp {
		protocol = tacacs.tcp
		destination address = @ADDRESS@
		destination port = @PORT@
		timeout = 60
		retry = 0
	}
}
"""
    # longer than the 30 s of run_tactester(): a client that waits for a reply body that does not come fails the test
    # TACACS+ modes of tactester, and the replies before the reply of the test
    MODES = {"authc pap": (["-m", "authc", "-A", "pap"], []),
             "authc ascii": (["-m", "authc"], []),
             "authc ascii, second reply": (["-m", "authc"], [authen_reply(AUTHEN_GETPASS, b"Password: ")]),
             "authz": (["-m", "authz"], []),
             "acct": (["-m", "acct"], [])}

    def serve(self, replies, length=None, split=False):
        """Answer each packet of one connection with the next reply; length: the header length of the last reply.

        split: send the first half of each reply, wait, then the rest, so that the client gets it in two reads.
        """
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.addCleanup(srv.close)
        srv.bind((self.ADDRESS, 0))
        srv.listen(1)
        srv.settimeout(30)

        def exact(conn, n):
            data = b""
            while len(data) < n:
                chunk = conn.recv(n - len(data))
                if not chunk:
                    raise EOFError
                data += chunk
            return data

        def answer():
            try:
                conn, _ = srv.accept()
                with conn:
                    conn.settimeout(30)
                    for i, body in enumerate(replies):
                        hdr = exact(conn, 12)
                        requests.append(exact(conn, struct.unpack("!I", hdr[8:12])[0]))
                        n = length if length is not None and i == len(replies) - 1 else len(body)
                        # the version and session of the request, the next sequence number, TAC_PLUS_UNENCRYPTED_FLAG
                        reply = hdr[:2] + bytes([hdr[2] + 1, 1]) + hdr[4:8] + struct.pack("!I", n) + body
                        if split:
                            conn.sendall(reply[:len(reply) // 2])
                            time.sleep(0.5)
                            reply = reply[len(reply) // 2:]
                        conn.sendall(reply)
                        sent.append(i)
                    conn.recv(1)
            except Exception as e:
                errors.append(e)

        sent, errors, requests = [], [], []
        t = threading.Thread(target=answer, daemon=True)
        t.start()
        self.addCleanup(t.join, 30)
        self.server = (t, sent, errors, len(replies))
        self.requests = requests    # the body of each request
        return srv.getsockname()[1]

    def client(self, port, *args):
        """The output lines of tactester; the server of serve() must have sent each reply."""
        with tempfile.TemporaryDirectory() as tmp:
            lines = run_tactester(self, tmp, self.ADDRESS, port, "-u", "alice", "-p", "alicepw", *args,
                                  client=self.CLIENT, server="tacacs.tcp")
        t, sent, errors, n = self.server
        t.join(30)
        self.assertEqual((len(sent), errors), (n, []), "the server did not send each reply")
        return lines

    def test_reply_longer_than_any_valid_reply(self):
        """A reply length of almost 2 GB (no body follows) is a failed request, not a buffer of that size."""
        for name, (args, before) in self.MODES.items():
            with self.subTest(name):
                port = self.serve(before + [b""], length=0x7FFFFF00)
                self.assertEqual(self.client(port, *args), [args[1] + " nak"])

    def test_reply_shorter_than_its_fixed_fields(self):
        for name, (args, before) in self.MODES.items():
            with self.subTest(name):
                # no body follows: a client that accepts the length waits for it
                port = self.serve(before + [b""], length=2)
                self.assertEqual(self.client(port, *args), [args[1] + " nak"])

    def test_reply_length_limits(self):
        """The fixed fields alone pass; one byte less, or one byte more than the largest valid reply, fails."""
        cases = {"authc pap": (authen_reply(AUTHEN_PASS), 6 + 2 * 0xFFFF),
                 "authz": (author_reply(AUTHOR_PASS_ADD), 6 + 2 * 0xFFFF + 255 * 256),
                 "acct": (acct_reply(ACCT_SUCCESS), 5 + 2 * 0xFFFF)}
        for name, (fixed, largest) in cases.items():
            args = self.MODES[name][0]
            with self.subTest(name, length=len(fixed)):
                self.assertEqual(self.client(self.serve([fixed]), *args), [args[1] + " ack"])
            # no body follows: a client that accepts the length waits for it
            for length in (len(fixed) - 1, largest + 1):
                with self.subTest(name, length=length):
                    self.assertEqual(self.client(self.serve([b""], length=length), *args), [args[1] + " nak"])

    def test_valid_replies(self):
        replies = {"authc pap": [authen_reply(AUTHEN_PASS, b"welcome")],
                   "authc ascii": [authen_reply(AUTHEN_GETPASS, b"Password: "), authen_reply(AUTHEN_PASS, b"welcome")],
                   "acct": [acct_reply(ACCT_SUCCESS, b"recorded", b"data")],
                   # the largest replies: a stream gives them in more than one read
                   "largest authc pap": [authen_reply(AUTHEN_PASS, b"m" * 0xFFFF, b"d" * 0xFFFF)],
                   "largest acct": [acct_reply(ACCT_SUCCESS, b"m" * 0xFFFF, b"d" * 0xFFFF)]}
        for name, body in replies.items():
            with self.subTest(name):
                args = self.MODES[name.replace("largest ", "")][0]
                port = self.serve(body, split=name.startswith("largest"))
                self.assertEqual(self.client(port, *args), [args[1] + " ack"])

    def test_authen_method(self):
        """-M sets authen_method in the authorization and the accounting request (RFC 8907 6.1, 7.1); tacplus is the
        default."""
        methods = {"none": 0x01, "line": 0x03, "enable": 0x04, "local": 0x05, "tacplus": 0x06, "radius": 0x10}
        for mode, reply, offset in (("authz", author_reply(AUTHOR_PASS_ADD), 0), ("acct", acct_reply(ACCT_SUCCESS), 1)):
            for name, method in [(None, 0x06)] + list(methods.items()):
                with self.subTest(mode=mode, method=name):
                    port = self.serve([reply])
                    args = ["-M", name] if name else []
                    self.assertEqual(self.client(port, "-m", mode, *args), [mode + " ack"])
                    self.assertEqual(self.requests[0][offset], method)

    def test_unknown_authen_method(self):
        p = subprocess.run([tactester.binary(), "-M", "krb5"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           stdin=subprocess.DEVNULL, timeout=30, env=sanitizer_env(), check=False)
        self.assertEqual((p.returncode, p.stdout.decode()),
                         (255, 'Unknown TACACS+ authentication method "krb5", recognized methods are: none line enable '
                               'local tacplus radius\n'))

    def test_usage_lists_each_option_once(self):
        p = subprocess.run([tactester.binary(), "-x"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           stdin=subprocess.DEVNULL, timeout=30, env=sanitizer_env(), check=False)
        options = re.findall(r"(?m)^  (-\w)", p.stdout.decode())
        self.assertEqual((p.returncode, len(options), sorted(set(options))),
                         (255, len(set(options)), ["-A", "-C", "-I", "-M", "-P", "-R", "-S", "-T", "-d", "-m", "-p",
                                                   "-s", "-u"]))

    def test_authorization_arguments_after_a_server_message(self):
        args = [b"priv-lvl=15", b"cmd=show"]
        for name, msg, data in (("no message", b"", b""), ("message", b"hello", b""),
                                ("message and data", b"hello", b"some data")):
            with self.subTest(name):
                port = self.serve([author_reply(AUTHOR_PASS_ADD, args, msg, data)])
                self.assertEqual(self.client(port, "-m", "authz"), ["authz ack", "priv-lvl=15", "cmd=show"])

    def test_largest_authorization_reply(self):
        """255 arguments of 255 bytes, a server message and data of 65535 bytes each; tactester keeps 64 arguments."""
        args = [b"a%03d=" % i + b"x" * 250 for i in range(255)]
        port = self.serve([author_reply(AUTHOR_PASS_ADD, args, b"m" * 0xFFFF, b"d" * 0xFFFF)], split=True)
        self.assertEqual(self.client(port, "-m", "authz"), ["authz ack"] + [a.decode() for a in args[:64]])


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
@unittest.skipUnless(tls.openssl_available(), "no openssl command for the server certificate")
class TlsVersion(unittest.TestCase):
    """conn_connect() set the TLS version of each protocol on the context after SSL_new(), so it had no effect."""

    ADDRESS = "127.0.0.1"
    CLIENT = """
id = tactester {
	server @PROTOCOL@ {
		protocol = @PROTOCOL@
		destination address = @ADDRESS@
		destination port = @PORT@
		timeout = 5
		retry = 0@ALPN@
	}
}
"""

    def negotiated(self, protocol, maximum=ssl.TLSVersion.TLSv1_3, alpn=None):
        """The TLS version of the handshake of tactester with a server that accepts TLS 1.2 up to maximum.

        The reason of the server's handshake error instead, e.g. ["UNSUPPORTED_PROTOCOL"].
        """
        tmp = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, tmp)
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        ctx.minimum_version = ssl.TLSVersion.TLSv1_2
        ctx.maximum_version = maximum
        if alpn:
            ctx.set_alpn_protocols([alpn])
        ctx.load_cert_chain(*tls.self_signed(tmp, "server", "/CN=localhost"))
        sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.addCleanup(sock.close)
        sock.bind((self.ADDRESS, 0))
        sock.listen(1)
        sock.settimeout(30)
        versions = []

        def serve():
            conn, _ = sock.accept()
            try:
                with ctx.wrap_socket(conn, server_side=True) as tls_conn:
                    tls_conn.settimeout(10)
                    # the first byte of the request: tactester accepted the connection
                    versions.append(tls_conn.version() if tls_conn.recv(1) else "no request")
            except ssl.SSLError as e:
                versions.append(e.reason)
            except OSError:
                versions.append("no request")

        t = threading.Thread(target=serve, daemon=True)
        t.start()
        cfg = os.path.join(tmp, "tactester.cfg")
        with open(cfg, "w") as f:
            f.write(self.CLIENT.replace("@PROTOCOL@", protocol).replace("@ADDRESS@", self.ADDRESS)
                    .replace("@PORT@", str(sock.getsockname()[1]))
                    .replace("@ALPN@", "\n\t\ttls alpn = " + alpn if alpn else ""))
        # the server closes after the handshake: only a refusal needs the result of tactester (self.client)
        self.client = subprocess.run([tactester.binary(), "-C", cfg, "-s", protocol, "-m", "authc", "-u", "alice",
                                      "-p", "alicepw"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                     stdin=subprocess.DEVNULL, timeout=30, env=sanitizer_env(), check=False)
        t.join(30)
        return versions

    def assertSetupFailed(self):
        out = self.client.stdout.decode("utf-8", "replace")
        self.assertEqual(self.client.returncode, 255, out)
        self.assertIn("Connection setup failed", out)

    def test_radius_tls_is_tls12(self):
        self.assertEqual(self.negotiated("radius.tls"), ["TLSv1.2"])

    def test_tacacs_tls_is_tls13(self):
        self.assertEqual(self.negotiated("tacacs.tls"), ["TLSv1.3"])
        self.assertEqual(self.negotiated("tacacs.tls", maximum=ssl.TLSVersion.TLSv1_2), ["UNSUPPORTED_PROTOCOL"])
        self.assertSetupFailed()

    def test_radius_1_1_over_tls_is_tls13_or_later(self):
        """RFC 9765 3.4: RADIUS/1.1 needs TLS 1.3 or later; the daemon refuses it over TLS 1.2."""
        self.assertEqual(self.negotiated("radius.tls", alpn="radius/1.1"), ["TLSv1.3"])
        self.assertEqual(self.negotiated("radius.tls", maximum=ssl.TLSVersion.TLSv1_2, alpn="radius/1.1"),
                         ["UNSUPPORTED_PROTOCOL"])
        self.assertSetupFailed()


def s_server_options():
    """The options of "openssl s_server", or an empty set without the openssl command."""
    if not tls.openssl_available():
        return set()
    p = subprocess.run(["openssl", "s_server", "-help"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       stdin=subprocess.DEVNULL, timeout=60)
    return set(re.findall(r"^\s*(-\w+)", p.stdout.decode("utf-8", "replace"), re.M))


S_SERVER_OPTIONS = s_server_options()


def openssl_version():
    """(major, minor) of the OpenSSL of tactester, from the daemon of the same build; (0, 0) if unknown."""
    try:
        out = subprocess.run([binary(), "-v"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             stdin=subprocess.DEVNULL, timeout=60).stdout.decode("utf-8", "replace")
    except OSError:
        return (0, 0)
    m = re.search(r"/OpenSSL (\d+)\.(\d+)", out)
    return (int(m.group(1)), int(m.group(2))) if m else (0, 0)


OPENSSL_VERSION = openssl_version()     # DTLS 1.3 needs OpenSSL 4.1


class SServer:
    """ "openssl s_server -naccept 1" on a port of its own choice; output() reads what it printed.

    A thread reads the output all the time, so a full pipe cannot stop
    s_server in the middle of a handshake.
    """

    def __init__(self, test, address, options):
        self.proc = subprocess.Popen(["openssl", "s_server", "-accept", address + ":0", "-naccept", "1"] + options,
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)  # EOF ends s_server
        self.out = b""
        self.done = False
        self.cond = threading.Condition()
        reader = threading.Thread(target=self.read, daemon=True)
        reader.start()
        # in reverse: kill, wait, join the reader at the end of the output, close stdin
        test.addCleanup(self.proc.stdin.close)
        test.addCleanup(reader.join, 10)
        test.addCleanup(self.proc.wait)
        test.addCleanup(self.proc.kill)
        m = self.read_until(rb"ACCEPT \S+:(\d+)\n")
        test.assertTrue(m, "s_server did not listen:\n%s" % self.out.decode("utf-8", "replace"))
        self.port = int(m.group(1))

    def read(self):
        with self.proc.stdout:
            for data in iter(lambda: os.read(self.proc.stdout.fileno(), 65536), b""):
                with self.cond:
                    self.out += data
                    self.cond.notify_all()
        with self.cond:
            self.done = True
            self.cond.notify_all()

    def read_until(self, pattern, timeout=10):
        """The match of pattern in the output, or None after timeout or the end of the output."""
        with self.cond:
            self.cond.wait_for(lambda: self.done or re.search(pattern, self.out), timeout)
            return re.search(pattern, self.out)

    def output(self, pattern=rb"CIPHER is .*\n"):
        """The output up to pattern (a whole line); s_server may print it after tactester ended."""
        self.read_until(pattern)
        with self.cond:
            return self.out.decode("utf-8", "replace")


# the DTLS 1.2 suite of the tactester default list, also with a system cipher list without PSK suites
DTLS12_PSK_CIPHER = ("-cipher", "ECDHE-PSK-CHACHA20-POLY1305")


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
@unittest.skipUnless({"-dtls1_2", "-psk", "-psk_identity", "-alpn", "-cipher", "-naccept"} <= S_SERVER_OPTIONS, "openssl s_server has no DTLS PSK")
@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class Radius11DtlsPsk(unittest.TestCase):
    """radius.dtls with a PSK against "openssl s_server": DTLS 1.2 only, DTLS 1.2 and later with radius/1.1."""

    ADDRESS = "127.0.0.1"

    def handshake(self, version, alpn=True, options=()):
        """The output of s_server (version e.g. "-dtls1_2", and options) after one tactester request."""
        server = SServer(self, self.ADDRESS, [version, "-nocert", "-psk_identity", "psknas", "-psk", PSK_KEY,
                                              "-alpn", "radius/1.1"] + list(options))
        client = DTLS_PSK_CLIENT.replace("timeout = 5", "timeout = 1")
        if alpn:
            client = client.replace("\t\tretry = 0\n", "\t\tretry = 0\n\t\ttls alpn = radius/1.1\n")
        with tempfile.TemporaryDirectory() as tmp:
            # s_server does not answer the request: the handshake is what counts
            lines = run_tactester(self, tmp, self.ADDRESS, server.port, "-m", "authc", "-u", "alice", "-p", "alicepw",
                                  client=client, server="radius.dtls")
        self.assertEqual(lines, ["authc nak"])
        out = server.output()
        if alpn:
            self.assertIn("ALPN protocols selected: radius/1.1", out)
        return out

    def test_dtls12_server(self):
        """psk_use_session_cb() gave the DTLS 1.3 offer a TLS 1.3 session: OpenSSL stopped with "bad psk"."""
        self.assertIn("CIPHER is ECDHE-PSK-CHACHA20-POLY1305", self.handshake("-dtls1_2", options=DTLS12_PSK_CIPHER))

    @unittest.skipUnless("-dtls1" in S_SERVER_OPTIONS, "openssl s_server has no DTLS 1.0")
    def test_dtls10_server_is_refused(self):
        """DTLS 1.2 is the minimum, also with radius/1.1; @SECLEVEL=0 on both sides lets only the version refuse it."""
        weak = "PSK-AES128-CBC-SHA:@SECLEVEL=0"
        for alpn in (False, True):
            with self.subTest(alpn=alpn):
                server = SServer(self, self.ADDRESS, ["-dtls1", "-nocert", "-psk_identity", "psknas", "-psk", PSK_KEY,
                                                      "-alpn", "radius/1.1", "-cipher", weak])
                client = DTLS_PSK_CLIENT.replace("timeout = 5", "timeout = 1").replace(
                    "\t\tretry = 0\n", '\t\tretry = 0\n\t\ttls ciphers = "%s"\n' % weak
                    + ("\t\ttls alpn = radius/1.1\n" if alpn else ""))
                with tempfile.TemporaryDirectory() as tmp:
                    lines = run_tactester(self, tmp, self.ADDRESS, server.port, "-m", "authc", "-u", "alice", "-p",
                                          "alicepw", client=client, server="radius.dtls", returncode=255)
                self.assertEqual(lines, ["Connection setup failed"])
                out = server.output(rb"(CIPHER is .*|ERROR\n.*)\n")
                self.assertNotIn("CIPHER is", out)
                # the alert of tactester (OpenSSL 3), or s_server refuses the version of the ClientHello (OpenSSL 4)
                self.assertRegex(out, "alert protocol version|unsupported protocol")

    @unittest.skipUnless("-dtls1_3" in S_SERVER_OPTIONS and OPENSSL_VERSION >= (4, 1),
                         "openssl s_server or tactester has no DTLS 1.3 (OpenSSL 4.1)")
    def test_dtls13_server(self):
        """The PSK took the first TLS 1.3 cipher, with SHA-384; the server takes SHA-256 (RFC 8446 4.2.11)."""
        self.assertRegex(self.handshake("-dtls"), r"CIPHER is TLS_\w+_SHA256")

    @unittest.skipUnless("-dtls1_3" in S_SERVER_OPTIONS and OPENSSL_VERSION >= (4, 1),
                         "openssl s_server or tactester has no DTLS 1.3 (OpenSSL 4.1)")
    def test_plain_radius_dtls_is_dtls12(self):
        """Without radius/1.1, radius.dtls stays at DTLS 1.2 against a server with DTLS 1.3."""
        self.assertIn("CIPHER is ECDHE-PSK-CHACHA20-POLY1305",
                      self.handshake("-dtls", alpn=False, options=DTLS12_PSK_CIPHER))


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
@unittest.skipUnless({"-tls1_3", "-groups", "-ciphersuites", "-tlsextdebug", "-psk", "-psk_identity", "-nocert",
                      "-naccept"} <= S_SERVER_OPTIONS,
                     "openssl s_server has no TLS 1.3 options")
@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class TlsPskHelloRetryRequest(unittest.TestCase):
    """tacacs.tls with a PSK and "tls ca-file" after a HelloRetryRequest.

    The client sends a P-256 key share and the server wants P-384, so the
    server sends a HelloRetryRequest. A server with a certificate and no
    PSK takes a SHA-384 suite: psk_use_session_cb() then must offer no
    PSK, as the PSK has SHA-256, else OpenSSL stops the handshake ("bad
    psk"), and the certificate must pass "tls ca-file". A server with the
    PSK and a SHA-256 suite gets the PSK again.
    """

    ADDRESS = "127.0.0.1"
    CLIENT = """
id = tactester {
	server tacacs.tls {
		protocol = tacacs.tls
		destination address = @ADDRESS@
		destination port = @PORT@
		tls psk id = psknas
		tls psk key = hex @PSK_KEY@
		tls psk dhe-supported-groups = P-256:P-384
		tls ca-file = "@CA@"
		timeout = 1
		retry = 0
	}
}
""".replace("@PSK_KEY@", PSK_KEY)

    def login(self, options, ca):
        """(exit status of tactester, its output, the extensions of the two ClientHellos, the output of the server).

        options: the s_server options in addition to TLS 1.3, P-384 and -tlsextdebug.
        """
        server = SServer(self, self.ADDRESS, ["-tls1_3", "-groups", "P-384", "-tlsextdebug"] + options)
        cfg = os.path.join(self.tmp, "tactester.cfg")
        with open(cfg, "w") as f:
            f.write(self.CLIENT.replace("@ADDRESS@", self.ADDRESS).replace("@PORT@", str(server.port))
                    .replace("@CA@", ca))
        p = subprocess.run([tactester.binary(), "-C", cfg, "-s", "tacacs.tls", "-m", "authc", "-u", "alice",
                            "-p", "alicepw"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           stdin=subprocess.DEVNULL, timeout=30, env=sanitizer_env(), check=False)
        out = server.output(rb"(CIPHER is |ERROR).*\n")
        # key share (51) once in each ClientHello, the PSK (41) is the last extension of a ClientHello
        ext = re.findall(r"TLS client extension .* \(id=(\d+)\)", out)
        shares = [i for i, e in enumerate(ext) if e == "51"]
        self.assertEqual(len(shares), 2, "not two ClientHellos:\n" + out)
        return p.returncode, p.stdout.decode("utf-8", "replace"), (ext[:shares[1]], ext[shares[1]:]), out

    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.tmp)
        self.crt, self.key = tls.self_signed(self.tmp, "server", "/CN=localhost")
        self.certificate = ["-cert", self.crt, "-key", self.key, "-ciphersuites", "TLS_AES_256_GCM_SHA384"]

    def test_trusted_sha384_server(self):
        code, out, hellos, server = self.login(self.certificate, self.crt)
        # s_server does not answer the request
        self.assertEqual((code, out), (0, "authc nak\n"))
        self.assertEqual(("41" in hellos[0], "41" in hellos[1]), (True, False), server)
        self.assertIn("CIPHER is TLS_AES_256_GCM_SHA384", server)

    def test_untrusted_sha384_server(self):
        other = tls.self_signed(self.tmp, "other", "/CN=localhost")[0]
        code, out, hellos, server = self.login(self.certificate, other)
        self.assertEqual((code, out), (255, "Connection setup failed\n"))
        self.assertEqual(("41" in hellos[0], "41" in hellos[1]), (True, False), server)

    def test_psk_sha256_server(self):
        """The server with the PSK keeps SHA-256: the second ClientHello offers the PSK again."""
        code, out, hellos, server = self.login(["-nocert", "-psk_identity", "psknas", "-psk", PSK_KEY,
                                                "-ciphersuites", "TLS_AES_128_GCM_SHA256"], self.crt)
        self.assertEqual((code, out), (0, "authc nak\n"))
        self.assertEqual(("41" in hellos[0], "41" in hellos[1]), (True, True), server)
        self.assertIn("CIPHER is TLS_AES_128_GCM_SHA256", server)


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class TacacsTlsPsk(TlsTestCase):
    """tacacs.tls with a PSK against the daemon: the PSK hash of tactester and the suite of the daemon must agree.

    tactester gives the PSK SHA-256 unless "tls cipher-suites" names
    another suite first (RFC 8446 4.2.11). The daemon gives the PSK the
    hash of the suite that it takes.
    """

    BODY = None
    CLIENTS = {}
    CLIENT = """
id = tactester {
	server tacacs.tls {
		protocol = tacacs.tls
		destination address = @ADDRESS@
		destination port = @PORT@
		tls psk id = psknas
		tls psk key = hex @PSK_KEY@
		timeout = 5
		retry = 0@SUITES@
	}
}
""".replace("@PSK_KEY@", PSK_KEY)

    def login(self, daemon_suites, client_suites=None):
        body = TLS_PSK.replace("\ttls cipher-suites = TLS_AES_128_GCM_SHA256\n",
                               "\ttls cipher-suites = %s\n" % daemon_suites if daemon_suites else "")
        d = self.start_daemon(body + policy(("psknas", "localhost")), listen={"psk": "tls = yes tls psk = yes"})
        client = self.CLIENT.replace("@SUITES@", "\n\t\ttls cipher-suites = " + client_suites if client_suites else "")
        with tempfile.TemporaryDirectory() as tmp:
            return run_tactester(self, tmp, d.address, d.ports["psk"], "-m", "authc", "-u", "alice", "-p", "alicepw",
                                 client=client, server="tacacs.tls")

    def test_daemon_default_suites(self):
        self.assertEqual(self.login(None), ["authc ack"])

    def test_daemon_sha256_suite(self):
        self.assertEqual(self.login("TLS_AES_128_GCM_SHA256"), ["authc ack"])

    def test_daemon_sha384_suite_needs_the_client_suite(self):
        # the first suite of the client gives the PSK hash, also with a SHA-256 suite after it
        self.assertEqual(self.login("TLS_AES_256_GCM_SHA384", "TLS_AES_256_GCM_SHA384:TLS_AES_128_GCM_SHA256"),
                         ["authc ack"])


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
class RadiusOverTlsWithCertificates(TlsTestCase):
    """The radius.tls and radius.dtls servers of the sample tactester.cfg, and radius.tls with "tls alpn = radius/1.1"."""

    LISTEN = {"tls": "tls = yes aaa.protocol = radius.tls", "dtls": "protocol = UDP tls = yes aaa.protocol = radius.dtls"}
    BODY = TLS_REALM + RADIUS_DEVICES + RADSEC
    CLIENT = """
id = tactester {
	include = "@DICTIONARY@"
	server s {
		protocol = @PROTOCOL@
		destination address = @ADDRESS@
		destination port = @PORT@@SOURCE@
		tls cert-file = "%s"
		tls key-file = "%s"
		tls ca-file = "%s"
		tls sni = localhost
		timeout = 5
		retry = 0@ALPN@
	}
}
"""

    def login(self, protocol, alpn):
        client = self.CLIENT % (self.certs["certnas"][0], self.certs["certnas"][1], self.ca.cert)
        client = client.replace("@PROTOCOL@", protocol).replace("@ALPN@", "\n\t\ttls alpn = radius/1.1" if alpn else "")
        client = client.replace("@SOURCE@", TEST_SOURCE if protocol == "radius.dtls" else "")
        port = self.daemon.ports["tls" if protocol == "radius.tls" else "dtls"]
        return run_tactester(self, self.daemon.tmp, self.daemon.address, port, "-m", "authc", "-u", "alice",
                             "-p", "alicepw", client=client, server="s")

    def test_access_accept(self):
        # radius.dtls with radius/1.1 needs DTLS 1.3: a ClientHello in 2 datagrams, then encrypted records
        cases = [("radius.tls", False), ("radius.tls", True), ("radius.dtls", False)]
        if "dtls1.3" in features():
            cases.append(("radius.dtls", True))
        for protocol, alpn in cases:
            with self.subTest(protocol=protocol, alpn=alpn):
                if protocol == "radius.dtls" and not tls.dtls_client_available():
                    self.skipTest("openssl has no DTLS 1.2")
                lines = self.login(protocol, alpn)
                self.assertEqual(lines[0], "authc ack", lines)
                self.assertIn("Reply-Message=certnas", lines)
                # RADIUS/1.1 has no Message-Authenticator (RFC 9765 5.2): the daemon took the ALPN
                self.assertEqual("Message-Authenticator=..." in lines, not alpn, lines)


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
class TlsSetupFailure(unittest.TestCase):
    """tactester stops when it cannot set up TLS, and sends nothing in plain text."""

    ADDRESS = "127.0.0.1"
    CLIENT = """
id = tactester {
	server tacacs.tls {
		protocol = tacacs.tls
		destination address = @ADDRESS@
		destination port = @PORT@
		tls ciphers = NO-SUCH-CIPHER
		timeout = 5
		retry = 0
	}
}
"""

    def test_invalid_tls_ciphers(self):
        sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.addCleanup(sock.close)
        sock.bind((self.ADDRESS, 0))
        sock.listen(1)
        sock.settimeout(30)
        received = []

        def serve():
            conn, _ = sock.accept()
            with conn:
                conn.settimeout(30)
                received.append(conn.recv(4096))

        t = threading.Thread(target=serve, daemon=True)
        t.start()
        with tempfile.TemporaryDirectory() as tmp:
            cfg = os.path.join(tmp, "tactester.cfg")
            with open(cfg, "w") as f:
                f.write(self.CLIENT.replace("@ADDRESS@", self.ADDRESS).replace("@PORT@", str(sock.getsockname()[1])))
            p = subprocess.run([tactester.binary(), "-C", cfg, "-s", "tacacs.tls", "-m", "authc", "-u", "alice",
                                "-p", "alicepw"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               stdin=subprocess.DEVNULL, timeout=30, env=sanitizer_env(), check=False)
        t.join(30)
        out = p.stdout.decode("utf-8", "replace")
        self.assertEqual(received, [b""], out)
        # exit(-1) after the message: a crash or a sanitizer report must not pass as the refusal
        self.assertEqual(p.returncode, 255, out)
        self.assertIn("Connection setup failed", out)
        self.assertNotRegex(out, r"Sanitizer|runtime error:")


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
class SourcePort(unittest.TestCase):
    """"source port" binds the client socket to that port of the source address."""

    ADDRESS = "127.0.0.1"
    CLIENT = """
id = tactester {
	server u {
		protocol = radius.udp
		destination address = @ADDRESS@
		destination port = @PORT@@SOURCE@
		key = @SECRET@
		timeout = 1
		retry = 0
	}
}
"""

    def test_request_comes_from_the_source_port(self):
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as server, tempfile.TemporaryDirectory() as tmp:
            server.bind((self.ADDRESS, free_udp_port(self.ADDRESS)))
            port = free_udp_port(self.ADDRESS)
            client = self.CLIENT.replace("@SOURCE@", TEST_SOURCE.replace("@SOURCE_PORT@", str(port)))
            # the server does not answer: tactester gives up after its timeout
            self.assertEqual(run_tactester(self, tmp, self.ADDRESS, server.getsockname()[1], "-m", "authc", "-u",
                                           "alice", "-p", "alicepw", client=client, server="u"), ["authc nak"])
            server.settimeout(5)
            _, source = server.recvfrom(4096)
        self.assertEqual(source, (self.ADDRESS, port))

    def test_source_port_needs_a_source_address(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = run_tactester(self, tmp, self.ADDRESS, 1812, "-P", client=self.CLIENT.replace(
                "@SOURCE@", "\n\t\tsource port = 1813"), server="u", returncode=78)
        self.assertIn("Source port needs a source address", "\n".join(out))


@unittest.skipUnless(tactester.binary(), "no tactester; run-tests builds it only with OpenSSL")
class RequestSize(unittest.TestCase):
    """tactester sends a request of up to 4096 bytes (RFC 2865 3) and refuses a larger one before it writes it."""

    ADDRESS = "127.0.0.1"

    def send(self, mode, attributes, requests=None, client=CLIENT, returncode=0):
        """tactester against a server that answers one request: its output lines and the size of the request.

        requests, a list, gets the request.
        """
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(sock.close)
        sock.bind((self.ADDRESS, 0))
        sock.settimeout(5)
        sizes = []
        done = threading.Event()

        def answer():
            # until tactester exits: a request comes before that, or never
            while not select.select([sock], [], [], 0.05)[0]:
                if done.is_set():
                    return
            req, peer = sock.recvfrom(65536)
            sizes.append(len(req))
            if requests is not None:
                requests.append(req)
            attrs = bytes([radius.MESSAGE_AUTHENTICATOR, 18]) + bytes(16)
            code = ACCESS_ACCEPT if mode == "authc" else ACCOUNTING_RESPONSE
            head = struct.pack("!BBH", code, req[1], radius.HEADER_LEN + len(attrs))
            mac = hmac.new(SECRET.encode(), head + req[4:20] + attrs, hashlib.md5).digest()
            attrs = attrs[:2] + mac
            auth = hashlib.md5(head + req[4:20] + attrs + SECRET.encode()).digest()
            sock.sendto(head + auth + attrs, peer)

        t = threading.Thread(target=answer, daemon=True)
        t.start()
        args = ["-m", mode, "-u", "alice"] + (["-p", "alicepw"] if mode == "authc" else []) + attributes
        try:
            with tempfile.TemporaryDirectory() as tmp:
                lines = run_tactester(self, tmp, self.ADDRESS, sock.getsockname()[1], *args, client=client,
                                      returncode=returncode)
        finally:    # also when run_tactester() fails: the thread must stop before cleanup closes sock
            done.set()
            t.join(10)
        sock.setblocking(False)
        try:    # a request that came after answer() stopped waiting
            sizes.append(len(sock.recv(65536)))
        except BlockingIOError:
            pass
        return lines, sizes

    def fill(self, mode, size):
        """Class attributes that make the request of mode size bytes long."""
        _, sizes = self.send(mode, ["Class=x"])
        self.assertEqual(len(sizes), 1)
        room = size - sizes[0] + 3          # "Class=x" is 3 bytes
        attributes = []
        while room:
            n = min(room, 255)
            if room - n in (1, 2):          # an attribute has at least 3 bytes
                n = room - 3
            attributes.append("Class=" + "x" * (n - 2))
            room -= n
        return attributes

    def test_request_of_4096_bytes(self):
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                lines, sizes = self.send(mode, self.fill(mode, 4096))
                self.assertEqual(sizes, [4096], lines)
                self.assertEqual(lines[0], mode + " ack", lines)

    def test_request_of_4097_bytes(self):
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                lines, sizes = self.send(mode, self.fill(mode, 4097))
                self.assertEqual((lines, sizes), ([mode + " nak"], []))

    def test_attributes_one_byte_past_the_buffer(self):
        """The attributes end one byte after the 4096 bytes of the packet buffer (the check of each attribute)."""
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                lines, sizes = self.send(mode, self.fill(mode, 4096 + 18 + 1))
                self.assertEqual((lines, sizes), ([mode + " nak"], []))

    def test_vendor_specific_attribute(self):
        """The length of a Vendor-Specific attribute counts its type, length and vendor id (RFC 2865 5.26)."""
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                requests = []
                lines, _ = self.send(mode, ["Cisco:Cisco-AVPair=ab"], requests)
                self.assertEqual(lines[0], mode + " ack", lines)
                attrs, vsa = requests[0][radius.HEADER_LEN:], None
                while len(attrs) >= 2 and attrs[1] >= 2:
                    if attrs[0] == 26:
                        vsa = attrs[:attrs[1]]
                    attrs = attrs[attrs[1]:]
                # type 26, length 10, vendor 9, then Cisco-AVPair (1), length 4, "ab"
                self.assertEqual(vsa, bytes([26, 10]) + struct.pack("!I", 9) + bytes([1, 4]) + b"ab")

    def test_vendor_specific_attribute_over_255_bytes(self):
        """Format 1, 2: header 6, type 1, length 2 and a value of 247 bytes do not fit the length byte of attribute 26."""
        client = CLIENT.replace("\tserver ", VENDOR_DICTIONARIES + "\tserver ", 1)
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                lines, sizes = self.send(mode, ["Long:Long-Group=" + "x" * 247], client=client)
                self.assertEqual((lines, sizes), ([mode + " nak"], []))

    def test_ipv6_address_without_a_vendor(self):
        """The first colon of the value was taken for the separator of the vendor: "missing value"."""
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                requests = []
                lines, _ = self.send(mode, ["NAS-IPv6-Address=2001:db8::1"], requests)
                self.assertEqual(lines[0], mode + " ack", lines)
                attr = bytes([95, 18]) + socket.inet_pton(socket.AF_INET6, "2001:db8::1")
                self.assertIn(attr, requests[0][radius.HEADER_LEN:])

    def test_vendor_name_with_an_equals_sign(self):
        """The name before the first "=" was taken for the attribute name, so "Acme=Lab:Role" was unknown."""
        client = CLIENT.replace("\tserver ", '\tradius.dictionary "Acme=Lab" 64996 {\n\t\tattribute Role 1 string\n\t}\n\tserver ', 1)
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                requests = []
                lines, _ = self.send(mode, ["Acme=Lab:Role=ops"], requests, client=client)
                self.assertEqual(lines[0], mode + " ack", lines)
                self.assertIn(bytes([26, 11]) + struct.pack("!I", 64996) + bytes([1, 5]) + b"ops",
                              requests[0][radius.HEADER_LEN:])

    def test_more_attributes_than_tactester_takes(self):
        """aaa_set() refused the 65th attribute, and tactester sent the request without it."""
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                lines, sizes = self.send(mode, ["NAS-Port=1"] * 65, returncode=255)
                self.assertEqual(sizes, [], lines)
                self.assertIn("more than 64 attributes", lines)

    def test_server_stops_when_tactester_fails(self):
        """A failed run_tactester() left answer() polling a socket that cleanup closes: a ValueError in the thread."""
        before = set(threading.enumerate())
        with self.assertRaises(AssertionError):
            self.send("authc", ["NAS-Port=1"] * 65)     # tactester exits with 255, no request
        self.assertEqual([t for t in threading.enumerate() if t not in before], [])

    def test_attribute_type_without_an_encoder(self):
        """An octets attribute: tactester wrote a Vendor-Specific attribute with no sub-attribute and sent it."""
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                lines, sizes = self.send(mode, ["Microsoft:MS-CHAP-Challenge=0123"], returncode=255)
                self.assertEqual(sizes, [], lines)
                self.assertIn("RADIUS attribute 'Microsoft:MS-CHAP-Challenge': type not supported", lines)

    def test_attribute_type_without_an_encoder_in_a_full_request(self):
        """The size check came first: with 11 bytes left, the request gave "nak", not the message."""
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                attributes = self.fill(mode, 4096 + 18 - 11) + ["Microsoft:MS-CHAP-Challenge=0123"]
                lines, sizes = self.send(mode, attributes, returncode=255)
                self.assertEqual(sizes, [], lines)
                self.assertIn("RADIUS attribute 'Microsoft:MS-CHAP-Challenge': type not supported", lines)

    def test_error_message_without_the_value(self):
        """A value can be a secret: the messages of a refused attribute printed the whole argument."""
        for attributes, text in ((["No-Such-Attribute=SECRET"], "RADIUS attribute 'No-Such-Attribute' unknown"),
                                 (["Microsoft:MS-CHAP-Challenge=SECRET"], "RADIUS attribute 'Microsoft:MS-CHAP-Challenge': type not supported"),
                                 (["Reply-Message=SECRET"] * 65, "more than 64 attributes")):
            with self.subTest(text=text):
                lines, sizes = self.send("authc", attributes, returncode=255)
                self.assertEqual(sizes, [], lines)
                self.assertIn(text, lines)
                self.assertFalse([l for l in lines if "SECRET" in l], lines)

    def test_attributes_past_the_buffer(self):
        """The attributes alone are longer than the 4096 bytes of the packet buffer."""
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                lines, sizes = self.send(mode, ["Class=" + "x" * 253] * 20)
                self.assertEqual((lines, sizes), ([mode + " nak"], []))

    def test_value_longer_than_an_attribute(self):
        """253 bytes is the longest value: the length field of an attribute has one byte."""
        for mode in ("authc", "acct"):
            with self.subTest(mode=mode):
                lines, sizes = self.send(mode, ["Class=" + "x" * 254])
                self.assertEqual((lines, sizes), ([mode + " nak"], []))


if __name__ == "__main__":
    unittest.main()

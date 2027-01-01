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


"""TACACS+ over TLS (RFC 9887), TLS 1.3 PSK, RADIUS over TLS and over DTLS.

The certificates come from a CA made for the test class (tactest.tls.CA,
the openssl command); nothing is kept in the tree. Skipped without the
openssl command or in a build without OpenSSL.
"""

import contextlib
import errno
import functools
import hashlib
import hmac
import os
import re
import resource
import select
import shlex
import shutil
import signal
import socket
import ssl
import string
import struct
import subprocess
import syslog
import tempfile
import threading
import time
import unittest
from unittest import mock

from tactest import (LINUX, SOURCE, DaemonTestCase, Stub, Syslog, cpu_seconds, features, needs_epoll, needs_loopback_net,
                     needs_syslog, needs_udp_diag, needs_wchan, radius, sample, syslog_outside, tacacs, tls, udp_diag_missing,
                     wchan)
from tactest.daemon import (alive, binary, candidate_ports, complete_lines, exiting, forked, free_udp_port, parse_only,
                            proc_stat, process_title, sigstop, spawnd_queue, udp_sockets, unix_diag_missing)
from tactest.failing_alloc import FailingAlloc, cannot_fail_alloc
from test_eap import CRL_PL_MODULE, CrlPerlModuleBasedir, chain_file, crl_names, crl_perl_missing, revoke
from test_process import DoneMessagesWaitForSpawnd, resume

TACTEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tactest")

TLS_REALM = """
	tls cert-file = "%(server_crt)s"
	tls key-file = "%(server_key)s"
	tls ca-file = "%(ca)s"
"""

DEVICES = """
	device certnas.tactest {
		welcome banner = "certnas\\n"
	}
	device ipnas {
		address = 127.0.0.9
		key = ipkey
		tls.peer.cert.validation = none
	}
"""


def policy(devices=("certnas.tactest", "ipnas", "localhost")):
    """alice; shell authorization answers which device and transport the daemon saw, as tactest-* AV pairs."""
    lines = "".join("\t\t\t\tif (device.name == %s) set tactest-device = %s\n" % (d, d.split(".")[0])
                    for d in devices)
    return """
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile shell {
		script {
			if (service == shell) {
%s				if (conn.transport == tls) set tactest-transport = tls
				if (conn.transport == tcp) set tactest-transport = tcp
				permit
			}
		}
	}
	ruleset {
		rule { script { profile = shell permit } }
	}
""" % lines


POLICY = DEVICES + policy()


def need_tls():
    if not tls.openssl_available():
        raise unittest.SkipTest("no openssl command to make certificates")
    if "openssl" not in features():
        raise unittest.SkipTest("tac_plus-ng built without OpenSSL")


class TlsTestCase(DaemonTestCase):
    """A daemon with a CA of its own; CONFIG is formatted with the paths of its certificates.

    CLIENTS maps a name to the subject of its client certificate, or to
    (subject, subjectAltName), or to (subject, subjectAltName, aki) where
    aki is the authorityKeyIdentifier form (see tls.CA.issue). BODY =
    None: the tests start their own daemons (cls.paths for the
    certificates).
    """

    BODY = ""
    CLIENTS = {"certnas": "/CN=certnas.tactest", "nobody": "/CN=nobody.tactest"}

    @classmethod
    def setUpClass(cls):
        need_tls()
        cls.ca = tls.CA(cls.__name__ + "-ca")
        cls.certs = {}
        for name, spec in cls.CLIENTS.items():
            subject, san, aki = (spec, None, "keyid") if isinstance(spec, str) else (spec + ("keyid",))[:3]
            cls.certs[name] = cls.ca.issue(name, subject, san=san, aki=aki)
        cls.paths = dict(ca=cls.ca.cert, server_crt=cls.ca.server[0], server_key=cls.ca.server[1])
        cls.CONFIG = None if cls.BODY is None else cls.BODY % cls.paths
        try:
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

    def context(self, client=None, **kw):
        return self.ca.context(self.certs[client] if client else None, **kw)

    def connect_tls(self, client="certnas", listener="tls", **kw):
        kw.setdefault("server_hostname", "localhost")
        kw.setdefault("timeout", 10.0)
        return self.connect(listener=listener, tls=self.context(client), **kw)

    def relay(self, version, listener=None, split=()):
        """A tls.RecordVersionRelay to the first listener, or to ports[listener]."""
        d = self.daemon
        r = tls.RecordVersionRelay(d.addr if listener is None else (d.address, d.ports[listener]), version, split=split)
        self.addCleanup(r.close)
        return r

    def connect_tls_in_record(self, version, listener=None, client="certnas"):
        """connect_tls() with the ClientHello in a record of that version (RFC 8446 5.1 allows 0x0301 and 0x0303)."""
        sock = socket.create_connection(self.relay(version, listener).addr, timeout=10.0)
        try:
            sock = self.context(client).wrap_socket(sock, server_hostname="localhost")
        except Exception:
            sock.close()
            raise
        return self.connect(sock=sock, timeout=10.0)

    def assertRefused(self, connect, login=lambda c: c.pap("alice", "alicepw")):
        """The handshake or the first request fails; how depends on when the daemon gives up.

        A TLS 1.3 server checks the client certificate after the client's
        handshake already finished, so the refusal may show up only when
        the first request is sent or its reply read.
        """
        with self.assertRaises((tacacs.Closed, ssl.SSLError, ConnectionError)):
            login(connect())

    def assertProtocolVersionRefused(self, connect):
        """The daemon answers the ClientHello with a protocol_version alert, not some other failure."""
        with self.assertRaises(ssl.SSLError) as cm:
            connect()
        self.assertEqual(cm.exception.reason, "TLSV1_ALERT_PROTOCOL_VERSION", cm.exception)

    def device_and_transport(self, conn):
        r = conn.author("alice", ["service=shell", "cmd="])
        self.assertTrue(r.ok, r)
        return dict(a.split("=", 1) for a in r.args if a.startswith("tactest-"))

    def assertDatagramsKeepTheConnection(self, body, datagrams, silent=False, debug=0):
        """users_inc() at "last-recently-used limit" evicts the oldest context; a dropped datagram must not.

        silent: the datagram also gets no reply and leaves no socket (a first fragment of a ClientHello, which would
        get a HelloVerifyRequest or wait for its cookie without a user). Returns the daemon.
        """
        d = self.start_daemon(body + "\tlast-recently-used limit = 1\n", udp=True, listen=self.LISTEN, debug=debug)
        for name, datagram in datagrams:
            with self.subTest(name):
                c = self.connect(daemon=d)
                c.pap("alice", "alicepw")   # the answer shows that the worker has the connection
                if not silent:
                    self.radius("radsecret", daemon=d, listener="dtls", source="127.0.0.9").send_raw(datagram)
                    self.assertFalse(c.closed(timeout=2.0), "the datagram evicted the TACACS+ connection")
                    continue
                with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:     # one sender for all checks
                    s.bind(("127.0.0.9", free_udp_port("127.0.0.9")))
                    s.connect((d.address, d.ports["dtls"]))
                    s.send(datagram)
                    self.assertFalse(c.closed(timeout=2.0), "the datagram evicted the TACACS+ connection")
                    self.assertEqual(select.select([s], [], [], 0.5)[0], [], "a reply to the datagram")
                    self.assertNotIn(s.getsockname(), [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])],
                                     "a socket of the daemon for the datagram")
        return d


class TacacsOverTls(TlsTestCase):
    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + POLICY

    def test_pap_over_tls(self):
        c = self.connect_tls()
        self.assertEqual(c.sock.version(), "TLSv1.3")
        self.assertTrue(c.pap("alice", "alicepw").ok)
        self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")

    def test_ascii_login_over_tls(self):
        self.assertEqual(self.connect_tls().ascii_login("alice", "alicepw").statuses, ["GETPASS", "PASS"])

    def test_device_by_certificate_name(self):
        """The common name of the client certificate selects the device, not the address."""
        self.assertEqual(self.device_and_transport(self.connect_tls()),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})

    @needs_loopback_net
    def test_device_by_address_without_client_certificate(self):
        """Only where the device of the address doesn't ask for one (tls.peer.cert.validation = none)."""
        self.assertEqual(self.device_and_transport(self.connect_tls(client=None, source="127.0.0.9")),
                         {"tactest-device": "ipnas", "tactest-transport": "tls"})

    def test_no_client_certificate_is_refused_by_default(self):
        self.assertRefused(lambda: self.connect_tls(client=None))

    @needs_loopback_net
    def test_unknown_certificate_name_falls_back_to_the_address(self):
        self.assertEqual(self.device_and_transport(self.connect_tls(client="nobody", source="127.0.0.9")),
                         {"tactest-device": "ipnas", "tactest-transport": "tls"})

    def test_untrusted_client_certificate_is_refused(self):
        other = tls.CA("other-ca")
        self.addCleanup(other.remove)
        ctx = self.ca.context(other.issue("certnas", "/CN=certnas.tactest"))
        self.assertRefused(lambda: self.connect(listener="tls", tls=ctx, server_hostname="localhost", timeout=10.0))

    def test_tls12_is_refused(self):
        """RFC 9887 requires TLS 1.3: a listener without aaa.protocol refuses a TLS 1.2 handshake."""
        self.assertProtocolVersionRefused(lambda: self.connect(
            listener="tls", tls=self.context("certnas", minimum=ssl.TLSVersion.TLSv1_2, maximum=ssl.TLSVersion.TLSv1_2),
            server_hostname="localhost", timeout=10.0))

    def test_obfuscated_packet_over_tls_is_refused(self):
        """RFC 9887: no obfuscation over TLS; a packet without TAC_PLUS_UNENCRYPTED_FLAG gets ERROR, then the close."""
        c = self.connect_tls()
        pkt = tacacs.Packet.authen_start(user="alice", data="alicepw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                         version=tacacs.VERSION_ONE)
        c.send_raw(pkt.encode("tactest"))
        r = tacacs.AuthenReply(c.recv())
        self.assertEqual((r.status_name, r.server_msg), ("ERROR", "Peers MUST NOT use Obfuscation with TLS."), r)
        self.assertTrue(c.closed(), "the connection stays open")

    def test_plain_tacacs_on_a_tls_listener_is_refused(self):
        c = self.connect(listener="tls", timeout=2.0)
        with self.assertRaises((tacacs.Closed, TimeoutError)):
            c.pap("alice", "alicepw")

    def test_plain_listener_still_plain(self):
        self.assertEqual(self.device_and_transport(self.connect()),
                         {"tactest-device": "localhost", "tactest-transport": "tcp"})


class TlsDataWithoutMemory(TlsTestCase):
    """The worker gets no memory for the tls_data of a TLS connection: it logs that and exits with EX_OSERR.

    spawnd starts a new worker, which serves the next connection.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = None

    def fail_one_connection(self):
        alloc = FailingAlloc("calloc", tls.TLS_DATA_SIZE)
        self.addCleanup(alloc.remove)
        with alloc.environ():
            d = self.start_daemon((TLS_REALM + POLICY) % self.paths, listen=self.LISTEN)
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok)    # the worker has read its configuration
        alloc.arm()
        with self.assertRaises((tacacs.Closed, ssl.SSLError, ConnectionError)):
            self.connect_tls(daemon=d).pap("alice", "alicepw")
        pid = alloc.failed()
        d.baseline.forget(pid)
        self.assertEqual(alloc.exit_code(pid), os.EX_OSERR)
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok)
        self.assertNotIn(pid, d.workers())

    def test_worker_exits_and_a_new_one_serves(self):
        self.fail_one_connection()

    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    def test_worker_logs_the_failure(self):
        why = cannot_fail_alloc("tac_plus-ng")
        if why:     # before syslog_outside(): a skip in the namespace run fails the outer test
            self.skipTest(why)
        if syslog_outside(self):
            return
        log = Syslog(self)
        self.fail_one_connection()
        text = re.compile(rb"calloc \(\S*memops\.c:\d+\): Cannot allocate memory")
        deadline = time.monotonic() + 5
        while not any(text.search(m) for m in log.messages) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertEqual(len([m for m in log.messages if text.search(m)]), 1, log.messages)


@needs_loopback_net
class PeerCertSan(TlsTestCase):
    """The subjectAltNames of a client certificate select the device; a DNS name in there crashed the worker.

    accept_control_tls() keeps the DNS names of the certificate in an
    array of pointers, but allocated it with one byte per name: the first
    DNS name looked at wrote 8 bytes into a 2-byte block. On musl (Alpine)
    the worker died with SIGSEGV when that memory was freed, on glibc the
    heap was quietly damaged; AddressSanitizer reports it at once. Found
    with Cisco IOS-XR and a certificate from an EST server: DNS name
    first, then the IP address of the device. An IP address SAN that
    comes first selects the device before any DNS name is looked at, so
    the order matters.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + """
	device xr {
		address = 127.0.0.65
		key = xrkey
	}
	device dnsnas.tactest {
	}
""" + policy(("xr", "dnsnas.tactest", "localhost"))
    CLIENTS = {
        # the shape from the field: CN first, then serialNumber; DNS name, then the address
        "dns_then_ip": ("/CN=xr.tactest.invalid/serialNumber=e3d752c5",
                        "DNS:xr.tactest.invalid, IP:127.0.0.65"),
        "dns_names": ("/CN=other.tactest.invalid", "DNS:a.tactest.invalid, DNS:b.tactest.invalid, "
                      "DNS:c.tactest.invalid, DNS:d.tactest.invalid, DNS:dnsnas.tactest"),
        "ip_then_dns": ("/CN=xr.tactest.invalid", "IP:127.0.0.65, DNS:xr.tactest.invalid"),
        "ip_twice": ("/serialNumber=e3d752c5/CN=xr.tactest.invalid", "IP:127.0.0.65, IP:127.0.0.65"),
    }

    def device(self, client, source="127.0.0.65", single_connect=False):
        c = self.connect_tls(client, source=source, single_connect=single_connect)
        self.assertTrue(c.pap("alice", "alicepw").ok)
        return self.device_and_transport(c)["tactest-device"]

    def test_dns_san_before_ip_san(self):
        self.assertEqual(self.device("dns_then_ip"), "xr")

    def test_dns_san_before_ip_san_single_connection(self):
        self.assertEqual(self.device("dns_then_ip", single_connect=True), "xr")

    def test_dns_san_before_ip_san_from_another_address(self):
        """IP:127.0.0.65 (device xr) from 127.0.0.9 selects nothing, and no device has the DNS name.

        An IP address SAN selects a device only if it is the peer's address,
        so the device of the address (localhost) answers, not xr.
        """
        self.assertEqual(self.device("dns_then_ip", source="127.0.0.9"), "localhost")

    def test_several_dns_sans(self):
        self.assertEqual(self.device("dns_names", source="127.0.0.9"), "dnsnas")

    def test_ip_san_before_dns_san(self):
        self.assertEqual(self.device("ip_then_dns"), "xr")

    def test_ip_san_twice(self):
        self.assertEqual(self.device("ip_twice"), "xr")


class AutoDetect(TlsTestCase):
    """#236: "tls auto-detect = yes" in the realm made the daemon expect TLS only where spawnd said "tls = yes".

    With auto-detection, TLS and plain TACACS+ share a port: the first
    bytes of a connection decide. Before 238653a a TLS session on a plain
    listener was dropped after the handshake ("rejected [tac_read]"); with
    238653a alone plain sessions broke instead (fixed in 0a1e650).
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + "\ttls auto-detect = yes\n" + POLICY

    def test_issue236_tls_on_a_listener_without_tls(self):
        self.assertEqual(self.device_and_transport(self.connect_tls(listener=None)),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})

    def test_issue236_plain_on_a_listener_without_tls(self):
        self.assertEqual(self.device_and_transport(self.connect()),
                         {"tactest-device": "localhost", "tactest-transport": "tcp"})

    def test_issue236_both_on_a_tls_listener(self):
        """With "tls = yes" on the listener, auto-detection is the fallback to plain TACACS+."""
        self.assertEqual(self.device_and_transport(self.connect_tls()),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})
        self.assertEqual(self.device_and_transport(self.connect(listener="tls")),
                         {"tactest-device": "localhost", "tactest-transport": "tcp"})

    def test_tls12_record_version_on_a_listener_without_tls(self):
        """RFC 8446 5.1: the record of the first ClientHello may say 0x0303 (LibreSSL clients with TLS 1.2 minimum)."""
        self.assertEqual(self.device_and_transport(self.connect_tls_in_record(0x0303)),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})


def client_hello(record_version):
    """The ClientHello of Python's ssl module, with the record layer version 3.<record_version>.

    RFC 5246 appendix E.1: a client may send any {03,XX} as the record
    version of its first ClientHello, for example {03,00}; RFC 8446
    section 5.1 allows 0x0301 and 0x0303.
    """
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    obj = ctx.wrap_bio(ssl.MemoryBIO(), out := ssl.MemoryBIO())
    try:
        obj.do_handshake()
    except ssl.SSLWantReadError:
        pass
    hello = out.read()
    return hello[:2] + bytes([record_version]) + hello[3:]


class AutoDetectRecordVersion(TlsTestCase):
    """Auto-detection takes a ClientHello with every record version 3.x (43a0aa99 took 3.1 and 3.3 only)."""

    BODY = TLS_REALM + "\ttls auto-detect = yes\n\ttls min version = TLSv1.2\n" + POLICY

    def answer(self, record_version):
        with socket.create_connection(self.daemon.addr, timeout=5.0) as s:
            s.sendall(client_hello(record_version))
            try:
                return s.recv(5)
            except (ConnectionError, TimeoutError):
                return b""

    def test_record_versions(self):
        for v in (0, 1, 2, 3):
            with self.subTest(record_version="3.%d" % v):
                self.assertEqual(self.answer(v)[:1], b"\x16", "no TLS handshake record in the answer")


class ListenerTlsAuto(TlsTestCase):
    """#236, second part: "tls = auto" on a spawnd listener (0a1e650) auto-detects on that listener only."""

    LISTEN = {"auto": "tls = auto"}
    BODY = TLS_REALM + POLICY

    def test_issue236_tls_auto_listener_takes_tls(self):
        self.assertEqual(self.device_and_transport(self.connect_tls(listener="auto")),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})

    def test_issue236_tls_auto_listener_takes_plain(self):
        self.assertEqual(self.device_and_transport(self.connect(listener="auto")),
                         {"tactest-device": "localhost", "tactest-transport": "tcp"})

    def test_tls_auto_listener_takes_any_record_version(self):
        """RFC 5246 E.1: accept any {03,XX} as the record version of a ClientHello; RFC 8446 5.1: ignore it."""
        for version in (0x0300, 0x0302, 0x0303, 0x0304):
            with self.subTest(version="%04x" % version):
                self.assertEqual(self.device_and_transport(self.connect_tls_in_record(version, listener="auto")),
                                 {"tactest-device": "certnas", "tactest-transport": "tls"})

    def test_plain_listener_does_not_auto_detect(self):
        self.assertRefused(lambda: self.connect_tls(listener=None))


def assertPlainRefused(test, daemon, listener):
    """The daemon closes a plain TACACS+ connection after its first request: no TACACS+ answer, a TLS alert at most."""
    d = daemon or test.daemon
    pap = tacacs.Packet.authen_start(user="alice", data="alicepw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                     version=tacacs.VERSION_ONE)
    answer = b""
    with socket.create_connection((d.address, d.ports[listener]), timeout=10.0) as s:
        with contextlib.suppress(ConnectionResetError, BrokenPipeError):
            s.sendall(pap.encode(d.key))
            while data := s.recv(4096):     # a timeout fails the test: the daemon must close
                answer += data
    test.assertTrue(answer == b"" or answer[:1] == b"\x15", "not refused, the daemon answered %r" % answer[:32])


class RealmAutoDetectOff(TlsTestCase):
    """"tls auto-detect = no" in the realm: a "tls = yes" or "tls = auto" TCP listener takes TLS only.

    Before ff9fa4da the realm "no" made the worker take each connection on these listeners as plain TACACS+.
    The "control" listener has "tls = yes" and a realm without "tls auto-detect".
    """

    LISTEN = {"tls": "tls = yes realm = off", "auto": "tls = auto realm = off", "control": "tls = yes"}
    BODY = TLS_REALM + POLICY + "\trealm off { tls auto-detect = no }\n"

    def assertTlsOnly(self, listener):
        self.assertTrue(self.connect_tls(listener=listener).pap("alice", "alicepw").ok)
        self.assertEqual(self.device_and_transport(self.connect_tls(listener=listener)),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})
        assertPlainRefused(self, None, listener)

    def test_tls_listener(self):
        self.assertTlsOnly("tls")

    def test_tls_auto_listener(self):
        self.assertTlsOnly("auto")

    def test_tls_listener_of_a_realm_without_auto_detect(self):
        self.assertTlsOnly("control")


PLAIN_ON_TLS = 'takes plain %s from 127.0.0.1: realm %s has "tls auto-detect = yes"'

PLAIN_ON_TLS_BODY = TLS_REALM + """
	include = "%s"
	device certnas.tactest {
		welcome banner = "certnas\\n"
	}
	device radnas {
		address = 127.0.0.1
		key = tactest
		radius.key = radsecret
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile any { script { permit } }
	ruleset {
		rule { script { profile = any permit } }
	}
""" % os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")


class PlainOnTlsListenerWarning(TlsTestCase):
    """"tls auto-detect = yes" in the realm lets a "tls = yes" listener take plain TACACS+ and RADIUS: one warning.

    The worker logs it at the first plain request of a listener that it takes, not again for that listener.
    A "tls = auto" listener takes plain connections by its own setting: no warning there.
    """

    BODY = None
    LISTEN = {"tls": "tls = yes", "tls2": "tls = yes", "auto": "tls = auto",
              "tcp-tls-only": "tls = yes aaa.protocol = tacacs.tls", "udp-tls": "protocol = UDP tls = yes"}

    def daemon_with(self, autodetect="\ttls auto-detect = yes\n"):
        return self.start_daemon(PLAIN_ON_TLS_BODY % self.paths + autodetect, listen=self.LISTEN, udp=True,
                                 debug=1 << 14)     # the warning to stderr

    def all_warnings(self, d):
        """The worker writes the warning before it answers the request."""
        with open(d.stderr_path) as f:
            return [line for line in f.read().splitlines() if "TLS listener " in line]

    def warnings(self, d, listener, transport="TCP"):
        return [line for line in self.all_warnings(d)
                if "TLS listener %s 127.0.0.1 port %d " % (transport, d.ports[listener]) in line]

    def plain_login(self, d, listener):
        self.assertTrue(self.connect(daemon=d, listener=listener).pap("alice", "alicepw").ok)

    def radius_login(self, d, listener, tcp):
        c = self.radius("radsecret", daemon=d, tcp=tcp, listener=listener)
        self.assertEqual(c.access_request("alice", "alicepw", message_authenticator=True).code_name, "Access-Accept")

    def test_one_warning_per_listener(self):
        d = self.daemon_with()
        self.plain_login(d, "tls")
        lines = self.warnings(d, "tls")
        self.assertEqual(len(lines), 1, lines)
        self.assertIn(PLAIN_ON_TLS % ("TACACS+", "default"), lines[0])
        self.plain_login(d, "tls")
        self.radius_login(d, "tls", tcp=True)   # the protocol is not part of the listener
        self.assertEqual(self.all_warnings(d), lines)
        self.plain_login(d, "tls2")
        self.assertEqual(len(self.warnings(d, "tls2")), 1)
        self.assertEqual(len(self.all_warnings(d)), 2)

    def test_plain_radius_over_tcp_warns(self):
        d = self.daemon_with()
        self.radius_login(d, "tls", tcp=True)
        lines = self.all_warnings(d)
        self.assertEqual(len(lines), 1, lines)
        self.assertIn("TLS listener TCP 127.0.0.1 port %d " % d.ports["tls"], lines[0])
        self.assertIn(PLAIN_ON_TLS % ("RADIUS", "default"), lines[0])

    def test_plain_radius_over_udp_warns(self):
        d = self.daemon_with()
        self.radius_login(d, "udp-tls", tcp=False)
        lines = self.all_warnings(d)
        self.assertEqual(len(lines), 1, lines)
        self.assertIn("TLS listener UDP 127.0.0.1 port %d " % d.ports["udp-tls"], lines[0])
        self.assertIn(PLAIN_ON_TLS % ("RADIUS", "default"), lines[0])
        self.radius_login(d, "udp-tls", tcp=False)
        self.assertEqual(self.all_warnings(d), lines)

    def test_request_that_the_daemon_refuses_gives_no_warning(self):
        """Not a RADIUS or TACACS+ request (here HTTP): no warning, so the first real plain request still gets one."""
        d = self.daemon_with()
        with socket.create_connection((d.address, d.ports["tls"]), timeout=10.0) as s:
            s.sendall(b"GET / HTTP/1.0\r\nHost: tactest\r\n\r\n")    # longer than a RADIUS header
            with contextlib.suppress(ConnectionResetError):
                while s.recv(4096):     # the daemon closes or resets the connection
                    pass
        self.assertEqual(self.all_warnings(d), [])
        self.plain_login(d, "tls")
        lines = self.warnings(d, "tls")
        self.assertEqual(len(lines), 1, lines)
        self.assertIn(PLAIN_ON_TLS % ("TACACS+", "default"), lines[0])

    def test_tacacs_request_that_the_daemon_refuses_gives_no_warning(self):
        """A TACACS+ packet of an unknown minor version gets ERROR: no warning, the next valid login gets it."""
        d = self.daemon_with()
        c = self.connect(daemon=d, listener="tls")
        pkt = tacacs.Packet.authen_start(user="alice", data="alicepw", authen_type=tacacs.AUTHEN_TYPE_PAP)
        c.send_raw(pkt.encode(c.key, version=0xC5))
        self.assertEqual(tacacs.AuthenReply(c.recv()).status_name, "ERROR")
        self.assertEqual(self.all_warnings(d), [])
        self.plain_login(d, "tls")
        lines = self.warnings(d, "tls")
        self.assertEqual(len(lines), 1, lines)
        self.assertIn(PLAIN_ON_TLS % ("TACACS+", "default"), lines[0])

    def test_tacacs_packet_that_does_not_decode_gives_no_warning(self):
        """A PAP request with the right key but a wrong user length field gets ERROR: no warning, the next login gets it."""
        d = self.daemon_with()
        c = self.connect(daemon=d, listener="tls")
        pkt = tacacs.Packet.authen_start(user="alice", data="alicepw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                         version=tacacs.VERSION_ONE)
        body = bytearray(pkt.body)
        body[4] += 1    # user_len: the fields no longer add up to the body length
        pkt.body = bytes(body)
        c.send(pkt)
        self.assertEqual(tacacs.AuthenReply(c.recv()).status_name, "ERROR")
        self.assertEqual(self.all_warnings(d), [])
        self.plain_login(d, "tls")
        lines = self.warnings(d, "tls")
        self.assertEqual(len(lines), 1, lines)
        self.assertIn(PLAIN_ON_TLS % ("TACACS+", "default"), lines[0])

    def test_radius_request_that_the_daemon_refuses_gives_no_warning(self):
        """An Access-Request without Message-Authenticator ends the connection: no warning, the next valid one gets it."""
        d = self.daemon_with()
        c = self.radius("radsecret", daemon=d, tcp=True, listener="tls", timeout=10.0)
        with self.assertRaises(ConnectionError):
            c.access_request("alice", "alicepw")
        self.assertEqual(self.all_warnings(d), [])
        self.radius_login(d, "tls", tcp=True)
        lines = self.warnings(d, "tls")
        self.assertEqual(len(lines), 1, lines)
        self.assertIn(PLAIN_ON_TLS % ("RADIUS", "default"), lines[0])

    def test_no_warning_for_tls(self):
        d = self.daemon_with()
        c = self.connect(daemon=d, listener="tls", tls=self.context("certnas"), server_hostname="localhost", timeout=10.0)
        self.assertTrue(c.pap("alice", "alicepw").ok)
        self.assertEqual(self.all_warnings(d), [])

    def test_no_warning_for_radius_over_tls(self):
        d = self.daemon_with()
        c = self.radius("radsec", daemon=d, listener="tls", tls=self.context("certnas"), timeout=10.0)
        self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")
        self.assertEqual(self.all_warnings(d), [])
        self.radius_login(d, "tls", tcp=True)
        self.assertEqual(len(self.warnings(d, "tls")), 1)

    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    def test_warning_has_the_syslog_priority_warning(self):
        """Without a debug mask the warning goes to syslog, with the priority LOG_WARNING."""
        if syslog_outside(self):
            return
        log = Syslog(self)
        d = self.start_daemon(PLAIN_ON_TLS_BODY % self.paths + "\ttls auto-detect = yes\n", listen=self.LISTEN, udp=True)
        self.plain_login(d, "tls")
        self.plain_login(d, "tls")
        # the worker logs before it replies: a marker after the replies comes after its messages
        marker = b"tactest-marker-%d" % os.getpid()
        with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as s:
            s.sendto(marker, log.sock.getsockname())
        deadline = time.monotonic() + 5
        while marker not in log.messages and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertIn(marker, log.messages)
        text = b"TLS listener TCP 127.0.0.1 port %d " % d.ports["tls"]
        lines = [m for m in log.messages if text in m]
        self.assertEqual(len(lines), 1, log.messages)
        self.assertEqual(int(re.match(rb"<(\d+)>", lines[0]).group(1)) & 7, syslog.LOG_WARNING, lines[0])

    def test_no_warning_for_a_tls_auto_listener(self):
        d = self.daemon_with()
        self.plain_login(d, "auto")
        self.assertEqual(self.all_warnings(d), [])

    def test_no_warning_for_a_plain_listener(self):
        d = self.daemon_with()
        self.plain_login(d, None)
        self.radius_login(d, None, tcp=True)
        self.radius_login(d, None, tcp=False)
        self.assertEqual(self.all_warnings(d), [])

    def test_no_warning_when_aaa_protocol_refuses_plain(self):
        d = self.daemon_with()
        assertPlainRefused(self, d, "tcp-tls-only")
        self.assertEqual(self.all_warnings(d), [])

    def test_no_warning_without_realm_auto_detect(self):
        d = self.daemon_with("")
        assertPlainRefused(self, d, "tls")
        self.assertEqual(self.all_warnings(d), [])


REJECT_LOG_FIELDS = ("version", "error_code", "error", "verify_code", "verify", "hint")

REJECT_LOG = """
	log connection {
		destination = "$tmp/connection.log"
		connection format = "$${msgid}$${FS}$${tls.conn.version}$${FS}$${tls.conn.error.code}$${FS}$${tls.conn.error}$${FS}$${tls.peer.cert.verify.code}$${FS}$${tls.peer.cert.verify}$${FS}$${hint}"
	}
	connection log = connection
"""


PROTOCOL_LOG = """
	log connection {
		destination = "$tmp/connection.log"
		connection format = "$${msgid}$${FS}$${realm}$${FS}$${hint}"
	}
	connection log = connection
"""


class AaaProtocolAllowedTls(TlsTestCase):
    """aaa.protocol.allowed and TLS: tacacs.tls and tacacs.tcp are two protocols (#339, #342).

    A realm for TACACS+ over TLS only (RFC 9887) refuses plain TACACS+,
    also on a listener without TLS; a realm for plain TACACS+ refuses a
    TLS client. The connection log gives the refused protocol as the hint
    of the CONN-REJECT record.
    """

    LISTEN = {
        "tls-only": "tls = yes realm = tls-only",
        "tls-only-plain": "realm = tls-only",
        "tcp-only": "realm = tcp-only",
        "tcp-only-tls": "tls = yes realm = tcp-only",
    }
    BODY = TLS_REALM + PROTOCOL_LOG + POLICY + """
	realm tls-only { aaa.protocol.allowed = tacacs.tls }
	realm tcp-only { aaa.protocol.allowed = tacacs.tcp }
"""

    def assert_reject_logged(self, realm, protocol):
        self.wait_log("connection", "CONN-REJECT\t%s\t%s not in aaa.protocol.allowed\n" % (realm, protocol))

    def test_tls_only_realm(self):
        self.assertTrue(self.connect_tls(listener="tls-only").pap("alice", "alicepw").ok)
        c = self.connect(listener="tls-only-plain", timeout=10.0)
        c.send(tacacs.Packet.authen_start(user="alice"))
        self.assertTrue(c.closed())
        self.assert_reject_logged("tls-only", "tacacs.tcp")

    def test_tcp_only_realm(self):
        self.assertTrue(self.connect(listener="tcp-only").pap("alice", "alicepw").ok)
        self.assertRefused(lambda: self.connect_tls(listener="tcp-only-tls"))
        self.assert_reject_logged("tcp-only", "tacacs.tls")


def tls11_client_hello():
    """A ClientHello of a client that speaks TLS 1.1 at most (no supported_versions extension)."""
    body = b"\x03\x02" + os.urandom(32) + b"\x00" + b"\x00\x04\xc0\x13\x00\x2f" + b"\x01\x00"
    handshake = b"\x01" + len(body).to_bytes(3, "big") + body
    return b"\x16\x03\x01" + len(handshake).to_bytes(2, "big") + handshake


class TlsRejectReason(TlsTestCase):
    """A failed TLS handshake: the connection log says why.

    The syslog line of the reject carried the OpenSSL error ("rejected
    (error:0A000418:SSL routines::tlsv1 alert unknown ca)"), but the
    CONN-REJECT record of the connection log got nothing of it:
    accept_control_tls() handed the error text to reject_conn() for
    syslog only, and ${hint}, documented as the error message for TLS
    failures, stayed empty. ${tls.conn.error} and ${tls.conn.error.code}
    give the OpenSSL error, ${tls.peer.cert.verify} and
    ${tls.peer.cert.verify.code} the result of the client certificate
    verification. The daemon is started in every test, as the format
    uses variables an older daemon rejects.
    """

    BODY = None
    CLIENTS = {"certnas": "/CN=certnas.tactest"}

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.other = tls.CA(cls.__name__ + "-other")
        cls.certs["untrusted"] = cls.other.issue("untrusted", "/CN=certnas.tactest")
        cls.certs["expired"] = cls.ca.issue("expired", "/CN=certnas.tactest", expired=True)
        cls.certs["rsa1024"] = cls.ca.issue("rsa1024", "/CN=certnas.tactest", rsa_bits=1024)

    @classmethod
    def tearDownClass(cls):
        try:
            super().tearDownClass()
        finally:
            if not cls._failed:
                cls.other.remove()

    def record(self, client, msgid="CONN-REJECT", realm="", **kw):
        """Run client(daemon) against a daemon of this test (realm: more realm settings); the fields of the first msgid record."""
        d = self.start_daemon(TLS_REALM % self.paths + realm + REJECT_LOG + POLICY, listen={"tls": "tls = yes"}, **kw)
        try:
            client(d)
        except (OSError, ssl.SSLError, tacacs.Closed):
            pass
        for line in d.wait_log("connection", msgid + "\t").splitlines():
            fields = line.split("\t")
            if fields[0].endswith(" " + msgid):
                return dict(zip(REJECT_LOG_FIELDS, fields[1:]))

    def tls_client(self, ctx, **kw):
        def client(d):
            c = self.connect(daemon=d, listener="tls", tls=ctx, server_hostname="localhost", timeout=10.0, **kw)
            c.pap("alice", "alicepw")   # TLS 1.3: a refused client certificate shows up after the handshake
        return client

    def raw_client(self, data):
        def client(d):
            with socket.create_connection((d.address, d.ports["tls"]), timeout=5) as s:
                if data:
                    s.sendall(data)
                    s.settimeout(2)
                    try:
                        while s.recv(4096):
                            pass
                    except OSError:
                        pass
        return client

    def reset_client(self, data):
        """Send data, then reset the connection (SO_LINGER 0) while the daemon waits for the rest."""
        def client(d):
            with socket.create_connection((d.address, d.ports["tls"]), timeout=5) as s:
                s.sendall(data)
                time.sleep(0.3)
                s.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        return client

    def assertRejected(self, r, code, error, verify_code="", verify=""):
        self.assertIsNotNone(r, "no CONN-REJECT record")
        self.assertEqual((r["error_code"], r["error"], r["verify_code"], r["verify"]), (code, error, verify_code, verify))
        self.assertEqual(r["hint"], "error:%s:SSL routines::%s" % (code, error))

    def test_client_does_not_trust_the_server(self):
        """The case from the field: the device has the wrong CA and aborts with an alert."""
        r = self.record(self.tls_client(self.other.context(self.certs["certnas"])))
        self.assertRejected(r, "0A000418", "tlsv1 alert unknown ca")
        self.assertEqual(r["version"], "TLSv1.3")

    def test_client_certificate_from_an_unknown_ca(self):
        r = self.record(self.tls_client(self.context("untrusted")))
        self.assertRejected(r, "0A000086", "certificate verify failed", "20", "unable to get local issuer certificate")

    def test_expired_client_certificate(self):
        r = self.record(self.tls_client(self.context("expired")))
        self.assertRejected(r, "0A000086", "certificate verify failed", "10", "certificate has expired")

    def weak_client(self, cert):
        return self.tls_client(self.ca.context(cert, ciphers=tls.SECLEVEL_0))

    def level_0_env(self):
        """The OpenSSL default level is 2 on many hosts: with level 0 there, only ssl_init() sets level 2."""
        return {"OPENSSL_CONF": self.scratch_file("openssl.cnf", tls.SECLEVEL_0_CNF)}

    def test_sha1_signed_client_certificate(self):
        """SSL_CTX_set_security_level(ctx, 2) in ssl_init(): no SHA-1 signature."""
        cert = tls.issue_sha1(self.ca, "sha1", "/CN=certnas.tactest")
        r = self.record(self.weak_client(cert), env=self.level_0_env())
        self.assertRejected(r, "0A000086", "certificate verify failed", "68", "CA signature digest algorithm too weak")

    def test_client_key_below_security_level_2(self):
        """Level 2 needs 112 bits; RSA 1024 has 80."""
        r = self.record(self.weak_client(self.certs["rsa1024"]), env=self.level_0_env())
        self.assertRejected(r, "0A000086", "certificate verify failed", "66", "EE certificate key too weak")

    def test_security_level_of_the_cipher_list(self):
        """"@SECLEVEL" in tls ciphers comes after the level of ssl_init(), so it can also lower the level."""
        cert = tls.issue_sha1(self.ca, "sha1", "/CN=certnas.tactest")
        r = self.record(self.weak_client(cert), "CONN-START", realm='\ttls ciphers = "%s"\n' % tls.SECLEVEL_0)
        self.assertEqual(r, dict(version="TLSv1.3", error_code="", error="", verify_code="", verify="", hint=""))

    @needs_loopback_net
    def test_client_of_no_device(self):
        """accept_control_common() rejects a client from an address of no device before the handshake.

        The certificate names device certnas.tactest, but only a device of the address starts TLS.
        """
        template = self.TEMPLATE.replace("address = 127.0.0.0/8", "address = 127.0.0.1/32")   # 127.0.0.77: no device
        r = self.record(self.tls_client(self.context("certnas"), source="127.0.0.77"), template=template)
        self.assertEqual(r, dict(version="", error_code="", error="", verify_code="", verify="", hint="host unknown"))

    def test_no_client_certificate(self):
        """The handshake succeeds, the daemon refuses afterwards: no OpenSSL error, the reason is in ${hint}."""
        r = self.record(self.tls_client(self.context()))
        self.assertEqual(r, dict(version="TLSv1.3", error_code="", error="", verify_code="", verify="", hint="no cert"))

    def test_tcp_close_without_handshake(self):
        self.assertRejected(self.record(self.raw_client(b"")), "0A000126", "unexpected eof while reading")

    def test_tcp_reset_during_handshake(self):
        """OpenSSL 3 puts nothing on the error queue at ECONNRESET: the hint was "error:00000000:lib(0)::reason(0)"."""
        r = self.record(self.reset_client(b"\x16\x03\x01\x00"))
        self.assertIsNotNone(r, "no CONN-REJECT record")
        self.assertEqual(r["hint"].rpartition(":")[2], os.strerror(errno.ECONNRESET))

    def test_not_tls(self):
        self.assertRejected(self.record(self.raw_client(b"GET / HTTP/1.0\r\n\r\n")), "0A00009C", "http request")

    def test_tls11_only_client(self):
        r = self.record(self.raw_client(tls11_client_hello()))
        self.assertRejected(r, "0A000102", "unsupported protocol")
        self.assertEqual(r["version"], "TLSv1.1")

    def test_accepted_connection_has_no_error(self):
        r = self.record(self.tls_client(self.context("certnas")), "CONN-START")
        self.assertEqual(r, dict(version="TLSv1.3", error_code="", error="", verify_code="", verify="", hint=""))


PSK_KEY = "0123456789abcdef0123456789abcdef"
# the tacng-crypt PSK example of the manual: the value, the tacng-key and the clear text PSK
_PSK_EXAMPLE = sample.manual_screen("tac_plus-ng", "tls psk id = myid")
PSK_TACNG, PSK_TACNG_KEY = re.search(r"tls psk key = tacng '([^']*)' # tacng-crypt, here with \"tacng-key = (\S+)\"",
                                     _PSK_EXAMPLE).groups()
PSK_TACNG_CLEAR = re.search(r"tls psk key = clear (\S+)", _PSK_EXAMPLE).group(1)

PSK = """
	tls psk = yes
	tls cipher-suites = TLS_AES_128_GCM_SHA256
	device psknas {
		tls psk id = psknas
		tls psk key = hex %s
	}
	device pskclear {
		tls psk id = pskclear
		tls psk key = clear demoDemoDemoDemo
	}
	device psk6 {
		tls psk id = psk6
		tls psk key = 6 '_ifbOASUKMTdIGXHEXTBPDWF[`CeFOBY^GgMVcAbMQAAB' # demoDemoDemoDemo
	}
	device psktacng {
		tls psk id = psktacng
		tls psk key = tacng '%s'
	}
	type6-key = demo
	tacng-key = %s
""" % (PSK_KEY, PSK_TACNG, PSK_TACNG_KEY)


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class Psk(TlsTestCase):
    """TLS 1.3 with a pre-shared key, through "openssl s_client -psk".

    The PSK identity is the device name here. An identity that names no
    device ("tls psk id = nas1@lab" on a device of another name) makes the
    worker use an uninitialized pointer (by_address in accept_control_tls(),
    #278), so these tests don't go there.
    """

    LISTEN = {"psk": "tls = yes tls psk = yes"}
    # the longest PSK that the configuration takes (PSK_MAX_PSK_LEN of OpenSSL 3)
    BODY = PSK + ("\tdevice psklong {\n\t\ttls psk id = psklong\n\t\ttls psk key = clear %s\n\t}\n" % ("x" * 512)
                  if "openssl3" in features() else "") + policy(("psknas", "pskclear", "localhost"))
    CLIENTS = {}

    def connect_psk(self, identity="psknas", key=PSK_KEY, timeout=10.0, **kw):
        sock = tls.PskSocket((self.daemon.address, self.daemon.ports["psk"]), identity, key, timeout=timeout, **kw)
        return self.connect(sock=sock, timeout=timeout)

    def test_pap_over_psk(self):
        c = self.connect_psk()
        self.assertTrue(c.pap("alice", "alicepw").ok)
        r = c.author("alice", ["service=shell", "cmd="])
        self.assertIn("tactest-transport=tls", r.args)

    def test_psk_identity_selects_the_device(self):
        r = self.connect_psk().author("alice", ["service=shell", "cmd="])
        self.assertTrue(r.ok, r)
        self.assertIn("tactest-device=psknas", r.args)

    def test_clear_text_psk(self):
        self.assertTrue(self.connect_psk("pskclear", b"demoDemoDemoDemo".hex()).pap("alice", "alicepw").ok)

    def test_type6_psk(self):
        self.assertTrue(self.connect_psk("psk6", b"demoDemoDemoDemo".hex()).pap("alice", "alicepw").ok)

    def test_type6_psk_encrypted_text_is_refused(self):
        self.assertRefused(lambda: self.connect_psk("psk6", b"_ifbOASUKMTdIGXHEXTBPDWF[`CeFOBY^GgMVcAbMQAAB".hex()))

    @unittest.skipUnless("openssl3" in features(), "the maximum is 512 bytes in OpenSSL 3 only")
    def test_longest_psk(self):
        self.assertTrue(self.connect_psk("psklong", (b"x" * 512).hex()).pap("alice", "alicepw").ok)

    def test_tacng_psk_of_the_manual(self):
        self.assertTrue(self.connect_psk("psktacng", PSK_TACNG_CLEAR.encode().hex()).pap("alice", "alicepw").ok)

    def test_tacng_psk_encrypted_text_is_refused(self):
        self.assertRefused(lambda: self.connect_psk("psktacng", PSK_TACNG.replace("$$", "$").encode().hex()))

    def test_wrong_psk_is_refused(self):
        self.assertRefused(lambda: self.connect_psk(key="00" * 16))

    def test_unknown_identity_is_refused(self):
        self.assertRefused(lambda: self.connect_psk(identity="nosuchnas"))

    def test_suite_not_in_cipher_suites_is_refused(self):
        self.assertRefused(lambda: self.connect_psk(cipher="TLS_CHACHA20_POLY1305_SHA256"))


PSK_SHARED = """
	tls psk = yes
	tls cipher-suites = TLS_AES_128_GCM_SHA256
	device pskgroup {
		tls psk key = hex %s
		device psknear {
			address = 127.0.0.1
			key = tactest	# the harness checks the daemon with plain TACACS+ from 127.0.0.1
			tls psk id = "nas@pskfar"
		}
		device pskfar { address = 10.9.9.9 }
		device pskany { }
	}
""" % PSK_KEY


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskSharedKey(TlsTestCase):
    """Devices with the PSK of their parent: the identity selects a device only if its address covers the peer address.

    The test connections come from 127.0.0.1, the address of psknear.
    """

    LISTEN = {"psk": "tls = yes tls psk = yes"}
    BODY = PSK_SHARED + policy(("psknear", "pskfar", "pskany", "localhost"))
    CLIENTS = {}

    def connect_psk(self, identity, key=PSK_KEY, timeout=10.0, **kw):
        sock = tls.PskSocket((self.daemon.address, self.daemon.ports["psk"]), identity, key, timeout=timeout, **kw)
        return self.connect(sock=sock, timeout=timeout)

    def test_identity_of_the_device_of_the_peer_address(self):
        self.assertEqual(self.device_and_transport(self.connect_psk("psknear"))["tactest-device"], "psknear")

    def test_identity_of_a_device_at_another_address(self):
        self.assertRefused(lambda: self.connect_psk("pskfar"))

    def test_identity_of_a_device_without_address(self):
        self.assertEqual(self.device_and_transport(self.connect_psk("pskany"))["tactest-device"], "pskany")

    def test_id_of_the_peer_device_names_a_device_at_another_address(self):
        """The id of psknear matches; after the handshake, the part after "@" selected pskfar by name."""
        self.assertEqual(self.device_and_transport(self.connect_psk("nas@pskfar"))["tactest-device"], "psknear")


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskSharedKeyNoNameValidation(PskSharedKey):
    """tls.peer.cert.name.validation = no: the identity selects the device from any peer address."""

    BODY = "\ttls.peer.cert.name.validation = no\n" + PskSharedKey.BODY

    def test_identity_of_a_device_at_another_address(self):
        self.assertEqual(self.device_and_transport(self.connect_psk("pskfar"))["tactest-device"], "pskfar")

    def test_id_of_the_peer_device_names_a_device_at_another_address(self):
        self.assertEqual(self.device_and_transport(self.connect_psk("nas@pskfar"))["tactest-device"], "pskfar")


def psk_handshake_device(peer_validation, handshake_validation, far_key=None):
    """The identity far.pskhs names a device at another address; the handshake uses the PSK of pskhs.

    far_key: a PSK of far.pskhs (default: none).
    """
    far = " tls psk key = hex " + far_key if far_key else ""
    return """
	tls psk = yes
	tls cipher-suites = TLS_AES_128_GCM_SHA256
	device psknear {
		address = 127.0.0.1
		key = tactest	# the harness checks the daemon with plain TACACS+ from 127.0.0.1
		tls.peer.cert.name.validation = %s
	}
	device pskhs {
		tls psk key = hex %s
		tls.peer.cert.name.validation = %s
	}
	device far.pskhs { address = 10.9.9.9%s }
""" % (peer_validation, PSK_KEY, handshake_validation, far) + policy(("psknear", "pskhs", "far.pskhs", "localhost"))


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskNameValidationOfThePeerDevice(TlsTestCase):
    """After the handshake, the option of the device of the peer address applies, not the option of the handshake device."""

    LISTEN = {"psk": "tls = yes tls psk = yes"}
    BODY = psk_handshake_device("yes", "no")
    CLIENTS = {}
    EXPECTED = "pskhs"

    def test_identity_of_a_device_without_psk_at_another_address(self):
        sock = tls.PskSocket((self.daemon.address, self.daemon.ports["psk"]), "far.pskhs", PSK_KEY, timeout=10.0)
        self.assertEqual(self.device_and_transport(self.connect(sock=sock, timeout=10.0))["tactest-device"], self.EXPECTED)


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskNoNameValidationOfThePeerDevice(PskNameValidationOfThePeerDevice):
    BODY = psk_handshake_device("no", "yes")
    EXPECTED = "far"


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskNameValidationAfterHelloRetryRequest(TlsTestCase):
    """The PSK callback for the second ClientHello applies the option of the device of the peer address too.

    The first callback selects pskhs (option "no"). With the option of pskhs, the second callback selected
    far.pskhs and its other key, and the handshake failed.
    """

    LISTEN = {"psk": "tls = yes tls psk = yes"}
    # the daemon offers only X25519: a key share for P-256 gets a HelloRetryRequest
    BODY = "\ttls psk dhe-supported-groups = X25519\n" + psk_handshake_device("yes", "no", far_key=PSK_KEY[::-1])
    CLIENTS = {}

    def device(self, groups):
        sock = tls.PskSocket((self.daemon.address, self.daemon.ports["psk"]), "far.pskhs", PSK_KEY, timeout=10.0,
                             groups=groups)
        return self.device_and_transport(self.connect(sock=sock, timeout=10.0))["tactest-device"]

    def test_without_hello_retry_request(self):
        self.assertEqual(self.device("X25519"), "pskhs")

    def test_after_hello_retry_request(self):
        self.assertEqual(self.device("P-256:X25519"), "pskhs")


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskDefaultCipherSuites(TlsTestCase):
    """TLS 1.3 PSK with the default "tls cipher-suites": the session takes the suite that the handshake selects."""

    LISTEN = Psk.LISTEN
    BODY = PSK.replace("\ttls cipher-suites = TLS_AES_128_GCM_SHA256\n", "") + policy(("psknas", "localhost"))
    CLIENTS = {}

    def pap_with_cipher(self, cipher):
        sock = tls.PskSocket((self.daemon.address, self.daemon.ports["psk"]), "psknas", PSK_KEY, timeout=10.0,
                             cipher=cipher)
        return self.connect(sock=sock, timeout=10.0).pap("alice", "alicepw").ok

    def test_last_suite_of_the_list(self):
        """psk_find_session_cb() took the first suite of the list, not the one of the handshake."""
        self.assertTrue(self.pap_with_cipher("TLS_AES_128_GCM_SHA256"))

    def test_second_suite_of_the_list(self):
        self.assertTrue(self.pap_with_cipher("TLS_CHACHA20_POLY1305_SHA256"))

    def test_sha384_suite_first(self):
        """The SHA-256 PSK of s_client needs a SHA-256 suite; psk_server_cb() makes OpenSSL prefer one."""
        self.assertTrue(self.pap_with_cipher("TLS_AES_256_GCM_SHA384:TLS_AES_128_GCM_SHA256"))

    def test_only_sha384_suite_is_refused(self):
        """No suite matches the SHA-256 hash of the s_client PSK (RFC 8446 4.2.11)."""
        self.assertRefused(lambda: self.pap_with_cipher("TLS_AES_256_GCM_SHA384"))

@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskBesideCertificates(TlsTestCase):
    """TLS 1.3 PSK and certificates on one listener without "tls psk = yes": the ClientHello names the PSK identity."""

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + PSK + DEVICES + policy(("certnas.tactest", "psknas", "localhost"))

    def connect_psk(self, addr, groups=None):
        return self.connect(sock=tls.PskSocket(addr, "psknas", PSK_KEY, timeout=10.0, groups=groups), timeout=10.0)

    def test_psk(self):
        self.assertEqual(self.device_and_transport(self.connect_psk((self.daemon.address, self.daemon.ports["tls"]))),
                         {"tactest-device": "psknas", "tactest-transport": "tls"})

    def test_psk_in_a_tls12_record(self):
        """RFC 8446 5.1: the record of the first ClientHello may say 0x0303 instead of 0x0301."""
        self.assertEqual(self.device_and_transport(self.connect_psk(self.relay(0x0303, listener="tls").addr)),
                         {"tactest-device": "psknas", "tactest-transport": "tls"})

    def test_psk_with_a_small_key_share(self):
        """X25519 only: a ClientHello of about 270 bytes, not 1500 as with the default ML-KEM key share."""
        self.assertEqual(self.device_and_transport(self.connect_psk((self.daemon.address, self.daemon.ports["tls"]),
                                                                    groups="X25519")),
                         {"tactest-device": "psknas", "tactest-transport": "tls"})

    def test_psk_in_three_segments(self):
        """The daemon waits for the rest of the ClientHello record: the header and the identity come later."""
        relay = self.relay(0x0301, listener="tls", split=(3, 200))
        self.assertEqual(self.device_and_transport(self.connect_psk(relay.addr, groups="X25519")),
                         {"tactest-device": "psknas", "tactest-transport": "tls"})

    def test_certificate(self):
        self.assertEqual(self.device_and_transport(self.connect_tls()),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})


@unittest.skipUnless(LINUX, "CPU time from /proc")
@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskHelloWait(TlsTestCase):
    """The worker waits for the rest of a ClientHello in poll() (SO_RCVLOWAT), not in a loop, also after EOF."""

    LISTEN = PskBesideCertificates.LISTEN
    BODY = PskBesideCertificates.BODY
    # the beginning of a TLS record with a ClientHello
    HELLO_START = bytes([0x16, 0x03, 0x01, 0x02, 0x00, 0x01, 0x00, 0x01, 0xfc, 0x03, 0x03])

    def assertIdle(self, worker):
        time.sleep(0.2)
        before = cpu_seconds(worker)
        time.sleep(1.5)
        self.assertLess(cpu_seconds(worker) - before, 0.5, "the worker is busy")

    def send_hello_start(self):
        s = socket.create_connection((self.daemon.address, self.daemon.ports["tls"]), timeout=5)
        self.addCleanup(s.close)
        s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        s.sendall(self.HELLO_START[:3])
        time.sleep(0.3)
        s.sendall(self.HELLO_START[3:])
        return s

    def test_idle_while_the_hello_is_incomplete(self):
        self.send_hello_start()
        (worker,) = self.daemon.workers()
        self.assertIdle(worker)

    def test_idle_after_the_peer_closes_in_the_hello(self):
        s = self.send_hello_start()
        (worker,) = self.daemon.workers()
        s.close()
        self.assertIdle(worker)


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskHelloTimer(TlsTestCase):
    """periodics_ctx() runs 60 s after the start of a connection, also while the worker waits for the ClientHello.

    A known device waits up to its "timeout" (600 s): the start of the wait set no last_io, and the check
    at 60 s closed it. This test takes 62 s.
    """

    LISTEN = PskBesideCertificates.LISTEN
    BODY = PskBesideCertificates.BODY

    def test_incomplete_hello_at_the_check_after_60_s(self):
        s = socket.create_connection((self.daemon.address, self.daemon.ports["tls"]), timeout=5)
        self.addCleanup(s.close)
        s.sendall(PskHelloWait.HELLO_START)
        time.sleep(62)
        s.settimeout(0.5)
        with self.assertRaises(TimeoutError, msg="the daemon closed the connection of the device"):
            s.recv(1)


RADSEC = """
	include = "%s"
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile radius {
		script {
			if (aaa.protocol == radius) {
				if (device.name == certnas.tactest) set radius[Reply-Message] = "certnas"
				permit
			}
		}
	}
	ruleset {
		rule { script { profile = radius permit } }
	}
""" % os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")


class RadiusOverTls(TlsTestCase):
    """RADIUS over TLS (RFC 6614) on a TLS listener: the daemon tells it from TACACS+ by the first bytes."""

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + DEVICES + RADSEC

    def radsec(self, client="certnas"):
        return self.radius("radsec", listener="tls", tls=self.context(client))

    def test_access_accept(self):
        r = self.radsec().access_request("alice", "alicepw")
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(r.get(radius.REPLY_MESSAGE), [b"certnas"], "device not selected by the certificate")
        self.assertTrue(r.message_authenticator, "no valid Message-Authenticator in the reply")

    def test_access_reject(self):
        self.assertEqual(self.radsec().access_request("alice", "wrong").code_name, "Access-Reject")

    def test_issue281_no_message_authenticator_needed_over_tls(self):
        """#281 (3): over TLS a request without Message-Authenticator is answered (bug compatibility 32 not set)."""
        self.assertNotIn("bug compatibility", self.BODY)
        r = self.radsec().access_request("alice", "alicepw")
        self.assertEqual(r.code_name, "Access-Accept", r)

    def test_wrong_shared_secret_gets_no_accept(self):
        """Over TLS the shared secret is "radsec"; a request under another one is not accepted."""
        c = self.radius("not-radsec", listener="tls", tls=self.context("certnas"), timeout=2.0)
        req = radius.Packet(radius.ACCESS_REQUEST)
        password = radius.encrypt_password("alicepw", "not-radsec", req.authenticator)
        req.attributes = [(radius.USER_NAME, b"alice"), (radius.USER_PASSWORD, password)]
        c.send_raw(req.encode("not-radsec", message_authenticator=True))
        try:
            r = radius.Packet.decode(c.recv_raw())
        except (TimeoutError, ConnectionError, ssl.SSLError):
            return
        self.assertNotEqual(r.code_name, "Access-Accept", r)


# RADIUS/1.1 has no Message-Authenticator attribute: new_rad_pak() adds
# none, so a reply may use all 4076 attribute bytes after the 20-byte header.
# Fifteen Cisco-AVPairs with a 247-byte value are 15 * 255 bytes; a 16th with
# a 243-byte value is 251 bytes, ending exactly at 4076. One more byte does
# not fit.
RADIUS11_BOUNDARY_VALUES = [247] * 15 + [243]
RADIUS11_OVERFLOW_VALUES = [247] * 15 + [244]


def radius11_policy():
    """Two profiles whose attributes end at, and one byte past, 4076 bytes."""
    def profile(name, values):
        return ("\tprofile %s {\n\t\tscript {\n\t\t\tif (aaa.protocol == radius) {\n" % name
                + "".join('\t\t\t\tset radius[Cisco:Cisco-AVPair] = "%s"\n' % ("y" * n) for n in values)
                + "\t\t\t\tpermit\n\t\t\t}\n\t\t}\n\t}\n")

    return ("\tinclude = \"%s\"\n" % os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")
            + "\tdevice certnas.tactest {\n\t}\n"
            + profile("boundary11", RADIUS11_BOUNDARY_VALUES)
            + profile("overflow11", RADIUS11_OVERFLOW_VALUES)
            + "\tuser boundary-user {\n\t\tpassword login = clear boundarypw\n\t\tpassword pap = login\n"
              "\t\tprofile = boundary11\n\t}\n"
            + "\tuser overflow-user {\n\t\tpassword login = clear overflowpw\n\t\tpassword pap = login\n"
              "\t\tprofile = overflow11\n\t}\n")


def radius11_attributes(raw):
    """(type, value) pairs in a RADIUS/1.1 reply; attributes start at offset 20."""
    attrs = []
    p = 20
    while p + 2 <= len(raw):
        attr_type, attr_len = raw[p], raw[p + 1]
        if attr_len < 2 or p + attr_len > len(raw):
            break
        attrs.append((attr_type, raw[p + 2:p + attr_len]))
        p += attr_len
    return attrs


def radius11_avpairs(raw):
    """Cisco-AVPair values (vendor 9, sub-type 1) in a RADIUS/1.1 reply."""
    values = []
    for attr_type, value in radius11_attributes(raw):
        if attr_type != 26 or len(value) < 4 or struct.unpack("!I", value[:4])[0] != 9:
            continue
        p = 4
        while p + 2 <= len(value):
            sub_type, sub_len = value[p], value[p + 1]
            if sub_len < 2 or p + sub_len > len(value):
                break
            if sub_type == 1:
                values.append(value[p + 2:p + sub_len])
            p += sub_len
    return values


class RadiusOverTls11(TlsTestCase):
    """RADIUS/1.1 (ALPN radius/1.1) replies reserve no Message-Authenticator.

    new_rad_pak() adds the 18-byte attribute only for RADIUS/1.0. A profile
    whose attributes end exactly at the 4076-byte limit makes a legal
    4096-byte packet; one byte past the limit gives an Access-Reject.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + radius11_policy()

    @staticmethod
    def request11(user, password, token):
        attrs = bytes([1, len(user) + 2]) + user.encode() + bytes([2, len(password) + 2]) + password.encode()
        return bytes([1, 0]) + struct.pack("!H", 20 + len(attrs)) + token + bytes(12) + attrs

    def exchange11(self, user, password, code=2):
        token = struct.pack("!I", 0x51ad1e55)
        request = self.request11(user, password, token)

        ctx = self.context("certnas")
        ctx.set_alpn_protocols(["radius/1.1"])
        c = self.radius(b"", listener="tls", tls=ctx)
        c.send_raw(request)
        raw = c.recv_raw()

        self.assertEqual(raw[0], code, "expected code %d, got code %d" % (code, raw[0]))
        self.assertEqual(raw[4:8], token, "the reply token does not echo the request token")
        self.assertEqual(struct.unpack("!H", raw[2:4])[0], len(raw), "the reply length field is wrong")
        return raw

    def test_attribute_ending_at_the_boundary_is_sent(self):
        raw = self.exchange11("boundary-user", "boundarypw")
        self.assertNotIn(80, [t for t, _ in radius11_attributes(raw)],
                         "a RADIUS/1.1 reply carries a Message-Authenticator")
        self.assertEqual([len(v) for v in radius11_avpairs(raw)], RADIUS11_BOUNDARY_VALUES,
                         "the attribute ending at the 4076-byte boundary was dropped")
        self.assertEqual(len(raw), 4096, "the boundary reply is not exactly 4096 bytes")

    def test_second_reply_starts_after_the_boundary(self):
        """A second request on the same connection proves no extra byte follows.

        recv_raw() reads exactly the Length field, so an extra byte after a
        4096-byte reply would be consumed as the start of the next reply.
        Send another token and check that its reply begins at the boundary.
        """
        token1 = struct.pack("!I", 0x51ad1e55)
        token2 = struct.pack("!I", 0x51ad1e56)
        ctx = self.context("certnas")
        ctx.set_alpn_protocols(["radius/1.1"])
        c = self.radius(b"", listener="tls", tls=ctx)

        c.send_raw(self.request11("boundary-user", "boundarypw", token1))
        raw1 = c.recv_raw()
        self.assertEqual(len(raw1), 4096, "the first boundary reply is not exactly 4096 bytes")

        c.send_raw(self.request11("boundary-user", "boundarypw", token2))
        raw2 = c.recv_raw()
        self.assertEqual(raw2[4:8], token2,
                         "the second reply does not start at the boundary; an extra byte followed the first reply")
        self.assertEqual(struct.unpack("!H", raw2[2:4])[0], len(raw2), "the second reply length field is wrong")

    def test_attribute_past_the_boundary_rejects(self):
        raw = self.exchange11("overflow-user", "overflowpw", code=3)
        self.assertEqual(radius11_avpairs(raw), [], "an Access-Reject carries profile attributes")
        self.assertEqual(len(raw), 20)


class ListenerAaaProtocol(TlsTestCase):
    """aaa.protocol on a TLS listener: TACACS+ over TLS and RADIUS over TLS each get their own listener."""

    LISTEN = {"tacacs-tls": "tls = yes aaa.protocol = tacacs.tls", "radius-tls": "tls = yes aaa.protocol = radius.tls"}
    BODY = TLS_REALM + DEVICES + RADSEC

    def radsec(self, listener):
        return self.radius("radsec", listener=listener, tls=self.context("certnas"), timeout=2.0)

    def test_tacacs_tls(self):
        self.assertTrue(self.connect_tls(listener="tacacs-tls").pap("alice", "alicepw").ok)
        with self.assertRaises((TimeoutError, ConnectionError, ssl.SSLError)):
            self.radsec("tacacs-tls").access_request("alice", "alicepw")

    def test_radius_tls(self):
        self.assertEqual(self.radsec("radius-tls").access_request("alice", "alicepw").code_name, "Access-Accept")
        self.assertRefused(lambda: self.connect_tls(listener="radius-tls"))


TLS12 = ssl.TLSVersion.TLSv1_2


class TlsMinVersionCase(TlsTestCase):
    LISTEN = {"tls": "tls = yes", "tacacs-tls": "tls = yes aaa.protocol = tacacs.tls",
              "radius-tls": "tls = yes aaa.protocol = radius.tls"}
    MIN_VERSION = ""

    @classmethod
    def setUpClass(cls):
        cls.BODY = TLS_REALM + cls.MIN_VERSION + DEVICES + RADSEC
        super().setUpClass()

    def radsec12(self, listener):
        """An Access-Request over a TLS 1.2 session."""
        c = self.radius("radsec", listener=listener, tls=self.context("certnas", minimum=TLS12, maximum=TLS12), timeout=5.0)
        return c.access_request("alice", "alicepw").code_name

    def tacacs12(self, listener):
        return self.connect(listener=listener, tls=self.context("certnas", minimum=TLS12, maximum=TLS12),
                            server_hostname="localhost", timeout=10.0)


class TlsMinVersion(TlsMinVersionCase):
    """The lowest TLS version: RADIUS over TLS (RFC 6614) takes TLS 1.2, TACACS+ over TLS (RFC 9887) only TLS 1.3.

    Without "tls min version", the aaa.protocol of the listener decides;
    a listener without one gets TLS 1.3. The realm-wide minimum on the
    SSL_CTX had no effect: every connection set its own minimum from the
    TLS versions of the listener, TLS 1.2 for "tls = yes".
    """

    def test_radius_tls_takes_tls12(self):
        self.assertEqual(self.radsec12("radius-tls"), "Access-Accept")

    def test_tacacs_tls_refuses_a_tls12_handshake(self):
        self.assertProtocolVersionRefused(lambda: self.tacacs12("tacacs-tls"))

    def test_listener_without_aaa_protocol_refuses_a_tls12_handshake(self):
        self.assertProtocolVersionRefused(lambda: self.radsec12("tls"))

    def test_tls13_on_every_listener(self):
        self.assertTrue(self.connect_tls(listener="tacacs-tls").pap("alice", "alicepw").ok)
        self.assertTrue(self.connect_tls(listener="tls").pap("alice", "alicepw").ok)
        r = self.radius("radsec", listener="radius-tls", tls=self.context("certnas")).access_request("alice", "alicepw")
        self.assertEqual(r.code_name, "Access-Accept")


class TlsMinVersionTls13(TlsMinVersionCase):
    """tls min version = TLSv1.3 holds for RADIUS over TLS as well."""

    MIN_VERSION = "\ttls min version = TLSv1.3\n"

    def test_radius_tls_refuses_a_tls12_handshake(self):
        self.assertProtocolVersionRefused(lambda: self.radsec12("radius-tls"))


class TlsMinVersionTls12(TlsMinVersionCase):
    """tls min version = TLSv1.2 lets a TLS 1.2 handshake through anywhere; TACACS+ still answers only TLS 1.3."""

    MIN_VERSION = "\ttls min version = TLSv1.2\n"

    def test_radius_over_tls12_without_aaa_protocol(self):
        self.assertEqual(self.radsec12("tls"), "Access-Accept")

    def test_tacacs_over_tls12_gets_no_answer(self):
        """The handshake goes through; tac_read() refuses the first packet of a TLS 1.2 session."""
        c = self.tacacs12("tacacs-tls")
        self.assertEqual(c.sock.version(), "TLSv1.2")
        self.assertRefused(lambda: c)


class TlsMinVersionBugCompatibility(TlsMinVersionCase):
    """bug compatibility 128 of the device of the address: TACACS+ over TLS 1.2, as before."""

    MIN_VERSION = """
	device oldnas {
		address = 127.0.0.66
		key = oldkey
		tls.peer.cert.validation = none
		bug compatibility = 128
	}
"""

    @needs_loopback_net
    def test_tacacs_over_tls12(self):
        c = self.connect(listener="tacacs-tls", tls=self.context(None, minimum=TLS12, maximum=TLS12), source="127.0.0.66",
                         server_hostname="localhost", timeout=10.0)
        self.assertEqual(c.sock.version(), "TLSv1.2")
        self.assertTrue(c.pap("alice", "alicepw").ok)


class TlsDefaultCiphers(TlsTestCase):
    """Without "tls ciphers", TLS 1.2 takes the ECDHE list of new_realm(), not the OpenSSL default."""

    LISTEN = {"radius-tls": "tls = yes aaa.protocol = radius.tls"}
    BODY = TLS_REALM + DEVICES + RADSEC

    def radsec12(self, cipher):
        ctx = self.context("certnas", minimum=TLS12, maximum=TLS12, ciphers=cipher)
        return self.radius("radsec", listener="radius-tls", tls=ctx, timeout=5.0).access_request("alice", "alicepw")

    def test_cipher_of_the_default_list(self):
        self.assertEqual(self.radsec12("ECDHE-ECDSA-AES128-GCM-SHA256").code_name, "Access-Accept")

    def test_cipher_outside_the_default_list_is_refused(self):
        """OpenSSL 3.0 and later have ECDHE-ECDSA-AES128-SHA in their default list; the daemon does not."""
        with self.assertRaises(ssl.SSLError) as cm:
            self.radsec12("ECDHE-ECDSA-AES128-SHA")
        self.assertEqual(cm.exception.reason, "SSLV3_ALERT_HANDSHAKE_FAILURE", cm.exception)


class TlsMinVersionSniCase(TlsTestCase):
    def radsec(self, sni, version):
        listener, = self.LISTEN
        ctx = self.context("certnas", minimum=version, maximum=version)
        ctx.check_hostname = False
        raw = socket.create_connection((self.daemon.address, self.daemon.ports[listener]), timeout=5.0)
        self.addCleanup(raw.close)
        sock = ctx.wrap_socket(raw, server_hostname=sni)
        return self.radius("radsec", tcp=True, listener=listener, sock=sock).access_request("alice", "alicepw").code_name


class TlsMinVersionSni(TlsMinVersionSniCase):
    """The realm that the SNI selects sets the lowest TLS version, not the realm of the listener."""

    LISTEN = {"radius-tls": "tls = yes aaa.protocol = radius.tls"}
    BODY = TLS_REALM + """
	tls sni required = yes
	tls sni = localhost
	realm strict {
		tls sni = strict.tactest
		tls min version = TLSv1.3
		log connection {
			destination = "$tmp/connection.log"
			connection format = "$${msgid}$${FS}$${realm}"
		}
		connection log = connection
	}
""" + DEVICES + RADSEC

    def test_tls12_for_the_realm_of_the_listener(self):
        self.assertEqual(self.radsec("localhost", TLS12), "Access-Accept")

    def test_tls13_for_the_realm_of_the_sni(self):
        self.assertEqual(self.radsec("strict.tactest", ssl.TLSVersion.TLSv1_3), "Access-Accept")

    def test_tls12_for_the_realm_of_the_sni_is_refused(self):
        """sni_cb() changed the realm, but the minimum stayed the one of the realm of the listener."""
        self.assertProtocolVersionRefused(lambda: self.radsec("strict.tactest", TLS12))

    def test_tls12_refusal_in_the_log_of_the_realm_of_the_sni(self):
        """The connection log of the realm that the SNI selects records the refused version."""
        self.assertProtocolVersionRefused(lambda: self.radsec("strict.tactest", TLS12))
        self.wait_log("connection", "CONN-REJECT\tstrict\n")


class TlsMinVersionSniLower(TlsMinVersionSniCase):
    """A realm that the SNI selects can set a lower minimum than the realm of the listener.

    OpenSSL selects the version before the servername callback, so the
    minimum of the listener (TLS 1.3 without aaa.protocol) refused the
    TLS 1.2 handshake before sni_cb() could change the realm.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + """
	tls sni required = yes
	tls sni = localhost
	realm lax {
		tls sni = lax.tactest
		tls min version = TLSv1.2
	}
""" + DEVICES + RADSEC

    def test_tls12_for_the_realm_of_the_sni(self):
        self.assertEqual(self.radsec("lax.tactest", TLS12), "Access-Accept")

    def test_tls13_for_the_realm_of_the_sni(self):
        self.assertEqual(self.radsec("lax.tactest", ssl.TLSVersion.TLSv1_3), "Access-Accept")

    def test_tls12_for_the_realm_of_the_listener_is_refused(self):
        self.assertProtocolVersionRefused(lambda: self.radsec("localhost", TLS12))


RADIUS_DEVICES = DEVICES.replace("key = ipkey", "key = ipkey\n\t\tradius.key = radsecret")


def dtls_first_hello(ca, cert, version="-dtls1_2", options=()):
    """The first ClientHello of s_client, sent to a socket of the test that never answers."""
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        s.bind(("127.0.0.1", 0))
        s.settimeout(5.0)
        client = tls.DtlsSocket(s.getsockname(), ca, cert, version=version, options=options)
        try:
            return s.recv(65535)
        finally:
            client.close()


def dtls_with_cookie(hello, cookie, seq=None):
    """The ClientHello hello again, as the second message (message_seq 1), with cookie (RFC 6347 4.2.1).

    seq: the record sequence number, else the one after hello.
    """
    body = hello[25:25 + int.from_bytes(hello[14:17], "big")]
    at = 2 + 32 + 1 + body[34]     # version, random, session id: the cookie length follows
    body = body[:at] + bytes([len(cookie)]) + cookie + body[at + 1 + body[at]:]
    n = len(body).to_bytes(3, "big")
    header = hello[13:14] + n + (1).to_bytes(2, "big") + bytes(3) + n
    seq = int.from_bytes(hello[5:11], "big") + 1 if seq is None else seq
    record = hello[:5] + seq.to_bytes(6, "big")
    return record + (12 + len(body)).to_bytes(2, "big") + header + body


def dtls_fragments(record, offsets, seq=None):
    """The handshake message of record (one unfragmented record) in fragments that start at 0 and at offsets.

    One record for each fragment, with record sequence numbers from seq (else the one of record) up.
    """
    body = record[25:25 + int.from_bytes(record[14:17], "big")]
    seq = int.from_bytes(record[5:11], "big") if seq is None else seq
    edges = [0] + list(offsets) + [len(body)]
    out = []
    for i in range(len(edges) - 1):
        a, b = edges[i], edges[i + 1]
        header = record[13:19] + a.to_bytes(3, "big") + (b - a).to_bytes(3, "big")
        out.append(record[:5] + (seq + i).to_bytes(6, "big") + (12 + b - a).to_bytes(2, "big") + header + body[a:b])
    return out


def dtls_hello_record(hello, body, frag=None):
    """hello (one unfragmented ClientHello record) with another body, or the first frag bytes of it as a fragment."""
    n = len(body).to_bytes(3, "big")
    frag = body if frag is None else body[:frag]
    header = hello[13:14] + n + hello[17:19] + bytes(3) + len(frag).to_bytes(3, "big")
    return hello[:11] + (12 + len(frag)).to_bytes(2, "big") + header + frag


def dtls_with_extension(hello, ext_type, data):
    """hello with one more extension."""
    body = hello[25:25 + int.from_bytes(hello[14:17], "big")]
    p = 2 + 32
    p += 1 + body[p]                                    # session id
    p += 1 + body[p]                                    # cookie
    p += 2 + int.from_bytes(body[p:p + 2], "big")       # cipher suites
    p += 1 + body[p]                                    # compression methods
    ext = body[p + 2:] + ext_type.to_bytes(2, "big") + len(data).to_bytes(2, "big") + data
    return dtls_hello_record(hello, body[:p] + len(ext).to_bytes(2, "big") + ext)


def dtls_with_extension_data(hello, ext_type, data):
    """hello with data as the data of its extension ext_type."""
    body = hello[25:25 + int.from_bytes(hello[14:17], "big")]
    p = 2 + 32
    p += 1 + body[p]                                    # session id
    p += 1 + body[p]                                    # cookie
    p += 2 + int.from_bytes(body[p:p + 2], "big")       # cipher suites
    p += 1 + body[p]                                    # compression methods
    ext, q = b"", p + 2
    while q < len(body):
        n = int.from_bytes(body[q + 2:q + 4], "big")
        t = int.from_bytes(body[q:q + 2], "big")
        ext += body[q:q + 2] + len(data).to_bytes(2, "big") + data if t == ext_type else body[q:q + 4 + n]
        q += 4 + n
    return dtls_hello_record(hello, body[:p] + len(ext).to_bytes(2, "big") + ext)


def dtls_hvr_cookie(record):
    """The cookie of a HelloVerifyRequest record."""
    return record[28:28 + record[27]]


# one key share of X25519MLKEM768: a first ClientHello of DTLS 1.3 of about 1450 bytes; P-256 for the certificate in DTLS 1.2
MLKEM_GROUPS = "X25519MLKEM768:X25519:P-256"


AUTO_REALM = """
	realm auto {
		tls auto-detect = yes
		device plainnas {
			address = 127.0.0.10
			radius.key = plainsecret
		}
		user alice {
			password login = clear alicepw
			password pap = login
		}
		ruleset {
			rule { script { permit } }
		}
	}
	device redirected {
		address = 127.0.0.10
		target-realm = auto
	}
"""


def needs_dtls_cookie(test):
    """A test of the cookie exchange (DTLSv1_listen()): a BoringSSL build has none, and it makes a context at once."""
    @functools.wraps(test)
    def run(self, *args, **kw):
        if "dtls-cookie" not in features():
            self.skipTest("no cookie exchange (BoringSSL)")
        return test(self, *args, **kw)
    return run


class DtlsCookie:
    """A new DTLS client starts with a cookie exchange: a forged source address gets one small reply and leaves no state."""

    def client(self, d=None):
        """A UDP socket from a test port to the DTLS listener of d (the daemon of the class): not the port of an earlier
        handshake of the daemon."""
        d = d or self.daemon
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(s.close)
        s.bind(("127.0.0.1", free_udp_port("127.0.0.1")))
        s.connect((d.address, d.ports["dtls"]))
        return s

    def replies(self, datagram, sock=None, wait=1.5):
        """Send datagram to the DTLS listener, from sock or from a new test port; the datagrams that come back within wait seconds."""
        s = sock or self.client()
        try:
            self.replied_from = s.getsockname()     # for assertNoNewUser()
            s.send(datagram)
            out, deadline = [], time.monotonic() + wait
            while (left := deadline - time.monotonic()) > 0 and select.select([s], [], [], left)[0]:
                out.append(s.recv(65535))
            return out
        finally:
            if sock is None:
                s.close()

    def fragments_wait(self):
        """A first fragment of a ClientHello waits for its cookie without a user on a listener with DTLS 1.3 (the default
        in a build with DTLS 1.3). Else it gets the HelloVerifyRequest at once, and nothing stays."""
        return "dtls1.3" in features()

    def needs_dtls12_client(self):
        if not tls.dtls_client_available("-dtls1_2"):
            self.skipTest("openssl s_client has no -dtls1_2")

    def assertNoNewUser(self, before):
        """The user count of spawnd goes back to before, and no socket of the daemon stays for the client of replies().

        Other tests can leave sessions: one that ends in the meantime hides a new user from the count alone.
        Without the list of UDP sockets, the test skips after the count check.
        """
        missing = udp_diag_missing()

        def context():
            return not missing and self.replied_from in [
                remote for remote, _ in udp_sockets(self.daemon.address, self.daemon.ports["dtls"])]

        deadline = time.monotonic() + 3.0
        while (self.daemon.users() > before or context()) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertLessEqual(self.daemon.users(), before, "users of spawnd")
        if missing:     # a handshake that waits for its cookie counts no user: only its socket shows it
            self.skipTest("no check of the socket for the datagram: %s" % missing)
        self.assertFalse(context(), "a socket of the daemon for the datagram")


class RadiusOverDtls(DtlsCookie, TlsTestCase):
    """RADIUS over DTLS (RFC 7360) on a "protocol = UDP tls = yes" listener, through "openssl s_client -dtls1_2"."""

    UDP = True
    LISTEN = {"dtls": "protocol = UDP tls = yes aaa.protocol = radius.dtls"}
    BODY = TLS_REALM + RADIUS_DEVICES + RADSEC
    VERSION = "-dtls1_2"    # the s_client option

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available(cls.VERSION):
            raise unittest.SkipTest("openssl s_client has no %s or no -bind" % cls.VERSION)
        super().setUpClass()

    def dtls(self, client="certnas", source_port=None, timeout=10.0):
        sock = tls.DtlsSocket((self.daemon.address, self.daemon.ports["dtls"]), self.ca.cert, self.certs[client],
                              timeout=timeout, source_port=source_port, version=self.VERSION)
        return self.radius("radius/dtls", listener="dtls", sock=sock, timeout=timeout)

    def test_new_handshake_from_the_port_of_an_open_session_gets_no_answer(self):
        """RFC 7360 5.1.1: the server ignores a new session on the address and port of a session that it still has."""
        old = self.dtls()
        self.assertEqual(old.access_request("alice", "alicepw").code_name, "Access-Accept")
        old.close()     # s_client ends without a close_notify
        with self.assertRaises(TimeoutError):
            self.dtls(source_port=old.sock.source_port, timeout=2.0).access_request("alice", "alicepw")

    @needs_udp_diag
    def test_each_session_has_a_test_port(self):
        """Not a port of the ephemeral range: the kernel can give one again while the daemon still has its session."""
        def sessions():
            return {r[1] for r, _ in udp_sockets(self.daemon.address, self.daemon.ports["dtls"]) if r}
        before = sessions()
        for _ in range(2):
            self.assertEqual(self.dtls().access_request("alice", "alicepw").code_name, "Access-Accept")
        ports = sessions() - before
        self.assertEqual(len(ports), 2, ports)
        self.assertEqual(ports - set(candidate_ports()), set(), "ports outside the test ports")

    def test_access_accept(self):
        r = self.dtls().access_request("alice", "alicepw")
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(r.get(radius.REPLY_MESSAGE), [b"certnas"], "device not selected by the certificate")

    def test_access_reject(self):
        self.assertEqual(self.dtls().access_request("alice", "wrong").code_name, "Access-Reject")

    def test_rejects_in_one_session_come_at_once(self):
        """No delay after a failed login, as for RADIUS over UDP (test_radius.RejectWithoutDelay)."""
        c = self.dtls()
        self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")    # after the handshake
        start = time.monotonic()
        for _ in range(5):
            self.assertEqual(c.access_request("alice", "wrong").code_name, "Access-Reject")
        self.assertLess(time.monotonic() - start, 2.5, "the rejects wait for a delay")

    def test_several_requests_in_one_session(self):
        c = self.dtls()
        for password, code in (("alicepw", "Access-Accept"), ("wrong", "Access-Reject"), ("alicepw", "Access-Accept")):
            with self.subTest(password=password):
                self.assertEqual(c.access_request("alice", password).code_name, code)

    def test_unknown_certificate_name_falls_back_to_the_address(self):
        r = self.dtls("nobody").access_request("alice", "alicepw")
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(r.get(radius.REPLY_MESSAGE), [], "a device other than localhost selected")

    def test_accounting(self):
        r = self.dtls().accounting_request([(radius.USER_NAME, b"alice"),
                                            (radius.ACCT_STATUS_TYPE, struct.pack("!I", 1))])
        self.assertEqual(r.code_name, "Accounting-Response", r)

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    @needs_dtls_cookie
    def test_hello_without_the_cookie_gets_one_small_reply(self):
        """RFC 6347 4.2.1: a ClientHello without the cookie gets a HelloVerifyRequest, and nothing stays.

        The worker made a context and sent its first flight (the certificate too) to a source that it did
        not know to be real, and the context used a user slot until it timed out.
        """
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        before = self.daemon.users()
        out = self.replies(hello)
        self.assertEqual([(len(r), r[13]) for r in out], [(60, 3)],
                         "one HelloVerifyRequest of 60 bytes, the ClientHello had %d" % len(hello))
        self.assertNoNewUser(before)

    @needs_loopback_net
    @needs_dtls_cookie
    def test_cookie_is_for_the_address(self):
        """The cookie of 127.0.0.1 is not valid for the same port on 127.0.0.9."""
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as a, socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as b:
            a.bind(("127.0.0.1", free_udp_port("127.0.0.1")))     # not the port of an earlier handshake
            b.bind(("127.0.0.9", a.getsockname()[1]))
            for s in (a, b):
                s.connect((self.daemon.address, self.daemon.ports["dtls"]))
            (hvr,) = self.replies(hello, a)
            (hvr_b,) = self.replies(dtls_with_cookie(hello, dtls_hvr_cookie(hvr)), b)
            self.assertEqual(hvr_b[13], 3, "the cookie of another address was taken")

    @needs_loopback_net
    @needs_dtls_cookie
    def test_hello_without_the_cookie_keeps_the_least_recently_used_connection(self):
        """A ClientHello without the cookie makes no context: at "last-recently-used limit" it evicts nothing."""
        self.assertDatagramsKeepTheConnection(self.CONFIG, (
            ("ClientHello", dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)),))

    @needs_dtls_cookie
    def test_cookie_is_for_the_address_and_port(self):
        """The cookie of one port is not valid for another; with its own cookie a port gets the ServerHello."""
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        with self.client() as a, self.client() as b:
            (hvr,) = self.replies(hello, a)
            cookie = dtls_hvr_cookie(hvr)
            self.assertEqual(len(cookie), 32)
            (hvr_b,) = self.replies(dtls_with_cookie(hello, cookie), b)
            self.assertEqual(hvr_b[13], 3, "the cookie of another port was taken")
            self.assertNotEqual(dtls_hvr_cookie(hvr_b), cookie)
            out = self.replies(dtls_with_cookie(hello, dtls_hvr_cookie(hvr_b)), b)
            self.assertTrue(out, "no reply to the ClientHello with the cookie")
            self.assertEqual((out[0][0], out[0][13]), (22, 2), "no ServerHello for the ClientHello with the cookie")

    @needs_dtls_cookie
    def test_cookie_is_for_the_local_port(self):
        """The cookie of one listener is not valid on another port of the daemon, from the same address and port."""
        d = self.start_daemon(self.CONFIG, listen={"dtls": self.LISTEN["dtls"], "dtls2": self.LISTEN["dtls"]}, udp=self.UDP)
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.bind(("127.0.0.1", 0))
            replies = []
            for port, datagram in ((d.ports["dtls"], hello), (d.ports["dtls2"], None)):
                s.sendto(datagram or dtls_with_cookie(hello, dtls_hvr_cookie(replies[-1])), (d.address, port))
                self.assertEqual(select.select([s], [], [], 10)[0], [s], "no reply from port %d" % port)
                replies.append(s.recv(65535))
            self.assertEqual(replies[1][13], 3, "the cookie of another port was taken")

    def assertServerHelloAfterTheCookie(self, d, between):
        """The first ClientHello gets the cookie; after between(), the ClientHello with it gets the ServerHello."""
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            s.send(hello)
            # a new worker can take long to start; then look at once: an idle worker above "instances min" ends soon
            self.assertEqual(select.select([s], [], [], 10.0)[0], [s], "no HelloVerifyRequest")
            hvr = s.recv(65535)
            between()
            out = self.replies(dtls_with_cookie(hello, dtls_hvr_cookie(hvr)), s)
        self.assertTrue(out, "no reply to the ClientHello with the cookie")
        self.assertEqual((out[0][0], out[0][13]), (22, 2), "no ServerHello for the ClientHello with the cookie")

    @unittest.skipUnless(LINUX, "workers through /proc")
    @needs_dtls_cookie
    def test_cookie_after_a_new_worker(self):
        """spawnd starts a worker for the first ClientHello: the new worker must not keep a copy of the client socket.

        The socket was not close-on-exec, so the new worker had an unread copy, connected to the client, which took
        the ClientHello with the cookie.
        """
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, debug=1 << 14,     # the log of each worker
                              spawnd="\tspawn { instances min = 1 instances max = 2 users min = 1 }\n")
        (first,) = d.workers()
        c = self.connect(daemon=d)          # the only worker reaches "users min"
        c.pap("alice", "alicepw")
        new = set()

        def between():      # an idle worker above "instances min" can end before the test looks: count the starts
            self.assertEqual(workers_started(d), 2)
            new.update(set(d.workers()) - {first})
            # SCM_DONE after close(): the worker of the HelloVerifyRequest does not read the ClientHello with the cookie
            self.assertTrue(wait_for(lambda: d.users() == 1, 5.0), "the socket of the client is still open")

        self.assertServerHelloAfterTheCookie(d, between)
        if not (new and new <= set(d.workers())):     # its end closes the copy of the socket
            self.skipTest("the new worker ended before the ClientHello with the cookie: nothing checked")

    @needs_dtls_cookie
    def test_cookie_after_a_reload(self):
        """The image of spawnd after a SIGHUP keeps the secret: the cookie of the image before stays valid.

        A new secret gave a second HelloVerifyRequest, and the next ClientHello of the client then has
        message_seq 2, which DTLSv1_listen() refuses.
        """
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, check=False)     # the old workers end
        self.assertServerHelloAfterTheCookie(d, d.reload)

    @unittest.skipUnless(LINUX, "/proc/<pid>/environ")
    def test_secret_is_not_in_the_environment(self):
        """No environment holds the secret of the cookies: not that of a new worker, not that of spawnd after a reload.

        A worker had SPAWND_SECRET in its environment from execve() until it cleared the value, so
        /proc/<pid>/environ of a worker that started showed it. The wrapper writes the variable names of each worker.
        """
        wrapper = self.scratch_file("worker", '#!/bin/sh\nawk \'BEGIN { for (k in ENVIRON) print k }\' > "$0.env.$$"\n'
                                    'exec %s "$@"\n' % shlex.quote(binary()))
        os.chmod(wrapper, 0o755)
        with mock.patch.dict(os.environ):   # spawnd gets no SPAWND_SECRET of the test runner
            os.environ.pop("SPAWND_SECRET", None)
            d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, check=False,  # the old workers end
                                  spawnd='\tspawn { exec = "%s" }\n' % wrapper)

        def environ(pid, starttime):
            """The environment of pid after its execve(), or None for an old worker that ended or exits."""
            deadline = time.monotonic() + 5
            while not exiting(pid, starttime):
                if not forked(pid):     # before its execve(), a worker shows the environment of spawnd
                    try:
                        with open("/proc/%d/environ" % pid, "rb") as f:
                            data = f.read()
                    except FileNotFoundError:   # an old worker that ended
                        return None
                    except PermissionError:     # an old worker that exits, or a new process with its pid
                        if exiting(pid, starttime):
                            return None
                        raise
                    if data:    # b"" during execve() and after exit_mm()
                        return data
                if time.monotonic() > deadline:
                    self.fail("process %d has no environment" % pid)
                time.sleep(0.01)
            return None

        # the first worker has its configuration: only a worker of the new image can answer the probe of d.reload()
        with d.connect() as c:
            self.assertTrue(c.pap("tactest-generation-0", "tactest").ok)
        for when in ("start", "reload"):
            if when == "reload":
                d.reload()
            read = []
            for pid, starttime in [(d.pid, None), *d.workers().items()]:
                env = environ(pid, starttime)
                if env is None:
                    continue
                read.append(pid)
                with self.subTest(when=when, pid=pid):
                    self.assertNotIn(b"SPAWND_SECRET", [entry.split(b"=", 1)[0] for entry in env.split(b"\0")])
            self.assertIn(d.pid, read, "the environment of spawnd (%s)" % when)
            self.assertGreaterEqual(len(read), 2, "the environment of a worker (%s)" % when)
        directory = os.path.dirname(wrapper)
        started = [os.path.join(directory, n) for n in os.listdir(directory) if n.startswith("worker.env.")]
        self.assertGreaterEqual(len(started), 2, "a worker of each image of spawnd")
        for path in started:
            with self.subTest(worker=os.path.basename(path)), open(path, "rb") as f:
                names = set(f.read().split())
                self.assertIn(b"PATH", names, "awk wrote the names")
                self.assertFalse({b"SPAWND_SECRET", b"SPAWND_SECRET_FD"} & names)

    @needs_loopback_net
    def test_plain_radius_of_a_device_with_auto_detection_in_its_target_realm(self):
        """The check of the first datagram takes the realm of the device ("target-realm"), as the context does."""
        d = self.start_daemon(self.CONFIG + AUTO_REALM, listen={"dtls": "protocol = UDP tls = yes"}, udp=self.UDP)
        c = self.radius("plainsecret", daemon=d, listener="dtls", source="127.0.0.10", timeout=2.0)
        self.assertEqual(c.access_request("alice", "alicepw", message_authenticator=True).code_name, "Access-Accept")

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    def test_plain_listener_answers_no_client_hello(self):
        """A UDP listener without DTLS and without auto-detection sends no HelloVerifyRequest and makes no context."""
        d = self.start_daemon(self.CONFIG, udp=True)
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.udp_port))
            s.send(hello)
            self.assertEqual(select.select([s], [], [], 1.5)[0], [], "a reply to the ClientHello")
        self.assertEqual(d.users(), 0, "users of spawnd")

    @needs_dtls_cookie
    def test_malformed_hello_gets_nothing(self):
        """A ClientHello that DTLSv1_listen() refuses gets no HelloVerifyRequest."""
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        body = hello[25:25 + int.from_bytes(hello[14:17], "big")]
        p = 2 + 32
        long_session_id = body[:p] + bytes([33]) + bytes(33) + body[p + 1 + body[p]:]
        p += 1 + body[p]
        p += 1 + body[p]        # the cipher suites follow
        n = int.from_bytes(body[p:p + 2], "big")
        no_ciphers = body[:p] + bytes(2) + body[p + 2 + n:]
        odd_ciphers = body[:p] + (n + 1).to_bytes(2, "big") + body[p + 2:p + 2 + n] + b"\x00" + body[p + 2 + n:]
        for name, b in (("no cipher suites", no_ciphers), ("an extension block one byte short", body[:-1]),
                        ("a TLS version in the message", b"\x03\x03" + body[2:]), ("a session id of 33 bytes", long_session_id),
                        ("an odd length of the cipher suites", odd_ciphers)):
            with self.subTest(name):
                self.assertEqual([len(r) for r in self.replies(dtls_hello_record(hello, b), wait=0.5)], [])
        with self.subTest("a message sequence of 2"):
            self.assertEqual([len(r) for r in self.replies(hello[:17] + (2).to_bytes(2, "big") + hello[19:], wait=0.5)], [])

    @needs_dtls_cookie
    def test_hello_record_longer_than_its_message_gets_nothing(self):
        """A record with one byte after the ClientHello gets no HelloVerifyRequest: DTLSv1_listen() refuses it."""
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        record = dtls_hello_record(hello, hello[25:25 + int.from_bytes(hello[14:17], "big")])
        longer = record[:11] + (len(record) - 13 + 1).to_bytes(2, "big") + record[13:] + b"\x00"
        self.assertEqual([len(r) for r in self.replies(longer, wait=0.5)], [])

    def assertFragmentsGetTheCookieFirst(self, offset):
        """The first fragment (offset(length of the ClientHello) bytes) gets the cookie first, and no user before it.

        DTLSv1_listen() takes no first ClientHello in fragments. With DTLS 1.3 on the listener, the handshake waits for
        its cookie: OpenSSL puts the fragments together and sends the HelloVerifyRequest (SSL_OP_COOKIE_EXCHANGE). Else
        the worker sends the HelloVerifyRequest for the first fragment, if the datagram is not shorter than it. Only the
        ClientHello with the cookie gets the ServerHello, and it makes a user.
        """
        self.needs_dtls12_client()
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP)
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        n = int.from_bytes(hello[14:17], "big")
        seq = int.from_bytes(hello[5:11], "big")
        first, rest = dtls_fragments(hello, (offset(n),))
        handshakes = lambda: [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])]  # noqa: E731
        with self.client(d) as s:
            out = self.replies(first, s)
            if self.fragments_wait():
                self.assertEqual(out, [], "a reply before the ClientHello is complete")
                self.assertTrue(wait_for(lambda: d.users() == 0 and s.getsockname() in handshakes()),
                                "the first fragment does not wait for its cookie without a user")
                out = self.replies(rest, s, wait=2.5)
            elif len(first) < 60:
                self.assertEqual(out, [], "a reply larger than the first fragment")
                self.assertTrue(wait_for(lambda: d.users() == 0 and s.getsockname() not in handshakes()), "a context")
                return
            self.assertEqual([(len(r), r[13]) for r in out], [(60, 3)], "not one HelloVerifyRequest")
            waits = self.fragments_wait()
            self.assertTrue(wait_for(lambda: d.users() == 0 and (s.getsockname() in handshakes()) == waits),
                            "a user before the cookie, or a context that does not wait")
            out = self.replies(dtls_with_cookie(hello, dtls_hvr_cookie(out[0]), seq + 2), s)
            self.assertEqual([t for t, _, _ in dtls_handshake(out[0])][:1], [2], "no ServerHello for the cookie")
            self.assertTrue(wait_for(lambda: d.users() == 1), "no user after the cookie")

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    @needs_dtls_cookie
    @needs_udp_diag
    def test_hello_in_fragments_gets_the_cookie_first(self):
        self.assertFragmentsGetTheCookieFirst(lambda n: n // 2)

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    @needs_dtls_cookie
    @needs_udp_diag
    def test_first_fragment_that_ends_before_the_cookie_gets_the_cookie_first(self):
        """RFC 6347 4.2.3: a first fragment of only the version and the random also starts the handshake."""
        self.assertFragmentsGetTheCookieFirst(lambda n: 2 + 32)

    @needs_dtls_cookie
    def test_server_hello_has_the_record_sequence_number_of_the_hello_with_the_cookie(self):
        """RFC 6347 4.2.1, after a first ClientHello that the client sent again (record sequence number 1).

        DTLSv1_listen() of OpenSSL 3.5 gives the ServerHello the number 1, as the manual says; OpenSSL 4.1 follows the RFC.
        """
        self.needs_dtls12_client()
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        hello = hello[:5] + (1).to_bytes(6, "big") + hello[11:]
        s = self.client()
        (hvr,) = self.replies(hello, s)
        self.assertEqual((hvr[0], hvr[13]), (22, 3), "no HelloVerifyRequest")
        self.assertEqual(int.from_bytes(hvr[5:11], "big"), 1, "the record sequence number of the HelloVerifyRequest")
        out = self.replies(dtls_with_cookie(hello, dtls_hvr_cookie(hvr), 2), s)
        self.assertTrue(out and (out[0][0], out[0][3:5], out[0][13]) == (22, bytes(2), 2), "no ServerHello")
        want = (2,) if "dtls1.3" in features() else (1, 2)     # "dtls1.3": OpenSSL 4.1 or later; OpenSSL 3.5 gives 1
        self.assertIn(int.from_bytes(out[0][5:11], "big"), want, "the record sequence number of the ServerHello")

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    @needs_udp_diag
    def test_first_fragment_of_a_too_short_hello_gets_nothing(self):
        """A first fragment of a ClientHello of 41 bytes makes no context: the fields of a ClientHello need 42 bytes.

        42: the version, the random, the lengths of the session id and the cookie, one cipher suite, one compression method.
        A length in the fragment adds to it: a ClientHello of 42 bytes with a session id of 32 bytes or with two cipher
        suites makes none. After the compression methods, 3 to 5 bytes of a ClientHello cannot hold an extension (the
        length of the extensions and the 4-byte header of one extension): a first fragment that ends there makes none.
        A first fragment of a ClientHello of 42 bytes waits for its cookie, or gets the HelloVerifyRequest, or in a build
        without the cookie exchange makes a context and a user.
        """
        self.needs_dtls12_client()
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP)
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        # a complete ClientHello of 42 bytes: no session id, no cookie, one cipher suite, the null compression method
        body = hello[25:25 + 2 + 32] + b"\x00\x00" + b"\x00\x02\xc0\x2b" + b"\x01\x00"

        def handshake(s):
            return s.getsockname() in [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])]

        def client():
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self.addCleanup(s.close)
            s.bind(("127.0.0.1", free_udp_port("127.0.0.1")))
            s.connect((d.address, d.ports["dtls"]))
            return s

        short = client()
        sid = body[:34] + b"\x20" + bytes(7)   # 42 bytes: the session id of 32 bytes does not fit
        suites = body[:36] + b"\x00\x04" + body[38:]    # 42 bytes: the second cipher suite does not fit
        cases = [("41 bytes", body[:41], 40), ("a session id of 32 bytes", sid, 40), ("two cipher suites", suites, 40)]
        cases += [("%d bytes after the compression methods" % n, body + bytes(n), 42) for n in (3, 4, 5)]
        for name, short_body, frag in cases:
            short.send(dtls_hello_record(hello, short_body, frag=frag))     # not shorter than a HelloVerifyRequest
            self.assertEqual(select.select([short], [], [], 1.5)[0], [], "a reply to the first fragment: " + name)
            self.assertTrue(wait_for(lambda: d.users() == 0), "users of spawnd for a ClientHello of " + name)
            self.assertFalse(handshake(short), "a context for a ClientHello of " + name)
        oks = [("42 bytes", body[:42], 40), ("an empty extensions block", body + b"\x00\x00", 42),
               ("one empty extension", body + b"\x00\x04\x00\x17\x00\x00", 42)]
        if "dtls-cookie" not in features():
            oks = oks[:1]   # each one makes a context and a user
        for name, ok_body, frag in oks:
            ok = client()
            ok.send(dtls_hello_record(hello, ok_body, frag=frag))
            if "dtls-cookie" not in features():
                users, context = 1, True
            elif self.fragments_wait():
                users, context = 0, True
            else:
                users, context = 0, False
                self.assertEqual(select.select([ok], [], [], 1.5)[0], [ok], "no HelloVerifyRequest for " + name)
                self.assertEqual(ok.recv(65535)[13], 3, "no HelloVerifyRequest for " + name)
            self.assertTrue(wait_for(lambda: handshake(ok) == context and d.users() == users),
                            "a ClientHello of %s: not %d users, context %s" % (name, users, context))
            select.select([], [], [], 1.0)   # the worker ends at once a context that it does not take
            self.assertTrue(handshake(ok) == context and d.users() == users, "a ClientHello of %s: it changed" % name)

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    @needs_dtls_cookie
    @needs_udp_diag
    def test_first_fragment_with_the_cookie_of_a_too_short_hello_gets_nothing(self):
        """A first fragment with a valid cookie makes no context if its ClientHello cannot hold the fields after the cookie."""
        self.needs_dtls12_client()
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        s = self.client()
        (hvr,) = self.replies(hello, s)
        cookie = dtls_hvr_cookie(hvr)
        body = hello[25:25 + 2 + 32] + b"\x00" + bytes([len(cookie)]) + cookie
        # one cipher suite and one compression method need 6 bytes after the cookie: the message has 5, after the fragment
        short = dtls_hello_record(hello, body + b"\x00\x02\xc0\x2b\x01", frag=len(body))
        short = short[:5] + (1).to_bytes(6, "big") + short[11:17] + b"\x00\x01" + short[19:]   # the second ClientHello
        before = self.daemon.users()
        self.assertEqual(self.replies(short, s), [], "a reply to the first fragment")
        self.assertNoNewUser(before)

    @needs_dtls_cookie
    def test_dtls10_hello_gets_nothing(self):
        """A ClientHello of DTLS 1.0 (no supported_versions) gets no HelloVerifyRequest: the listener has no DTLS 1.0.

        A ClientHello of DTLS 1.2 in a record of DTLS 1.0 gets it.
        """
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        body = hello[25:25 + int.from_bytes(hello[14:17], "big")]
        self.assertEqual(body[:2], b"\xfe\xfd", "not a ClientHello of DTLS 1.2")
        self.assertEqual([len(r) for r in self.replies(dtls_hello_record(hello, b"\xfe\xff" + body[2:]), wait=0.5)], [])
        record10 = hello[:1] + b"\xfe\xff" + hello[3:]
        self.assertEqual([(len(r), r[13]) for r in self.replies(record10)], [(60, 3)], "no HelloVerifyRequest")

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    @needs_dtls_cookie
    def test_hello_that_offers_dtls13_gets_a_hello_verify_request(self):
        """A daemon without DTLS 1.3 answers a ClientHello that offers DTLS 1.3 with the HelloVerifyRequest of DTLS 1.2."""
        if "dtls1.3" in features():
            self.skipTest("the daemon has DTLS 1.3: the HelloRetryRequest (RadiusOverDtlsAnyVersion)")
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        hello = dtls_with_extension(hello, 43, bytes([4, 0xfe, 0xfc, 0xfe, 0xfd]))    # supported_versions
        before = self.daemon.users()
        self.assertEqual([(len(r), r[13]) for r in self.replies(hello)], [(60, 3)])
        self.assertNoNewUser(before)

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    def test_plain_radius_length_gets_no_context(self):
        """A DTLS listener without auto-detection takes no plain RADIUS: a datagram with a RADIUS length leaves no user."""
        before = self.daemon.users()
        self.assertEqual([len(r) for r in self.replies(b"\x01\x00\x00\x14" + bytes(16))], [])
        self.assertNoNewUser(before)

    @needs_loopback_net
    def test_plain_radius_length_keeps_the_least_recently_used_connection(self):
        """A DTLS listener without auto-detection takes no plain RADIUS: at "last-recently-used limit" it evicts nothing."""
        self.assertDatagramsKeepTheConnection(self.CONFIG, (("RADIUS length", b"\x01\x00\x00\x14" + bytes(16)),))

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    def test_application_data_of_a_new_client_gets_nothing(self):
        """A new DTLS client starts with a ClientHello: a record of application data gets no context and no reply."""
        record = bytes([23, 0xfe, 0xfd, 0, 1]) + bytes(6) + (48).to_bytes(2, "big") + os.urandom(48)
        before = self.daemon.users()
        self.assertEqual([len(r) for r in self.replies(record)], [])
        self.assertNoNewUser(before)

    @unittest.skipUnless(LINUX, "workers through /proc")
    @needs_dtls_cookie
    def test_cookie_of_another_worker(self):
        """spawnd can pass the second ClientHello to another worker: each worker takes the cookies of the others."""
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP,
                              spawnd="\tspawn { instances min = 2 instances max = 2 }\n")
        self.assertTrue(wait_for(lambda: len(d.workers()) == 2), "spawnd did not start two workers")   # one at a time
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        busy = [self.connect(daemon=d)]        # spawnd takes the worker with the fewest users, the first on a tie
        busy[0].pap("alice", "alicepw")
        (first,) = [pid for pid in d.workers() if d.users(pid) == 1]
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            (hvr,) = self.replies(hello, s)    # second worker
            # SCM_DONE of the second worker: before it, spawnd counts one user in each worker, and busy[1] goes to the first
            self.assertTrue(wait_for(lambda: d.users() == 1), "spawnd did not read SCM_DONE of the HelloVerifyRequest")
            busy.append(self.connect(daemon=d))
            busy[1].pap("alice", "alicepw")
            out = self.replies(dtls_with_cookie(hello, dtls_hvr_cookie(hvr)), s)    # first worker
        self.assertTrue(out, "no reply to the ClientHello with the cookie")
        self.assertEqual((out[0][0], out[0][13]), (22, 2), "no ServerHello for the cookie of the other worker")
        self.assertEqual(d.users(first), 2, "the ClientHello with the cookie did not go to the first worker")

    @needs_dtls_cookie
    def test_cookie_in_a_dtls10_hello_makes_no_context(self):
        """A ClientHello of DTLS 1.0 with a valid cookie: no reply, and no context that DTLSv1_listen() refuses."""
        self.needs_dtls12_client()
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, debug=1 << 14)   # refusals to stderr
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        s = self.client(d)
        (hvr,) = self.replies(hello, s)
        second = bytearray(dtls_with_cookie(hello, dtls_hvr_cookie(hvr)))
        second[25:27] = b"\xfe\xff"     # client_version: DTLS 1.0
        self.assertEqual(self.replies(bytes(second), s), [])
        with open(d.stderr_path) as f:
            self.assertNotIn("DTLS cookie", f.read())

    @needs_dtls_cookie
    def test_cookie_after_a_reload_to_dtls13_only(self):
        """A DTLS 1.2 ClientHello with a valid cookie on a listener of DTLS 1.3 only: no reply, and no handshake.

        The same for this ClientHello in fragments: a listener with DTLS 1.2 would give it to DTLSv1_listen().

        The worker made a handshake for each valid cookie before the version check, and DTLSv1_listen() refused it.
        """
        if "dtls1.3" not in features():
            self.skipTest("tac_plus-ng built without DTLS 1.3 (OpenSSL 4.1 or later)")
        self.needs_dtls12_client()
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, check=False,  # the old workers end
                              debug=1 << 14)    # the refusal of DTLSv1_listen() to stderr
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        s = self.client(d)
        (hvr,) = self.replies(hello, s)
        d.listen["dtls"] = "protocol = UDP tls = DTLSv1.3 aaa.protocol = radius.dtls"
        d.reload()
        second = dtls_with_cookie(hello, dtls_hvr_cookie(hvr))
        self.assertEqual(self.replies(second, s), [])
        first, rest = dtls_fragments(second, (int.from_bytes(second[14:17], "big") // 2,))
        self.assertEqual(self.replies(first, s, wait=0.5) + self.replies(rest, s), [], "a reply in fragments")
        with open(d.stderr_path) as f:
            self.assertNotIn("DTLS cookie", f.read())

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    @needs_loopback_net
    @needs_dtls_cookie
    def test_cookie_that_was_valid_at_its_receipt_after_a_slow_device_lookup(self):
        """The cookie key changes during the device lookup: the cookie that was valid when it came is still valid.

        DTLSv1_listen() checked the cookie again after the lookup, with the key of that time, and the worker refused
        the handshake. The hook moves CLOCK_MONOTONIC of the daemon on by two periods of the key (60 s each).
        """
        self.needs_dtls12_client()
        from test_radius_udp_queue import SpawndHook   # that module imports this one
        hook = SpawndHook(self)
        d = hook.start_daemon(self.CONFIG + Stub.module(childs=(1, 1)) + MAVIS_DEVICE, listen=self.LISTEN, udp=self.UDP,
                              debug=1 << 14)    # the refusal of DTLSv1_listen() to stderr
        stub = Stub(d)
        stub.set(hosts={"127.0.0.6": "{ }"}, hold=1)    # the answer to the device lookup waits for release()
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s, \
                socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as late:
            for sock in (s, late):
                sock.bind(("127.0.0.6", 0))
                sock.connect((d.address, d.ports["dtls"]))
            (hvr,) = self.replies(hello, s)
            (late_hvr,) = self.replies(hello, late)
            s.send(dtls_with_cookie(hello, dtls_hvr_cookie(hvr)))
            self.assertTrue(wait_for(lambda: stub.count("HOST") == 1, 5.0), "no device lookup")
            with open(hook.path("monotonic-offset"), "w") as f:
                f.write("120")
            self.addCleanup(os.unlink, hook.path("monotonic-offset"))
            stub.release(1)
            self.assertEqual(select.select([s], [], [], 5)[0], [s], "no reply after the device lookup")
            reply = s.recv(65535)
            self.assertEqual((reply[0], reply[13]), (22, 2), "not a ServerHello")
            # the control: the same cookie, checked first after the clock moved on, is too old
            again = self.replies(dtls_with_cookie(hello, dtls_hvr_cookie(late_hvr)), late)
            self.assertEqual([(x[0], x[13]) for x in again], [(22, 3)], "the clock of the worker did not move on")
        with open(d.stderr_path) as f:
            self.assertNotIn("DTLS cookie", f.read())

    @needs_loopback_net
    def test_plain_radius_on_the_dtls_listener_gets_no_answer(self):
        """The same request that the plain UDP listener accepts."""
        plain = self.radius("radsecret", source="127.0.0.9")
        self.assertEqual(plain.access_request("alice", "alicepw", message_authenticator=True).code_name,
                         "Access-Accept")
        c = self.radius("radsecret", listener="dtls", source="127.0.0.9", timeout=2.0)
        with self.assertRaises(TimeoutError):
            c.access_request("alice", "alicepw", message_authenticator=True)


@unittest.skipUnless(LINUX, "processes through /proc")
class DtlsCookieOfARetiredWorker(DoneMessagesWaitForSpawnd, DtlsCookie, TlsTestCase):
    """A retired worker that sends a HelloVerifyRequest keeps no user, exits, and leaves the client to another worker."""

    UDP = True
    LISTEN = RadiusOverDtls.LISTEN
    BODY = RadiusOverDtls.BODY
    VERSION = "-dtls1_2"

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available(cls.VERSION):
            raise unittest.SkipTest("openssl s_client has no %s" % cls.VERSION)
        super().setUpClass()

    def to_a_retired_worker(self, datagram):
        """Send datagram to a worker that retired and has no users: (the daemon, the worker, the socket)."""
        # "cleanup interval": the retire tick is at 15 s, the next one is later than the end of the test
        if unix_diag_missing():
            self.skipTest(unix_diag_missing())
        d, worker, conn = self.retire_while_spawnd_stopped("\tcleanup interval = 15\n", listen=self.LISTEN, udp=True)
        sigstop(worker)
        self.addCleanup(resume, worker)
        conn.close()
        os.kill(d.pid, signal.SIGCONT)
        before = spawnd_queue(d.pid, worker)
        s = self.client(d)
        s.send(datagram)
        # the stopped worker reads nothing: the datagram of spawnd waits in its socket
        self.assertTrue(wait_for(lambda: spawnd_queue(d.pid, worker) > before, 10.0),
                        "spawnd did not pass the datagram to the retired worker")
        os.kill(worker, signal.SIGCONT)
        return d, worker, s

    @needs_dtls_cookie
    def test_retired_worker_starts_no_handshake_for_a_first_fragment(self):
        """The first fragment of a ClientHello gets the HelloVerifyRequest from a listener without DTLS 1.3. Else no
        handshake waits in a retired worker, and the first fragment gets no reply. The worker exits."""
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        first = dtls_fragments(hello, (int.from_bytes(hello[14:17], "big") // 2,))[0]
        d, worker, s = self.to_a_retired_worker(first)
        if self.fragments_wait():   # no handshake waits: the worker exits well before DTLS_PENDING_SECONDS
            self.assertEqual(select.select([s], [], [], 1.0)[0], [], "a reply of the retired worker")
        else:
            self.assertEqual(select.select([s], [], [], 5.0)[0], [s], "no HelloVerifyRequest")
            self.assertEqual(s.recv(65535)[13], 3, "not a HelloVerifyRequest")
        self.assertFalse(self.wait_exit(worker, 2.0), "the retired worker did not exit")

    @needs_dtls_cookie
    def test_retired_worker_exits_after_a_hello_verify_request(self):
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], self.VERSION)
        d, worker, s = self.to_a_retired_worker(hello)
        with s:
            self.assertEqual(select.select([s], [], [], 5.0)[0], [s], "no HelloVerifyRequest")
            hvr = s.recv(65535)
            self.assertEqual((len(hvr), hvr[13]), (60, 3), "not a HelloVerifyRequest")
            self.assertFalse(self.wait_exit(worker, 3.0), "the retired worker did not exit after the HelloVerifyRequest")
            # the retired worker closed the client socket: the ClientHello with the cookie goes to a new worker
            out = self.replies(dtls_with_cookie(hello, dtls_hvr_cookie(hvr)), s)
        self.assertTrue(out, "no reply to the ClientHello with the cookie")
        self.assertEqual((out[0][0], out[0][13]), (22, 2), "no ServerHello for the ClientHello with the cookie")


for _name in [n for n in vars(DoneMessagesWaitForSpawnd) if n.startswith("test_")]:
    setattr(DtlsCookieOfARetiredWorker, _name, None)  # they run in test_process


MAVIS_DEVICE = """
	device mavisnas {
		address = 127.0.0.6
		mavis backend = yes
	}
"""

DTLS13_LISTEN = {"dtls": "protocol = UDP tls = DTLSv1.3 aaa.protocol = radius.dtls"}


@unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
class RadiusOverDtlsAnyVersion(RadiusOverDtls):
    """A ClientHello that offers DTLS 1.3 gets a HelloRetryRequest with the cookie (RFC 9147 5.1), and DTLS 1.3.

    The client is "openssl s_client -dtls" of OpenSSL 4.1 and later: DTLS 1.2 and 1.3. The handshake waits for the
    ClientHello with the cookie in the worker that sent the HelloRetryRequest, without a user slot.
    """

    VERSION = "-dtls"
    PENDING_SECONDS = 5     # DTLS_PENDING_SECONDS
    PENDING_LATE = 1.5      # the end of a handshake that waits can come this late: timer and observation

    @classmethod
    def setUpClass(cls):
        if "dtls1.3" not in features():
            raise unittest.SkipTest("tac_plus-ng built without DTLS 1.3 (OpenSSL 4.1 or later)")
        if not tls.dtls_client_available("-dtls1_3"):
            raise unittest.SkipTest("openssl s_client has no -dtls1_3")
        super().setUpClass()

    def hello13(self, version="-dtls1_3", groups="X25519"):
        """A small first ClientHello: one key share."""
        return dtls_first_hello(self.ca.cert, self.certs["certnas"], version, options=["-groups", groups])

    def held_cookie(self, d, timeout=10.0, cert=None, keep=(), version="-dtls1_3"):
        """A DTLS 1.3 client through a relay that holds its ClientHello with the cookie: (relay, sock, held).

        The first ClientHello is not in fragments, so the handshake waits for its cookie without a user.
        keep: earlier results of held_cookie(). Their handshakes end 5 s after the last datagram of their client, so
        while this client starts, their relays send the first ClientHello again, and drop the replies (kept()).
        """
        held, offsets, first = [], set(), []

        def hold(datagram, from_server):
            if from_server:
                return False
            offsets.update(off for t, seq, off in dtls_handshake(datagram) if t == 1 and not seq)
            if any(t == 1 and not seq for t, seq, _ in dtls_handshake(datagram)):
                first.append(datagram)
            if any(t == 1 and seq == 1 for t, seq, _ in dtls_handshake(datagram)):
                held.append(datagram)
                return True
            return False

        relay = LossyRelay((d.address, d.ports["dtls"]), hold)
        relay.first = first     # the first ClientHello: sent again, it keeps the handshake that waits
        self.addCleanup(relay.close)
        with contextlib.ExitStack() as stack:
            for r, _, _ in keep:    # before the start of s_client
                stack.enter_context(self.kept(r))
            # one key share: the ClientHello stays in one datagram
            sock = tls.DtlsSocket(("127.0.0.1", relay.port), self.ca.cert, cert or self.certs["certnas"],
                                  timeout=timeout, version=version, options=["-groups", "X25519"])
            self.addCleanup(sock.close)
            deadline = time.monotonic() + 10
            while not held:
                self.assertLess(time.monotonic(), deadline, "no ClientHello with the cookie")
                time.sleep(0.05)
        self.assertEqual(offsets, {0}, "the first ClientHello is in fragments")
        return relay, sock, held

    def release_cookie(self, d, relay, sock, held):
        """The relay sends the ClientHello with the cookie: the handshake completes, and the client gets an Access-Accept."""
        relay.drop = lambda datagram, from_server: False
        for datagram in held:
            relay.back.send(datagram)
        r = self.radius("radius/dtls", daemon=d, listener="dtls", sock=sock, timeout=10.0).access_request("alice", "alicepw")
        self.assertEqual(r.code_name, "Access-Accept", r)

    @contextlib.contextmanager
    def kept(self, relay):
        """A relay of held_cookie() sends the first ClientHello again each second: the handshake that waits stays."""
        drop, stop = relay.drop, threading.Event()
        relay.drop = lambda datagram, from_server: True     # the replies, and the resends of the client

        def keep():
            while True:
                relay.back.send(relay.first[0])
                if stop.wait(1):
                    return

        keeper = threading.Thread(target=keep, daemon=True)
        keeper.start()
        try:
            yield
        finally:
            stop.set()
            keeper.join()
            relay.drop = drop

    def skipPastTheRetirementDeadline(self, retired, margin=0.0):
        """Skip a test that is slower than the earliest end of the handshakes that wait in a retiring worker.

        retired: time.monotonic() before the worker retires. dtls_pending_end_retired() ends these handshakes at a
        check DTLS_PENDING_SECONDS after its first check, in whole seconds of io_now: not before retired + 4 s, also
        when their clients keep sending. margin: the time that the worker can take to read the next datagram.
        """
        late = time.monotonic() - retired
        if late >= self.PENDING_SECONDS - 1 - margin:
            self.skipTest("%.1f s after the retirement of the worker: past the earliest end of its handshakes that wait"
                          % late)

    def assertHelloRetryRequest(self, reply):
        self.assertEqual((reply[0], reply[13]), (22, 2), "no ServerHello")
        self.assertEqual(reply[25 + 2:25 + 34], HRR_RANDOM, "a ServerHello, not a HelloRetryRequest")
        self.assertTrue(hrr_cookie(reply), "a HelloRetryRequest without a cookie")

    def test_dtls13_only_client_gets_an_access_accept(self):
        sock = tls.DtlsSocket((self.daemon.address, self.daemon.ports["dtls"]), self.ca.cert, self.certs["certnas"],
                              timeout=10.0, version="-dtls1_3")
        r = self.radius("radius/dtls", listener="dtls", sock=sock, timeout=10.0).access_request("alice", "alicepw")
        self.assertEqual(r.code_name, "Access-Accept", r)

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    def test_handshake_is_a_user_after_the_cookie(self):
        """spawnd counts no user for a handshake before the cookie, and one after it (SCM_UDPUSER), for one handshake.

        spawnd counts the first ClientHello as a user until the worker sends SCM_DONE: the count must go to 0 first.
        """
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP)
        cookie = self.held_cookie(d)
        wait_for(lambda: d.users() == 0)
        self.assertEqual(d.users(), 0, "users of spawnd before the cookie")
        self.release_cookie(d, *cookie)
        wait_for(lambda: d.users() == 1)    # the Access-Accept can come before spawnd reads SCM_UDPUSER
        self.assertEqual(d.users(), 1, "users of spawnd after the cookie")

    @unittest.skipUnless(LINUX, "the process title of spawnd")
    def test_title_of_spawnd_above_users_max(self):
        """At "users max", the title of spawnd shows the user that SCM_UDPUSER adds, and the stopped listeners.

        TCP clients took the last user slots while a handshake waited for its cookie. The title kept the count before
        SCM_UDPUSER, and after the next SCM_DONE it said "accepting up to 0 more". The user of the handshake leaves
        one slot for the check after the test.
        """
        spawnd = "\tspawn { instances min = 1 instances max = 1 users max = 2 }\n"
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, spawnd=spawnd)
        cookie = self.held_cookie(d)
        with contextlib.ExitStack() as stack:
            with self.kept(cookie[0]):      # the handshake waits 5 s after the last datagram of its client
                wait_for(lambda: d.users() == 0)
                self.assertEqual(d.users(), 0, "users of spawnd before the cookie")
                c = stack.enter_context(self.connect(daemon=d))
                last = stack.enter_context(self.connect(daemon=d))
                self.assertTrue(c.pap("alice", "alicepw").ok)
                self.assertTrue(last.pap("alice", "alicepw").ok)    # the last user slot
            self.release_cookie(d, *cookie)
            wait_for(lambda: d.users() == 3)
            self.assertEqual(d.users(), 3, "users of spawnd after SCM_UDPUSER")
            c.close()
            wait_for(lambda: d.users() == 2 and b"queueing new ones" in spawnd_title(d))
            self.assertEqual((d.users(), b"queueing new ones" in spawnd_title(d)), (2, True), spawnd_title(d))

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    def test_tcp_connection_above_users_max_is_closed(self):
        """"overload = close" above the limit (SCM_UDPUSER): spawnd closes a new TCP connection and keeps running.

        A check for a count equal to the limit lets the connection go on to the selection of a worker, which finds
        none and stops spawnd ("BUG").
        """
        spawnd = "\toverload = close\n\tspawn { instances min = 1 instances max = 1 users max = 2 }\n"
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, spawnd=spawnd)
        cookie = self.held_cookie(d)
        with contextlib.ExitStack() as stack:
            with self.kept(cookie[0]):      # the handshake waits 5 s after the last datagram of its client
                wait_for(lambda: d.users() == 0)
                c = stack.enter_context(self.connect(daemon=d))
                last = stack.enter_context(self.connect(daemon=d))
                self.assertTrue(c.pap("alice", "alicepw").ok)
                self.assertTrue(last.pap("alice", "alicepw").ok)    # the last user slot
            self.release_cookie(d, *cookie)
            wait_for(lambda: d.users() == 3)
            self.assertEqual(d.users(), 3, "users of spawnd after SCM_UDPUSER")
            self.assertRejected(daemon=d)
            self.assertTrue(alive(d.pid), "spawnd stopped")
        wait_for(lambda: d.users() == 1)
        with self.connect(daemon=d) as again:
            self.assertTrue(again.pap("alice", "alicepw").ok)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build, and the process titles")
    def test_users_after_the_cookie_in_a_worker_that_may_die(self):
        """spawnd reads SCM_UDPUSER after it sent SCM_MAY_DIE: the worker gives these users back with SCM_DYING.

        spawnd flags a worker that has no users in its count, but handshakes that wait in the worker can become
        users at the same time. The worker closed its socket at SCM_MAY_DIE and sent no SCM_DONE for these users,
        so spawnd counted them until the worker ended. The hook holds SCM_MAY_DIE until both users are made.
        """
        if not shutil.which("ss"):
            self.skipTest("no ss (iproute2) to see the queue of spawnd")
        from test_radius_udp_queue import SpawndHook   # that module imports this one
        hook = SpawndHook(self)
        spawnd = "\tspawn { instances min = 1 instances max = 2 users min = 1 }\n"
        d = hook.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, spawnd=spawnd, check=False)  # a worker ends
        (first,) = d.workers()
        cookies = []
        for _ in range(2):
            cookies.append(self.held_cookie(d, keep=cookies))
            wait_for(lambda: d.users() == 0)
            self.assertEqual(d.users(), 0, "users of spawnd before the cookie")
        for relay, _, _ in cookies:     # the client sends nothing to the worker, and gets nothing
            relay.drop = lambda datagram, from_server: True
        with contextlib.ExitStack() as stack:
            keepers = stack.enter_context(contextlib.ExitStack())
            for relay, _, _ in cookies:     # a handshake waits 5 s after the last datagram of its client
                keepers.enter_context(self.kept(relay))
            c = self.connect(daemon=d)          # the first worker
            self.assertTrue(c.pap("alice", "alicepw").ok)
            other = stack.enter_context(self.connect(daemon=d))     # a new worker: the first one is at "users min"
            self.assertTrue(other.pap("alice", "alicepw").ok)
            keepers.close()     # the loop below sends the first ClientHellos again
            self.assertEqual(len(d.workers()), 2)
            hook.arm("pause-send-%d" % SCM_MAY_DIE)
            c.close()                       # the first worker has no users in the count of spawnd
            deadline = time.monotonic() + 20
            while not os.path.exists(hook.path("paused")):
                self.assertLess(time.monotonic(), deadline, "spawnd sent no SCM_MAY_DIE")
                for relay, _, _ in cookies:     # a handshake waits 5 s after the last datagram of its client
                    relay.back.send(relay.first[0])
                time.sleep(0.5)
            for relay, _, held in cookies:
                relay.drop = lambda datagram, from_server: False
                for datagram in held:
                    relay.back.send(datagram)
            wait_for(lambda: d.users(first) == 2, 5.0)
            self.assertEqual(d.users(first), 2, "users of the first worker after the cookies")
            hook.go()

            def worker_title():
                with open("/proc/%d/cmdline" % first, "rb") as f:
                    return f.read()

            # the worker read SCM_MAY_DIE, and spawnd read all that the worker sent before it and applied SCM_DYING
            drained = wait_for(lambda: b"dying when idle" in worker_title() and not unix_receive_queue(d.pid)
                               and d.users() == 1, 5.0)
            self.assertIn(b"dying when idle", worker_title(), "the first worker did not read SCM_MAY_DIE")
            self.assertEqual(d.users(), 1, "users of spawnd: only the connection to the other worker")
            self.assertTrue(drained, "spawnd did not read all that the first worker sent")
            for _, sock, _ in cookies:      # the first worker keeps its users
                r = self.radius("radius/dtls", daemon=d, listener="dtls", sock=sock, timeout=10.0).access_request(
                    "alice", "alicepw")
                self.assertEqual(r.code_name, "Access-Accept", r)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build, and the process titles")
    @needs_udp_diag
    def test_handshake_after_the_cookie_in_a_worker_that_may_die(self):
        """A worker without users, but with a handshake that waits for its cookie, reads SCM_MAY_DIE: it sends SCM_DYING.

        A user that ended found the socket to spawnd full, so its SCM_DONE waited. The worker closed its socket at
        SCM_MAY_DIE and did not send it. The handshake kept the worker, and spawnd counted the user until the
        worker ended. The hook holds SCM_MAY_DIE, and makes the socket of the worker full for SCM_DONE.
        """
        if not shutil.which("ss"):
            self.skipTest("no ss (iproute2) to see the queue of spawnd")
        from test_radius_udp_queue import SpawndHook   # that module imports this one
        hook = SpawndHook(self)
        other_ca = tls.CA(type(self).__name__ + "-may-die-ca")
        self.addCleanup(other_ca.remove)
        spawnd = "\tspawn { instances min = 1 instances max = 2 users min = 1 }\n"
        d = hook.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, spawnd=spawnd, check=False)  # a worker ends
        (first,) = d.workers()
        refused = self.held_cookie(d, cert=other_ca.issue("certnas", "/CN=certnas.tactest"))    # a user that ends
        waits = self.held_cookie(d, keep=[refused])
        for relay, _, _ in (refused, waits):
            relay.drop = lambda datagram, from_server: True

        def keep(*clients):     # a handshake waits 5 s after the last datagram of its client
            for relay, _, _ in clients:
                relay.back.send(relay.first[0])

        with contextlib.ExitStack() as stack:
            keepers = stack.enter_context(contextlib.ExitStack())
            for relay, _, _ in (refused, waits):
                keepers.enter_context(self.kept(relay))
            c = self.connect(daemon=d)          # the first worker
            self.assertTrue(c.pap("alice", "alicepw").ok)
            other = stack.enter_context(self.connect(daemon=d))     # a new worker: the first one is at "users min"
            self.assertTrue(other.pap("alice", "alicepw").ok)
            keepers.close()     # the loop below sends the first ClientHellos again
            self.assertEqual(len(d.workers()), 2)
            hook.arm("pause-send-%d" % SCM_MAY_DIE)
            c.close()                       # the first worker has no users in the count of spawnd
            deadline = time.monotonic() + 20
            while not os.path.exists(hook.path("paused")):
                self.assertLess(time.monotonic(), deadline, "spawnd sent no SCM_MAY_DIE")
                keep(refused, waits)
                time.sleep(0.5)
            hook.arm("full-send-%d" % SCM_DONE)
            relay, sock, held = refused
            relay.drop = lambda datagram, from_server: False
            for datagram in held:
                relay.back.send(datagram)
            deadline = time.monotonic() + 5
            while sock.proc.poll() is None:     # the worker refuses the certificate after the cookie
                self.assertLess(time.monotonic(), deadline, "the client of the other CA did not end")
                keep(waits)     # not refused: after its end, its ClientHello is a new user of spawnd
                time.sleep(0.2)
            blocked = hook.path("full-sent-%d" % SCM_DONE)     # the hook writes the pid of the process
            deadline = time.monotonic() + 5     # the client can end at the alert, before the worker ends the context
            while not (d.users(first) == 0 and os.path.exists(blocked)) and time.monotonic() < deadline:
                keep(waits)
                time.sleep(0.2)
            self.assertEqual(d.users(first), 0, "users of the first worker after the refused handshake")
            self.assertTrue(os.path.exists(blocked), "no SCM_DONE found the full socket")
            with open(blocked) as f:
                self.assertEqual(f.read(), str(first), "SCM_DONE of another process found the full socket")
            retired = time.monotonic()      # the worker retires at SCM_MAY_DIE
            hook.go()

            keep(waits)     # the handshake keeps the worker, and a count that is too high stays, for 5 s
            # the worker read SCM_MAY_DIE, and spawnd read all that the worker sent before it and applied SCM_DYING
            drained = wait_for(lambda: b"dying when idle" in process_title(first) and not unix_receive_queue(d.pid)
                               and d.users() == 1, 3.0)
            title, users = process_title(first), d.users()
            os.unlink(hook.path("full-send-%d" % SCM_DONE))
            self.skipPastTheRetirementDeadline(retired)
            self.assertIn(b"dying when idle", title, "the first worker did not read SCM_MAY_DIE")
            self.assertEqual(users, 1, "users of spawnd: only the connection to the other worker")
            self.assertTrue(drained, "spawnd did not read all that the first worker sent")
            self.skipPastTheRetirementDeadline(retired, margin=1.0)     # the release comes next
            self.release_cookie(d, *waits)      # the first worker keeps its handshake

    @unittest.skipUnless(LINUX, "the worker stopped with SIGSTOP, and its process title")
    @needs_udp_diag
    def test_two_users_after_the_cookie_in_one_turn_at_the_lru_limit(self):
        """Two handshakes become users in one loop turn of the worker, at "last-recently-used limit": the limit holds.

        users_inc() ended the least recently used context only at a count equal to the limit. The second user of the
        turn found the count above it: no context ended, and the limit had no effect until the count went down.
        """
        d = self.start_daemon("\tlast-recently-used limit = 1\n" + self.CONFIG, listen=self.LISTEN, udp=self.UDP)
        (worker,) = d.workers()
        cookies = []
        for _ in range(2):
            cookies.append(self.held_cookie(d, keep=cookies))
        with contextlib.ExitStack() as stack:
            for relay, _, _ in cookies:
                stack.enter_context(self.kept(relay))
            c = self.connect(daemon=d)
            self.addCleanup(c.close)
            self.assertTrue(c.pap("alice", "alicepw").ok)   # the least recently used context
        clients = {relay.back.getsockname() for relay, _, _ in cookies}

        def queued():
            return {r for r, q in udp_sockets(d.address, d.ports["dtls"]) if q}

        for relay, _, _ in cookies:     # a handshake waits 5 s after the last datagram of its client
            relay.drop = lambda datagram, from_server: True
            relay.back.send(relay.first[0])
        # the worker reads one datagram for each event: a resend that it did not read puts the cookie in the next turn
        self.assertTrue(wait_for(lambda: not clients & queued(), 5.0), "the worker did not read the first ClientHellos")
        replies = [[], []]
        try:
            sigstop(worker)
            for (relay, _, held), got in zip(cookies, replies):
                relay.drop = lambda datagram, from_server, got=got: from_server and got.append(datagram) and False
                for datagram in held:
                    relay.back.send(datagram)
            deadline = time.monotonic() + 5
            while clients - queued():
                self.assertLess(time.monotonic(), deadline, "the ClientHellos with the cookie are not on the sockets")
                time.sleep(0.02)
        finally:
            resume(worker)
        self.assertTrue(c.closed(5.0), "the first user went on")   # it ends after both users of the turn
        wait_for(lambda: d.users(worker) == 1)
        self.assertEqual(d.users(worker), 1, "users of the worker at the limit")

        def server_hello(got):
            return any(server_hellos([x]) and not cookie_request(x) for x in list(got))

        wait_for(lambda: all(map(server_hello, replies)), 5.0)     # the relays read the ServerHellos in their threads
        for got in replies:     # both handshakes went on after the cookie: both were users
            self.assertTrue(server_hello(got), "no ServerHello")
        self.assertEqual(d.users(worker), 1, "users of the worker after both ServerHellos")

    @unittest.skipUnless(LINUX, "the process titles")
    def test_title_of_spawnd_after_a_worker_ends_above_users_max(self):
        """A worker ends while spawnd is above "users max" (SCM_UDPUSER): the title shows the stopped listeners.

        Two workers with one slot each. The worker of the handshake has two users after the cookie, the other one has
        one. The end of the other worker leaves spawnd at the limit, and its title said "accepting up to 0 more".
        """
        spawnd = "\tspawn { instances min = 2 instances max = 2 users min = 1 users max = 1 }\n"
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, spawnd=spawnd, check=False)    # a worker ends
        wait_for(lambda: len(d.workers()) == 2)
        cookie = self.held_cookie(d)
        with contextlib.ExitStack() as stack:
            with self.kept(cookie[0]):      # the handshake waits 5 s after the last datagram of its client
                c = stack.enter_context(self.connect(daemon=d))
                last = stack.enter_context(self.connect(daemon=d))
                self.assertTrue(c.pap("alice", "alicepw").ok)
                self.assertTrue(last.pap("alice", "alicepw").ok)    # the last user slot
            self.release_cookie(d, *cookie)
            wait_for(lambda: d.users() == 3)
            self.assertEqual(d.users(), 3, "users of spawnd after SCM_UDPUSER")
            counts = {pid: d.users(pid) for pid in d.workers()}
            self.assertEqual(sorted(counts.values()), [1, 2], counts)
            os.kill(min(counts, key=counts.get), signal.SIGKILL)
            wait_for(lambda: d.users() == 2 and b"queueing new ones" in spawnd_title(d))
            self.assertEqual((d.users(), b"queueing new ones" in spawnd_title(d)), (2, True), spawnd_title(d))

    def test_hello_gets_a_hello_retry_request(self):
        """A ClientHello of DTLS 1.3 only, or of DTLS 1.2 and 1.3, gets the HelloRetryRequest with the cookie."""
        for version in ("-dtls1_3", "-dtls"):
            with self.subTest(version):
                hello = self.hello13(version)
                replies = self.replies(hello, wait=0.5)
                self.assertEqual(len(replies), 1)
                self.assertHelloRetryRequest(replies[0])
                self.assertLessEqual(len(replies[0]), len(hello))

    def test_no_more_bytes_than_the_hello_before_the_cookie(self):
        """Before the cookie, the bytes to the address stay at most the bytes from it, for all datagrams together.

        A small ClientHello gets a HelloRetryRequest that is larger than itself. The client sends the ClientHello again
        with new record numbers, and OpenSSL sends the HelloRetryRequest again for each one.
        """
        options = ["-groups", "X25519", "-ciphersuites", "TLS_AES_128_GCM_SHA256", "-no_ticket", "-sigalgs",
                   "ECDSA+SHA256", "-noservername"]
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_3", options=options)
        seq = int.from_bytes(hello[5:11], "big")
        out, totals = [], []
        with self.client() as s:
            for i in range(8):
                out += self.replies(hello[:5] + (seq + i).to_bytes(6, "big") + hello[11:], s, wait=0.3)
                totals.append((sum(len(r) for r in out), (i + 1) * len(hello)))
        self.assertTrue(out, "no HelloRetryRequest")
        self.assertEqual([(r[13], cookie_request(r)) for r in out], [(2, True)] * len(out), [r[:32].hex() for r in out])
        self.assertEqual([t for t in totals if t[0] > t[1]], [], "(bytes to the client, bytes from it): %s" % totals)
        if max(len(r) for r in out) <= len(hello):
            self.skipTest("the HelloRetryRequest is not larger than the ClientHello of these options")

    @needs_udp_diag
    def test_handshake_without_the_cookie_ends(self):
        """A handshake that gets no ClientHello with the cookie ends after some seconds, and its socket closes."""
        with self.client() as s:
            s.send(self.hello13())
            self.assertEqual(select.select([s], [], [], 5)[0], [s], "no HelloRetryRequest")
            hrr = time.monotonic()
            me = s.getsockname()

            def waiting():
                return me in [remote for remote, _ in udp_sockets(self.daemon.address, self.daemon.ports["dtls"])]

            self.assertTrue(waiting(), "no socket for the handshake")
            deadline = hrr + self.PENDING_SECONDS + self.PENDING_LATE
            while waiting() and time.monotonic() < deadline:
                time.sleep(0.1)
            self.assertFalse(waiting(), "the socket of the handshake is still open")

    def assertHandshakeEnds(self, d, s, seconds, msg="the socket of the handshake is still open"):
        """The socket of the worker for s closes within seconds."""
        me = s.getsockname()

        def waiting():
            return me in [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])]

        deadline = time.monotonic() + seconds
        while waiting() and time.monotonic() < deadline:
            time.sleep(0.1)
        self.assertFalse(waiting(), msg)

    @needs_loopback_net
    @needs_udp_diag
    def test_handshake_waits_for_a_slow_device_lookup(self):
        """The time of a handshake that waits for its cookie starts after the MAVIS backend looked up its device.

        The time of the device lookup has no limit, as for other new contexts. A full table ends the oldest handshake,
        also one whose device lookup does not end (test_full_table_of_handshakes_keeps_dtls12).
        """
        d = self.start_daemon(self.CONFIG + Stub.module(childs=(1, 1)) + MAVIS_DEVICE, listen=self.LISTEN, udp=self.UDP)
        stub = Stub(d)
        stub.set(hosts={"127.0.0.6": "{ }"}, hold=1)    # the answer to the device lookup waits for release()
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.bind(("127.0.0.6", 0))
            s.connect((d.address, d.ports["dtls"]))
            s.send(self.hello13())
            deadline = time.monotonic() + 5
            while not stub.count("HOST") and time.monotonic() < deadline:
                time.sleep(0.1)
            self.assertEqual(stub.count("HOST"), 1, "no device lookup")
            # 7.5 s: a time that ran during the lookup would end the handshake before the check below
            self.assertEqual(select.select([s], [], [], self.PENDING_SECONDS + 2.5)[0], [], "a reply before the device lookup")
            stub.release(1)
            self.assertEqual(select.select([s], [], [], 5)[0], [s], "no HelloRetryRequest after the device lookup")
            self.assertHelloRetryRequest(s.recv(65535))
            time.sleep(self.PENDING_SECONDS - 1.5)
            self.assertIn(s.getsockname(), [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])],
                          "the handshake ended less than %d s after the device lookup" % self.PENDING_SECONDS)
            self.assertHandshakeEnds(d, s, 5)

    @needs_udp_diag
    def test_handshake_waits_after_the_last_datagram(self):
        """A handshake that waits for its cookie ends some seconds after the last datagram of the client, not before."""
        hello = self.hello13()
        with self.client() as s:
            s.send(hello)
            self.assertEqual(select.select([s], [], [], 5)[0], [s], "no HelloRetryRequest")
            start = time.monotonic()
            time.sleep(4)
            s.send(hello)       # again: after the OpenSSL timer, which then sends nothing more
            last = time.monotonic()
            time.sleep(max(0.0, start + 7.5 - time.monotonic()))
            me = s.getsockname()
            self.assertIn(me, [remote for remote, _ in udp_sockets(self.daemon.address, self.daemon.ports["dtls"])],
                          "the handshake ended less than %d s after the last datagram" % self.PENDING_SECONDS)
            self.assertHandshakeEnds(self.daemon, s, last + self.PENDING_SECONDS + self.PENDING_LATE - time.monotonic())

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    @needs_loopback_net
    @needs_udp_diag
    def test_handshake_waits_after_a_hello_retry_request_that_waited(self):
        """A HelloRetryRequest that waits for a full socket: the handshake waits some seconds after it is sent.

        The time ran from the ClientHello: the client had less time to answer, or none.
        """
        from test_radius_udp_queue import SpawndHook   # that module imports this one
        hook = SpawndHook(self)
        d = hook.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP)
        hello = self.hello13()
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            hook.arm("full-write-udp")
            s.send(hello)
            self.assertTrue(wait_for(lambda: os.path.exists(hook.path("full-written-udp")), 5.0),
                            "the worker wrote no HelloRetryRequest")
            with open(hook.path("full-written-udp")) as f:
                start = float(f.read().split()[1])     # the first write: the handshake started before it
            time.sleep(max(0.0, start + self.PENDING_SECONDS - 1.5 - time.monotonic()))
            os.unlink(hook.path("full-write-udp"))
            self.assertEqual(select.select([s], [], [], 1.0)[0], [s], "no HelloRetryRequest after the socket is free")
            sent = time.monotonic()
            self.assertHelloRetryRequest(s.recv(65535))
            # after the end of the time from the ClientHello, before the end of the time from the HelloRetryRequest
            time.sleep(max(0.0, start + self.PENDING_SECONDS + self.PENDING_LATE - time.monotonic()))
            self.assertIn(s.getsockname(), [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])],
                          "the handshake ended less than %d s after the HelloRetryRequest" % self.PENDING_SECONDS)
            self.assertHandshakeEnds(d, s, sent + self.PENDING_SECONDS + self.PENDING_LATE - time.monotonic())

    @needs_udp_diag
    def test_dtls_timer_does_not_move_the_end_of_a_handshake_that_waits(self):
        """A handshake that waits for its cookie ends 5 s after the last datagram, also when OpenSSL has a timer for it.

        Each DTLS timer event of the worker started the 5 s of periodics_ctx() again: the handshake ended up to the
        timer of OpenSSL (1, 2, 4 s, and longer) after the time.
        """
        hello = self.hello13()
        with self.client() as s:
            s.send(hello)
            self.assertEqual(select.select([s], [], [], 5)[0], [s], "no HelloRetryRequest")
            start = time.monotonic()
            for at in (1.5, 3.5):   # before the OpenSSL timer expires (1 s, then 2 s and 4 s after it)
                time.sleep(max(0.0, start + at - time.monotonic()))
                s.send(hello)
            last = time.monotonic()
            time.sleep(max(0.0, last + self.PENDING_SECONDS - 1 - time.monotonic()))
            me = s.getsockname()
            self.assertIn(me, [remote for remote, _ in udp_sockets(self.daemon.address, self.daemon.ports["dtls"])],
                          "the handshake ended less than %d s after the last datagram" % (self.PENDING_SECONDS - 1))
            self.assertHandshakeEnds(self.daemon, s, last + self.PENDING_SECONDS + self.PENDING_LATE - time.monotonic(),
                                     "the handshake did not end %d s after the last datagram" % self.PENDING_SECONDS)

    @needs_udp_diag
    def test_handshake_waits_with_a_short_udp_idle_time(self):
        """A handshake that waits for its cookie keeps its time also when the worker runs after "stateless timeout"."""
        d = self.start_daemon("\tstateless timeout = 1\n" + self.CONFIG, listen=self.LISTEN, udp=self.UDP)
        (worker,) = d.workers()
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            s.send(self.hello13())
            self.assertEqual(select.select([s], [], [], 5)[0], [s], "no HelloRetryRequest")
            start = time.monotonic()
            time.sleep(0.2)
            sigstop(worker)     # the worker gets to its events after the UDP idle time
            try:
                time.sleep(2.5)
            finally:
                os.kill(worker, signal.SIGCONT)
            time.sleep(max(0.0, start + 4 - time.monotonic()))
            me = s.getsockname()
            self.assertIn(me, [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])],
                          "the handshake ended before %d s" % self.PENDING_SECONDS)
            self.assertHandshakeEnds(d, s, self.PENDING_SECONDS + 3)

    def test_handshake_of_a_retiring_worker_completes(self):
        """A worker that retires keeps its handshakes that wait for the cookie, and exits only after them.

        "retire limit = 1": the TACACS+ connection makes the worker retire, and its end leaves the worker without a
        user. The relay keeps the ClientHello with the cookie until then, and it sends the first ClientHello again each
        second, so that the handshake does not end after DTLS_PENDING_SECONDS. Only the worker that sent the
        HelloRetryRequest can continue the handshake. The retiring worker also ends the handshake some seconds after the
        retirement: a test that is slower than that skips.
        """
        d = self.start_daemon("\tretire limit = 1\n" + self.CONFIG, listen=self.LISTEN, udp=self.UDP,
                              spawnd="\tspawn { instances min = 1 instances max = 1 }\n")
        (worker,) = d.workers()
        d.baseline.forget(worker)
        relay, sock, held = self.held_cookie(d)

        with self.kept(relay):
            retired = time.monotonic()
            c = self.connect(daemon=d)
            self.assertTrue(c.pap("alice", "alicepw").ok)
            c.close()
            deadline = retired + self.PENDING_SECONDS - 2     # the checks below come before the end of the handshake
            while b"0 connections left" not in process_title(worker) and time.monotonic() < deadline:
                time.sleep(0.05)
            time.sleep(0.5)     # the worker would exit now without the handshake
            running, title = alive(worker), process_title(worker)
        self.skipPastTheRetirementDeadline(retired)
        self.assertTrue(running, "the retiring worker exited with a handshake that waits")
        self.assertIn(b"0 connections left, dying when idle", title, "the worker does not retire without users")
        self.skipPastTheRetirementDeadline(retired, margin=1.0)     # the release comes next
        self.release_cookie(d, relay, sock, held)

    def test_retiring_worker_exits_while_a_client_keeps_sending(self):
        """A client that sends its first ClientHello again and again does not keep a retiring worker running."""
        d = self.start_daemon("\tretire limit = 1\n" + self.CONFIG, listen=self.LISTEN, udp=self.UDP,
                              spawnd="\tspawn { instances min = 1 instances max = 1 }\n")
        (worker,) = d.workers()
        d.baseline.forget(worker)
        hello = self.hello13()
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            s.send(hello)
            self.assertEqual(select.select([s], [], [], 5)[0], [s], "no HelloRetryRequest")
            self.assertHelloRetryRequest(s.recv(65535))
            retired = time.monotonic()
            c = self.connect(daemon=d)
            self.assertTrue(c.pap("alice", "alicepw").ok)
            c.close()
            start = time.monotonic()
            while time.monotonic() < start + 2:     # the handshake that waits keeps the worker at first
                running = alive(worker)
                self.skipPastTheRetirementDeadline(retired)
                self.assertTrue(running, "the retiring worker exited with a handshake that waits")
                s.send(hello)
                time.sleep(0.5)
            while alive(worker) and time.monotonic() < start + self.PENDING_SECONDS + 7:   # and up to two "cleanup interval"
                s.send(hello)
                time.sleep(0.5)
            self.assertFalse(alive(worker), "the retiring worker still runs")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    @needs_udp_diag
    def test_no_handshake_waits_in_a_worker_that_retires_at_its_scm_done(self):
        """SCM_DONE of a first ClientHello fails: the worker retires, and the ClientHello starts no handshake that waits.

        dtls_hello_check() found a worker that did not retire, and the failed SCM_DONE after it started the retirement.
        """
        from test_radius_udp_queue import SpawndHook   # that module imports this one
        hook = SpawndHook(self)
        d = hook.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, check=False)  # the worker ends
        (worker,) = d.workers()
        hook.arm("fail-send-%d" % SCM_DONE)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            s.send(self.hello13())
            self.assertEqual(select.select([s], [], [], 2)[0], [], "a HelloRetryRequest of a worker that retires")
            # before the time of a handshake that waits ends
            self.assertNotIn(s.getsockname(), [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])],
                             "a handshake waits in the worker that retires")
        with open(hook.path("fail-sent-%d" % SCM_DONE)) as f:
            self.assertEqual(f.read(), str(worker), "SCM_DONE of another process failed")
        os.unlink(hook.path("fail-send-%d" % SCM_DONE))
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:     # a new worker
            s.connect((d.address, d.ports["dtls"]))
            s.send(self.hello13())
            self.assertEqual(select.select([s], [], [], 5)[0], [s], "no HelloRetryRequest after the retirement")
            self.assertHelloRetryRequest(s.recv(65535))

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build, and the process title of the worker")
    def test_worker_retires_when_spawnd_does_not_get_the_user(self):
        """SCM_UDPUSER after the cookie is not sent: the worker refuses the handshake; after a send error it also retires.

        A full socket, also one where a SCM_DONE waits, is no error. After a send error the worker kept on, and the
        counts of spawnd were wrong. The worker that retires sends SCM_DYING, so spawnd counts none of its users.
        """
        self.assertUserNotSentAfterTheCookie((("a full socket", SCM_UDPUSER, "full", False),
                                              ("a SCM_DONE that waits", SCM_DONE, "full", False),
                                              ("a send error", SCM_UDPUSER, "fail", True)))

    def test_worker_retires_when_a_scm_done_that_waits_fails(self):
        """A SCM_DONE that waits gets a send error when SCM_UDPUSER must pass it: the worker also retires."""
        self.assertUserNotSentAfterTheCookie((("a SCM_DONE that fails", SCM_DONE, "fail", True),))

    def assertUserNotSentAfterTheCookie(self, cases):
        """For each case (name, scm_token, "full" or "fail", retires) a handshake after the cookie that spawnd does not get."""
        from test_radius_udp_queue import SpawndHook   # that module imports this one
        hook = SpawndHook(self)
        d = hook.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, check=False, debug=1 << 14)  # the worker ends
        (worker,) = d.workers()

        def title():
            return process_title(worker) or b"ended"

        c = self.connect(daemon=d)
        self.assertTrue(c.pap("alice", "alicepw").ok)   # a user of the worker in the count of spawnd
        late = None
        for name, message, error, retires in cases:
            with self.subTest(name):
                relay, sock, held = self.held_cookie(d)
                hook.arm("%s-send-%d" % ("full" if message == SCM_DONE else error, message))
                with self.kept(relay):
                    if message == SCM_DONE:     # a user ends, and its SCM_DONE waits for the socket
                        full = hook.path("full-sent-%d" % SCM_DONE)
                        with self.connect(daemon=d) as other:
                            self.assertTrue(other.pap("alice", "alicepw").ok)
                        self.assertTrue(wait_for(lambda: os.path.exists(full), 5.0), "no SCM_DONE found the full socket")
                    if message == SCM_DONE and error == "fail":     # just after a retry: the next one is 1 s later
                        before = os.stat(full).st_mtime_ns
                        self.assertTrue(wait_for(lambda: os.stat(full).st_mtime_ns != before, 5.0), "no retry of SCM_DONE")
                        hook.arm("fail-send-%d" % SCM_DONE)     # full-send-N comes first in the hook
                        os.unlink(hook.path("full-send-%d" % SCM_DONE))
                        retried = os.stat(full).st_mtime_ns
                relay.drop = lambda datagram, from_server: False
                for datagram in held:
                    relay.back.send(datagram)
                if message == SCM_DONE and error == "fail":     # the next retry, 1 s later, can take the error first
                    failed = hook.path("fail-sent-%d" % SCM_DONE)
                    self.assertTrue(wait_for(lambda: os.path.exists(failed), 5.0), "no SCM_DONE failed")
                    if os.stat(failed).st_mtime_ns - retried > 500_000_000:
                        late = name
                        break
                with self.assertRaises((TimeoutError, ConnectionError), msg="a user that spawnd does not count"):
                    self.radius("radius/dtls", daemon=d, listener="dtls", sock=sock, timeout=3.0).access_request(
                        "alice", "alicepw")
                with open(hook.path("%s-sent-%d" % (error, message))) as f:
                    self.assertEqual(f.read(), str(worker), "the message of another process")
                os.unlink(hook.path("%s-send-%d" % (error, message)))
                users = 0 if retires else 1     # SCM_DYING: spawnd counts no user of the worker, also not c
                wait_for(lambda: d.users() == users and (b"dying when idle" in title()) == retires)
                self.assertEqual((d.users(), b"dying when idle" in title()), (users, retires), title())
        if late:
            self.skipTest("%s: the retry timer got the send error before the promotion: nothing checked" % late)
        c.close()
        wait_for(lambda: title() == b"ended", 15.0)     # a retired worker exits after its last user
        with open(d.stderr_path) as f:
            log = f.read()
        self.assertEqual(log.count("refused after the cookie: spawnd did not get the user"), len(cases))
        self.assertEqual([line.split(" - ")[-1] for line in log.splitlines()
                          if line.startswith("%d: " % worker) and "exit status" in line], ["exit status=0"])

    @needs_udp_diag
    def test_malformed_supported_versions_gets_nothing(self):
        """A supported_versions vector that does not fill its extension, or has an odd length, makes no context.

        A handshake that waits for its cookie counts no user: the socket of the client shows it.
        """
        hello = self.hello13()
        for name, versions in (("a byte after the vector", bytes([2, 0xfe, 0xfc, 0])),
                               ("odd length", bytes([3, 0xfe, 0xfc, 0xfe]))):
            with self.subTest(name), self.client() as s:
                before = self.daemon.users()
                self.assertEqual(self.replies(dtls_with_extension_data(hello, 43, versions), sock=s), [])
                self.assertNoNewUser(before)
                self.assertNotIn(s.getsockname(), [remote for remote, _ in udp_sockets(self.daemon.address,
                                                                                       self.daemon.ports["dtls"])],
                                 "a handshake waits")

    def test_dtls12_hello_on_a_dtls13_listener_gets_nothing(self):
        """A listener of DTLS 1.3 only sends no HelloVerifyRequest: DTLSv1_listen() would refuse DTLS 1.2 after it."""
        if not tls.dtls_client_available("-dtls1_2"):
            self.skipTest("openssl s_client has no -dtls1_2")
        d = self.start_daemon(self.CONFIG, listen=DTLS13_LISTEN, udp=self.UDP)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            s.send(dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2"))
            self.assertEqual(select.select([s], [], [], 1.5)[0], [], "a reply to DTLS 1.2")

    @needs_udp_diag
    def test_hello13_with_message_sequence_1_gets_nothing(self):
        """A ClientHello of DTLS 1.3 only with message sequence 1 makes no handshake that waits: no reply, no socket.

        Its handshake ended. A new SSL object waits for message sequence 0, so it can not continue the handshake.
        """
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP)
        hello = bytearray(self.hello13())
        hello[17:19] = (1).to_bytes(2, "big")   # message_seq (RFC 9147 5.2)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            s.send(bytes(hello))
            self.assertEqual(select.select([s], [], [], 1.5)[0], [], "a reply to a second ClientHello")
            self.assertNotIn(s.getsockname(), [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])],
                             "a handshake waits for a second ClientHello")

    @needs_udp_diag
    def test_second_hello_after_the_end_of_its_handshake_gets_nothing(self):
        """The ClientHello with the cookie comes after its handshake ended: no reply, also for a client of DTLS 1.2 and 1.3.

        The worker sent a HelloVerifyRequest to the ClientHello of "-dtls", which can not continue after it (RFC 9147 5.1).
        """
        for version in ("-dtls1_3", "-dtls"):
            with self.subTest(version):
                relay, sock, held = self.held_cookie(self.daemon, version=version)
                self.assertHandshakeEnds(self.daemon, relay.back, self.PENDING_SECONDS + self.PENDING_LATE)
                replies = []
                # no resend of the client: spawnd makes a reply socket for each datagram, and the check below sees it
                relay.drop = lambda datagram, from_server: not from_server or not replies.append(datagram)
                for datagram in held:
                    relay.back.send(datagram)
                time.sleep(1.5)
                self.assertEqual(replies, [], "a reply to the ClientHello with the cookie")
                # a new SSL object would wait for message sequence 0 without a reply
                self.assertNotIn(relay.back.getsockname(),
                                 [remote for remote, _ in udp_sockets(self.daemon.address, self.daemon.ports["dtls"])],
                                 "a handshake waits for the ClientHello with the cookie")

    def test_dtls13_hello_on_a_dtls12_listener_gets_nothing(self):
        """A listener of DTLS 1.2 only sends no HelloVerifyRequest to a ClientHello of DTLS 1.3 only.

        DTLSv1_listen() would refuse the version after the cookie.
        """
        d = self.start_daemon(self.CONFIG, listen={"dtls": "protocol = UDP tls = DTLSv1.2 aaa.protocol = radius.dtls"},
                              udp=self.UDP)
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            s.send(self.hello13())
            self.assertEqual(select.select([s], [], [], 1.5)[0], [], "a reply to DTLS 1.3")

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    @needs_loopback_net
    @needs_udp_diag
    def test_full_table_of_handshakes_keeps_dtls12(self):
        """Many ClientHellos of DTLS 1.3 from other addresses fill the table of the handshakes that wait for the cookie.

        Then a ClientHello of DTLS 1.2 and 1.3 gets the HelloVerifyRequest of DTLS 1.2, and no handshake takes a user
        slot: a client of DTLS 1.2 and 1.3 gets DTLS 1.2 and its answer, and a TACACS+ client gets its answer. A
        ClientHello that can not use DTLS 1.2 on its listener ends the oldest handshake and gets the HelloRetryRequest.
        """
        d = self.start_daemon(self.CONFIG + Stub.module(childs=(1, 1)) + MAVIS_DEVICE,
                              listen=dict(self.LISTEN, dtls13=DTLS13_LISTEN["dtls"]), udp=self.UDP,
                              spawnd="\tspawn { instances min = 1 instances max = 1 users max = 4 }\n")
        stub = Stub(d)
        stub.set(hosts={"127.0.0.6": "{ }"}, hold=1)    # the device lookup of 127.0.0.6 does not end
        (worker,) = d.workers()
        with open("/proc/%d/limits" % worker) as f:
            nofile = int(re.search(r"^Max open files\s+(\d+)", f.read(), re.M).group(1))
        table = min(256, nofile // 4)   # DTLS_PENDING_MAX, a quarter of the descriptors
        need = table + 64   # a socket for each handshake, and those of the test and its clients
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        if soft != resource.RLIM_INFINITY and soft < need:
            if hard != resource.RLIM_INFINITY and hard < need:
                self.skipTest("the hard descriptor limit is below %d" % need)
            resource.setrlimit(resource.RLIMIT_NOFILE, (need, hard))
            self.addCleanup(resource.setrlimit, resource.RLIMIT_NOFILE, (soft, hard))
        hello, hello_any = self.hello13(), self.hello13("-dtls")     # s_client is slow: before the fill
        opened, sent = [], {}   # sent: the time of the last ClientHello of each pending handshake, and that ClientHello
        first_reply, keeper = threading.Event(), None

        def keep(age):
            """Send the ClientHello again on each handshake whose last datagram is age seconds old: it must not end."""
            for s, (t, h) in sent.items():
                if time.monotonic() - t >= age:
                    s.send(h)
                    sent[s] = (time.monotonic(), h)

        try:
            # the oldest handshake: its device lookup does not end
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            opened.append(s)
            s.bind(("127.0.0.6", 0))
            s.connect((d.address, d.ports["dtls"]))
            s.send(hello)
            deadline = time.monotonic() + 5
            while not stub.count("HOST"):
                self.assertLess(time.monotonic(), deadline, "no device lookup")
                time.sleep(0.05)
            # one ClientHello at a time: at "users max" spawnd stops to read the listener, and a burst is lost there
            for i in range(1, table):
                keep(self.PENDING_SECONDS / 2)
                s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                opened.append(s)
                s.connect((d.address, d.ports["dtls"]))
                s.send(hello)
                t, deadline = time.monotonic(), time.monotonic() + 10
                while not select.select([s], [], [], 1)[0]:    # spawnd can be slow: the others must not end meanwhile
                    self.assertLess(time.monotonic(), deadline, "no HelloRetryRequest for ClientHello %d" % i)
                    keep(self.PENDING_SECONDS / 2)
                self.assertHelloRetryRequest(s.recv(65535))
                sent[s] = (t, hello)
            deadline = time.monotonic() + 3     # the last SCM_DONE can come after the HelloRetryRequest
            while d.users() and time.monotonic() < deadline:
                time.sleep(0.05)
                keep(self.PENDING_SECONDS / 2)
            self.assertEqual(d.users(), 0, "users of spawnd")
            keep(0)
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.connect((d.address, d.ports["dtls"]))
                s.send(hello_any)
                self.assertEqual(select.select([s], [], [], 2)[0], [s], "no reply to DTLS 1.2 and 1.3")
                self.assertEqual(s.recv(65535)[13], 3, "no HelloVerifyRequest")
            for i, (port, h, name) in enumerate((("dtls", hello, "DTLS 1.3 only"),
                                                 ("dtls13", hello_any, "DTLS 1.2 and 1.3 to a listener of DTLS 1.3 only"))):
                oldest = opened[i]
                sent.pop(oldest, None)    # the daemon closes its socket: a ClientHello again would be a new handshake
                keep(0)
                s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                opened.append(s)
                s.connect((d.address, d.ports[port]))
                t = time.monotonic()
                s.send(h)
                self.assertEqual(select.select([s], [], [], 2)[0], [s], "no reply to %s" % name)
                self.assertHelloRetryRequest(s.recv(65535))
                sent[s] = (t, h)    # the new handshake keeps the table full up to the last client
                self.assertHandshakeEnds(d, oldest, 2, "the oldest handshake did not end for %s" % name)
            # the first fragment of a ClientHello of DTLS 1.2 and 1.3: its versions are not known, no HelloVerifyRequest
            first_any = dtls_fragments(hello_any, (int.from_bytes(hello_any[14:17], "big") // 2,))[0]
            oldest = opened[2]
            sent.pop(oldest, None)
            keep(0)
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            opened.append(s)
            s.connect((d.address, d.ports["dtls"]))
            t = time.monotonic()
            s.send(first_any)
            self.assertEqual(select.select([s], [], [], 1.5)[0], [], "a reply to the first fragment in a full table")
            sent[s] = (t, first_any)
            self.assertHandshakeEnds(d, oldest, 1, "the oldest handshake did not end for the first fragment")
            seen = []

            def capture(datagram, from_server):
                seen.append((from_server, datagram))
                if from_server:
                    first_reply.set()
                return False

            def refresh():
                """keep() up to the first reply to the last client: the start of s_client can take more than PENDING_SECONDS."""
                while not first_reply.wait(0.2):
                    keep(1)

            keeper = threading.Thread(target=refresh, daemon=True)
            keeper.start()
            self.assertTrue(self.connect(daemon=d).pap("alice", "alicepw").ok)

            # a client of DTLS 1.2 and 1.3 goes on with DTLS 1.2 after the HelloVerifyRequest
            relay = LossyRelay((d.address, d.ports["dtls"]), capture)
            self.addCleanup(relay.close)
            sock = tls.DtlsSocket(("127.0.0.1", relay.port), self.ca.cert, self.certs["certnas"], timeout=10.0,
                                  version="-dtls")
            r = self.radius("radius/dtls", daemon=d, listener="dtls", sock=sock, timeout=10.0).access_request("alice", "alicepw")
            self.assertEqual(r.code_name, "Access-Accept", r)
            first = next((x for from_server, x in seen if from_server), b"")
            self.assertEqual(first[13:14], b"\x03", "the first reply is not a HelloVerifyRequest")
            # DTLS 1.3 has a unified header (RFC 9147 4)
            self.assertTrue(any(x[0] == 23 and x[1:3] == b"\xfe\xfd" for from_server, x in seen if from_server),
                            "no application data of DTLS 1.2")
        finally:
            first_reply.set()
            if keeper:
                keeper.join()
            for s in opened:
                s.close()

    @needs_loopback_net
    @needs_udp_diag
    def test_full_table_keeps_its_handshakes_for_a_client_of_no_device(self):
        """A ClientHello of DTLS 1.3 from an address of no device, at a full table of handshakes that wait: none ends.

        The oldest handshake ended before the device lookup of the new client, and the daemon then rejected that
        client. A descriptor limit of 64 makes a table of 16 handshakes.
        """
        template = self.TEMPLATE.replace("address = 127.0.0.0/8", "address = 127.0.0.1/32")   # 127.0.0.77: no device
        self.assertNotEqual(template, self.TEMPLATE)
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, template=template,
                              preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64)))
        (worker,) = d.workers()
        with open("/proc/%d/limits" % worker) as f:
            self.assertEqual(re.search(r"^Max open files\s+(\d+)", f.read(), re.M).group(1), "64")
        hello, opened, sent = self.hello13(), [], {}

        def keep():
            """Send the ClientHello again on each handshake whose last datagram is some seconds old: it must not end."""
            for s, t in sent.items():
                if time.monotonic() - t >= self.PENDING_SECONDS / 2:
                    s.send(hello)
                    sent[s] = time.monotonic()

        def handshakes():
            return [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])]

        try:
            for i in range(16):
                s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                opened.append(s)
                s.connect((d.address, d.ports["dtls"]))
                t, deadline = time.monotonic(), time.monotonic() + 10
                s.send(hello)
                while not select.select([s], [], [], 1)[0]:
                    self.assertLess(time.monotonic(), deadline, "no HelloRetryRequest for ClientHello %d" % i)
                    keep()
                self.assertHelloRetryRequest(s.recv(65535))
                sent[s] = t
            keep()
            # the last datagram of the oldest handshake: without an end by the next client it waits PENDING_SECONDS
            refreshed = time.monotonic()
            opened[0].send(hello)
            sent.pop(opened[0])
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
                s.bind(("127.0.0.77", 0))
                s.connect((d.address, d.ports["dtls"]))
                s.send(hello)
                self.assertEqual(select.select([s], [], [], 1.5)[0], [], "a reply to the client of no device")
            self.assertIn(opened[0].getsockname(), handshakes(), "the client of no device ended the oldest handshake")
            keep()      # the table is full: a client of a device ends the oldest handshake
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            opened.append(s)
            s.connect((d.address, d.ports["dtls"]))
            s.send(hello)
            own_end = refreshed + self.PENDING_SECONDS - 0.5      # the oldest handshake must end before its own end
            left = own_end - time.monotonic()
            self.assertGreater(left, 0, "the test ran late: no time left to see the end of the oldest handshake")
            self.assertEqual(select.select([s], [], [], left)[0], [s], "no reply to the client of a device")
            self.assertHelloRetryRequest(s.recv(65535))
            while opened[0].getsockname() in handshakes() and time.monotonic() < own_end:
                time.sleep(0.1)
            self.assertLess(time.monotonic(), own_end, "the table was not full, or the test ran late")
        finally:
            for s in opened:
                s.close()

    def test_cookie_at_users_max_in_single_process_mode(self):
        """TCP clients take the last user slots while a handshake waits for its cookie: no user above "users max".

        In single-process mode the worker counted only its descriptors before it made the handshake a user.
        "overload = close": at the limit spawnd keeps its listeners and closes each new connection. The second
        slot is for the check after the test, when the client can still get its handshake.
        """
        spawnd = "\tsingle process = yes\n\toverload = close\n\tspawn { instances min = 1 instances max = 1 users max = 2 }\n"
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, spawnd=spawnd, debug=1 << 14)
        relay, sock, held = self.held_cookie(d, timeout=3.0)
        with contextlib.ExitStack() as stack:
            with self.kept(relay):      # the handshake waits 5 s after the last datagram of its client
                c = stack.enter_context(self.connect(daemon=d))
                last = stack.enter_context(self.connect(daemon=d))
                self.assertTrue(c.pap("alice", "alicepw").ok)
                self.assertTrue(last.pap("alice", "alicepw").ok)
            relay.drop = lambda datagram, from_server: False
            for datagram in held:
                relay.back.send(datagram)
            with self.assertRaises((TimeoutError, ConnectionError), msg="a user above users max"):   # an alert ends s_client
                self.radius("radius/dtls", daemon=d, listener="dtls", sock=sock, timeout=3.0).access_request("alice", "alicepw")
        with open(d.stderr_path) as f:
            self.assertIn("refused after the cookie: no user slot", f.read())

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    def test_cookie_takes_the_last_slot_in_single_process_mode(self):
        """Single-process mode: a handshake that takes the last user slot after its cookie stops the listeners.

        "overload = queue" (the default): a new TCP client waits for a slot, and its request gets the answer when a
        slot is free. spawnd did not see the user of the handshake, so it accepted the next connection and closed it at
        once.
        """
        spawnd = "\tsingle process = yes\n\tspawn { instances min = 1 instances max = 1 users max = 2 }\n"
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, spawnd=spawnd)
        cookie = self.held_cookie(d)
        with contextlib.ExitStack() as stack:
            with self.kept(cookie[0]):      # the handshake waits 5 s after the last datagram of its client
                c = stack.enter_context(self.connect(daemon=d))
                self.assertTrue(c.pap("alice", "alicepw").ok)    # the first slot
            self.release_cookie(d, *cookie)    # the last slot
            self.assertEqual(d.users(), 2, "users after the cookie")
            with self.connect(daemon=d) as waiting:
                session = waiting.session()
                session.send(tacacs.Packet.authen_start(user="alice", data="alicepw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                        version=tacacs.VERSION_ONE))
                self.assertTrue(waiting.silent(1.0), "a reply above users max")
                c.close()   # a slot for the connection that waits, with its request
                reply = tacacs.AuthenReply(session.recv())
                self.assertEqual(reply.status_name, "PASS", reply)

    def test_radius11_over_dtls13_after_the_cookie(self):
        """RADIUS/1.1 (RFC 9765) needs DTLS 1.3: the handshake after the HelloRetryRequest with the cookie."""
        sock = tls.DtlsSocket((self.daemon.address, self.daemon.ports["dtls"]), self.ca.cert, self.certs["certnas"],
                              timeout=10.0, version="-dtls1_3", options=["-alpn", "radius/1.0,radius/1.1"])
        c = self.radius("radius/dtls", listener="dtls", sock=sock, timeout=10.0)
        token = os.urandom(4)   # RFC 9765 4: a Token instead of the Authenticator, User-Password in clear text
        req = radius.Packet(radius.ACCESS_REQUEST, identifier=0, authenticator=token + bytes(12),
                            attributes=[(radius.USER_NAME, b"alice"), (radius.USER_PASSWORD, b"alicepw")])
        c.send_raw(req.encode())
        r = radius.Packet.decode(c.recv_raw())
        self.assertEqual((r.code_name, r.authenticator[:4]), ("Access-Accept", token), r)


for _name in ("test_hello_without_the_cookie_gets_one_small_reply", "test_cookie_is_for_the_address",
              "test_cookie_is_for_the_address_and_port", "test_cookie_is_for_the_local_port", "test_cookie_after_a_new_worker",
              "test_cookie_after_a_reload", "test_cookie_of_another_worker", "test_hello_that_offers_dtls13_gets_a_hello_verify_request"):
    setattr(RadiusOverDtlsAnyVersion, _name, None)     # the HelloVerifyRequest of DTLS 1.2: RadiusOverDtls


class RadiusDtlsAutoDetect(RadiusOverDtls):
    """"tls = auto" on the UDP listener: DTLS and plain RADIUS on the same port."""

    LISTEN = {"dtls": "protocol = UDP tls = auto"}

    test_plain_radius_on_the_dtls_listener_gets_no_answer = None    # the port takes plain RADIUS too
    test_plain_radius_length_gets_no_context = None
    test_plain_radius_length_keeps_the_least_recently_used_connection = None

    @needs_loopback_net
    def test_plain_radius_on_the_same_port(self):
        c = self.radius("radsecret", listener="dtls", source="127.0.0.9")
        self.assertEqual(c.access_request("alice", "alicepw", message_authenticator=True).code_name, "Access-Accept")

    @needs_loopback_net
    def test_datagram_the_dtls_check_refuses_keeps_the_least_recently_used_connection(self):
        """Only a record that accept_control_check_tls() takes for DTLS skips the RADIUS length check."""
        self.assertDatagramsKeepTheConnection(self.CONFIG, (
            ("handshake of no DTLS version", b"\x16\xfe\x01" + bytes(17)),
            ("application data of no DTLS version", b"\x17\xfe\x01" + bytes(17)),
            ("shorter than the header check", b"\x16\xfe\xfd\x00\x00"),
            # the first byte of a DTLS 1.3 unified header (RFC 9147 4), too short for a record
            ("unified header byte only", b"\x20"),
            ("unified header byte and 1 byte", b"\x20\x00"),
            ("text that starts with a digit", b"0123456789")))

    @needs_loopback_net
    @needs_udp_diag
    def test_encrypted_record_without_a_handshake_gets_nothing(self):
        """Application data of DTLS 1.2, or a DTLS 1.3 record with the unified header: the daemon has no session for it.

        Only a ClientHello starts a DTLS context: the record gets no reply, and its socket closes.
        """
        d = self.start_daemon(self.CONFIG + "\tlast-recently-used limit = 1\n", udp=True, listen=self.LISTEN)
        # DTLS 1.2: type, version, epoch and sequence number (8 bytes), length (RFC 6347 4.1)
        records = [("DTLS 1.2 application data", b"\x17\xfe\xfd" + bytes(8) + b"\x00\x20" + bytes(32))]
        if "dtls1.3" in features():
            records.append(("DTLS 1.3 unified header", b"\x2e" + bytes(2) + b"\x00\x20" + bytes(32)))
        for name, record in records:
            with self.subTest(name):
                c = self.connect(daemon=d)
                c.pap("alice", "alicepw")   # the answer shows that the worker has the connection
                s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                self.addCleanup(s.close)
                s.bind(("127.0.0.9", 0))
                s.connect((d.address, d.ports["dtls"]))
                s.send(record)
                self.assertEqual(select.select([s], [], [], 1.5)[0], [], "a reply to the record")
                deadline = time.monotonic() + 5.0
                while s.getsockname() in {r for r, _ in udp_sockets(d.address, d.ports["dtls"])}:
                    self.assertLess(time.monotonic(), deadline, "the context of the record stays")
                    select.select([], [], [], 0.05)
                # users_inc() at "last-recently-used limit" evicts the oldest context
                self.assertFalse(c.closed(timeout=0.5), "the record evicted the TACACS+ connection")
                c.close()


class RadiusDtlsRealmAutoDetect(RadiusDtlsAutoDetect):
    """"tls auto-detect = yes" in the realm: a plain UDP listener takes DTLS too."""

    LISTEN = {"dtls": "protocol = UDP"}
    BODY = RadiusOverDtls.BODY + "\ttls auto-detect = yes\n"
    test_plain_listener_answers_no_client_hello = None     # the realm takes DTLS on each UDP listener


class RadiusDtlsListenerRealmAutoDetect(RadiusDtlsAutoDetect):
    """"tls auto-detect = yes" in the realm also on a "tls = yes" UDP listener: plain RADIUS works there too."""

    LISTEN = {"dtls": "protocol = UDP tls = yes"}
    BODY = RadiusOverDtls.BODY + "\ttls auto-detect = yes\n"
    test_plain_listener_answers_no_client_hello = None     # the realm takes DTLS on each UDP listener


class RadiusDtlsRealmAutoDetectOff(RadiusOverDtls):
    """"tls auto-detect = no" in the realm on a "tls = auto" UDP listener: the listener takes DTLS only."""

    LISTEN = {"dtls": "protocol = UDP tls = auto"}
    BODY = RadiusOverDtls.BODY + "\ttls auto-detect = no\n"


class ListenerAaaProtocolDtls(TlsTestCase):
    """aaa.protocol on a "protocol = UDP tls = yes" listener: radius.dtls answers RADIUS over DTLS, another value refuses it."""

    UDP = True
    LISTEN = {"radius-dtls": "protocol = UDP tls = yes aaa.protocol = radius.dtls",
              "radius-udp-on-dtls": "protocol = UDP tls = yes aaa.protocol = radius.udp",
              "radius-tls-on-dtls": "protocol = UDP tls = yes aaa.protocol = radius.tls"}
    BODY = TLS_REALM + RADIUS_DEVICES + RADSEC + """
	log connection {
		destination = "$tmp/connection.log"
		connection format = "$${msgid}$${FS}$${hint}"
	}
	connection log = connection
"""

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available():
            raise unittest.SkipTest("openssl s_client has no DTLS or no -bind")
        super().setUpClass()

    def request(self, listener, timeout=10.0):
        sock = tls.DtlsSocket((self.daemon.address, self.daemon.ports[listener]), self.ca.cert, self.certs["certnas"],
                              timeout=timeout)
        return self.radius("radius/dtls", listener=listener, sock=sock, timeout=timeout).access_request("alice", "alicepw")

    def assert_refused(self, listener):
        with self.assertRaises((TimeoutError, ConnectionError)):
            self.request(listener, timeout=3.0)
        self.wait_log("connection", "CONN-REJECT\tradius.dtls is not the aaa.protocol of the listener\n")

    def test_radius_dtls(self):
        self.assertEqual(self.request("radius-dtls").code_name, "Access-Accept")

    def test_radius_udp_listener_refuses_dtls(self):
        self.assert_refused("radius-udp-on-dtls")

    def test_radius_tls_listener_refuses_dtls(self):
        self.assert_refused("radius-tls-on-dtls")


class DtlsTargetRealmOfTheDevice(TlsTestCase):
    """DTLS on a "tls = auto" listener whose realm has no certificate, for a device whose target-realm has one."""

    BODY = None
    UDP = True

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available():
            raise unittest.SkipTest("openssl s_client has no DTLS or no -bind")
        super().setUpClass()

    def test_first_datagram_takes_the_target_realm(self):
        """The check of the first datagram takes the realm that accept_control_common() takes, in both modes."""
        good = "\trealm good {\n" + TLS_REALM % self.paths + "\t\tdevice dtlsnas { address = 127.0.0.1 key = tactest }\n\t}\n"
        to_good = "\tdevice to-good {\n\t\taddress = 127.0.0.1\n\t\tkey = tactest\n\t\ttarget-realm = good\n\t}\n"
        body = good + to_good + RADIUS_DEVICES + RADSEC
        for spawnd in ("", "\tsingle process = yes\n"):
            with self.subTest(spawnd=spawnd.strip()):
                d = self.start_daemon(body, listen={"dtls": "protocol = UDP tls = auto"}, udp=True, spawnd=spawnd)
                sock = tls.DtlsSocket((d.address, d.ports["dtls"]), self.ca.cert, self.certs["certnas"], timeout=10.0)
                c = self.radius("radius/dtls", daemon=d, listener="dtls", sock=sock, timeout=10.0)
                self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class RadiusOverDtlsPsk(TlsTestCase):
    """DTLS 1.2 with a pre-shared key in a realm without a certificate, through "openssl s_client -psk"."""

    UDP = True
    LISTEN = {"dtls": "protocol = UDP tls = yes tls psk = yes", "auto": "protocol = UDP tls = auto tls psk = yes"}
    CIPHER = "PSK-AES128-GCM-SHA256"
    BODY = PSK + DEVICES + RADSEC + '\ttls ciphers = "%s"\n' % CIPHER
    CLIENTS = {}

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available():
            raise unittest.SkipTest("openssl s_client has no DTLS or no -bind")
        super().setUpClass()

    def test_access_accept(self):
        for listener in ("dtls", "auto"):
            with self.subTest(listener=listener):
                sock = tls.SClientSocket((self.daemon.address, self.daemon.ports[listener]),
                                         ["-dtls1_2", "-timeout", "-psk_identity", "psknas", "-psk", PSK_KEY,
                                          "-cipher", self.CIPHER], timeout=10.0)
                c = self.radius("radius/dtls", listener=listener, sock=sock, timeout=10.0)
                self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class Tls12PskDefaultCiphers(TlsTestCase):
    """TLS 1.2 and DTLS 1.2 PSK without "tls ciphers": the default list has a PSK cipher.

    The default had ECDHE-ECDSA and ECDHE-RSA ciphers only, so a PSK
    client without a certificate got "no shared cipher".
    """

    UDP = True
    LISTEN = {"tls": "tls = yes tls psk = yes aaa.protocol = radius.tls",
              "dtls": "protocol = UDP tls = yes tls psk = yes"}
    BODY = PSK + DEVICES + RADSEC
    CLIENTS = {}

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available():
            raise unittest.SkipTest("openssl s_client has no DTLS or no -bind")
        super().setUpClass()

    def access_request(self, listener, version, secret, **kw):
        sock = tls.SClientSocket((self.daemon.address, self.daemon.ports[listener]),
                                 [version, "-psk_identity", "psknas", "-psk", PSK_KEY], timeout=10.0)
        c = self.radius(secret, listener=listener, sock=sock, timeout=10.0, **kw)
        try:
            return c.access_request("alice", "alicepw").code_name
        except (ConnectionError, radius.ProtocolError) as e:
            self.fail("%s\n%s" % (e, sock.stderr()))

    def test_radius_over_tls12(self):
        self.assertEqual(self.access_request("tls", "-tls1_2", "radsec", tcp=True), "Access-Accept")

    def test_radius_over_dtls12(self):
        self.assertEqual(self.access_request("dtls", "-dtls1_2", "radius/dtls"), "Access-Accept")


@needs_loopback_net
class DtlsAutoDetectWithoutContext(TlsTestCase):
    """"tls = auto" in a realm without a certificate or a PSK: the worker cannot take DTLS."""

    UDP = True
    LISTEN = {"dtls": "protocol = UDP tls = auto"}
    BODY = None

    @needs_udp_diag
    def test_dtls_record_keeps_the_least_recently_used_connection(self):
        """The first fragment of a ClientHello: with an SSL context, it is a new DTLS client.

        Without one, no worker gets it: a handshake that waits for its cookie would end at once with the refusal.
        """
        if not tls.dtls_client_available("-dtls1_2"):
            self.skipTest("openssl s_client has no -dtls1_2")
        first = dtls_fragments(dtls_first_hello(self.ca.cert, self.certs["certnas"]), (100,))[0]
        d = self.assertDatagramsKeepTheConnection(DEVICES + RADSEC, (("first fragment of a ClientHello", first),), silent=True,
                                                  debug=1 << 14)   # the refusal to stderr
        with open(d.stderr_path) as f:
            self.assertNotIn("DTLS detected but realm", f.read(), "a worker got the first fragment")


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskRealmWithoutCertificate(TlsTestCase):
    """"tls psk = yes" and no certificate: a handshake without a PSK has no SSL context and is refused."""

    UDP = True
    LISTEN = {"tls": "tls = yes", "dtls": "protocol = UDP tls = yes"}
    BODY = PSK + DEVICES + RADSEC
    CLIENTS = {}

    def test_tls_without_psk_is_refused(self):
        self.assertRefused(lambda: self.connect_tls(client=None))

    def test_dtls_without_psk_is_refused(self):
        """A ClientHello without a PSK gets the HelloVerifyRequest; the ClientHello with the cookie is refused, no reply."""
        if not tls.dtls_client_available("-dtls1_2"):
            self.skipTest("openssl s_client has no -dtls1_2")
        d = self.start_daemon(self.CONFIG, listen=self.LISTEN, udp=self.UDP, debug=1 << 14)    # the refusal to stderr
        hello = dtls_first_hello(self.ca.cert, self.ca.issue("nopsk", "/CN=nopsk.tactest"))

        def refused():
            with open(d.stderr_path) as f:
                return "no TLS context for realm" in f.read()

        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect((d.address, d.ports["dtls"]))
            if "dtls-cookie" in features():     # the context comes after the cookie
                s.send(hello)
                self.assertEqual(select.select([s], [], [], 5)[0], [s], "no HelloVerifyRequest")
                hello = dtls_with_cookie(hello, dtls_hvr_cookie(s.recv(65535)))
            deadline = time.monotonic() + 10
            while not refused():    # the worker can close the socket of the client before the ClientHello comes
                self.assertLess(time.monotonic(), deadline, "the worker did not refuse the handshake")
                s.send(hello)
                self.assertEqual(select.select([s], [], [], 1)[0], [], "a reply to a ClientHello without a PSK")


class DtlsMinimumVersion(TlsTestCase):
    """DTLS 1.2 is the minimum (doc/spawnd.html: "tls = yes" is DTLSv1.2 and DTLSv1.3 for UDP).

    "tls ciphers" with @SECLEVEL=0 takes away the OpenSSL security level,
    which refuses DTLS 1.0 on its own; only the minimum version is left.
    """

    UDP = True
    LISTEN = {"dtls": "protocol = UDP tls = yes", "auto": "protocol = UDP tls = auto", "plain": "protocol = UDP"}
    WEAK = tls.SECLEVEL_0
    BODY = (TLS_REALM + '\ttls ciphers = "%s"\n' % WEAK
            + DEVICES.replace("key = ipkey", "key = ipkey\n\t\tradius.key = radsecret") + RADSEC)

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available("-dtls1"):
            raise unittest.SkipTest("openssl s_client has no -dtls1 (DTLS 1.0) or no -bind")
        super().setUpClass()

    def request(self, listener, version):
        sock = tls.DtlsSocket((self.daemon.address, self.daemon.ports[listener]), self.ca.cert, self.certs["certnas"],
                              timeout=5.0, version=version, cipher=self.WEAK)
        return self.radius("radius/dtls", listener=listener, sock=sock, timeout=5.0).access_request("alice", "alicepw")

    def test_dtls12_is_accepted(self):
        for listener in ("dtls", "auto"):
            with self.subTest(listener=listener):
                self.assertEqual(self.request(listener, "-dtls1_2").code_name, "Access-Accept")

    def test_dtls10_is_refused(self):
        for listener in ("dtls", "auto"):
            with self.subTest(listener=listener):
                with self.assertRaises((TimeoutError, ConnectionError)):
                    self.request(listener, "-dtls1")


class DtlsMinimumVersionRealmAutoDetect(DtlsMinimumVersion):
    """"tls auto-detect = yes" in the realm: the worker sets the DTLS versions of a plain UDP listener."""

    BODY = DtlsMinimumVersion.BODY + "\ttls auto-detect = yes\n"

    def test_dtls12_is_accepted(self):
        self.assertEqual(self.request("plain", "-dtls1_2").code_name, "Access-Accept")

    def test_dtls10_is_refused(self):
        with self.assertRaises((TimeoutError, ConnectionError)):
            self.request("plain", "-dtls1")


@needs_loopback_net
@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class DtlsAutoDetectWithoutVersions(TlsTestCase):
    """Realm auto-detection on a plain UDP listener, "tls psk = yes" and no certificate: no DTLS versions."""

    UDP = True
    LISTEN = {"dtls": "protocol = UDP"}
    BODY = None

    @needs_udp_diag
    def test_dtls10_record_keeps_the_least_recently_used_connection(self):
        """The record version DTLS 1.0 of a ClientHello counts only next to DTLS versions.

        The first fragment of a ClientHello: as DTLS, it is a new DTLS client.
        """
        if not tls.dtls_client_available("-dtls1_2"):
            self.skipTest("openssl s_client has no -dtls1_2")
        first = dtls_fragments(dtls_first_hello(self.ca.cert, self.certs["certnas"]), (100,))[0]
        self.assertDatagramsKeepTheConnection(PSK + DEVICES + RADSEC + "\ttls auto-detect = yes\n",
                                              (("ClientHello record of DTLS 1.0", first[:2] + b"\xff" + first[3:]),), silent=True)


def dtls_handshake(d):
    """(type, message_seq, fragment_offset) of each plaintext DTLS handshake record in datagram d (RFC 6347 4.1, 4.2.2)."""
    p = 0
    while p + 13 <= len(d):
        body = d[p + 13:p + 13 + int.from_bytes(d[p + 11:p + 13], "big")]
        if d[p] == 22 and d[p + 3:p + 5] == b"\0\0" and len(body) >= 12:     # epoch 0: not encrypted
            yield body[0], int.from_bytes(body[4:6], "big"), int.from_bytes(body[6:9], "big")
        p += 13 + len(body)


def dtls_message(datagrams, msg_type, seq):
    """The body of the plaintext handshake message msg_type with message_seq seq, from its fragments in datagrams.

    b"" until the fragments hold each byte of the message.
    """
    body, have = bytearray(), bytearray()
    for d in datagrams:
        p = 0
        while p + 13 <= len(d):
            h = d[p + 13:p + 13 + int.from_bytes(d[p + 11:p + 13], "big")]
            if d[p] == 22 and d[p + 3:p + 5] == b"\0\0" and len(h) >= 12 and h[0] == msg_type \
                    and int.from_bytes(h[4:6], "big") == seq:
                if not body:
                    body = bytearray(int.from_bytes(h[1:4], "big"))
                    have = bytearray(len(body))
                off, n = int.from_bytes(h[6:9], "big"), int.from_bytes(h[9:12], "big")
                body[off:off + n] = h[12:12 + n]     # RFC 6347 4.2.3
                have[off:off + n] = b"\1" * len(h[12:12 + n])
            p += 13 + len(h)
    return bytes(body) if body and all(have) else b""


HRR_RANDOM = hashlib.sha256(b"HelloRetryRequest").digest()     # RFC 8446 4.1.3
SCM_DONE = 0        # enum scm_token in mavis/scm.h
SCM_MAY_DIE = 2
SCM_UDPUSER = 10


def server_hellos(datagrams):
    """The number of ServerHello messages (also HelloRetryRequest): the number of server flights that started."""
    return sum(1 for d in datagrams for t, _, offset in dtls_handshake(d) if t == 2 and offset == 0)


def unix_receive_queue(pid):
    """The bytes in the receive queues of the unix sockets of process pid, from ss (iproute2)."""
    out = subprocess.run(["ss", "-xpnH"], stdout=subprocess.PIPE, text=True, check=True).stdout
    return sum(int(line.split()[2]) for line in out.splitlines() if "pid=%d," % pid in line)


RADIUS_ALPN = ["radius/1.0", "radius/1.1"]


def radius11_access_request(client, user, password):
    """RADIUS/1.1 (RFC 9765 4, 5.1): a Token instead of the Authenticator, User-Password in clear text."""
    token = os.urandom(4)
    req = radius.Packet(radius.ACCESS_REQUEST, identifier=0, authenticator=token + bytes(12),
                        attributes=[(radius.USER_NAME, user), (radius.USER_PASSWORD, password)])
    client.send_raw(req.encode())
    reply = radius.Packet.decode(client.recv_raw())
    if reply.authenticator[:4] != token:
        raise radius.ProtocolError("reply token %s, request token %s" % (reply.authenticator[:4].hex(), token.hex()))
    return reply


def dtls12_server_hello_alpn(datagrams):
    """The ALPN protocol in the first DTLS 1.2 ServerHello (RFC 6347 4.2.2, RFC 7301 3.1) of datagrams, else None."""
    for d in datagrams:
        p = 0
        while p + 13 <= len(d):
            content_type = d[p]
            body = d[p + 13:p + 13 + int.from_bytes(d[p + 11:p + 13], "big")]
            p += 13 + len(body)
            if content_type != 22 or len(body) < 12 or body[0] != 2:
                continue
            if body[1:4] != body[9:12]:
                raise AssertionError("ServerHello in fragments")
            hello = body[12:]
            q = 34 + 1 + hello[34] + 3     # version, random, session id, cipher suite, compression method
            end = q + 2 + int.from_bytes(hello[q:q + 2], "big")
            q += 2
            while q + 4 <= end:
                if hello[q:q + 2] == b"\x00\x10":   # list length (2), name length (1), name
                    return hello[q + 7:q + 7 + hello[q + 6]].decode()
                q += 4 + int.from_bytes(hello[q + 2:q + 4], "big")
            return None
    raise AssertionError("no ServerHello from the daemon")


class Radius11OverTls(TlsTestCase):
    """RADIUS/1.1 (RFC 9765, ALPN "radius/1.1") needs TLS 1.3 (3.4): the daemon decides in the handshake.

    Below TLS 1.3, a client that also offers radius/1.0 gets radius/1.0, and
    a client that offers only radius/1.1 gets the alert
    no_application_protocol (120) instead of a ServerHello (3.3). Before,
    the daemon took radius/1.1 at every version and reset the connection
    at the first request.
    """

    LISTEN = {"tls": "tls = yes", "radius-tls": "tls = yes aaa.protocol = radius.tls",
              "tacacs-tls": "tls = yes aaa.protocol = tacacs.tls"}
    BODY = RadiusOverTls.BODY

    def radsec_context(self, alpn, tls12=False):
        ctx = self.context("certnas", **(dict(minimum=ssl.TLSVersion.TLSv1_2, maximum=ssl.TLSVersion.TLSv1_2)
                                         if tls12 else {}))
        if alpn:    # [] offers no ALPN
            ctx.set_alpn_protocols(alpn)
        return ctx

    def radsec(self, alpn, tls12=False, listener="tls", daemon=None):
        return self.radius("radsec", listener=listener, tls=self.radsec_context(alpn, tls12), timeout=5.0, daemon=daemon)

    def assertAlert120(self, alpn, tls12=False, listener="tls", daemon=None, server_hostname=None):
        """The first record from the daemon is the fatal alert 120 (no_application_protocol), not a ServerHello.

        The record, not the ssl.SSLError text: that text depends on the OpenSSL and Python of the client.
        """
        d = daemon or self.daemon
        hello = ssl.MemoryBIO()
        client = self.radsec_context(alpn, tls12).wrap_bio(ssl.MemoryBIO(), hello, server_hostname=server_hostname or d.address)
        with self.assertRaises(ssl.SSLWantReadError):
            client.do_handshake()
        record = b""
        with socket.create_connection((d.address, d.ports[listener]), timeout=5.0) as s:
            s.sendall(hello.read())
            while len(record) < 7 and (chunk := s.recv(7 - len(record))):
                record += chunk
        self.assertEqual((record[:1], record[5:]), (b"\x15", b"\x02\x78"), "not a fatal alert 120 first: %s" % record.hex())

    def test_tls12_and_only_radius11_gets_alert_120(self):
        self.assertAlert120(["radius/1.1"], tls12=True, listener="radius-tls")

    def test_tls12_and_radius10_too_gets_radius10(self):
        c = self.radsec(RADIUS_ALPN, tls12=True, listener="radius-tls")
        self.assertEqual(c.sock.selected_alpn_protocol(), "radius/1.0")
        self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")

    def test_tls13_gets_radius11(self):
        c = self.radsec(RADIUS_ALPN)
        self.assertEqual(c.sock.selected_alpn_protocol(), "radius/1.1")
        r = radius11_access_request(c, b"alice", b"alicepw")
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(r.get(radius.REPLY_MESSAGE), [b"certnas"])

    def test_tls13_and_only_radius10_gets_radius10(self):
        c = self.radsec(["radius/1.0"])
        self.assertEqual(c.sock.selected_alpn_protocol(), "radius/1.0")
        self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")

    def test_tls13_session_has_no_ticket(self):
        """RFC 9765 3.5: a radius/1.1 session is not resumed, the daemon sends no TLS 1.3 session ticket."""
        c = self.radsec(RADIUS_ALPN)
        self.assertEqual(radius11_access_request(c, b"alice", b"alicepw").code_name, "Access-Accept")
        self.assertFalse(c.sock.session.has_ticket)

    def test_unknown_protocol_is_not_selected(self):
        """The daemon took the first protocol of the client (SSL_select_next_proto() without a match) as its own.

        The listener may also take TACACS+ over TLS, which has no ALPN protocol.
        """
        c = self.radsec(["unknown/1"])
        self.assertIsNone(c.sock.selected_alpn_protocol())
        self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")

    def test_unknown_protocol_on_a_radius_listener_gets_alert_120(self):
        """RFC 9765 3.3: a listener with "aaa.protocol = radius.tls" has no other protocol."""
        self.assertAlert120(["unknown/1"], listener="radius-tls")

    def test_no_radius_protocol_on_a_tacacs_listener(self):
        """A listener with "aaa.protocol = tacacs.tls" does not take RADIUS: no RADIUS protocol, also from "tls alpn"."""
        self.assertIsNone(self.radsec(RADIUS_ALPN, listener="tacacs-tls").sock.selected_alpn_protocol())
        d = self.start_daemon(self.CONFIG + '\ttls alpn = "radius/1.0,tacacs-local,radius/1.1"\n', listen=self.LISTEN)
        c = self.radsec(RADIUS_ALPN + ["tacacs-local"], listener="tacacs-tls", daemon=d)
        self.assertEqual(c.sock.selected_alpn_protocol(), "tacacs-local")
        self.assertAlert120(["radius/1.0"], listener="tacacs-tls", daemon=d)

    def test_alert_120_on_a_plain_listener_with_tls_auto_detection(self):
        """"tls auto-detect = yes" on a listener with "aaa.protocol = tacacs.tcp" or "radius.tcp": no protocol over TLS."""
        d = self.start_daemon(self.CONFIG + '\ttls auto-detect = yes\n\ttls alpn = "tacacs-local,radius/1.1,radius/1.0"\n',
                              listen={"tacacs": "aaa.protocol = tacacs.tcp", "radius": "aaa.protocol = radius.tcp"})
        without_list = self.start_daemon(self.CONFIG + "\ttls auto-detect = yes\n",
                                         listen={"tacacs": "aaa.protocol = tacacs.tcp", "radius": "aaa.protocol = radius.tcp"})
        for listener in ("tacacs", "radius"):
            for daemon, alpn in ((d, RADIUS_ALPN), (d, ["tacacs-local"]), (d, ["unknown/1"]), (without_list, ["unknown/1"])):
                with self.subTest(listener=listener, alpn=alpn, list=daemon is d):
                    self.assertAlert120(alpn, listener=listener, daemon=daemon)

    def test_no_tacacs_name_on_a_radius_listener(self):
        """A name of "tls alpn" other than the RADIUS names is for TACACS+: not on a radius.tls listener."""
        d = self.start_daemon(self.CONFIG + '\ttls alpn = "tacacs-local,radius/1.1"\n', listen=self.LISTEN)
        self.assertAlert120(["tacacs-local"], listener="radius-tls", daemon=d)
        c = self.radsec(["tacacs-local", "radius/1.1"], listener="radius-tls", daemon=d)
        self.assertEqual(c.sock.selected_alpn_protocol(), "radius/1.1")

    def sni_radsec(self, alpn, daemon, server_hostname="localhost"):
        """RADIUS over TLS 1.3 with SNI (radius.Client sends none for an address)."""
        ctx = self.context("certnas")
        if alpn:
            ctx.set_alpn_protocols(alpn)
        sock = ctx.wrap_socket(socket.create_connection((daemon.address, daemon.ports["tls"]), timeout=5.0),
                               server_hostname=server_hostname)
        self.addCleanup(sock.close)
        return sock

    def assertRefusedWithoutAlpn(self, daemon, tls12=False, listener="tls", server_hostname=None, realm="default"):
        """Alert 120 in the handshake; LibreSSL (no ClientHello callback): a close after the handshake, with no answer.

        daemon has PROTOCOL_LOG: its CONN-REJECT record gives the reason.
        """
        offset = daemon.log_end("connection")
        if "libressl" not in features():
            self.assertAlert120([], tls12=tls12, listener=listener, daemon=daemon, server_hostname=server_hostname)
        else:
            sock = self.radsec_context([], tls12).wrap_socket(
                socket.create_connection((daemon.address, daemon.ports[listener]), timeout=5.0),
                server_hostname=server_hostname or daemon.address)
            self.addCleanup(sock.close)
            c = self.radius("radsec", daemon=daemon, listener=listener, tcp=True, sock=sock, timeout=5.0)
            with self.assertRaises((ConnectionError, ssl.SSLError)):
                c.access_request("alice", "alicepw")
        daemon.wait_log("connection", "CONN-REJECT\t%s\tALPN radius/1.1 required\n" % realm, offset=offset)

    def test_radius11_only_realm_refuses_a_client_without_alpn(self):
        """RFC 9765 3.3.2 Table 2: server "1.1", client "no ALPN": Close-S, with alert 120 in the handshake."""
        d = self.start_daemon(self.CONFIG + PROTOCOL_LOG + '\ttls alpn = "radius/1.1"\n', listen=self.LISTEN)
        for tls12, listener in ((False, "tls"), (True, "radius-tls")):     # "tls" needs TLS 1.3
            with self.subTest(tls12=tls12):
                self.assertRefusedWithoutAlpn(d, tls12=tls12, listener=listener)
        c = self.radsec(["radius/1.1"], daemon=d)
        self.assertEqual(c.sock.selected_alpn_protocol(), "radius/1.1")
        self.assertEqual(radius11_access_request(c, b"alice", b"alicepw").code_name, "Access-Accept")

    def test_radius11_only_realm_after_the_sni_realm_switch(self):
        """With "tls sni required = yes", the realm that SNI selects decides, not the realm of the listener."""
        child = "\trealm child {\n\t\ttls sni = localhost\n\t\ttls alpn = \"%s\"\n\t}\n\ttls sni required = yes\n"
        strict_child = self.start_daemon(self.CONFIG + PROTOCOL_LOG + child % "radius/1.1", listen=self.LISTEN)
        self.assertRefusedWithoutAlpn(strict_child, server_hostname="localhost", realm="child")
        self.assertEqual(self.sni_radsec(["radius/1.1"], strict_child).selected_alpn_protocol(), "radius/1.1")
        strict_parent = self.start_daemon(self.CONFIG + '\ttls alpn = "radius/1.1"\n' + child % "radius/1.1,radius/1.0",
                                          listen=self.LISTEN)
        sock = self.sni_radsec([], strict_parent)
        self.assertIsNone(sock.selected_alpn_protocol())
        c = self.radius("radsec", daemon=strict_parent, listener="tls", tcp=True, sock=sock, timeout=5.0)
        self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")

    def test_other_realm_lists_keep_historic_radius_without_alpn(self):
        """Only a list with radius/1.1 alone refuses a client without ALPN."""
        for alpn_list in ("radius/1.1,radius/1.0", "radius/1.0", "tacacs-local,radius/1.1"):
            with self.subTest(alpn_list=alpn_list):
                d = self.start_daemon(self.CONFIG + '\ttls alpn = "%s"\n' % alpn_list, listen=self.LISTEN)
                c = self.radsec([], daemon=d)
                self.assertIsNone(c.sock.selected_alpn_protocol())
                self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")

    def test_realm_list_order_between_protocols(self):
        """RFC 7301 3.2: the server order of "tls alpn" also holds for radius/1.1 behind another protocol."""
        d = self.start_daemon(self.CONFIG + '\ttls alpn = "tacacs-local,radius/1.1"\n', listen=self.LISTEN)
        self.assertEqual(self.radsec(RADIUS_ALPN + ["tacacs-local"], daemon=d).sock.selected_alpn_protocol(),
                         "tacacs-local")

    def test_no_radius_protocol_without_a_dictionary(self):
        """Without a RADIUS dictionary, the daemon takes no RADIUS (doc: "If you don't care about RADIUS")."""
        d = self.start_daemon(TLS_REALM % self.paths + POLICY, listen=self.LISTEN)
        self.assertIsNone(self.radsec(RADIUS_ALPN, daemon=d).sock.selected_alpn_protocol())

    def test_realm_list_with_only_radius10(self):
        """The "tls alpn" list replaces the default list: no radius/1.1, also with TLS 1.3."""
        d = self.start_daemon(self.CONFIG + '\ttls alpn = "radius/1.0"\n', listen=self.LISTEN)
        c = self.radsec(RADIUS_ALPN, daemon=d)
        self.assertEqual(c.sock.selected_alpn_protocol(), "radius/1.0")
        self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")

    def test_radius11_before_radius10_in_the_realm_list(self):
        """RFC 9765 3.3: the highest common version, also if "tls alpn" names radius/1.0 first."""
        d = self.start_daemon(self.CONFIG + '\ttls alpn = "radius/1.0,radius/1.1"\n', listen=self.LISTEN)
        self.assertEqual(self.radsec(RADIUS_ALPN, daemon=d).sock.selected_alpn_protocol(), "radius/1.1")
        self.assertEqual(self.radsec(RADIUS_ALPN, tls12=True, listener="radius-tls", daemon=d).sock.selected_alpn_protocol(), "radius/1.0")


class Radius11OverDtls(TlsTestCase):
    """RADIUS/1.1 over DTLS needs DTLS 1.3 (RFC 9765 2: "TLS" includes DTLS), through "openssl s_client -alpn"."""

    UDP = True
    LISTEN = RadiusOverDtls.LISTEN
    BODY = RadiusOverDtls.BODY

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available():
            raise unittest.SkipTest("openssl s_client has no DTLS")
        super().setUpClass()

    def dtls(self, alpn, version="-dtls1_2", daemon=None):
        """(s_client, radius.Client, datagrams from the daemon): a relay keeps the datagrams. alpn [] offers none."""
        d = daemon or self.daemon
        datagrams = []
        relay = LossyRelay((d.address, d.ports["dtls"]), lambda dg, server: server and datagrams.append(dg) is not None)
        self.addCleanup(relay.close)
        sock = tls.DtlsSocket(("127.0.0.1", relay.port), self.ca.cert, self.certs["certnas"], timeout=5.0,
                              version=version, options=["-alpn", ",".join(alpn)] if alpn else [])
        return sock, self.radius("radius/dtls", daemon=d, listener="dtls", sock=sock, timeout=5.0), datagrams

    def assertAlert120(self, alpn, version="-dtls1_2", daemon=None):
        sock, c, datagrams = self.dtls(alpn, version=version, daemon=daemon)
        with self.assertRaises((TimeoutError, ConnectionError)):
            c.access_request("alice", "alicepw")
        self.assertIn("alert number 120", sock.stderr())
        self.assertEqual(server_hellos(datagrams), 0, "the alert came after the ServerHello")

    def assertRefusedWithoutAlpn(self, daemon, version="-dtls1_2"):
        """Alert 120 in the handshake; LibreSSL (no ClientHello callback): a close after the handshake, with no answer.

        daemon has PROTOCOL_LOG: its CONN-REJECT record gives the reason, after the handshake for LibreSSL.
        """
        offset = daemon.log_end("connection")
        if "libressl" not in features():
            self.assertAlert120([], version=version, daemon=daemon)
        else:
            _, c, datagrams = self.dtls([], version=version, daemon=daemon)
            with self.assertRaises((TimeoutError, ConnectionError)):
                c.access_request("alice", "alicepw")
            self.assertGreaterEqual(server_hellos(datagrams), 1)    # the DTLS timer can send the flight again
        daemon.wait_log("connection", "CONN-REJECT\tdefault\tALPN radius/1.1 required\n", offset=offset)

    def test_radius11_only_realm_refuses_a_client_without_alpn(self):
        """RFC 9765 3.3.2 Table 2: server "1.1", client "no ALPN": Close-S, with alert 120 in the handshake."""
        d = self.start_daemon(self.CONFIG + PROTOCOL_LOG + '\ttls alpn = "radius/1.1"\n', udp=True, listen=self.LISTEN)
        self.assertRefusedWithoutAlpn(d)
        if "dtls1.3" in features() and tls.dtls_client_available("-dtls1_3"):
            self.assertRefusedWithoutAlpn(d, version="-dtls1_3")
            _, c, _ = self.dtls(["radius/1.1"], version="-dtls1_3", daemon=d)
            self.assertEqual(radius11_access_request(c, b"alice", b"alicepw").code_name, "Access-Accept")

    def test_realm_list_with_radius10_keeps_historic_radius_without_alpn(self):
        d = self.start_daemon(self.CONFIG + '\ttls alpn = "radius/1.1,radius/1.0"\n', udp=True, listen=self.LISTEN)
        _, c, datagrams = self.dtls([], daemon=d)
        self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")
        self.assertIsNone(dtls12_server_hello_alpn(datagrams))

    def test_dtls12_and_only_radius11_gets_alert_120(self):
        self.assertAlert120(["radius/1.1"])

    def test_dtls12_and_radius10_too_gets_radius10(self):
        _, c, datagrams = self.dtls(RADIUS_ALPN)
        self.assertEqual(c.access_request("alice", "alicepw").code_name, "Access-Accept")
        self.assertEqual(dtls12_server_hello_alpn(datagrams), "radius/1.0")

    def test_unknown_protocol_gets_alert_120(self):
        """RFC 9765 3.3: no TACACS+ over DTLS, so a DTLS listener has no other protocol."""
        self.assertAlert120(["unknown/1"])

    def test_dtls13_gets_radius11(self):
        if "dtls1.3" not in features():
            self.skipTest("tac_plus-ng built without DTLS 1.3 (OpenSSL 4.1 or later)")
        if not tls.dtls_client_available("-dtls1_3"):
            self.skipTest("openssl s_client has no -dtls1_3")
        _, c, _ = self.dtls(RADIUS_ALPN, version="-dtls1_3")
        r = radius11_access_request(c, b"alice", b"alicepw")
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(r.get(radius.REPLY_MESSAGE), [b"certnas"])


class LossyRelay:
    """A UDP relay to server for one client; drop(datagram, from_server) is true for a datagram to drop.

    sent(datagram) runs after the relay sent a datagram of the client to server. close() first relays the datagrams
    that wait in its sockets.
    """

    def __init__(self, server, drop, sent=None):
        self.front = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.front.bind(("127.0.0.1", 0))
        self.port = self.front.getsockname()[1]
        self.back = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.back.bind(("127.0.0.1", free_udp_port("127.0.0.1")))     # not a port of an earlier session of the daemon
        self.back.connect(server)
        self.drop = drop
        self.sent = sent
        self.running = True
        self.thread = threading.Thread(target=self.run, daemon=True)
        self.thread.start()

    def run(self):
        client = None
        while True:
            running = self.running     # after close(), one more pass without a wait reads what the socket buffers hold
            ready = select.select([self.front, self.back], [], [], 0.1 if running else 0)[0]
            if not running and not ready:
                return
            for s in ready:
                try:
                    if s is self.front:
                        data, client = self.front.recvfrom(65536)
                        if not self.drop(data, False):
                            self.back.send(data)
                            if self.sent:
                                self.sent(data)
                    else:
                        data = self.back.recv(65536)
                        if not self.drop(data, True) and client:
                            self.front.sendto(data, client)
                except OSError:     # ICMP port unreachable after the daemon closed its socket
                    continue

    def close(self):
        self.running = False
        self.thread.join()
        self.front.close()
        self.back.close()


class DtlsLostDatagram(TlsTestCase):
    """DTLS 1.3 (RFC 9147 5.8): the server sends a lost part of its handshake flight again when its timer expires.

    After the ServerHello, the client waits for the rest of the flight and
    sends nothing. The daemon did not run the DTLS timer of OpenSSL
    (DTLSv1_handle_timeout()), so a lost datagram stopped the handshake.
    In DTLS 1.2 the client sends its flight again and OpenSSL answers it.
    """

    UDP = True
    LISTEN = RadiusOverDtls.LISTEN
    BODY = RadiusOverDtls.BODY

    @classmethod
    def setUpClass(cls):
        if "dtls1.3" not in features():
            raise unittest.SkipTest("tac_plus-ng built without DTLS 1.3 (OpenSSL 4.1 or later)")
        if not tls.dtls_client_available("-dtls1_3"):
            raise unittest.SkipTest("openssl s_client has no -dtls1_3")
        super().setUpClass()

    def exchange(self, options=("-groups", "X25519"), drop_retry_request=False, lost=0.0):
        """Access-Request through a relay that drops the first DTLS 1.3 ciphertext datagram from the daemon.

        The relay also drops each ClientHello datagram that the client sends
        again: OpenSSL would answer it with its flight. drop_retry_request:
        the relay drops the first HelloRetryRequest, and lets the first
        ClientHello through again, so that the daemon sends the
        HelloRetryRequest again before the second ClientHello. The relay
        holds that ClientHello for 1.5 s first: a HelloRetryRequest that
        the daemon sends again without it comes before it. One key share
        keeps the first ClientHello in one datagram: a ClientHello in
        fragments makes a handshake with a timer of its own. lost: the relay
        also drops the ciphertext datagrams of the next lost seconds.
        """
        seen = {"dropped": 0, "hellos": set(), "fragments": set(), "retry_requests": 0, "offsets": set(), "lost": [],
                "order": [], "held": None}

        def release(d):
            """The first ClientHello that the client sent again, after the time without a HelloRetryRequest."""
            seen["order"].append("hello again")
            seen["held"] = "released"
            relay.back.send(d)

        def drop(d, from_server):
            if from_server:
                if any(t == 2 and seq == 0 and offset == 0 for t, seq, offset in dtls_handshake(d)):
                    seen["retry_requests"] += 1
                    seen["order"].append("retry request")
                    if drop_retry_request and seen["retry_requests"] == 1 and cookie_request(d):
                        return True
                # unified header 001xxxxx (RFC 9147 4): EncryptedExtensions and on
                if d[0] & 0xe0 != 0x20 or (seen["lost"] and time.monotonic() - seen["lost"][0] >= lost):
                    return False
                seen["lost"].append(time.monotonic())
                seen["dropped"] += 1
                return True
            hello = [seq for t, seq, _ in dtls_handshake(d) if t == 1]
            if not hello:
                return False
            seen["offsets"].update(off for t, seq, off in dtls_handshake(d) if t == 1 and not seq)
            again = drop_retry_request and hello == [0]     # the first ClientHello, for the lost HelloRetryRequest
            if d[13:] in seen["fragments"]:     # the same fragment, with another record sequence number
                if not again or seen["held"] == "holds":
                    return True
                if not seen["held"]:
                    seen["held"] = "holds"
                    threading.Timer(1.5, release, (d,)).start()
                    return True
                seen["order"].append("hello again")
            seen["fragments"].add(d[13:])
            seen["hellos"].update(hello)
            return False

        relay = LossyRelay((self.daemon.address, self.daemon.ports["dtls"]), drop)
        self.addCleanup(relay.close)
        sock = tls.DtlsSocket(("127.0.0.1", relay.port), self.ca.cert, self.certs["certnas"], timeout=10.0,
                              version="-dtls1_3", options=list(options))
        r = self.radius("radius/dtls", listener="dtls", sock=sock, timeout=10.0).access_request("alice", "alicepw")
        self.assertEqual(r.code_name, "Access-Accept", r)
        if not lost:
            self.assertEqual(seen["dropped"], 1)
        self.assertEqual(seen["offsets"], {0}, "the first ClientHello is in fragments")
        return seen

    def test_lost_datagram_of_the_encrypted_server_flight(self):
        self.exchange()

    @needs_dtls_cookie
    def test_lost_flight_and_its_first_resend_after_the_cookie(self):
        """After the cookie the address of the client is verified: the DTLS timer sends the flight again more than once.

        The relay drops the encrypted flight of the daemon and its first resend, and the client sends nothing. For an
        address that is not verified, the daemon sends a flight again at most once for each datagram of the client.
        """
        seen = self.exchange(lost=1.5)
        self.assertGreater(seen["lost"][-1] - seen["lost"][0], 0.5, "the relay dropped no resend of the flight")

    def test_lost_datagram_after_a_hello_retry_request(self):
        """The HelloRetryRequest goes again before the second ClientHello: the next flight gets its own retry.

        The relay drops the first HelloRetryRequest. The client sends its first ClientHello again, and the daemon
        answers it with the HelloRetryRequest: the worker has no timer of its own for a handshake that waits.
        """
        seen = self.exchange(drop_retry_request=True)
        if seen["hellos"] == {0} and "dtls-cookie" not in features():   # with the cookie, each handshake has one
            self.skipTest("no HelloRetryRequest: the server groups of the OpenSSL configuration take P-384 first")
        self.assertEqual(seen["hellos"], {0, 1})
        self.assertGreaterEqual(seen["retry_requests"], 2, "the HelloRetryRequest did not come again")
        order = seen["order"]
        second = [i for i, event in enumerate(order) if event == "retry request"][1]
        self.assertIn("hello again", order[:second], "the HelloRetryRequest came again before the ClientHello: %s" % order)


def hrr_cookie(d):
    """The cookie of the HelloRetryRequest datagram d (RFC 8446 4.2.2), or None.

    d must be one record with one unfragmented message, and the extensions must fill the message.
    """
    p = 25 + 2 + 32
    end = 25 + int.from_bytes(d[14:17], "big")     # 25: the record header and the handshake header
    if len(d) <= p or d[19:22] != bytes(3) or d[14:17] != d[22:25] or end != len(d) \
            or 13 + int.from_bytes(d[11:13], "big") != len(d):
        return None
    p += 1 + d[p] + 2 + 1       # session id, cipher suite, compression method
    if p + 2 + int.from_bytes(d[p:p + 2], "big") != end:
        return None
    p += 2
    cookie = None
    while p + 4 <= end:
        size = int.from_bytes(d[p + 2:p + 4], "big")
        if p + 4 + size > end:
            return None
        if int.from_bytes(d[p:p + 2], "big") == 44:     # opaque cookie<1..2^16-1>
            if not 3 <= size == 2 + int.from_bytes(d[p + 4:p + 6], "big"):
                return None
            cookie = d[p + 6:p + 4 + size]
        p += 4 + size
    return cookie if p == end else None


def wait_for(check, seconds=3.0):
    """Poll check() until it is true or the time is up. Returns the last result of check()."""
    deadline = time.monotonic() + seconds
    while not (result := check()) and time.monotonic() < deadline:
        time.sleep(0.05)
    return result


def workers_started(d):
    """The number of worker starts of daemon d: each worker logs its version once."""
    with open(d.stderr_path) as f:
        return sum(" initialized" in line for line in f)


def spawnd_title(d):
    """The process title of spawnd (Linux). setproctitle() writes it in place, so a read can see it half written."""
    for _ in range(100):
        with open("/proc/%d/cmdline" % d.pid, "rb") as f:
            t = f.read()
        if b" connection" in t:
            return t
        time.sleep(0.01)
    raise AssertionError("no user count in the title of spawnd")


def request_cookie(d):
    """The cookie of datagram d, if d is one HelloVerifyRequest, or one HelloRetryRequest (the random of RFC 8446 4.1.3)
    with a cookie; else None."""
    if len(d) < 25 + 34 or d[0] != 22:
        return None
    if d[13] == 3:
        one = 13 + int.from_bytes(d[11:13], "big") == len(d) == 25 + int.from_bytes(d[14:17], "big") == 28 + d[27]
        return dtls_hvr_cookie(d) if one and d[14:17] == d[22:25] else None
    return hrr_cookie(d) if d[13] == 2 and d[25 + 2:25 + 34] == HRR_RANDOM else None


def cookie_request(d):
    """Datagram d is one HelloVerifyRequest, or one HelloRetryRequest with a cookie."""
    return request_cookie(d) is not None


class DtlsHelloInFragments(DtlsCookie, TlsTestCase):
    """A first ClientHello in more than one datagram: the handshake starts, and the cookie comes before the server flight.

    The worker dropped each fragment (DTLSv1_listen() takes no first ClientHello in fragments), so
    the client got no answer. A DTLS 1.3 ClientHello with the X25519MLKEM768
    key share is two datagrams at a path MTU of 1280, over IPv6 on Ethernet,
    and when the client offers DTLS 1.2 too.
    """

    UDP = True
    LISTEN = RadiusOverDtls.LISTEN
    BODY = RadiusOverDtls.BODY

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available("-dtls1_2"):
            raise unittest.SkipTest("openssl s_client has no -dtls1_2 or no -bind")
        super().setUpClass()

    def needs_dtls13(self):
        if "dtls1.3" not in features():
            self.skipTest("tac_plus-ng built without DTLS 1.3 (OpenSSL 4.1 or later)")
        if not tls.dtls_client_available("-dtls1_3"):
            self.skipTest("openssl s_client has no -dtls1_3")

    def needs_mlkem(self):
        """MLKEM_GROUPS: the client must know X25519MLKEM768 (OpenSSL 3.5 and later, not "no-ml-kem")."""
        if not tls.client_has_group("X25519MLKEM768"):
            self.skipTest("openssl s_client has no group X25519MLKEM768")

    def login(self, version, options, stopped=False, d=None):
        """Access-Request through a relay that keeps the datagrams: the reply code, and [(from the daemon, datagram)].

        The list holds each datagram of the client up to the end of s_client.
        stopped: spawnd is stopped until the relay has sent a fragment of the first ClientHello after the first one.
        The relay then drops a resend of the first ClientHello.
        """
        d = d or self.daemon
        seen, sent, first = [], threading.Event(), set()

        def keep(data, from_server):
            if stopped and not from_server:     # the daemon must use the fragments that spawnd held, not a resend
                fragments = {off for t, seq, off in dtls_handshake(data) if t == 1 and not seq}
                if fragments and fragments <= first:
                    return True
                first.update(fragments)
            seen.append((from_server, data))
            return False

        def forwarded(data):
            if any(t == 1 and not seq and off for t, seq, off in dtls_handshake(data)):
                sent.set()

        relay = LossyRelay((d.address, d.ports["dtls"]), keep, forwarded)
        self.addCleanup(relay.close)
        try:
            if stopped:
                sigstop(d.pid)
            sock = tls.DtlsSocket(("127.0.0.1", relay.port), self.ca.cert, self.certs["certnas"], timeout=10.0,
                                  version=version, options=options)
            self.addCleanup(sock.close)
            if stopped:
                self.assertTrue(sent.wait(5), "the client sent no second fragment")
        finally:
            if stopped:
                os.kill(d.pid, signal.SIGCONT)
        try:
            r = self.radius("radius/dtls", daemon=d, listener="dtls", sock=sock, timeout=10.0).access_request("alice", "alicepw")
            code = r.code_name
        except (TimeoutError, ConnectionError) as e:
            code = repr(e)[:300]
        sock.close()    # s_client can send after it gets the reply: its last datagrams wait in the relay socket
        relay.close()
        return code, list(seen)

    def assertCookieFirst(self, seen):
        """The first ClientHello is in fragments, and the daemon sends only its cookie before the ClientHello with it.

        Before the cookie, the daemon sends no more bytes than it gets.
        """
        offsets = {off for from_server, d in seen if not from_server for t, seq, off in dtls_handshake(d) if t == 1 and not seq}
        self.assertIn(0, offsets, "no start of the first ClientHello")
        self.assertGreater(max(offsets), 0, "the first ClientHello is not in fragments")
        sent, got, cookies, client = 0, 0, set(), []
        for from_server, d in seen:     # up to the datagram that completes the second ClientHello, with the cookie
            if not from_server:
                got += len(d)
                client.append(d)
                if any(c in dtls_message(client, 1, 1) for c in cookies):
                    break
                continue
            self.assertTrue(cookie_request(d), d[:32].hex())
            cookies.add(request_cookie(d))
            sent += len(d)
            self.assertLessEqual(sent, got, "bytes to the client before the cookie")
        else:
            self.fail("no ClientHello with the cookie")
        self.assertTrue(cookies, "no cookie from the daemon")

    @needs_dtls_cookie
    def test_dtls12_hello_in_two_datagrams(self):
        """-mtu 256 (the lowest of s_client) and all cipher suites: the ClientHello of DTLS 1.2 is two datagrams."""
        code, seen = self.login("-dtls1_2", ["-mtu", "256", "-cipher", "ALL"])
        self.assertEqual(code, "Access-Accept", self.daemon.stderr_tail())
        self.assertCookieFirst(seen)

    @unittest.skipUnless(LINUX, "sigstop() waits for the stop through /proc")
    @needs_dtls_cookie
    def test_dtls12_hello_in_two_datagrams_while_spawnd_is_stopped(self):
        """spawnd reads both fragments from the listener: the second one alone starts no handshake."""
        code, seen = self.login("-dtls1_2", ["-mtu", "256", "-cipher", "ALL"], stopped=True)
        self.assertEqual(code, "Access-Accept", self.daemon.stderr_tail())
        self.assertCookieFirst(seen)

    @needs_dtls_cookie
    def test_dtls13_hello_in_two_datagrams(self):
        """The key share of X25519MLKEM768 at a path MTU of 1280."""
        self.needs_dtls13()
        self.needs_mlkem()
        code, seen = self.login("-dtls1_3", ["-mtu", "1280", "-groups", MLKEM_GROUPS])
        self.assertEqual(code, "Access-Accept", self.daemon.stderr_tail())
        self.assertCookieFirst(seen)

    @needs_dtls_cookie
    def test_dtls_any_version_hello_in_two_datagrams(self):
        """"-dtls" offers DTLS 1.2 and 1.3: with the key share of X25519MLKEM768 the ClientHello is two datagrams at MTU 1500."""
        self.needs_dtls13()
        self.needs_mlkem()
        code, seen = self.login("-dtls", ["-mtu", "1500", "-groups", MLKEM_GROUPS])
        self.assertEqual(code, "Access-Accept", self.daemon.stderr_tail())
        self.assertCookieFirst(seen)
        first = next(x for from_server, x in seen if from_server)
        self.assertEqual((first[13], cookie_request(first)), (2, True), "no HelloRetryRequest")
        # the Access-Accept in a DTLS 1.3 record: the unified header (RFC 9147 4), not a record of DTLS 1.2
        self.assertTrue(any(x[0] & 0xe0 == 0x20 for from_server, x in seen if from_server), "no record of DTLS 1.3")
        self.assertFalse(any(x[0] == 23 for from_server, x in seen if from_server), "application data of DTLS 1.2")

    @needs_dtls_cookie
    def test_fragments_out_of_order(self):
        """Three fragments, the last one before the middle one, get one HelloVerifyRequest; the cookie in fragments too."""
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        n = int.from_bytes(hello[14:17], "big")
        seq = int.from_bytes(hello[5:11], "big")
        a, b, c = dtls_fragments(hello, (n // 3, 2 * n // 3))
        with self.client() as s:
            if not self.fragments_wait():     # the HelloVerifyRequest for the first fragment, and nothing stays
                out = self.replies(a, s, wait=0.5)
                self.assertEqual([(len(r), r[13]) for r in out], [(60, 3)], "not one HelloVerifyRequest")
                self.assertEqual(self.replies(c, s, wait=0.5) + self.replies(b, s, wait=0.5), [], "a later fragment")
                out = self.replies(dtls_with_cookie(hello, dtls_hvr_cookie(out[0]), seq + 3), s)
                types = [t for d in out for t, _, _ in dtls_handshake(d)]
                self.assertEqual(types[:2], [2, 11], "no ServerHello and Certificate for the cookie")
                return
            self.assertEqual(self.replies(a, s, wait=0.5), [])     # the socket of the handshake takes the next ones
            s.send(c)
            out = self.replies(b, s, wait=2.5)
            self.assertEqual([(len(r), r[13]) for r in out], [(60, 3)], "not one HelloVerifyRequest")
            second = dtls_with_cookie(hello, dtls_hvr_cookie(out[0]))
            m = int.from_bytes(second[14:17], "big")
            x, y = dtls_fragments(second, (m // 2,), seq + 3)
            s.send(y)
            out = self.replies(x, s)
        types = [t for d in out for t, _, _ in dtls_handshake(d)]
        self.assertEqual(types[:2], [2, 11], "no ServerHello and Certificate for the cookie")

    @unittest.skipUnless(LINUX, "spawnd stopped with SIGSTOP")
    @needs_dtls_cookie
    def test_hello_behind_a_later_fragment_in_one_batch(self):
        """spawnd passes a later fragment and the whole ClientHello of one client together: the ClientHello gets the cookie.

        The worker checked only the first datagram of the batch, and dropped the ClientHello behind it.
        """
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        rest = dtls_fragments(hello, (int.from_bytes(hello[14:17], "big") // 2,))[1]
        s = self.client()
        sigstop(self.daemon.pid)
        try:
            s.send(rest)
            s.send(hello)
        finally:
            os.kill(self.daemon.pid, signal.SIGCONT)
        out, deadline = [], time.monotonic() + 2.5
        while (left := deadline - time.monotonic()) > 0 and select.select([s], [], [], left)[0]:
            out.append(s.recv(65535))
        self.assertEqual([(len(r), r[13]) for r in out], [(60, 3)], "not one HelloVerifyRequest")

    @unittest.skipUnless(LINUX, "the worker stopped with SIGSTOP")
    @needs_udp_diag
    @needs_wchan
    @needs_dtls_cookie
    def test_hello_on_the_socket_behind_a_later_fragment(self):
        """spawnd passes a later fragment, and the whole ClientHello waits on the socket of the client: the cookie comes.

        The worker dropped the fragment and closed the socket of the client without a read of it. With one more later
        fragment on the socket before the ClientHello, it read only that fragment.
        """
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        rest = dtls_fragments(hello, (int.from_bytes(hello[14:17], "big") // 2,))[1]
        for name, on_socket in (("ClientHello", [hello]), ("fragment and ClientHello", [rest, hello])):
            with self.subTest(name):
                s = self.client()
                me = s.getsockname()
                workers = list(self.daemon.workers())
                try:
                    for pid in workers:     # after a failed stop, "finally" resumes the workers before it
                        sigstop(pid)
                    s.send(rest)
                    deadline = time.monotonic() + 5
                    while me not in [r for r, _ in udp_sockets(self.daemon.address, self.daemon.ports["dtls"])]:
                        self.assertLess(time.monotonic(), deadline, "spawnd made no socket for the client")
                        time.sleep(0.02)
                    # spawnd reads the new socket after connect(): it must wait again before the datagrams come
                    while not (proc_stat(self.daemon.pid)[0] == "S" and wchan(self.daemon.pid) != "0"):
                        self.assertLess(time.monotonic(), deadline, "spawnd did not wait again")
                        time.sleep(0.01)
                    for d in on_socket:
                        s.send(d)
                finally:
                    for pid in workers:
                        resume(pid)
                out, deadline = [], time.monotonic() + 2.5
                while (left := deadline - time.monotonic()) > 0 and select.select([s], [], [], left)[0]:
                    out.append(s.recv(65535))
                self.assertEqual([(len(r), r[13]) for r in out], [(60, 3)], "not one HelloVerifyRequest")

    @needs_dtls_cookie
    def test_hello_with_the_cookie_in_fragments(self):
        """A ClientHello that fits in one datagram, then the ClientHello with the cookie in two: the ServerHello.

        The cookie makes the second ClientHello 32 bytes longer. DTLSv1_listen() takes its first fragment, if the
        cookie is in it, and OpenSSL puts the fragments together.
        """
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        with self.client() as s:
            (hvr,) = self.replies(hello, s)
            second = dtls_with_cookie(hello, dtls_hvr_cookie(hvr))
            first, rest = dtls_fragments(second, (int.from_bytes(second[14:17], "big") // 2,))
            self.assertEqual(self.replies(first, s, wait=0.5), [], "a reply before the ClientHello is complete")
            out = self.replies(rest, s)
        types = [t for d in out for t, _, _ in dtls_handshake(d)]
        self.assertEqual(types[:2], [2, 11], "no ServerHello and Certificate for the cookie")

    def test_dtls12_listener_and_a_client_of_dtls12_and_dtls13(self):
        """"tls = DTLSv1.2" and "-dtls": the handshake is DTLS 1.2, with one ClientHello datagram and with two.

        OpenSSL took DTLS 1.3 from the second ClientHello (an alert after the cookie, or DTLS 1.3 and no reply to
        the request), because the SSL object had no highest version.
        """
        self.needs_dtls13()
        d = self.start_daemon(self.CONFIG, listen={"dtls": "protocol = UDP tls = DTLSv1.2 aaa.protocol = radius.dtls"},
                              udp=self.UDP)
        for name, options in (("one datagram", ["-mtu", "4000"]), ("two datagrams", ["-mtu", "1500", "-groups", MLKEM_GROUPS])):
            with self.subTest(name):
                if "-groups" in options:
                    self.needs_mlkem()
                code, seen = self.login("-dtls", options, d=d)
                self.assertEqual(code, "Access-Accept", d.stderr_tail())
                # the first ClientHello (message sequence 0) is in fragments: the path of SSL_OP_COOKIE_EXCHANGE
                offsets = {off for from_server, x in seen if not from_server for t, seq, off in dtls_handshake(x)
                           if t == 1 and not seq}
                self.assertEqual(max(offsets) > 0, name == "two datagrams", offsets)
                # the Access-Accept in a DTLS 1.2 record: DTLS 1.3 has a unified header (RFC 9147 4)
                self.assertTrue(any(x[0] == 23 and x[1:3] == b"\xfe\xfd" for from_server, x in seen if from_server),
                                "no application data of DTLS 1.2")

    def test_dtls13_only_client_in_two_datagrams_on_a_dtls12_listener(self):
        """"tls = DTLSv1.2" and a first ClientHello of DTLS 1.3 only in two datagrams: the HelloVerifyRequest, as the manual says.

        No version check before the fragments are together: the worker sends the HelloVerifyRequest for the first
        fragment, and the client ends.
        """
        self.needs_dtls13()
        self.needs_mlkem()
        d = self.start_daemon(self.CONFIG, listen={"dtls": "protocol = UDP tls = DTLSv1.2 aaa.protocol = radius.dtls"},
                              udp=self.UDP)
        code, seen = self.login("-dtls1_3", ["-mtu", "1280", "-groups", MLKEM_GROUPS], d=d)
        self.assertNotEqual(code, "Access-Accept")
        offsets = {off for from_server, x in seen if not from_server for t, seq, off in dtls_handshake(x) if t == 1 and not seq}
        self.assertGreater(max(offsets), 0, "the first ClientHello is not in fragments")
        self.assertEqual([(x[0], x[13]) for from_server, x in seen if from_server], [(22, 3)], "not one HelloVerifyRequest")

    @needs_dtls_cookie
    def test_dtls13_with_sni_required(self):
        """"tls sni required = yes": the HelloRetryRequest comes after the servername callback, also with fragments.

        The callback gave the handshake the TLS SSL_CTX of the realm, which has no DTLS cookie callbacks.
        """
        self.needs_dtls13()
        d = self.start_daemon(self.CONFIG + "\ttls sni required = yes\n\ttls sni = localhost\n", listen=self.LISTEN,
                              udp=self.UDP)
        for name, options in (("one datagram", ["-groups", "X25519"]), ("two datagrams", ["-mtu", "1280", "-groups", MLKEM_GROUPS])):
            with self.subTest(name):
                if MLKEM_GROUPS in options:
                    self.needs_mlkem()
                code, seen = self.login("-dtls1_3", options + ["-servername", "localhost"], d=d)
                self.assertEqual(code, "Access-Accept", d.stderr_tail())
                if name == "two datagrams":
                    self.assertCookieFirst(seen)
                else:
                    first = next((x for from_server, x in seen if from_server), b"")
                    self.assertTrue(cookie_request(first), "the first reply is not the cookie: %s" % first[:32].hex())

    @unittest.skipUnless(LINUX, "the user count of spawnd from its process title")
    @needs_dtls_cookie
    def test_fragment_after_the_start_of_a_hello_gets_nothing(self):
        """Only the fragment at offset 0 starts a handshake: a later fragment alone gets no reply and no user."""
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_2")
        _, rest = dtls_fragments(hello, (int.from_bytes(hello[14:17], "big") // 2,))
        before = self.daemon.users()
        self.assertEqual(self.replies(rest, self.client()), [])
        self.assertNoNewUser(before)

    @needs_dtls_cookie
    def test_dtls13_hello_in_fragments_gets_only_the_hello_retry_request(self):
        """Without the second ClientHello, the daemon sends the HelloRetryRequest and nothing more.

        A handshake that waits for its cookie has no DTLS timer in the worker: the client sends its ClientHello again.
        """
        self.needs_dtls13()
        self.needs_mlkem()
        # a large key share: the HelloRetryRequest is fewer bytes than the ClientHello
        hello = dtls_first_hello(self.ca.cert, self.certs["certnas"], "-dtls1_3", options=["-mtu", "1500", "-groups", MLKEM_GROUPS])
        self.assertEqual(hello[14:17], hello[22:25], "ClientHello in fragments")
        first, rest = dtls_fragments(hello, (int.from_bytes(hello[14:17], "big") // 2,))
        with self.client() as s:
            self.assertEqual(self.replies(first, s, wait=0.5), [])
            out = self.replies(rest, s, wait=3.5)     # the first timer of OpenSSL is 1 s
        self.assertEqual(len(out), 1, "not one HelloRetryRequest: %s" % [d[:32].hex() for d in out])
        self.assertEqual((cookie_request(out[0]), out[0][13]), (True, 2), out[0][:32].hex())
        self.assertEqual(int.from_bytes(out[0][11:13], "big"), len(out[0]) - 13, "one record in the datagram")
        self.assertLessEqual(len(out[0]), len(first) + len(rest))


class DtlsHandshakeTimer(TlsTestCase):
    """The DTLS timer of the worker during the handshake."""

    UDP = True
    LISTEN = RadiusOverDtls.LISTEN
    BODY = None

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available():
            raise unittest.SkipTest("openssl s_client has no DTLS")
        super().setUpClass()

    def silent_peer(self, d):
        """A connected socket that sent one ClientHello of s_client to the daemon d, with the cookie if d asks for it.

        Returns the socket, the datagrams after the ClientHello with the cookie, and whether d asked for a cookie.
        """
        capture = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(capture.close)
        capture.bind(("127.0.0.1", 0))
        capture.settimeout(10)
        # -mtu: one datagram also where OpenSSL cannot get the MTU of the loopback interface
        client = tls.DtlsSocket(capture.getsockname(), self.ca.cert, self.certs["certnas"], options=["-mtu", "1500"])
        self.addCleanup(client.close)
        hello = capture.recv(65536)
        client.close()
        self.assertEqual(hello[14:17], hello[22:25], "ClientHello in fragments")
        silent = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(silent.close)
        silent.connect((d.address, d.ports["dtls"]))
        silent.send(hello)
        self.assertEqual(select.select([silent], [], [], 10)[0], [silent], "no reply to the ClientHello")
        first = silent.recv(65536)
        if "dtls-cookie" not in features():
            self.assertEqual((first[0], first[13]), (22, 2), "no ServerHello: %s" % first[:32].hex())
            return silent, [first], False
        self.assertEqual((len(first), first[13]), (60, 3), "no HelloVerifyRequest: %s" % first[:32].hex())
        for _ in range(2):      # the worker closes the socket after the HelloVerifyRequest: a datagram on it is lost
            silent.send(dtls_with_cookie(hello, dtls_hvr_cookie(first)))
            if select.select([silent], [], [], 2)[0]:
                return silent, [silent.recv(65536)], True
        self.fail("no server flight after the ClientHello with the cookie")

    def receive(self, sock, seconds, datagrams, until=None):
        """Add the datagrams of sock to datagrams for seconds, or until until(datagrams) is true."""
        end = time.monotonic() + seconds
        while time.monotonic() < end and not (until and until(datagrams)):
            if select.select([sock], [], [], max(0, end - time.monotonic()))[0]:
                datagrams.append(sock.recv(65536))

    @needs_udp_diag
    def test_verified_peer_that_never_answers_ends_at_the_udp_idle_time(self):
        """The timer of a verified peer does not keep the context after "stateless timeout": no flight after it."""
        d = self.start_daemon("\tstateless timeout = 2\n" + RadiusOverDtls.BODY % self.paths, udp=True, listen=self.LISTEN)
        silent, datagrams, verified = self.silent_peer(d)
        if not verified:
            self.skipTest("no cookie exchange (BoringSSL)")
        self.receive(silent, 10, datagrams, until=server_hellos)
        self.assertTrue(datagrams, "no server flight")
        self.receive(silent, 8, datagrams)      # 1, 3 and 7 s after the first flight without the idle check
        self.assertEqual(server_hellos(datagrams), 2, "flights")
        me = silent.getsockname()
        self.assertNotIn(me, [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"])], "the socket is still open")

    def test_peer_that_never_answers_gets_the_flight_twice(self):
        """The address of the peer is not verified (no cookie exchange): one flight again when the timer expires, not more.

        Without the limit, OpenSSL sent its flight again after 1, 3, 7 and
        15 s, until the UDP idle time ended the context. After the cookie,
        the address is verified, and the flight goes again after 1 and 3 s
        without a new datagram of the peer (RFC 9147 5.8).
        """
        d = self.start_daemon(RadiusOverDtls.BODY % self.paths, udp=True, listen=self.LISTEN)
        silent, datagrams, verified = self.silent_peer(d)
        self.receive(silent, 10, datagrams, until=server_hellos)
        self.assertTrue(datagrams, "no server flight")
        self.receive(silent, 5, datagrams)      # 1 s and 3 s after the first flight without the limit
        self.assertEqual(server_hellos(datagrams), 3 if verified else 2, "flights")

    def test_datagram_after_the_timer_gets_one_flight(self):
        """After its timer, OpenSSL sends the flight again for the datagram itself: the worker timer adds none."""
        d = self.start_daemon(RadiusOverDtls.BODY % self.paths, udp=True, listen=self.LISTEN)
        silent, datagrams, verified = self.silent_peer(d)
        if verified:
            self.skipTest("the limit is only for a peer without the cookie exchange (BoringSSL)")
        # the first flight, and the one of the worker timer after 1 s
        self.receive(silent, 10, datagrams, until=lambda d: server_hellos(d) >= 2)
        self.assertEqual(server_hellos(datagrams), 2, "flights")
        time.sleep(2.5)     # the OpenSSL timer expired 2 s after the second flight
        silent.send(b"\x16\xfe\xfd" + bytes(20))
        self.receive(silent, 6, datagrams)      # the worker timer would expire 4 s later
        self.assertEqual(server_hellos(datagrams), 3, "flights")

    @unittest.skipUnless(LINUX, "the worker from /proc")
    def test_datagram_at_the_timer_gets_one_flight(self):
        """A datagram and the first worker timer at the same time: OpenSSL sends the flight for the datagram, the timer adds none.

        The worker is stopped over the first timer of 1 s, so that it reads
        the datagram after the OpenSSL timer expired, and before its own
        timer event runs. Also for a datagram of 0 bytes.
        """
        for payload in (b"\x16\xfe\xfd" + bytes(20), b""):
            with self.subTest(length=len(payload)):
                d = self.start_daemon(RadiusOverDtls.BODY % self.paths, udp=True, listen=self.LISTEN)
                (worker,) = d.workers()
                silent, datagrams, verified = self.silent_peer(d)
                if verified:
                    self.skipTest("the limit is only for a peer without the cookie exchange (BoringSSL)")
                self.receive(silent, 10, datagrams, until=server_hellos)
                time.sleep(0.2)     # SSL_accept() starts the OpenSSL timer after it sent the flight
                sigstop(worker)
                try:
                    self.receive(silent, 0.1, datagrams)
                    if server_hellos(datagrams) != 1:
                        self.skipTest("the worker timer ran before the worker stopped")
                    time.sleep(1.0)
                    silent.send(payload)
                    time.sleep(0.05)
                finally:
                    os.kill(worker, signal.SIGCONT)
                self.receive(silent, 5, datagrams)      # the worker timer would expire 2 s later
                self.assertEqual(server_hellos(datagrams), 2, "flights")

    @unittest.skipUnless(LINUX, "the worker from /proc")
    @needs_epoll
    def test_evicted_context_in_the_handshake_ends(self):
        """users_inc() queues cleanup() of the least recently used context: the DTLS timer must not go above it.

        The worker is stopped while a new connection and a datagram for the
        context in the DTLS handshake come in, so that it handles both in one
        batch: first the eviction, then the datagram. epoll reports the
        sockets in the order their data came in; poll() reports the socket of
        the context first, so the datagram would come before the eviction.
        """
        if not shutil.which("ss"):
            self.skipTest("no ss (iproute2) to see the queue of the worker")
        with mock.patch.dict(os.environ, IO_POLL_MECHANISM="4"):
            d = self.start_daemon(RadiusOverDtls.BODY % self.paths + "\tlast-recently-used limit = 1\n", udp=True,
                                  listen=self.LISTEN)
        from_server = []

        def drop(data, server):
            if server:
                from_server.append(data)
                return False
            return server_hellos(from_server) > 0      # the handshake waits for the client flight

        relay = LossyRelay((d.address, d.ports["dtls"]), drop)
        self.addCleanup(relay.close)
        (worker,) = d.workers()
        start = time.monotonic()    # the server flight and its DTLS timer come later
        self.addCleanup(tls.DtlsSocket(("127.0.0.1", relay.port), self.ca.cert, self.certs["certnas"]).close)
        deadline = time.monotonic() + 10
        while not server_hellos(from_server) and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertTrue(server_hellos(from_server), "no server flight")
        time.sleep(0.1)     # SSL_accept() starts the OpenSSL timer after it sent the flight
        sigstop(worker)
        try:
            c = self.connect(daemon=d)
            deadline = time.monotonic() + 5
            while not unix_receive_queue(worker) and time.monotonic() < deadline:
                time.sleep(0.01)
            self.assertTrue(unix_receive_queue(worker), "spawnd did not pass the connection to the worker")
            relay.back.send(b"\x16\xfe\xfd" + bytes(20))
            time.sleep(0.05)
            count = server_hellos(from_server)
        finally:
            os.kill(worker, signal.SIGCONT)
        self.assertTrue(c.pap("alice", "alicepw").ok)    # the worker handled the batch
        if time.monotonic() - start > 0.9:
            # OpenSSL itself sends the flight again when the datagram comes in after its timer
            self.skipTest("the worker handled the datagram after the DTLS timer")
        self.assertEqual(count, 1, "flights before the eviction")
        time.sleep(2.5)     # the DTLS timer expires 1 s after the server flight
        self.assertEqual(server_hellos(from_server), 1, "the evicted context sends its flight again")


class TlsAlpnKeyword(unittest.TestCase):
    """"tls alpn" with an empty protocol name is a parse error: alpn_cb() would not find radius/1.1 behind it."""

    def parse(self, alpn):
        if "openssl" not in features():
            self.skipTest("tac_plus-ng built without OpenSSL")
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "alpn.cfg")
            with open(path, "w") as f:
                f.write('id = spawnd { listen = { port = 4949 } }\nid = tac_plus-ng { tls alpn = "%s" }\n' % alpn)
            return parse_only(path)

    def test_empty_names_are_a_parse_error(self):
        for alpn in (",radius/1.1", "radius/1.1,", "radius/1.0,,radius/1.1", ""):
            with self.subTest(alpn=alpn):
                code, out = self.parse(alpn)
                self.assertGreater(code, 0, out)
                self.assertIn("TLS ALPN is malformed", out)

    def test_list_parses(self):
        code, out = self.parse("radius/1.1,radius/1.0")
        self.assertEqual(code, 0, out)

    def test_nul_escape_is_a_parse_error(self):
        """Before, the list ended at the NUL: "radius/1.1\\000,," was a valid radius/1.1-only list."""
        for alpn in (r"radius/1.1\000,,", r"radius/1.1\0,radius/1.0", r"radius/1.1\00", "radius/1.1\x00,,", "radius/1.1\\\x00,radius/1.0"):
            with self.subTest(alpn=alpn):
                code, out = self.parse(alpn)
                self.assertGreater(code, 0, out)
                self.assertIn("The configuration cannot contain a NUL byte", out)


class DtlsVersionKeywords(unittest.TestCase):
    """spawnd "tls = DTLSv1.0" is a parse error; DTLSv1.2 is the oldest DTLS version."""

    def parse(self, versions):
        if "openssl" not in features():
            self.skipTest("tac_plus-ng built without OpenSSL")
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "dtls.cfg")
            with open(path, "w") as f:
                f.write("id = spawnd { listen = { port = 4949 protocol = UDP tls = %s } }\nid = tac_plus-ng { }\n"
                        % versions)
            return parse_only(path)

    def test_dtls10_is_a_parse_error(self):
        code, out = self.parse("DTLSv1.0")
        self.assertGreater(code, 0, out)
        self.assertIn("'DTLSv1.0'", out)

    def test_dtls12_parses(self):
        code, out = self.parse("DTLSv1.2")
        self.assertEqual(code, 0, out)


@unittest.skipUnless(LINUX, "CPU time from /proc")
class PeerCloses(TlsTestCase):
    """PR 201, 203, 204: a connection the peer closed in the middle of a packet kept the worker busy.

    recv_inject() took the 0 of recv() at EOF for data, so the worker read
    the closed socket again and again (CPU, CLOSE_WAIT). Rewritten in
    9f1167f/866f730 instead of the PRs. For every transport: send a part
    of a packet, close, and the worker must stay idle; the socket check
    after the test sees whether it closed its end.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + DEVICES.replace("key = ipkey", "key = ipkey\n\t\tradius.key = radsecret") + RADSEC

    def idle_after(self, close):
        (worker,) = self.daemon.workers()
        close()
        time.sleep(0.2)
        before = cpu_seconds(worker)
        time.sleep(1.5)
        self.assertLess(cpu_seconds(worker) - before, 0.5, "the worker is busy after the peer closed")

    def half(self, data):
        return data[:len(data) // 2]

    def test_peer_closes_plain_tacacs(self):
        c = self.connect()
        c.send_raw(self.half(tacacs.Packet.authen_start(user="alice").encode("tactest")))
        self.idle_after(c.close)

    def test_peer_closes_during_the_tls_handshake(self):
        s = socket.create_connection((self.daemon.address, self.daemon.ports["tls"]), timeout=5)
        self.addCleanup(s.close)
        # the beginning of a TLS record with a ClientHello
        s.sendall(bytes([0x16, 0x03, 0x01, 0x02, 0x00, 0x01, 0x00, 0x01, 0xfc, 0x03, 0x03]))
        self.idle_after(s.close)

    def test_peer_closes_tacacs_over_tls(self):
        c = self.connect_tls()
        c.send_raw(self.half(tacacs.Packet.authen_start(user="alice").encode("")))
        self.idle_after(c.close)

    def test_peer_closes_radius_over_tls(self):
        c = self.radius("radsec", listener="tls", tls=self.context("certnas"))
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[(radius.USER_NAME, b"alice")])
        c.send_raw(self.half(req.encode("radsec", message_authenticator=True)))
        self.idle_after(c.close)

    @needs_loopback_net
    def test_peer_closes_radius_over_tcp(self):
        c = self.radius("radsecret", tcp=True, source="127.0.0.9")
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[(radius.USER_NAME, b"alice")])
        c.send_raw(self.half(req.encode("radsecret", message_authenticator=True)))
        self.idle_after(c.close)


@needs_loopback_net
class PeerCertSanValidation(TlsTestCase):
    """tls.peer.cert.san.validation = yes: an IP address SAN selects a device only if it is the peer's address.

    The address SAN was compared with the peer address over its own
    length, 4 bytes for IPv4, but both are kept as IPv4-mapped IPv6
    addresses, whose first 4 bytes are zero: every IPv4 SAN passed, and a
    certificate naming another device's address selected that device.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + """
	device checked {
		address = 127.0.0.9
		key = checkedkey
		tls.peer.cert.san.validation = yes
	}
	device xr {
		address = 127.0.0.65
		key = xrkey
	}
""" + policy(("checked", "xr", "localhost"))
    CLIENTS = {
        "xr_address": ("/CN=nothing.tactest.invalid", "IP:127.0.0.65"),
        "own_address": ("/CN=nothing.tactest.invalid", "IP:127.0.0.9"),
    }

    def device(self, client, source):
        return self.device_and_transport(self.connect_tls(client, source=source))["tactest-device"]

    def test_ip_san_of_another_device_is_ignored(self):
        self.assertEqual(self.device("xr_address", "127.0.0.9"), "checked")

    def test_ip_san_of_the_peer_is_used(self):
        self.assertEqual(self.device("own_address", "127.0.0.9"), "checked")

    def test_by_default_the_ip_san_of_another_device_selects_nothing(self):
        """Without "tls.peer.cert.san.validation = yes" the daemon skips IP address SANs: localhost (127.0.0.0/8) answers."""
        self.assertEqual(self.device("xr_address", "127.0.0.10"), "localhost")


class PeerCertSanCnValidationOfRealm(TlsTestCase):
    """tls.peer.cert.san.validation and tls.peer.cert.cn.validation at realm level, inherited by the devices and child realms.

    The realm parser did not take the two keywords, so a realm-level
    setting failed to parse, and only a device could set them.
    """

    LISTEN = {"tls": "tls = yes", "child": "tls = yes realm = child"}
    REALM = """
	tls.peer.cert.san.validation = yes
	tls.peer.cert.cn.validation = yes
	device certnas.tactest { }
	device ipnas {
		address = 127.0.0.9
		key = ipkey
	}
	realm child {
		device childcert.tactest { welcome banner = "childcert\\n" }
		device childip {
			address = 127.0.0.11
			key = childkey
			welcome banner = "childip\\n"
		}
	}
"""
    BODY = TLS_REALM + REALM + policy(("certnas.tactest", "ipnas", "localhost"))
    CLIENTS = {
        "san": ("/CN=certnas.tactest", "IP:127.0.0.9"),
        "childsan": ("/CN=childcert.tactest", "IP:127.0.0.11"),
        "cnaddress": "/CN=127.0.0.9",
    }
    DEBUG_PACKET = 1 << 5

    def device(self, client, source, listener="tls"):
        return self.device_and_transport(self.connect_tls(client, listener=listener, source=source))["tactest-device"]

    @needs_loopback_net
    def test_ip_san_of_the_peer_selects_the_device(self):
        """The validated IP address SAN (priority 8) wins over the CN."""
        self.assertEqual(self.device("san", "127.0.0.9"), "ipnas")

    @needs_loopback_net
    def test_child_realm_inherits_the_san_validation(self):
        """The welcome banner names the device: the profile of the parent realm can't name a device of the child."""
        s = self.connect_tls("childsan", listener="child", source="127.0.0.11").session()
        r = s.start(user="", authen_type=tacacs.AUTHEN_TYPE_ASCII)
        self.assertEqual((r.status_name, r.server_msg), ("GETUSER", "childip\nUsername: "), r)

    @needs_loopback_net
    def test_cn_address_of_the_peer_is_validated(self):
        d = self.start_daemon(self.BODY % self.paths, listen=self.LISTEN, debug=self.DEBUG_PACKET)
        self.assertEqual(self.device_and_transport(
            self.connect_tls("cnaddress", daemon=d, source="127.0.0.9"))["tactest-device"], "ipnas")
        with open(d.stderr_path) as log:
            self.assertIn("Cert CN IP address validated.", log.read())


@needs_loopback_net
class PeerCertDnSelectsDevice(TlsTestCase):
    """The subject DN and a directory name SAN select the device with that name.

    The parser keeps a device name with "=" in lower case, but the DN of
    the certificate came with upper case keys ("/O=..."): no device name
    matched, and the device of the peer address answered.

    A DNS SAN without a device after a directory name SAN with one gave
    the DNS priority to the earlier match: a later, longer directory name
    SAN was not examined.

    X509_NAME_oneline() into a 512 byte buffer drops the fields that do
    not fit: a long DN lost its last fields, and the rest gave names that
    are not in the DN.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + """
	device "/o=tactest/cn=dndev" {
	}
	device "/cn=dnfirst/o=tactest" {
	}
	device "/o=order" {
	}
	device "/o=order/cn=branch" {
	}
	device "/ou=branch" {
	}
	device "/ou=branch/o=exampleorganization" {
	}
	user alice {
		password login = clear alicepw
	}
	profile shell {
		script {
			if (service == shell) {
				if (device.name == "/o=tactest/cn=dndev") set tactest-device = dndev
				if (device.name == "/cn=dnfirst/o=tactest") set tactest-device = dnfirst
				if (device.name == "/o=order") set tactest-device = order
				if (device.name == "/o=order/cn=branch") set tactest-device = branch
				if (device.name == "/ou=branch") set tactest-device = oubranch
				if (device.name == "/ou=branch/o=exampleorganization") set tactest-device = branchorg
				if (device.name == localhost) set tactest-device = localhost
				permit
			}
		}
	}
	ruleset {
		rule { script { profile = shell permit } }
	}
"""
    CLIENTS = {
        "subject": "/O=tactest/CN=dndev",
        "subject_mixed_case": "/O=TacTest/CN=DnDev",
        "cn_first": "/CN=dnfirst/O=tactest",
        "dir_san": ("/CN=nothing.tactest.invalid", "dirName:dir_dn\n[dir_dn]\nO = tactest\nCN = dndev"),
        "dir_san_order": ("/CN=nothing.tactest.invalid", "dirName:d1, DNS:nothing.tactest.invalid, dirName:d2\n"
                          "[d1]\nO = order\n[d2]\nO = order\nCN = branch"),
        # 516 bytes: the last field is past a 512 byte buffer
        "long": "/CN=edge" + "".join("/OU=%s" % (c * 64) for c in "abcdefg") + "/OU=branch/O=ExampleOrganization",
    }

    def test_dn_selects_the_device(self):
        for client, label in (("subject", "dndev"), ("subject_mixed_case", "dndev"), ("cn_first", "dnfirst"),
                              ("dir_san", "dndev"), ("dir_san_order", "branch"), ("long", "branchorg")):
            with self.subTest(client):
                self.assertEqual(self.device_and_transport(self.connect_tls(client, source="127.0.0.9")),
                                 {"tactest-device": label})


@needs_loopback_net
class PeerCertNameValidation(TlsTestCase):
    """tls.peer.cert.name.validation: a certificate name selects a device only if the device covers the peer address.

    A DNS SAN, a directory name SAN, the subject DN or the CN as a name
    selected a device from any peer address. The option (default yes)
    lets a name select a device only if the device has no address, or
    one of its addresses covers the peer address; a device without an
    address of its own takes the addresses of its parent. Else the
    selection continues and ends at the device of the peer address.

    The named devices cover the peer with a prefix that also holds a
    more specific device: the device of the peer address is not the one
    the name selects, so the address fall-back can't give the result.
    """

    LISTEN = {"tls": "tls = yes"}
    DEVICES = """
	aggregate device = 127.0.0.96/28
	device a {
		address = 127.0.0.9
	}
	device b.tactest {
		address = 127.0.0.64/30
	}
	device inner {
		address = 127.0.0.65
	}
	device "/o=tactest/cn=dnb" {
		address = 127.0.0.68/30
	}
	device inner2 {
		address = 127.0.0.69
	}
	device "/o=order" {
	}
	device "/o=order/cn=branch" {
	}
	device noaddr.tactest {
	}
	device site {
		address = 127.0.0.80/29
		device child.tactest {
		}
	}
	device r1.site2.tactest {
		address = 127.0.0.72/30
	}
	device inner3 {
		address = 127.0.0.73
	}
	device site2.tactest {
	}
	device agg {
		address = 127.0.0.96
		device aggchild.tactest {
		}
	}
"""
    LABELS = {"a": "a", "b.tactest": "b", "inner": "inner", "/o=tactest/cn=dnb": "dnb", "inner2": "inner2",
              "/o=order": "order", "/o=order/cn=branch": "branch", "noaddr.tactest": "noaddr", "site": "site",
              "child.tactest": "child", "r1.site2.tactest": "r1", "inner3": "inner3", "site2.tactest": "site2",
              "agg": "agg", "aggchild.tactest": "aggchild", "localhost": "localhost"}
    POLICY = """
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile shell {
		script {
			if (service == shell) {
%s				permit
			}
		}
	}
	ruleset {
		rule { script { profile = shell permit } }
	}
""" % "".join('\t\t\t\tif (device.name == "%s") set tactest-device = %s\n' % n for n in LABELS.items())
    BODY = TLS_REALM + DEVICES + POLICY
    CLIENTS = {
        "cn": "/CN=b.tactest",
        "dns_san": ("/CN=nothing.tactest.invalid", "DNS:b.tactest"),
        "dir_san": ("/CN=nothing.tactest.invalid", "dirName:dir_b\n[dir_b]\nO = tactest\nCN = dnb"),
        "subject": "/O=tactest/CN=dnb",
        "noaddr": "/CN=noaddr.tactest",
        "child": "/CN=child.tactest",
        "r1": "/CN=r1.site2.tactest",
        "aggchild": "/CN=aggchild.tactest",
        "dir_san_order": ("/CN=nothing.tactest.invalid", "dirName:d1, DNS:b.tactest, dirName:d2\n"
                          "[d1]\nO = order\n[d2]\nO = order\nCN = branch"),
    }
    # name source: (client, label of the device the name selects, an address it covers that selects another device)
    SOURCES = {"cn": ("cn", "b", "127.0.0.65"), "dns_san": ("dns_san", "b", "127.0.0.65"),
               "dir_san": ("dir_san", "dnb", "127.0.0.69"), "subject": ("subject", "dnb", "127.0.0.69")}
    A = "127.0.0.9"

    def daemon_with(self, option):
        return self.start_daemon((TLS_REALM + "\ttls.peer.cert.name.validation = %s\n" % option + self.DEVICES
                                  + self.POLICY) % self.paths, listen=self.LISTEN)

    def device(self, client, source, daemon=None):
        c = self.connect_tls(client, source=source, daemon=daemon)
        r = c.author("alice", ["service=shell", "cmd="])
        self.assertTrue(r.ok, r)
        return dict(a.split("=", 1) for a in r.args if a.startswith("tactest-")).get("tactest-device")

    def test_by_default_a_name_selects_no_device_of_another_address(self):
        """The default is yes: from an address of device a, a name of another device selects a."""
        for source, (client, _, _) in self.SOURCES.items():
            with self.subTest(source):
                self.assertEqual(self.device(client, self.A), "a")

    def test_no_lets_a_name_select_a_device_from_any_address(self):
        d = self.daemon_with("no")
        for source, (client, label, _) in self.SOURCES.items():
            with self.subTest(source):
                self.assertEqual(self.device(client, self.A, daemon=d), label)

    def test_yes_lets_a_name_select_no_device_of_another_address(self):
        d = self.daemon_with("yes")
        for source, (client, _, _) in self.SOURCES.items():
            with self.subTest(source):
                self.assertEqual(self.device(client, self.A, daemon=d), "a")

    def test_name_selects_a_device_that_covers_the_peer_address(self):
        d = self.daemon_with("yes")
        for source, (client, label, address) in self.SOURCES.items():
            with self.subTest(source):
                self.assertEqual(self.device(client, address, daemon=d), label)

    def test_name_selects_a_device_without_an_address(self):
        self.assertEqual(self.device("noaddr", self.A), "noaddr")

    def test_child_device_takes_the_addresses_of_its_parent(self):
        self.assertEqual(self.device("child", self.A), "a")
        self.assertEqual(self.device("child", "127.0.0.81"), "child")

    def test_shorter_name_is_the_next_candidate(self):
        """r1.site2.tactest has another address; site2.tactest has none, so it is the next candidate."""
        self.assertEqual(self.device("r1", self.A), "site2")
        self.assertEqual(self.device("r1", "127.0.0.73"), "r1")

    def test_name_that_is_not_used_keeps_the_next_directory_name_san(self):
        """DNS:b.tactest between two directory name SANs selects nothing from a; the longer directory name wins."""
        self.assertEqual(self.device("dir_san_order", self.A), "branch")

    def test_aggregate_of_the_realm_of_the_device_after_sni(self):
        """The SNI selects a realm with its own aggregate; the aggregate of the realm of agg still maps 127.0.0.100."""
        d = self.start_daemon((TLS_REALM + "\ttls sni required = yes\n\ttls sni = localhost\n" + self.DEVICES
                               + "\trealm child {\n\t\ttls sni = child.tactest\n"
                               + "\t\taggregate device = 127.0.0.128/28\n\t}\n" + self.POLICY) % self.paths,
                              listen=self.LISTEN)
        ctx = self.context("aggchild")
        ctx.check_hostname = False
        c = self.connect(daemon=d, listener="tls", tls=ctx, server_hostname="child.tactest", source="127.0.0.100",
                         timeout=10.0)
        r = c.author("alice", ["service=shell", "cmd="])
        self.assertTrue(r.ok, r)
        self.assertIn("tactest-device=aggchild", r.args)

    def test_aggregate_maps_the_peer_address_first(self):
        """As for the device of the peer address, 127.0.0.100 is 127.0.0.96 (aggregate device = 127.0.0.96/28)."""
        self.assertEqual(self.device("aggchild", "127.0.0.100"), "aggchild")
        self.assertEqual(self.device("aggchild", self.A), "a")


class PeerCertValidationOfChildRealm(TlsTestCase):
    """tls.peer.cert.validation: a child realm without the setting takes the value of its parent realm.

    complete_realm() copied the parent value only for a child value of
    "any": a child realm without the setting kept no value, and the
    daemon refused every client certificate for the devices of that
    realm. An explicit "any" in the child got the parent value instead.
    """

    LISTEN = {"child": "tls = yes realm = child", "child-any": "tls = yes realm = child-any"}
    BODY = TLS_REALM + POLICY + """
	realm child {
		device childnas.tactest {
			address = 127.0.0.11
			key = childkey
		}
	}
	realm open {
		tls.peer.cert.validation = none
		realm child-any {
			tls.peer.cert.validation = any
			device childlocal {
				address = 127.0.0.10
				key = childkey
			}
		}
	}
"""
    CLIENTS = {"childnas": "/CN=childnas.tactest"}

    @needs_loopback_net
    def test_child_realm_without_the_setting_takes_a_client_certificate(self):
        self.assertTrue(self.connect_tls("childnas", listener="child", source="127.0.0.11").pap("alice", "alicepw").ok)

    @needs_loopback_net
    def test_explicit_any_in_the_child_realm_needs_a_client_certificate(self):
        self.assertRefused(lambda: self.connect_tls(client=None, listener="child-any", source="127.0.0.10"))


class PeerCertIntermediateCa(TlsTestCase):
    """"tls ca-file": each CA in the file is a trust anchor, also an intermediate CA (the manual, "tls ca-file").

    The CAs: root -> a, root -> b (a sibling of a), a -> a2. Clients "a",
    "b" and "a2" have a certificate signed by that CA and send it with
    the CAs above it, but not the root; "certnas" sends only its
    certificate, signed by a. The handshake checks the chain
    (SSL_VERIFY_PEER), so the daemon refuses with a TLS alert; with TLS
    1.3 the client gets it at its first read. The client sends a request
    only after the CONN-START record of its connection: a write after the
    alert and the reset of the daemon fails. For validation cert and
    any, X509_verify_cert_post_handshake() checks an accepted chain
    again; it did not take X509_V_FLAG_PARTIAL_CHAIN of the handshake.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = None
    CLIENTS = {}
    CONNECTION_LOG = """
	log connection {
		destination = "$tmp/connection.log"
		connection format = "$${msgid}$${FS}$${peer.port}$${FS}$${tls.peer.cert.verify.code}"
	}
	connection log = connection
"""

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        a = cls.ca.issue("sub", "/O=tactest/CN=tactest sub", ca=True)
        b = cls.ca.issue("sibling", "/O=tactest/CN=tactest sibling", ca=True)
        a2 = cls.ca.issue("sub-sub", "/O=tactest/CN=tactest sub sub", ca=True, issuer=a)
        cls.certs["certnas"] = cls.ca.issue("certnas", "/CN=certnas.tactest", issuer=a)
        for name, cas in (("a", (a,)), ("b", (b,)), ("a2", (a2, a))):
            crt, key = cls.ca.issue(name, "/CN=certnas.tactest", issuer=cas[0])
            cls.certs[name] = (cls.bundle(name + "-chain.crt", [crt] + [ca[0] for ca in cas]), key)
        cls.ca_files = {"a": a[0], "root": cls.ca.cert, "root+a": cls.bundle("root-and-a.crt", [cls.ca.cert, a[0]])}

    @classmethod
    def bundle(cls, name, files):
        path = cls.ca.path(name)
        with open(path, "w") as out:
            for f in files:
                with open(f) as pem:
                    out.write(pem.read())
        return path

    def start(self, ca_file, validation, extra=""):
        body = tls_realm(cert=self.ca.server[0], key=self.ca.server[1], ca=self.ca_files[ca_file])
        body += "\ttls.peer.cert.validation = %s\n" % validation + extra + self.CONNECTION_LOG + POLICY
        return self.start_daemon(body, listen=self.LISTEN)

    def outcome(self, d, client):
        """"PASS", or (where the client saw the refusal, the TLS alert, ${tls.peer.cert.verify.code} of the CONN-REJECT)."""
        offset = d.log_end("connection")
        sock = socket.create_connection((d.address, d.ports["tls"]), timeout=10.0)
        self.addCleanup(sock.close)
        port = sock.getsockname()[1]    # before the handshake: after a reset, OpenBSD has no local address
        try:
            c = self.connect(daemon=d, sock=self.context(client).wrap_socket(sock, server_hostname="localhost"),
                             timeout=10.0)
        except ssl.SSLError as e:
            stage, alert = "handshake", e.reason
        else:
            if self.record(d, offset, port)[0] == "CONN-START":
                return c.pap("alice", "alicepw").status_name
            with self.assertRaises(tacacs.Closed) as cm:
                c.recv()
            stage, alert = "first read", getattr(cm.exception.__context__, "reason", None)
        msgid, verify_code = self.record(d, offset, port)
        self.assertEqual(msgid, "CONN-REJECT")
        return stage, alert, verify_code

    def record(self, d, offset, port):
        """(msgid, verify code) of the CONN-START or CONN-REJECT of the client port, from offset on."""
        deadline = time.monotonic() + 10.0
        while True:
            for line in complete_lines(d.read_log("connection", offset)).splitlines():
                head, peer_port, verify_code = line.split("\t")
                msgid = head.rsplit(" ", 1)[1]
                if msgid in ("CONN-START", "CONN-REJECT") and int(peer_port) == port:
                    return msgid, verify_code
            self.assertLess(time.monotonic(), deadline, "no CONN-START or CONN-REJECT of port %s" % port)
            select.select([], [], [], 0.02)

    def assertOutcomes(self, ca_file, expected, extra=""):
        for validation in ("cert", "any"):
            d = self.start(ca_file, validation, extra)
            for client, want in expected.items():
                with self.subTest(validation=validation, client=client):
                    self.assertEqual(self.outcome(d, client), want)

    def test_only_the_intermediate_ca(self):
        """Only a in the file: the daemon accepts the chains that end at a, not the chain from its sibling b."""
        self.assertOutcomes("a", {"certnas": "PASS", "a": "PASS", "a2": "PASS", "b": REFUSED_UNKNOWN_ISSUER})

    def test_root_ca(self):
        """The root in the file: the daemon accepts each chain to the root, from a and from b."""
        self.assertOutcomes("root", {"a": "PASS", "a2": "PASS", "b": "PASS"})

    def test_root_and_intermediate_ca(self):
        """The root next to a: the root accepts the chain from b too."""
        self.assertOutcomes("root+a", {"a": "PASS", "a2": "PASS", "b": "PASS"})

    def test_verify_depth_0_with_the_intermediate_ca(self):
        """Only a and "tls verify-depth = 0": a certificate that a signed, not one that a2 under a signed."""
        # b: OpenSSL stops at the depth limit before it looks for the issuer of b
        self.assertOutcomes("a", {"certnas": "PASS", "a": "PASS", "a2": REFUSED_CHAIN_TOO_LONG, "b": REFUSED_CHAIN_TOO_LONG},
                            "\ttls verify-depth = 0\n")

    def test_radius_tls12_refusal_is_a_handshake_failure(self):
        """RADIUS over TLS 1.2 with only a in the file: the client gets the alert during its handshake."""
        body = tls_realm(cert=self.ca.server[0], key=self.ca.server[1], ca=self.ca_files["a"]) + DEVICES + RADSEC
        d = self.start_daemon(body, listen={"tls": "tls = yes aaa.protocol = radius.tls"})

        def radsec12(client):
            return self.radius("radsec", daemon=d, listener="tls", tls=self.context(client, minimum=TLS12, maximum=TLS12))

        self.assertEqual(radsec12("a").access_request("alice", "alicepw").code_name, "Access-Accept")
        with self.assertRaises(ssl.SSLError) as cm:
            radsec12("b")   # the handshake, before a request
        self.assertEqual(cm.exception.reason, REFUSED_UNKNOWN_ISSUER[1], cm.exception)


# the refusals of PeerCertIntermediateCa: X509_V_ERR_UNABLE_TO_GET_ISSUER_CERT_LOCALLY and X509_V_ERR_CERT_CHAIN_TOO_LONG
REFUSED_UNKNOWN_ISSUER = ("first read", "TLSV1_ALERT_UNKNOWN_CA", "20")
REFUSED_CHAIN_TOO_LONG = ("first read", "TLSV1_ALERT_UNKNOWN_CA", "22")


TLS_PARSE = "id = spawnd { listen = { port = 4949 } }\nid = tac_plus-ng {\n%s}\n"


def parse_realm(ca, body, options=()):
    """tac_plus-ng -P of a configuration with body in its tac_plus-ng block: (exit code, output)."""
    path = ca.path("tls.cfg")
    with open(path, "w") as f:
        f.write(TLS_PARSE % body)
    return parse_only(path, options=options)


def tls_realm(**kw):
    """tls directives, e.g. tls_realm(cert="a.crt", key="a.key"); cert, key, chain, ca, passphrase."""
    names = dict(cert="cert-file", key="key-file", chain="cert-chain", ca="ca-file", passphrase="passphrase")
    return "".join('\ttls %s = "%s"\n' % (names[k], v) for k, v in kw.items())


class Pkcs11(TlsTestCase):
    """"pkcs11:" URIs in the tls directives, served by the test provider tactest/p11store.c.

    The test provider takes the place of pkcs11-provider (OPENSSL_MODULES).
    Its store serves "pkcs11:<path>" from a file, checks the PIN 1234, and
    is at its end right after its last object, as a token is. Skipped for a
    daemon without OpenSSL 3 or without a C compiler for the provider.
    """

    BODY = None

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        try:
            cls.setup_provider()
        except BaseException:
            cls.ca.remove()
            raise

    @classmethod
    def setup_provider(cls):
        out = subprocess.run([binary(), "-v"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout.decode()
        version = re.search(r"/OpenSSL (\d+)\.", out)
        if not version or int(version.group(1)) < 3:
            raise unittest.SkipTest("the daemon has no OpenSSL 3")
        cc = shlex.split(os.environ.get("CC", "")) or ["cc"]
        if not shutil.which(cc[0]):
            raise unittest.SkipTest("no C compiler %s for the test provider" % cc[0])
        p = subprocess.run(cc + ["-E", "-x", "c", "-"], input=b"#include <openssl/core_dispatch.h>\n",
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if p.returncode:
            raise unittest.SkipTest("no OpenSSL 3 core headers (openssl/core_dispatch.h) for %s" % " ".join(cc))
        p = subprocess.run(cc + ["-shared", "-fPIC", "-o", cls.ca.path("pkcs11.so"), os.path.join(TACTEST, "p11store.c")],
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode:
            raise AssertionError("%s does not compile tactest/p11store.c:\n%s" % (" ".join(cc), p.stdout.decode()))
        modules = os.environ.get("OPENSSL_MODULES")
        cls.addClassCleanup(lambda: os.environ.pop("OPENSSL_MODULES") if modules is None
                            else os.environ.update(OPENSSL_MODULES=modules))
        os.environ["OPENSSL_MODULES"] = cls.ca.dir
        code, out = cls.parse(cls.uri(cls.ca.server[0]), cls.uri(cls.ca.server[1]))
        if code:
            raise AssertionError("the PKCS#11 probe exited with %d:\n%s" % (code, out))

    @staticmethod
    def uri(path):
        return "pkcs11:" + path

    @classmethod
    def parse(cls, cert, key, options=(), **kw):
        kw.setdefault("passphrase", "1234")
        return parse_realm(cls.ca, tls_realm(cert=cert, key=key, **kw), options=options)

    def handshake(self, cert, key, client="certnas", **kw):
        kw.setdefault("passphrase", "1234")
        kw.setdefault("ca", self.ca.cert)
        d = self.start_daemon(tls_realm(cert=cert, key=key, **kw) + POLICY, listen={"tls": "tls = yes"})
        return self.connect_tls(client, daemon=d).pap("alice", "alicepw").ok

    def test_certificate_uri_that_does_not_open_is_a_configuration_error(self):
        """load_cert_from_token() (now load_chain_from_token()) went on with the NULL store of a failed OSSL_STORE_open()."""
        code, out = self.parse(self.uri(self.ca.path("no-such.crt")), self.uri(self.ca.server[1]))
        self.assertEqual(code, 78, out)
        self.assertIn("realm default: tls cert-file: OSSL_STORE_open() of the URI: ", out)    # the reason, not only "no certificate"
        self.assertNotIn("no-such.crt", out)

    def test_pin_for_the_tls_and_the_dtls_context(self):
        """ssl_init() erased the PIN after the key of the TLS context, and the DTLS context got an empty PIN."""
        code, out = self.parse(self.uri(self.ca.server[0]), self.uri(self.ca.server[1]))
        self.assertEqual(code, 0, out)

    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_psk_without_the_pin_of_a_certificate_uri(self):
        """ssl_init() also checked the PIN of a certificate URI for the PSK contexts, so the realm refused TLS-PSK too."""
        body = tls_realm(cert=self.uri(self.ca.server[0]), key=self.uri(self.ca.server[1]), ca=self.ca.cert) + PSK
        code, out = parse_realm(self.ca, body)
        self.assertEqual(code, 78, out)
        self.assertIn('needs the PIN in "tls passphrase"', out)
        d = self.start_daemon(body + policy(("psknas", "localhost")), listen={"tls": "tls = yes", "psk": "tls = yes tls psk = yes"})
        sock = tls.PskSocket((d.address, d.ports["psk"]), "psknas", PSK_KEY, timeout=10.0)
        self.assertTrue(self.connect(daemon=d, sock=sock, timeout=10.0).pap("alice", "alicepw").ok)
        self.assertRefused(lambda: self.connect_tls(daemon=d))

    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_psk_without_the_pkcs11_provider(self):
        """ssl_init() also loaded the "pkcs11" provider for the PSK contexts, so the realm refused TLS-PSK too."""
        empty = self.ca.path("no-modules")
        os.makedirs(empty, exist_ok=True)
        os.environ["OPENSSL_MODULES"] = empty      # setup_provider() restores it after the class
        body = tls_realm(cert=self.uri(self.ca.server[0]), key=self.uri(self.ca.server[1]), ca=self.ca.cert, passphrase="1234")
        try:
            d = self.start_daemon(body + PSK + policy(("psknas", "localhost")), listen={"tls": "tls = yes", "psk": "tls = yes tls psk = yes"})
        finally:
            os.environ["OPENSSL_MODULES"] = self.ca.dir
        sock = tls.PskSocket((d.address, d.ports["psk"]), "psknas", PSK_KEY, timeout=10.0)
        self.assertTrue(self.connect(daemon=d, sock=sock, timeout=10.0).pap("alice", "alicepw").ok)
        self.assertRefused(lambda: self.connect_tls(daemon=d))

    def test_wrong_pin_is_a_configuration_error(self):
        code, out = self.parse(self.uri(self.ca.server[0]), self.uri(self.ca.server[1]), passphrase="4321")
        self.assertEqual(code, 78, out)

    def test_certificate_uri_without_the_certificate_of_the_key_file(self):
        """"no certificate from the URI matches the key" did not name the key file."""
        other = self.ca.issue("other-uri-leaf", "/CN=other.tactest")
        code, out = self.parse(self.uri(other[0]), self.ca.server[1])
        self.assertEqual(code, 78, out)
        self.assertIn('tls cert-file: no certificate from the URI matches the key of tls key-file "%s"' % self.ca.server[1], out)

    def test_key_of_a_certificate_uri_without_a_key_file(self):
        """Without "tls key-file", the key comes from the "tls cert-file" URI; the message named "tls key-file"."""
        code, out = parse_realm(self.ca, tls_realm(cert=self.uri(self.ca.server[0]), passphrase="1234"))
        self.assertEqual(code, 78, out)
        self.assertIn("realm default: tls cert-file: key not found", out)
        self.assertNotIn("tls key-file", out)

    def test_wrong_pin_for_the_key_is_logged(self):
        """load_key_from_token() skipped the failed OSSL_STORE_load() and logged only "Key not found"."""
        code, out = self.parse(self.ca.server[0], self.uri(self.ca.server[1]), passphrase="4321", options=("-d", "2", "-D"))
        self.assertEqual(code, 78, out[-500:])
        self.assertIn("OSSL_STORE_load()", out)

    def test_key_after_unreadable_objects(self):
        """A failed OSSL_STORE_load() is logged once per key load, and the loop reads on: the next object can be the key."""
        bad_then_key = self.ca.path("bad-then-key.pem")
        bad = "-----BEGIN CERTIFICATE-----\n" + "A" * 64 + "\n-----END CERTIFICATE-----\n"
        with open(self.ca.server[1]) as key, open(bad_then_key, "w") as out:
            out.write(bad + bad + key.read())
        code, out = self.parse(self.ca.server[0], self.uri(bad_then_key), options=("-d", "2", "-D"))
        self.assertEqual(code, 0, out[-500:])
        self.assertEqual(out.count("OSSL_STORE_load()"), 2, out[-800:])     # the key of the TLS and of the DTLS context

    def unreadable_then(self, name, path):
        """A token file: two objects that do not decode, then the objects of path."""
        bad = "-----BEGIN CERTIFICATE-----\n" + "A" * 64 + "\n-----END CERTIFICATE-----\n"
        with open(path) as f, open(self.ca.path(name), "w") as out:
            out.write(bad + bad + f.read())
        return self.uri(self.ca.path(name))

    def test_certificate_after_unreadable_objects(self):
        """load_chain_from_token() stopped at an object that did not load, and logged no reason."""
        cert = self.unreadable_then("bad-then-cert.pem", self.ca.server[0])
        code, out = self.parse(cert, self.ca.server[1], options=("-d", "2", "-D"))
        self.assertEqual(code, 0, out[-500:])
        self.assertEqual(out.count("tls cert-file: OSSL_STORE_load()"), 2, out[-800:])    # the TLS and the DTLS context

    def test_ca_after_unreadable_objects(self):
        ca = self.unreadable_then("bad-then-ca.pem", self.ca.cert)
        code, out = self.parse(self.ca.server[0], self.ca.server[1], ca=ca, options=("-d", "2", "-D"))
        self.assertEqual(code, 0, out[-500:])
        self.assertEqual(out.count("tls ca-file: OSSL_STORE_load()"), 2, out[-800:])
        self.assertTrue(self.handshake(self.ca.server[0], self.ca.server[1], ca=ca))

    def test_error_of_an_object_after_the_ca_is_not_reported_for_the_key(self):
        """Only the first object that did not load was read off the OpenSSL queue, so the key error showed the reason of the second."""
        bad = "-----BEGIN CERTIFICATE-----\n" + "A" * 64 + "\n-----END CERTIFICATE-----\n"
        ca = self.ca.path("ca-then-bad.pem")
        with open(self.ca.cert) as f, open(ca, "w") as out:
            out.write(f.read() + bad + bad)
        code, out = parse_realm(self.ca, tls_realm(cert=self.ca.server[0], key="/nonexistent/server.key", ca=self.uri(ca),
                                                   passphrase="1234"))
        self.assertEqual(code, 78, out[-500:])
        line = [l for l in out.splitlines() if 'tls key-file "/nonexistent/server.key"' in l]
        self.assertEqual(len(line), 1, out[-800:])
        self.assertIn("No such file or directory", line[0])

    def test_ca_uri_with_the_same_certificate_twice(self):
        """X509_STORE_add_cert() returns 1 for a certificate that is already in the store."""
        twice = self.ca.path("ca-twice.pem")
        with open(self.ca.cert) as f, open(twice, "w") as out:
            out.write(f.read() * 2)
        self.assertTrue(self.handshake(self.ca.server[0], self.ca.server[1], ca=self.uri(twice)))

    def weak_certificate(self):
        """A CA certificate with an RSA key of 1024 bits: the security level 2 of ssl_init() refuses it in a chain."""
        crt, key = self.ca.path("rsa1024.crt"), self.ca.path("rsa1024.key")
        if not os.path.exists(crt):
            subprocess.run(["openssl", "req", "-x509", "-batch", "-newkey", "rsa:1024", "-nodes", "-keyout", key,
                            "-subj", "/O=tactest/CN=rsa1024", "-days", "2", "-out", crt],
                           stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)
        return crt

    def test_refused_chain_certificate_is_a_tls_setup_error(self):
        """ssl_init() logged a refused chain certificate of a URI and went on, so the server sent an incomplete chain."""
        with_weak = self.ca.path("server-and-rsa1024.crt")
        with open(with_weak, "w") as f:
            f.write(open(self.ca.server[0]).read() + open(self.weak_certificate()).read())
        for name, kw in (("tls cert-chain", dict(cert=self.uri(self.ca.server[0]), chain=self.uri(self.weak_certificate()))),
                         ("tls cert-file", dict(cert=self.uri(with_weak)))):
            with self.subTest(directive=name):
                code, out = self.parse(key=self.uri(self.ca.server[1]), **kw)
                self.assertEqual(code, 78, out[-500:])
                self.assertIn("%s: SSL_CTX_add1_chain_cert: " % name, out)
                self.assertIn("ca key too small", out)

    def test_refused_chain_certificate_of_a_file(self):
        """Control: add_intermediates_from_pem() already made a refused certificate of a file a TLS setup error."""
        code, out = self.parse(self.ca.server[0], self.ca.server[1], chain=self.weak_certificate())
        self.assertEqual(code, 78, out[-500:])
        self.assertIn("tls cert-chain", out)
        self.assertIn("ca key too small", out)

    def test_worker_with_a_refused_chain_certificate_has_no_certificate_tls(self):
        body = tls_realm(cert=self.uri(self.ca.server[0]), key=self.uri(self.ca.server[1]),
                         chain=self.uri(self.weak_certificate()), ca=self.ca.cert, passphrase="1234")
        d = self.start_daemon(body + POLICY, listen={"tls": "tls = yes"}, debug=TlsSetupError.DEBUG_NET)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        self.assertRefused(lambda: self.connect_tls(daemon=d))
        with open(d.stderr_path) as f:
            log = f.read()
        self.assertIn("tls cert-chain: SSL_CTX_add1_chain_cert: ", log)
        self.assertIn("realm default has no certificate TLS after a TLS setup error", log)

    def test_error_of_a_certificate_uri_is_not_reported_for_the_next_realm(self):
        """After "no certificate from the URI matches the key", the key check errors stayed in the OpenSSL queue for the next realm."""
        other = self.ca.issue("other-leaf", "/CN=other.tactest")
        body = (tls_realm(cert=self.uri(other[0]), key=self.uri(self.ca.server[1]), passphrase="1234")
                + "\trealm child {\n\t" + tls_realm(cert=self.ca.server[0], key="/nonexistent/child.key") + "\t}\n" + POLICY)
        d = self.start_daemon(body, debug=TlsSetupError.DEBUG_NET)
        with d.connect() as c:  # a worker that answers has completed the realm setup
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        with open(d.stderr_path) as f:
            log = f.read()
        self.assertIn("realm default: tls cert-file: no certificate from the URI matches the key", log)
        line = [l for l in log.splitlines() if 'realm child: tls key-file "/nonexistent/child.key"' in l]
        self.assertEqual(len(line), 1, log[-2000:])
        self.assertIn("No such file or directory", line[0])

    def test_chain_after_unreadable_objects(self):
        sub, leaf = self.sub_ca()
        self.assertTrue(self.handshake(leaf[0], leaf[1], chain=self.unreadable_then("bad-then-sub.pem", sub[0])))

    def test_key_uri_in_the_log_without_its_pin(self):
        """A key URI that does not open is not logged: it can hold a "pin-value", as a query attribute (RFC 7512) or as
        a path attribute (as in sample/democa/softhsm2-demo.sh), in any case and after any separator."""
        for suffix in ("?pin-value=s3cr3tpin", ";pin-value=s3cr3tpin;type=private", "?pin-value=s3cr3tpin&module-name=x",
                       "?pin-value=s3cr;3tpin", "?pin-value=s3cr?3tpin", ";pin-value=s3cr&3tpin", ";type=private&pin-value=s3cr3tpin",
                       "?PIN-VALUE=s3cr3tpin"):
            with self.subTest(suffix=suffix):
                uri = self.uri(self.ca.path("no-such.key")) + suffix
                code, out = self.parse(self.ca.server[0], uri, options=("-d", "2", "-D"))    # "-d 1" traces the configuration
                self.assertEqual(code, 78, out[-500:])
                self.assertIn("OSSL_STORE_open()", out)
                self.assertNotIn("3tpin", out)

    def test_uri_that_does_not_load_is_not_printed(self):
        """A "pkcs11:" URI can hold a "pin-value": no message prints it, in any case of the scheme (RFC 3986 3.1).

        ssl_init() took "PKCS11:" for a file name, and the message printed the URI with the PIN.
        """
        for directive, name in (("key", "tls key-file"), ("cert", "tls cert-file"), ("ca", "tls ca-file"),
                                ("chain", "tls cert-chain")):
            for scheme, sep in (("PKCS11:", ";"), ("pkcs11:", "?"), ("Pkcs11:", "?")):
                with self.subTest(directive=directive, scheme=scheme):
                    kw = dict(cert=self.ca.server[0], key=self.ca.server[1])
                    kw[directive] = scheme + self.ca.path("no-such.pem") + sep + "pin-value=SECRETPIN"
                    code, out = self.parse(**kw)
                    self.assertEqual(code, 78, out[-500:])
                    self.assertIn(name, out)
                    self.assertNotIn("SECRETPIN", out)

    def test_key_uri_with_a_certificate_file(self):
        """The certificate from a file, the key from the URI: ssl_init() did not use the key of the URI."""
        self.assertTrue(self.handshake(self.ca.server[0], self.uri(self.ca.server[1])))

    def test_realm_with_uris_only(self):
        """complete_realm() made the TLS contexts only for "tls cert-file" or "tls key-file"."""
        self.assertTrue(self.handshake(self.uri(self.ca.server[0]), self.uri(self.ca.server[1])))

    def sub_ca(self):
        """(intermediate CA, server certificate it signed); the client trusts only the root."""
        sub = self.ca.issue("sub", "/O=tactest/CN=tactest sub", ca=True)
        leaf = self.ca.issue("leaf", "/O=tactest/CN=localhost", server=True, issuer=sub,
                             san="IP:127.0.0.1, IP:::1, DNS:localhost")
        return sub, leaf

    def test_certificate_uri_with_a_key_file(self):
        """ssl_init() looked for the leaf with the key of a key URI only, and found none for a key file."""
        self.assertTrue(self.handshake(self.uri(self.ca.server[0]), self.ca.server[1]))

    def test_certificate_uri_with_a_chain_file(self):
        """ssl_init() did not read "tls cert-chain" as a file if "tls cert-file" was a URI."""
        sub, leaf = self.sub_ca()
        self.assertTrue(self.handshake(self.uri(leaf[0]), self.uri(leaf[1]), chain=sub[0]))

    def test_certificate_file_with_a_chain_uri(self):
        """ssl_init() read "tls cert-chain" as a PEM file if "tls cert-file" was a file."""
        sub, leaf = self.sub_ca()
        der = self.ca.path("sub.der")   # a token object, not a PEM file
        tls._openssl("x509", "-in", sub[0], "-outform", "DER", "-out", der)
        self.assertTrue(self.handshake(leaf[0], leaf[1], chain=self.uri(der)))

    def test_ca_uri_with_an_encrypted_key_file(self):
        """A "pkcs11:" URI turned off the PEM passphrase callback, also for the key file."""
        key = self.ca.path("server-enc.key")
        tls._openssl("pkey", "-in", self.ca.server[1], "-aes256", "-passout", "pass:1234", "-out", key)
        self.assertTrue(self.handshake(self.ca.server[0], key, ca=self.uri(self.ca.cert)))

    def test_refused_certificate_uri_is_reported_at_the_leaf(self):
        """ssl_init() did not check SSL_CTX_use_certificate(), and the error came from SSL_CTX_build_cert_chain()."""
        crt, key = self.ca.issue("rsa1024-leaf", "/O=tactest/CN=localhost", server=True, rsa_bits=1024)
        both = self.ca.path("root-and-rsa1024-leaf.crt")   # the root first: its key check fails before the leaf
        with open(both, "w") as f:
            f.write(open(self.ca.cert).read() + open(crt).read())
        code, out = self.parse(self.uri(both), self.uri(key), options=("-d", "1", "-D"))
        self.assertEqual(code, 78, out[-500:])
        self.assertIn("SSL_CTX_use_certificate:", out[-500:])
        self.assertIn("ee key too small", out[-500:])


class CertificateChainFile(TlsTestCase):
    """"tls cert-chain" with the intermediate CA of the server certificate; the client trusts only the root."""

    BODY = None
    CLIENTS = {"certnas": "/CN=certnas.tactest"}

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.sub = cls.ca.issue("sub", "/O=tactest/CN=tactest sub", ca=True)
        cls.leaf = cls.ca.issue("leaf", "/O=tactest/CN=localhost", server=True, issuer=cls.sub,
                                san="IP:127.0.0.1, IP:::1, DNS:localhost")

    def test_chain_file_with_the_intermediate(self):
        d = self.start_daemon(tls_realm(cert=self.leaf[0], key=self.leaf[1], chain=self.sub[0], ca=self.ca.cert) + POLICY,
                              listen={"tls": "tls = yes"})
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok)

    def test_malformed_certificate_after_the_intermediate_is_a_configuration_error(self):
        """add_intermediates_from_pem() took a PEM error after the first certificate as the end of the file."""
        chain = self.ca.path("bad-chain.pem")
        with open(self.sub[0]) as f, open(chain, "w") as out:
            out.write(f.read() + "-----BEGIN CERTIFICATE-----\n" + "A" * 64 + "\n-----END CERTIFICATE-----\n")
        code, out = parse_realm(self.ca, tls_realm(cert=self.leaf[0], key=self.leaf[1], chain=chain))
        self.assertEqual(code, 78, out)

    def test_chain_without_a_certificate_in_the_realm_is_a_configuration_error(self):
        """A realm that inherits the SSL_CTX of its parent never reads its own "tls cert-chain"."""
        body = tls_realm(cert=self.leaf[0], key=self.leaf[1]) + "\trealm child {\n\t" + tls_realm(chain=self.sub[0]) + "\t}\n"
        code, out = parse_realm(self.ca, body, options=("-d", "1", "-D"))
        self.assertEqual(code, 78, out[-500:])
        self.assertIn('realm child: "tls cert-chain" needs "tls cert-file" in the same realm', out)

    def test_configuration_errors_of_tls_are_printed_without_debug(self):
        """"-P" printed the reason of a TLS configuration error with "-d ... -D" or on a tty only, not through a pipe."""
        missing = self.ca.path("missing")
        for body, reason in ((tls_realm(cert=missing + ".crt", key=missing + ".key"), "SSL_CTX_use_PrivateKey_file"),
                             (tls_realm(chain=self.sub[0]), '"tls cert-chain" needs "tls cert-file" in the same realm')):
            with self.subTest(reason=reason):
                code, out = parse_realm(self.ca, body)
                self.assertEqual(code, 78, out[-500:])
                self.assertIn(reason, out)


class TlsSetupError(TlsTestCase):
    """A TLS file that does not load is a configuration error (upstream PR 436).

    The message of "-P" had no realm, no directive and no file name. A
    start bound the listeners, and spawnd started a new worker each time
    the last one exited in ssl_init(), so also plain TACACS+ failed. Now a
    worker logs the error and has no TLS for the realm.
    """

    BODY = None
    CLIENTS = {"certnas": "/CN=certnas.tactest"}
    MISSING = dict(cert="/nonexistent/server.crt", key="/nonexistent/server.key")
    MISSING_KEY = 'realm default: tls key-file "/nonexistent/server.key"'
    LISTEN = {"tls": "tls = yes"}
    DEBUG_NET = 1 << 14     # the messages of the start go to syslog, and with a debug mask also to stderr

    def test_parse_only_prints_a_missing_key_file(self):
        code, out = parse_realm(self.ca, tls_realm(**self.MISSING))
        self.assertEqual(code, 78, out)
        self.assertIn(self.MISSING_KEY, out)
        self.assertIn("No such file or directory", out)

    def test_parse_only_prints_a_missing_certificate_file(self):
        code, out = parse_realm(self.ca, tls_realm(cert="/nonexistent/server.crt", key=self.ca.server[1]))
        self.assertEqual(code, 78, out)
        self.assertIn('realm default: tls cert-file "/nonexistent/server.crt"', out)
        self.assertIn("No such file or directory", out)

    def test_parse_only_prints_a_missing_key_file_with_debug_output(self):
        """With "-d" and no terminal, report() sent the error to syslog only."""
        code, out = parse_realm(self.ca, tls_realm(**self.MISSING), options=("-d", "2"))
        self.assertEqual(code, 78, out)
        self.assertEqual(out.count(self.MISSING_KEY), 1, out)

    def test_parse_only_prints_an_error_with_syslog_default_deny(self):
        """report_flag_set() dropped the error before the "-P" output: no debug output and no syslog."""
        code, out = parse_realm(self.ca, "\tsyslog default = deny\n" + tls_realm(**self.MISSING))
        self.assertEqual(code, 78, out)
        self.assertIn(self.MISSING_KEY, out)

    def test_parse_only_does_not_print_a_file_name_with_a_uri(self):
        """A file name that holds "pkcs11:" prints as "pkcs11:...", as a "pkcs11:" URI does in a build without PKCS#11.

        Before OpenSSL 3, ssl_init() gives a "pkcs11:" URI to the file functions, and their messages use tls_location().
        """
        secret = self.ca.path("pkcs11:pin-value=SECRETPIN")
        missing = os.path.join(secret, "missing.pem")
        for directive, name in (("key", "tls key-file"), ("cert", "tls cert-file"), ("ca", "tls ca-file"),
                                ("chain", "tls cert-chain")):
            with self.subTest(directive=directive):
                kw = dict(cert=self.ca.server[0], key=self.ca.server[1])
                kw[directive] = missing
                code, out = parse_realm(self.ca, tls_realm(**kw))
                self.assertEqual(code, 78, out)
                self.assertIn('realm default: %s "pkcs11:..."' % name, out)
                self.assertNotIn("SECRETPIN", out)
        os.makedirs(secret, exist_ok=True)
        other = self.ca.issue("other-key", "/CN=other.tactest")
        cert, key = shutil.copy(self.ca.server[0], secret), shutil.copy(other[1], secret)
        for kw, text in ((dict(cert=cert, key=key), 'tls cert-file "pkcs11:..." and tls key-file "pkcs11:..."'),
                         (dict(cert=cert, key=other[1]), 'tls cert-file "pkcs11:..." and tls key-file "%s"' % other[1])):
            with self.subTest(**kw):
                code, out = parse_realm(self.ca, tls_realm(**kw))
                self.assertEqual(code, 78, out)
                self.assertIn("realm default: %s: SSL_CTX_check_private_key: " % text, out)
                self.assertNotIn("SECRETPIN", out)

    def test_parse_only_names_the_certificate_file_that_holds_the_key(self):
        """Without "tls key-file", the key comes from "tls cert-file"; the message named "tls key-file"."""
        code, out = parse_realm(self.ca, tls_realm(cert="/nonexistent/server.pem"))
        self.assertEqual(code, 78, out)
        self.assertIn('realm default: tls cert-file "/nonexistent/server.pem"', out)
        self.assertNotIn("tls key-file", out)

    def test_parse_only_names_the_files_of_a_key_that_does_not_match(self):
        """SSL_CTX_check_private_key(): the message named the directives, not the files."""
        other = self.ca.issue("other-key", "/CN=other.tactest")
        code, out = parse_realm(self.ca, tls_realm(cert=self.ca.server[0], key=other[1]))
        self.assertEqual(code, 78, out)
        self.assertIn('realm default: tls cert-file "%s" and tls key-file "%s": SSL_CTX_check_private_key: ' % (self.ca.server[0], other[1]),
                      out)

    def test_parse_only_prints_the_reason_without_the_legacy_provider(self):
        """main() loads the "legacy" provider if it can; its error stayed in the OpenSSL queue for the first TLS message."""
        empty = self.ca.path("no-modules")
        os.makedirs(empty, exist_ok=True)
        old = os.environ.get("OPENSSL_MODULES")
        os.environ["OPENSSL_MODULES"] = empty
        try:
            code, out = parse_realm(self.ca, tls_realm(**self.MISSING))
        finally:
            if old is None:
                del os.environ["OPENSSL_MODULES"]
            else:
                os.environ["OPENSSL_MODULES"] = old
        self.assertEqual(code, 78, out)
        line = [l for l in out.splitlines() if self.MISSING_KEY in l]
        self.assertEqual(len(line), 1, out[-800:])
        self.assertIn("No such file or directory", line[0])

    def test_parse_only_names_a_key_file_without_a_certificate(self):
        code, out = parse_realm(self.ca, tls_realm(key=self.ca.server[1]))
        self.assertEqual(code, 78, out)
        self.assertIn('realm default: tls key-file "%s": SSL_CTX_check_private_key: ' % self.ca.server[1], out)

    def test_parse_only_prints_the_reason_after_a_long_cipher_list(self):
        """The message had a buffer of PATH_MAX + 1024 bytes, so a long value cut off the OpenSSL reason."""
        ciphers = ":".join("NOSUCH%04d" % i for i in range(600))
        code, out = parse_realm(self.ca, tls_realm(cert=self.ca.server[0], key=self.ca.server[1]) + '\ttls ciphers = "%s"\n' % ciphers)
        self.assertEqual(code, 78, out[-500:])
        self.assertIn("SSL_CTX_set_cipher_list: error:", out)
        self.assertIn("no cipher match", out)

    def test_parse_only_prints_a_certificate_file_that_is_not_pem(self):
        crt = self.ca.path("not-pem.crt")
        with open(crt, "w") as f:
            f.write("not a certificate\n")
        code, out = parse_realm(self.ca, tls_realm(cert=crt, key=self.ca.server[1]))
        self.assertEqual(code, 78, out)
        self.assertIn('realm default: tls cert-file "%s"' % crt, out)
        self.assertIn("no start line", out)

    def assertPlainTacacsOnly(self, d, key_file):
        """PAP on the plain listener passes, TLS is refused, and the worker logged the error once."""
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        self.assertRefused(lambda: self.connect_tls(None, daemon=d))
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        with open(d.stderr_path) as f:
            log = f.read()
        self.assertEqual(log.count('realm default: tls key-file "%s"' % key_file), 1, log[-2000:])
        self.assertIn("realm default has no certificate TLS after a TLS setup error", log)

    def test_start_with_a_missing_key_file_serves_plain_tacacs(self):
        d = self.start_daemon(tls_realm(**self.MISSING) + POLICY, listen=self.LISTEN, debug=self.DEBUG_NET)
        workers = d.workers()
        self.assertPlainTacacsOnly(d, self.MISSING["key"])
        self.assertEqual(d.workers(), workers, "the worker was replaced")

    @unittest.skipUnless(LINUX, "the workers are found through /proc")
    def test_new_worker_after_the_key_file_went_away_serves_plain_tacacs(self):
        key = self.ca.path("worker.key")
        shutil.copy(self.ca.server[1], key)
        d = self.start_daemon(tls_realm(cert=self.ca.server[0], key=key, ca=self.ca.cert) + POLICY, check=False,
                              listen=self.LISTEN, debug=self.DEBUG_NET)
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok)    # the worker has read the key
        os.unlink(key)
        old = d.workers()
        for pid in old:
            os.kill(pid, signal.SIGKILL)
        deadline = time.monotonic() + 10
        while True:     # a connection makes spawnd start a new worker, once it saw the old one go
            try:
                with d.connect(timeout=2.0) as c:
                    if c.pap("alice", "alicepw").status_name == "PASS":
                        break
            except (OSError, tacacs.Closed, tacacs.ProtocolError):
                pass
            self.assertLess(time.monotonic(), deadline, "no new worker that serves plain TACACS+\n" + d.stderr_tail())
            select.select([], [], [], 0.1)
        self.assertPlainTacacsOnly(d, key)
        self.assertIsNone(d.proc.poll())
        self.assertFalse(set(d.workers()) & set(old))

    def test_parse_only_does_not_print_a_uri_in_a_cipher_list(self):
        """A "pkcs11:" key URI in the wrong directive: the message printed it with its "pin-value"."""
        uri = "PKCS11:token=a;object=b;pin-value=SECRETPIN"
        for directive, value in (("ciphers", uri), ("cipher-suites", uri), ("ciphers", "NOSUCH:" + uri),
                                 ("cipher-suites", "TLS_NOSUCH:" + uri)):
            with self.subTest(directive=directive, value=value):
                body = tls_realm(cert=self.ca.server[0], key=self.ca.server[1]) + '\ttls %s = "%s"\n' % (directive, value)
                code, out = parse_realm(self.ca, body)
                self.assertEqual(code, 78, out)
                self.assertIn("tls %s" % directive, out)
                self.assertNotIn("SECRETPIN", out)

    def test_error_of_one_realm_is_not_reported_for_the_next(self):
        """tls_error() left the other errors of a realm in the OpenSSL queue, and the next realm reported them."""
        empty = self.ca.path("empty.key")
        open(empty, "w").close()
        body = (tls_realm(cert=self.ca.server[0], key=empty)
                + "\trealm child {\n\t" + tls_realm(cert=self.ca.server[0], key="/nonexistent/child.key") + "\t}\n" + POLICY)
        d = self.start_daemon(body, debug=self.DEBUG_NET)
        with d.connect() as c:  # a worker that answers has completed the realm setup
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        with open(d.stderr_path) as f:
            line = [l for l in f if 'realm child: tls key-file "/nonexistent/child.key"' in l]
        self.assertEqual(len(line), 1, line)
        self.assertIn("No such file or directory", line[0])

    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_psk_after_a_certificate_error(self):
        """A certificate error turns off certificate TLS for the realm; TLS-PSK has a context of its own."""
        d = self.start_daemon(tls_realm(ca=self.ca.cert, **self.MISSING) + PSK + policy(("psknas", "localhost")), debug=self.DEBUG_NET,
                              listen={"tls": "tls = yes", "psk": "tls = yes tls psk = yes"})
        sock = tls.PskSocket((d.address, d.ports["psk"]), "psknas", PSK_KEY, timeout=10.0)
        self.assertTrue(self.connect(daemon=d, sock=sock, timeout=10.0).pap("alice", "alicepw").ok)
        self.assertRefused(lambda: self.connect_tls(daemon=d))
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        with open(d.stderr_path) as f:     # the reason, not only "no TLS context"
            self.assertIn("realm default has no certificate TLS after a TLS setup error", f.read())

    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_parse_only_refuses_a_psk_hint_that_openssl_refuses(self):
        """ssl_init() did not check SSL_CTX_use_psk_identity_hint(): OpenSSL refuses a hint of more than 256 bytes."""
        for length, code in ((256, 0), (257, 78)):
            with self.subTest(length=length):
                # PSK is template text for start_daemon(); parse_realm() writes it as it is
                rc, out = parse_realm(self.ca, string.Template(PSK).substitute() + '\ttls psk hint = "%s"\n' % ("h" * length))
                self.assertEqual(rc, code, out[-500:])
                if code:
                    self.assertIn("tls psk hint: SSL_CTX_use_psk_identity_hint: ", out)
                    self.assertIn("data length too long", out)

    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_worker_with_a_psk_hint_that_openssl_refuses_has_no_tls_psk(self):
        d = self.start_daemon(PSK + '\ttls psk hint = "%s"\n' % ("h" * 257) + policy(("psknas", "localhost")),
                              debug=self.DEBUG_NET, listen={"psk": "tls = yes tls psk = yes"})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        sock = tls.PskSocket((d.address, d.ports["psk"]), "psknas", PSK_KEY, timeout=10.0)
        self.assertRefused(lambda: self.connect(daemon=d, sock=sock, timeout=10.0))
        with open(d.stderr_path) as f:
            self.assertIn("tls psk hint: SSL_CTX_use_psk_identity_hint: ", f.read())

    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_psk_listener_after_a_psk_setup_error_takes_no_certificate(self):
        """A TLS-PSK listener of a realm whose TLS-PSK setup failed must not take a certificate client instead."""
        child = ('\trealm child {\n' + PSK.replace("\ttls cipher-suites = TLS_AES_128_GCM_SHA256\n", "")
                 + '\t\ttls psk hint = "%s"\n\t\tdevice lo { address = 127.0.0.0/8 }\n\t}\n' % ("h" * 257))
        body = tls_realm(cert=self.ca.server[0], key=self.ca.server[1], ca=self.ca.cert) + child + POLICY
        d = self.start_daemon(body, listen={"psk": "tls = yes tls psk = yes realm = child"}, debug=self.DEBUG_NET)
        self.assertRefused(lambda: self.connect_tls(daemon=d, listener="psk"))
        sock = tls.PskSocket((d.address, d.ports["psk"]), "psknas", PSK_KEY, timeout=10.0)
        self.assertRefused(lambda: self.connect(daemon=d, sock=sock, timeout=10.0))

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_dtls_psk_after_a_psk_setup_error_keeps_the_least_recently_used_connection(self):
        """The worker took a DTLS-PSK datagram as a connection before the refusal, and "last-recently-used limit" closed the oldest one."""
        if not tls.dtls_client_available():
            self.skipTest("openssl s_client has no DTLS or no -bind")
        body = PSK + '\ttls psk hint = "%s"\n' % ("h" * 257) + RADIUS_DEVICES + RADSEC + "\tlast-recently-used limit = 1\n"
        d = self.start_daemon(body, udp=True, listen={"auto": "protocol = UDP tls = auto tls psk = yes"}, debug=self.DEBUG_NET)
        c = self.connect(daemon=d)
        c.pap("alice", "alicepw")      # the worker has the connection
        sock = tls.SClientSocket((d.address, d.ports["auto"]), ["-dtls1_2", "-timeout", "-psk_identity", "psknas", "-psk", PSK_KEY],
                                 timeout=2.0)
        self.addCleanup(sock.close)
        try:
            self.assertEqual(sock.recv(1), b"")     # the worker drops it: s_client ends, or no answer
        except (TimeoutError, ConnectionError):
            pass
        self.assertFalse(c.closed(timeout=2.0), "a refused DTLS-PSK datagram evicted the TACACS+ connection")
        self.assertTrue(c.pap("alice", "alicepw").status_name)

    @needs_loopback_net
    def test_dtls_on_an_auto_detect_listener(self):
        """The RADIUS length check dropped the DTLS ClientHello, and the log had no refusal."""
        if not tls.dtls_client_available():
            self.skipTest("openssl s_client has no DTLS or no -bind")
        body = tls_realm(**self.MISSING) + RADIUS_DEVICES + RADSEC
        d = self.start_daemon(body, udp=True, listen={"dtls": "protocol = UDP tls = auto"}, debug=self.DEBUG_NET)
        plain = self.radius("radsecret", daemon=d, listener="dtls", source="127.0.0.9")
        self.assertEqual(plain.access_request("alice", "alicepw", message_authenticator=True).code_name, "Access-Accept")
        sock = tls.DtlsSocket((d.address, d.ports["dtls"]), self.ca.cert, self.certs["certnas"], timeout=2.0)
        self.addCleanup(sock.close)
        with self.assertRaises((TimeoutError, ConnectionError)):     # the worker still drops it
            sock.recv(1)
        text = "DTLS detected but realm default has no certificate TLS after a TLS setup error"
        deadline = time.monotonic() + 10
        while True:     # s_client sends the ClientHello when it starts
            with open(d.stderr_path) as f:
                if text in f.read():
                    break
            self.assertLess(time.monotonic(), deadline, "%r not logged\n%s" % (text, d.stderr_tail()))
            select.select([], [], [], 0.1)

    def test_sni_child_of_a_realm_with_a_certificate_error(self):
        """The manual: the realm of the listener refuses the connection before the SNI selects the child realm."""
        child = tls_realm(cert=self.ca.server[0], key=self.ca.server[1], ca=self.ca.cert)
        body = (tls_realm(**self.MISSING) + "\ttls sni required = yes\n\ttls sni = localhost\n"
                + "\trealm child {\n\t\ttls sni = child.tactest\n" + child + "\t}\n" + POLICY)
        d = self.start_daemon(body, listen=self.LISTEN, debug=self.DEBUG_NET)
        ctx = self.context("certnas")
        ctx.check_hostname = False      # the server certificate has no name child.tactest
        self.assertRefused(lambda: self.connect(daemon=d, listener="tls", tls=ctx, server_hostname="child.tactest", timeout=10.0))
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        with open(d.stderr_path) as f:
            self.assertIn("realm default has no certificate TLS after a TLS setup error", f.read())

    def test_child_realm_without_a_certificate_of_its_own(self):
        """The manual: such a child realm takes the missing certificate context of its parent.

        The child did not take the TLS setup error of its parent, and the refusal said "isn't configured suitably".
        """
        device = "\t\tdevice child { address = 127.0.0.0/8 }\n"
        for realm, body in (("child", "\trealm child {\n" + device + "\t}\n"),
                            ("grandchild", "\trealm child {\n\trealm grandchild {\n" + device + "\t}\n\t}\n")):
            with self.subTest(realm=realm):
                d = self.start_daemon(tls_realm(**self.MISSING) + body + POLICY,
                                      listen={"child": "tls = yes realm = " + realm}, debug=self.DEBUG_NET)
                self.assertRefused(lambda: self.connect_tls(daemon=d, listener="child"))
                with open(d.stderr_path) as f:
                    log = f.read()
                self.assertIn("realm %s has no certificate TLS after a TLS setup error" % realm, log)
                self.assertNotIn("isn't configured suitably", log)

    def test_child_realm_with_a_ca_file_that_does_not_load(self):
        """A child with a tls ca-file of its own does not fall back to the contexts of its parent."""
        child = '\trealm child {\n\t\ttls ca-file = "/nonexistent/child-ca.pem"\n\t}\n'
        d = self.start_daemon(tls_realm(cert=self.ca.server[0], key=self.ca.server[1], ca=self.ca.cert) + child + POLICY,
                              listen={"tls": "tls = yes", "child": "tls = yes realm = child"}, debug=self.DEBUG_NET)
        self.assertRefused(lambda: self.connect_tls(daemon=d, listener="child"))
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok)
        with open(d.stderr_path) as f:
            log = f.read()
        self.assertIn('realm child: tls ca-file "/nonexistent/child-ca.pem": SSL_CTX_load_verify_locations: ', log)
        self.assertIn("realm child has no certificate TLS after a TLS setup error", log)

    @needs_loopback_net
    def test_target_realm_of_a_device(self):
        """The manual: a device whose target-realm has a TLS setup error has no certificate TLS on another listener."""
        broken = "\trealm broken {\n\t" + tls_realm(**self.MISSING) + "\t\tdevice nas66 { address = 127.0.0.66 }\n\t}\n"
        body = (tls_realm(cert=self.ca.server[0], key=self.ca.server[1], ca=self.ca.cert) + broken
                + "\tdevice to-broken {\n\t\taddress = 127.0.0.66\n\t\ttarget-realm = broken\n\t}\n" + POLICY)
        d = self.start_daemon(body, listen=self.LISTEN, debug=self.DEBUG_NET)
        self.assertRefused(lambda: self.connect_tls(daemon=d, source="127.0.0.66"))
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok)
        with open(d.stderr_path) as f:
            self.assertIn("realm broken has no certificate TLS after a TLS setup error", f.read())

    @needs_loopback_net
    def test_device_with_a_target_realm_without_an_error(self):
        """The manual: the worker assigns the connection to the target-realm of the device before the handshake."""
        good = "\trealm good {\n\t" + tls_realm(cert=self.ca.server[0], key=self.ca.server[1], ca=self.ca.cert)
        body = (tls_realm(**self.MISSING) + good + "\t\tdevice nas66 { address = 127.0.0.66 }\n\t}\n"
                + "\tdevice to-good {\n\t\taddress = 127.0.0.66\n\t\ttarget-realm = good\n\t}\n" + POLICY)
        d = self.start_daemon(body, listen=self.LISTEN, debug=self.DEBUG_NET)
        self.assertTrue(self.connect_tls(daemon=d, source="127.0.0.66").pap("alice", "alicepw").ok)
        self.assertRefused(lambda: self.connect_tls(daemon=d))

    def test_sni_selects_a_child_realm_with_a_certificate_error(self):
        """The manual: the SNI assigns the connection to the child realm during the handshake, which ends with an alert."""
        child = "\trealm child {\n\t\ttls sni = child.tactest\n\t" + tls_realm(**self.MISSING) + "\t}\n"
        body = (tls_realm(cert=self.ca.server[0], key=self.ca.server[1], ca=self.ca.cert)
                + "\ttls sni required = yes\n\ttls sni = localhost\n" + child + POLICY)
        d = self.start_daemon(body, listen=self.LISTEN, debug=self.DEBUG_NET)
        ctx = self.context("certnas")
        ctx.check_hostname = False      # the server certificate has no name child.tactest
        with self.assertRaises(ssl.SSLError) as cm:
            self.connect(daemon=d, listener="tls", tls=ctx, server_hostname="child.tactest", timeout=10.0)
        self.assertEqual(cm.exception.reason, "TLSV1_UNRECOGNIZED_NAME", cm.exception)
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok)


class CipherSecurityLevel(TlsTestCase):
    """"@SECLEVEL" in tls ciphers; the server key is EC P-256, 128 bits."""

    BODY = None
    CLIENTS = {}

    def parse(self, ciphers):
        body = tls_realm(cert=self.ca.server[0], key=self.ca.server[1]) + '\ttls ciphers = "%s"\n' % ciphers
        code, out = parse_realm(self.ca, body, options=("-d", "1", "-D"))
        return code, out[-500:]

    def test_higher_security_level_is_kept(self):
        """ssl_init() set security level 2 after the cipher list, and so replaced the level of the list."""
        code, out = self.parse("DEFAULT:@SECLEVEL=4")     # level 4 needs 192 bits
        self.assertEqual(code, 78, out)
        self.assertIn("ee key too small", out)

    def test_rejected_cipher_list_is_a_configuration_error(self):
        """SSL_CTX_set_cipher_list() failed after "@SECLEVEL=0" took effect, and ssl_init() went on at level 0."""
        code, out = self.parse("NO-SUCH-CIPHER:@SECLEVEL=0")
        self.assertEqual(code, 78, out)
        self.assertIn("SSL_CTX_set_cipher_list", out)

    def test_level_of_the_list_accepts_the_key(self):
        code, out = self.parse("DEFAULT:@SECLEVEL=3")
        self.assertEqual(code, 0, out)


@needs_loopback_net
class PeerCertCnAddress(TlsTestCase):
    """An IP address as the CN of a client certificate selects a device only if it is the peer's address."""

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + """
	device xr {
		address = 127.0.0.65
		key = xrkey
	}
""" + policy(("xr", "localhost"))
    CLIENTS = {"xr_cn": "/CN=127.0.0.65"}

    def device(self, source):
        return self.device_and_transport(self.connect_tls("xr_cn", source=source))["tactest-device"]

    def test_cn_address_of_the_peer(self):
        self.assertEqual(self.device("127.0.0.65"), "xr")

    def test_cn_address_of_another_device_selects_nothing(self):
        self.assertEqual(self.device("127.0.0.9"), "localhost")


class PipeLogAfterReject(TlsTestCase):
    """#299: after a refused TLS handshake, a pipe log destination of the worker got no more records.

    The CONN-REJECT record queues the pipe for writing after the client
    socket, then the socket is closed. epoll_io_close() dropped the last
    entry of the pending change list instead of the socket's: the pipe was
    never armed for writing again, and every later record stayed in its
    buffer. A file destination doesn't go through that list.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + """
	log connpipe { destination = "|exec cat >> '$tmp/connpipe.log'" }
	connection log = connpipe
""" + POLICY

    def test_issue299_pipe_log_after_a_refused_handshake(self):
        other = tls.CA("other-ca")
        self.addCleanup(other.remove)
        with self.assertRaises(ssl.SSLError):
            self.connect(listener="tls", tls=other.context(), server_hostname="localhost", timeout=10.0)
        c = self.connect()
        port = c.sock.getsockname()[1]
        self.assertTrue(c.pap("alice", "alicepw").ok)
        c.close()
        text = self.wait_log("connpipe", "stop\ttcp\t127.0.0.1\t%d\t" % port)
        self.assertIn("reject\ttcp\t127.0.0.1\t", text)


class AkiWithoutKeyIdentifier(TlsTestCase):
    """A client certificate whose AuthorityKeyIdentifier has no keyIdentifier crashed the worker.

    accept_control_tls() reads aki->keyid without a NULL check. An
    AuthorityKeyIdentifier that carries only authorityCertIssuer and
    authorityCertSerialNumber (OpenSSL "authorityKeyIdentifier =
    issuer:always") leaves keyid NULL: the daemon dereferences it first
    when it records ${tls.peer.cert.aki}, and again, when "tls crl-dir"
    is set, while it builds the <crl-dir>/<AKI>/<serial> revocation path.
    A realm that trusts a CA it does not control and has crl-dir
    configured is hit by any peer certificate issued that way. A
    certificate with no AKI at all was already handled -- the revocation
    path falls back to an MD5 of the issuer DN -- and is kept here so
    that path stays covered.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + '\ttls crl-dir = "$tmp/crl"\n' + POLICY
    CLIENTS = {
        "keyid": "/CN=certnas.tactest",                              # a keyIdentifier (the working case)
        "issuer_serial": ("/CN=certnas.tactest", None, "issuer:always"),  # issuer + serial, keyid NULL
        "no_aki": ("/CN=certnas.tactest", None, None),              # no AuthorityKeyIdentifier at all
    }

    def selected(self, client):
        return self.device_and_transport(self.connect_tls(client=client))

    def test_aki_with_issuer_and_serial_only(self):
        """keyid NULL: the worker dereferenced it; the certificate must now be served normally."""
        self.assertEqual(self.selected("issuer_serial"), {"tactest-device": "certnas", "tactest-transport": "tls"})

    def test_no_authority_key_identifier(self):
        """No AKI: the revocation path uses the MD5 of the issuer DN; this always worked."""
        self.assertEqual(self.selected("no_aki"), {"tactest-device": "certnas", "tactest-transport": "tls"})

    def test_key_identifier_still_works(self):
        self.assertEqual(self.selected("keyid"), {"tactest-device": "certnas", "tactest-transport": "tls"})


class CrlDirPathBuffer(TlsTestCase):
    """With "tls crl-dir" the <crl-dir>/<AKI>/<serial> path is built per handshake; its buffers are too small on OpenSSL >= 4.1.

    accept_control_tls() sizes the AuthorityKeyIdentifier and serial
    parts of the path for the raw byte lengths on OpenSSL >= 4.1
    (aki_len = length + 2, serial_len = length) but then writes them as
    hex, which is twice as long. A 20-byte keyIdentifier writes 40
    characters into a 23-byte stack buffer (aki_txt), and the serial
    overruns crlfile the same way. AddressSanitizer reports the overflow
    of aki_txt at the first TLS handshake; without a sanitizer the stack
    or the resulting path is corrupted. The OpenSSL < 4.1 branch sizes
    both parts *2 and is correct, so a build against OpenSSL 3.x is not
    affected -- this test needs a daemon built against OpenSSL >= 4.1 to
    turn red.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + '\ttls crl-dir = "$tmp/crl"\n' + POLICY

    def test_crl_dir_handshake_does_not_overflow(self):
        c = self.connect_tls()
        self.assertTrue(c.pap("alice", "alicepw").ok)
        self.assertEqual(self.device_and_transport(c),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})


class CrlDirEmptyName(TlsTestCase):
    """tls crl-dir with a chain certificate that has an empty subject or issuer name.

    X509_NAME_print_ex() prints nothing for an empty name, and BIO_read()
    then returns -1. accept_control_tls() kept this in a size_t: it wrote
    the string end before its name buffer and, without an AKI, gave md5v()
    a length of SIZE_MAX. Without an AKI and without an issuer name, no CRL
    directory applies: the daemon refuses the connection.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = None
    REFUSED = "cert issuer name not printable"

    @classmethod
    def empty_name_cert(cls, name, aki):
        """A self-signed CA certificate with an empty subject and issuer name; aki: with an AKI keyIdentifier."""
        key, crt, cnf = (cls.ca.path(name + ext) for ext in (".key", ".crt", ".cnf"))
        with open(cnf, "w") as f:
            f.write("[req]\ndistinguished_name = dn\n[dn]\n[v3]\nbasicConstraints = critical, CA:true\n"
                    + ("subjectKeyIdentifier = hash\nauthorityKeyIdentifier = keyid:always\n" if aki else
                       "subjectKeyIdentifier = none\nauthorityKeyIdentifier = none\n"))
        tls._openssl("req", "-batch", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes",
                     "-sha256", "-days", "2", "-subj", "/", "-config", cnf, "-extensions", "v3",
                     "-keyout", key, "-out", crt)
        return crt

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        cls.empty_issuer = cls.empty_name_cert("empty-issuer", aki=False)
        cls.empty_issuer_aki = cls.empty_name_cert("empty-issuer-aki", aki=True)
        cls.empty_subject = cls.ca.issue("empty-subject", "/")[0]

    def start(self, debug=1 << 14):     # "cert subject" and the refusal to stderr
        return self.start_daemon(TLS_REALM % self.paths + '\ttls crl-dir = "$tmp/crl"\n' + POLICY,
                                 listen=self.LISTEN, debug=debug)

    def connect_with(self, d, extra):
        """certnas, with extra as a second certificate of its chain."""
        crt, key = self.certs["certnas"]
        chain = crt[:-len(".crt")] + "-" + os.path.basename(extra)
        with open(chain, "w") as f, open(crt) as c, open(extra) as e:
            f.write(c.read() + e.read())
        return self.connect(daemon=d, listener="tls", tls=self.ca.context((chain, key)), server_hostname="localhost",
                            timeout=10.0)

    def stderr(self, d):
        with open(d.stderr_path, errors="replace") as f:
            return f.read()

    def test_empty_issuer_name_without_aki_is_refused(self):
        d = self.start(debug=None)      # no "cert subject": only the issuer name is read
        self.assertRefused(lambda: self.connect_with(d, self.empty_issuer))
        self.assertTrue(self.connect(daemon=d).pap("alice", "alicepw").ok)

    def test_refusal_is_logged(self):
        d = self.start()
        self.assertRefused(lambda: self.connect_with(d, self.empty_issuer))
        self.assertIn("rejected (%s)" % self.REFUSED, self.stderr(d))

    def test_empty_issuer_name_with_aki(self):
        """With an AKI, the issuer name is only logged: the revocation path does not need it."""
        d = self.start()
        self.assertEqual(self.device_and_transport(self.connect_with(d, self.empty_issuer_aki)),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})
        self.assertNotIn(self.REFUSED, self.stderr(d))

    def test_empty_subject_name(self):
        d = self.start()
        self.assertEqual(self.device_and_transport(self.connect_with(d, self.empty_subject)),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})


class CrlDirLookupError(TlsTestCase):
    """tls crl-dir: only a missing <crl-dir>/<AKI>/<serial> file means "not listed".

    Another error of the lookup (no search access, a path component that is
    not a directory) refuses the certificate, and the daemon logs the file
    name and the error.
    """

    LISTEN = {"tls": "tls = yes"}
    BODY = None
    REFUSED = "crl-dir lookup failed"

    def start(self):
        d = self.start_daemon(TLS_REALM % self.paths + '\ttls crl-dir = "$tmp/crl"\n' + POLICY,
                              listen=self.LISTEN, debug=1 << 14)   # the refusal to stderr
        aki, serial = crl_names(self.certs["certnas"])
        os.makedirs(os.path.join(d.tmp, "crl"))
        return d, os.path.join(d.tmp, "crl", aki), serial

    def stderr(self, d):
        with open(d.stderr_path, errors="replace") as f:
            return f.read()

    def assertLookupErrorRefused(self, d, crlfile, error):
        self.assertRefused(lambda: self.connect_tls(daemon=d))
        text = self.stderr(d)
        self.assertIn("rejected (%s)" % self.REFUSED, text)
        self.assertIn("%s: %s" % (crlfile, os.strerror(error)), text)

    @unittest.skipIf(os.geteuid() == 0, "root has search access to a directory with mode 0")
    def test_aki_directory_without_search_access_is_refused(self):
        d, akidir, serial = self.start()
        os.mkdir(akidir, 0)
        self.addCleanup(os.chmod, akidir, 0o755)
        self.assertLookupErrorRefused(d, os.path.join(akidir, serial), errno.EACCES)

    def test_aki_path_that_is_a_file_is_refused(self):
        d, akidir, serial = self.start()
        open(akidir, "w").close()
        self.assertLookupErrorRefused(d, os.path.join(akidir, serial), errno.ENOTDIR)

    def test_listed_file_is_refused(self):
        d, akidir, serial = self.start()
        os.mkdir(akidir)
        open(os.path.join(akidir, serial), "w").close()
        self.assertRefused(lambda: self.connect_tls(daemon=d))
        self.assertIn("rejected (peer cert revoked)", self.stderr(d))

    def test_missing_file_passes(self):
        d, akidir, _ = self.start()
        os.mkdir(akidir)
        self.assertEqual(self.device_and_transport(self.connect_tls(daemon=d)),
                         {"tactest-device": "certnas", "tactest-transport": "tls"})
        self.assertNotIn(self.REFUSED, self.stderr(d))


def _hkdf_expand_label(secret, label, context, length=32):
    """RFC 8446 7.1 HKDF-Expand-Label with SHA-256, for at most one hash length."""
    full = b"tls13 " + label
    info = struct.pack("!HB", length, len(full)) + full + bytes([len(context)]) + context
    return hmac.new(secret, info + b"\x01", hashlib.sha256).digest()[:length]


def psk_ke_client_hello(identity, key, padding=0):
    """A TLS 1.3 ClientHello with an external PSK that offers only psk_ke (no (EC)DHE) and no key share.

    openssl s_client always offers psk_dhe_ke, so this one is built by
    hand; the binder follows RFC 8446 4.2.11.2 for TLS_AES_128_GCM_SHA256.
    """
    def ext(kind, data):
        return struct.pack("!HH", kind, len(data)) + data

    identities = struct.pack("!H", len(identity)) + identity + struct.pack("!I", 0)
    identities = struct.pack("!H", len(identities)) + identities
    binders_len = 2 + 1 + 32
    extensions = (ext(43, b"\x02\x03\x04")                        # supported_versions: TLS 1.3
                  + ext(13, b"\x00\x04\x04\x03\x08\x04")          # signature_algorithms
                  + ext(45, b"\x01\x00")                          # psk_key_exchange_modes: psk_ke only
                  + (ext(21, bytes(padding)) if padding else b""))  # padding, before pre_shared_key (the last one)
    psk_ext_len = len(identities) + binders_len
    extensions_len = len(extensions) + 4 + psk_ext_len
    body = (b"\x03\x03" + os.urandom(32) + b"\x20" + os.urandom(32)
            + b"\x00\x02\x13\x01" + b"\x01\x00"                  # TLS_AES_128_GCM_SHA256, no compression
            + struct.pack("!H", extensions_len) + extensions
            + struct.pack("!HH", 41, psk_ext_len) + identities)  # pre_shared_key, up to the binders
    length = len(body) + binders_len
    truncated = b"\x01" + length.to_bytes(3, "big") + body
    early = hmac.new(bytes(32), key, hashlib.sha256).digest()
    binder_key = _hkdf_expand_label(early, b"ext binder", hashlib.sha256(b"").digest())
    finished_key = _hkdf_expand_label(binder_key, b"finished", b"")
    binder = hmac.new(finished_key, hashlib.sha256(truncated).digest(), hashlib.sha256).digest()
    handshake = truncated + struct.pack("!HB", 33, 32) + binder
    return b"\x16\x03\x01" + struct.pack("!H", len(handshake)) + handshake


def server_hello_extensions(sock):
    """The extension types of the ServerHello, or None if the server answers with an alert or closes."""
    data = b""
    while len(data) < 5 or len(data) < 5 + struct.unpack("!H", data[3:5])[0]:
        try:
            chunk = sock.recv(4096)
        except (ConnectionError, TimeoutError):
            return None
        if not chunk:
            return None
        data += chunk
    if data[0] != 22 or data[5] != 2:                             # not a handshake record with a ServerHello
        return None
    p = 5 + 4 + 2 + 32
    p += 1 + data[p]                                              # legacy_session_id_echo
    p += 2 + 1                                                    # cipher_suite, legacy_compression_method
    end = p + 2 + struct.unpack("!H", data[p:p + 2])[0]
    p += 2
    found = []
    while p + 4 <= end:
        kind, size = struct.unpack("!HH", data[p:p + 4])
        found.append(kind)
        p += 4 + size
    return found


PSK_POLICY = policy(("psknas", "pskclear", "localhost"))


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskIdentitySniffer(TlsTestCase):
    """accept_control_check_tls() reads the PSK identity of a ClientHello on a "tls = yes" listener of a realm with
    a certificate and PSKs, to select the PSK context."""

    BODY = None
    LISTEN = {"tls": "tls = yes"}
    PEEK = 5 + 16384        # the record header and the largest record (RFC 8446 5.1)

    def start(self, setting=""):
        return self.start_daemon(TLS_REALM % self.paths + PSK.replace("\ttls psk = yes\n", "\ttls psk = yes\n" + setting)
                                 + PSK_POLICY, listen=self.LISTEN)

    def psk_server_hello(self, data):
        d = self.start("\ttls psk key-exchange = auto\n")
        with socket.create_connection((d.address, d.ports["tls"]), timeout=10.0) as s:
            s.sendall(data)
            return server_hello_extensions(s)

    def test_psk_extension_at_the_end_of_the_peek(self):
        """A pre_shared_key extension at the end of a ClientHello of the size of the peek (one TLS record).

        get_tls13_hello_identifier() read the identities length (empty extension) and the identity length (empty
        identities vector) behind the received bytes, behind its buffer under ASan. The worker must go on.
        """
        d = self.start()

        def ext(kind, data):
            return struct.pack("!HH", kind, len(data)) + data

        head = b"\x03\x03" + bytes(32) + b"\x00" + b"\x00\x02\x13\x01" + b"\x01\x00"
        for name, psk in (("empty extension", b""), ("empty identities vector", b"\x00\x00")):
            with self.subTest(name):
                fixed = 5 + 4 + len(head) + 2 + 4 + 4 + len(psk)   # record, handshake, body, extensions length, 2 headers
                extensions = ext(21, bytes(self.PEEK - fixed)) + ext(41, psk)
                body = head + struct.pack("!H", len(extensions)) + extensions
                handshake = b"\x01" + len(body).to_bytes(3, "big") + body
                hello = b"\x16\x03\x03" + struct.pack("!H", len(handshake)) + handshake
                self.assertEqual(len(hello), self.PEEK)
                with socket.create_connection((d.address, d.ports["tls"]), timeout=5.0) as s:
                    s.sendall(hello)
                    server_hello_extensions(s)
                self.assertTrue(self.connect_tls(daemon=d, listener="tls").pap("alice", "alicepw").ok)

    def test_large_psk_client_hello(self):
        """openssl s_client 3.5 sends a PSK ClientHello of 1513 bytes (a post-quantum key share); the sniffer
        peeked at 1024 bytes and gave such a client the certificate context."""
        hello = psk_ke_client_hello(b"psknas", bytes.fromhex(PSK_KEY), padding=1400)
        self.assertGreater(len(hello), 1500)
        found = self.psk_server_hello(hello)
        self.assertIsNotNone(found, "no ServerHello")
        self.assertIn(41, found, "the server did not take the PSK")

    def test_psk_client_hello_followed_by_a_record(self):
        """A ChangeCipherSpec record (RFC 8446 D.4) in the same peek as the ClientHello: the sniffer wanted the
        peek to end with the ClientHello record."""
        hello = psk_ke_client_hello(b"psknas", bytes.fromhex(PSK_KEY))
        found = self.psk_server_hello(hello + b"\x14\x03\x03\x00\x01\x01")
        self.assertIsNotNone(found, "no ServerHello")
        self.assertIn(41, found, "the server did not take the PSK")


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class PskKeyExchange(TlsTestCase):
    """A TLS 1.3 PSK session takes an (EC)DHE exchange unless "tls psk key-exchange" says otherwise.

    With psk_ke alone, the session keys come from the PSK only: whoever
    learns the PSK later decrypts every recorded session. RFC 9257 and
    the ANSSI TLS guide recommend psk_dhe_ke. The default accepted psk_ke
    as well (SSL_OP_ALLOW_NO_DHE_KEX), the same as "auto".
    """

    LISTEN = {"psk": "tls = yes tls psk = yes"}
    BODY = None
    CLIENTS = {}

    def server_extensions(self, setting=""):
        d = self.start_daemon(PSK.replace("\ttls psk = yes\n", "\ttls psk = yes\n" + setting) + PSK_POLICY,
                              listen=self.LISTEN)
        with socket.create_connection((d.address, d.ports["psk"]), timeout=10.0) as s:
            s.sendall(psk_ke_client_hello(b"psknas", bytes.fromhex(PSK_KEY)))
            return server_hello_extensions(s)

    def test_psk_ke_is_refused_by_default(self):
        self.assertIsNone(self.server_extensions())

    def test_psk_ke_is_refused_with_dhe(self):
        self.assertIsNone(self.server_extensions("\ttls psk key-exchange = dhe\n"))

    def test_psk_identity_with_record_version_3_3(self):
        """The PSK identity sniffer of accept_control_check_tls() took only record version 3.1; RFC 8446 5.1 allows 3.3.

        On a "tls = yes" listener of a realm with a certificate and PSKs, the sniffer picks the PSK context.
        """
        body = TLS_REALM % self.paths + PSK.replace("\ttls psk = yes\n", "\ttls psk = yes\n\ttls psk key-exchange = auto\n")
        d = self.start_daemon(body + PSK_POLICY, listen={"tls": "tls = yes"})
        hello = psk_ke_client_hello(b"psknas", bytes.fromhex(PSK_KEY))
        for v in (1, 3):
            with self.subTest(record_version="3.%d" % v), socket.create_connection((d.address, d.ports["tls"]), timeout=10.0) as s:
                s.sendall(hello[:2] + bytes([v]) + hello[3:])
                found = server_hello_extensions(s)
                self.assertIsNotNone(found, "no ServerHello")
                self.assertIn(41, found, "the server did not take the PSK")

    def test_psk_ke_with_auto(self):
        """The ClientHello itself is right: with "auto" the server takes the PSK without a key share."""
        found = self.server_extensions("\ttls psk key-exchange = auto\n")
        self.assertIsNotNone(found, "no ServerHello")
        self.assertIn(41, found, "the server did not take the PSK")
        self.assertNotIn(51, found, "a key share in a psk_ke session")

    def test_psk_dhe_ke_still_works(self):
        """openssl s_client offers psk_dhe_ke: the default must still let it in."""
        d = self.start_daemon(PSK + PSK_POLICY, listen=self.LISTEN)
        sock = tls.PskSocket((d.address, d.ports["psk"]), "psknas", PSK_KEY, timeout=10.0)
        self.assertTrue(self.connect(daemon=d, sock=sock, timeout=10.0).pap("alice", "alicepw").ok)


class ChildRealmTlsSettings(TlsTestCase):
    """A child realm with TLS contexts of its own takes the TLS settings of its parent into these contexts.

    complete_realm() built the contexts of the child before the child took
    the settings of its parent, so the contexts had the defaults.
    """

    BODY = None
    CLIENTS = {"certnas": "/CN=certnas.tactest"}
    PSK_LISTEN = {"psk": "tls = yes tls psk = yes realm = child"}
    # the devices of the child hide the address devices of the parent
    CHILD_PSK = PSK.replace("\ttls cipher-suites = TLS_AES_128_GCM_SHA256\n", "") + "\tdevice lo { address = 127.0.0.0/8 }\n"

    def start(self, parent, child, listen):
        return self.start_daemon(parent + "\trealm child {\n" + child + "\t}\n" + POLICY, listen=listen)

    def psk_login(self, d, *options):
        sock = tls.SClientSocket((d.address, d.ports["psk"]), ["-tls1_3", "-psk_identity", "psknas", "-psk", PSK_KEY]
                                 + list(options), timeout=10.0)
        return self.connect(daemon=d, sock=sock, timeout=10.0).pap("alice", "alicepw").ok

    def assertPskRefused(self, d, *options):
        with self.assertRaises((tacacs.Closed, ConnectionError)):
            self.psk_login(d, *options)

    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_psk_dhe_supported_groups(self):
        d = self.start("\ttls psk dhe-supported-groups = P-384\n", self.CHILD_PSK, self.PSK_LISTEN)
        self.assertTrue(self.psk_login(d, "-groups", "P-384"))
        self.assertPskRefused(d, "-groups", "X25519")

    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_psk_key_exchange(self):
        d = self.start("\ttls psk key-exchange = auto\n", self.CHILD_PSK, self.PSK_LISTEN)
        with socket.create_connection((d.address, d.ports["psk"]), timeout=10.0) as s:
            s.sendall(psk_ke_client_hello(b"psknas", bytes.fromhex(PSK_KEY)))
            found = server_hello_extensions(s)
        self.assertIsNotNone(found, "no ServerHello: the child refused psk_ke")
        self.assertIn(41, found, "the server did not take the PSK")

    @unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
    def test_psk_hint(self):
        """The TLS 1.2 ServerKeyExchange carries the hint; s_client -debug prints it."""
        d = self.start("\ttls psk hint = parenthint\n", self.CHILD_PSK,
                       {"psk": "tls = yes tls psk = yes aaa.protocol = radius.tls realm = child"})
        p = subprocess.run(["openssl", "s_client", "-connect", "%s:%d" % (d.address, d.ports["psk"]), "-tls1_2",
                            "-psk_identity", "psknas", "-psk", PSK_KEY, "-debug"],
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30)
        out = p.stdout.decode("utf-8", "replace")
        self.assertIn("Received PSK identity hint 'parenthint'", out, out[-2000:])

    def test_verify_depth(self):
        """Depth 0 allows no intermediate CA between the client certificate and the trusted root."""
        sub = self.ca.issue("depth-sub", "/O=tactest/CN=tactest depth sub", ca=True)
        crt, key = self.ca.issue("depth-leaf", "/CN=certnas.tactest", issuer=sub)
        chain = self.ca.path("depth-leaf-chain.crt")
        with open(chain, "w") as f:
            f.write(open(crt).read() + open(sub[0]).read())
        child = TLS_REALM % self.paths
        for depth, ok in (("", True), ("\ttls verify-depth = 0\n", False)):
            with self.subTest(depth=depth):
                d = self.start(depth, child, {"tls": "tls = yes realm = child"})
                connect = lambda: self.connect(daemon=d, listener="tls", tls=self.ca.context((chain, key)),
                                               server_hostname="localhost", timeout=10.0)
                if ok:
                    self.assertTrue(connect().pap("alice", "alicepw").ok)
                else:
                    self.assertRefused(connect)

    def test_sni_required(self):
        """The child context had no SNI callback, so the worker refused the connection that had the SNI of the child."""
        child = TLS_REALM % self.paths + "\t\ttls sni = localhost\n"
        d = self.start("\ttls sni required = yes\n", child, {"tls": "tls = yes realm = child"})
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok)

    def test_parse_only_loads_the_ca_file_of_a_child(self):
        """A child without a certificate of its own took the contexts of its parent and did not load its tls ca-file."""
        code, out = parse_realm(self.ca, TLS_REALM % self.paths + '\trealm child {\n\t\ttls ca-file = "/nonexistent/child-ca.pem"\n\t}\n')
        self.assertEqual(code, 78, out[-500:])
        self.assertIn('realm child: tls ca-file "/nonexistent/child-ca.pem": SSL_CTX_load_verify_locations: ', out)

    def test_manual_names_the_ca_file_directive(self):
        """The directive of the manual heading parses; the heading said "tls cafile"."""
        with open(os.path.join(SOURCE, "tac_plus-ng", "doc", "manual.xml")) as f:
            heading = re.search(r"<literal>(tls [a-z-]+) =</literal>\s*<emphasis>\w+</emphasis>\s*</para>\s*"
                                r"<para>Specifies\s+a\s+file\s+with\s+the\s+CAs", f.read())
        self.assertIsNotNone(heading, "manual.xml: no heading before \"Specifies a file with the CAs\"")
        heading = heading.group(1)
        code, out = parse_realm(self.ca, TLS_REALM % self.paths + '\trealm child {\n\t\t%s = "/nonexistent/child-ca.pem"\n\t}\n' % heading)
        self.assertEqual(code, 78, out[-500:])
        self.assertIn('realm child: tls ca-file "/nonexistent/child-ca.pem": SSL_CTX_load_verify_locations: ', out)

    def test_ca_file_of_a_child(self):
        """The child checks a client certificate with its own tls ca-file and the parent with its own; both use the certificate of the parent."""
        other = tls.CA(type(self).__name__ + "-other-ca")
        self.addCleanup(other.remove)
        other_cert = other.issue("certnas", "/CN=certnas.tactest")
        d = self.start(TLS_REALM % self.paths, '\t\ttls ca-file = "%s"\n' % other.cert,
                       {"tls": "tls = yes", "child": "tls = yes realm = child"})

        def login(listener, cert):
            return self.connect(daemon=d, listener=listener, tls=self.ca.context(cert), server_hostname="localhost",
                                timeout=10.0).pap("alice", "alicepw")

        self.assertTrue(login("child", other_cert).ok)
        self.assertRefused(lambda: login("child", self.certs["certnas"]), login=lambda r: r)
        self.assertTrue(login("tls", self.certs["certnas"]).ok)
        self.assertRefused(lambda: login("tls", other_cert), login=lambda r: r)

    def test_ca_file_of_a_child_with_the_server_chain_of_the_parent(self):
        """The parent sends an intermediate CA that OpenSSL takes from its tls ca-file; the child sends it too."""
        sub = self.ca.issue("server-sub", "/O=tactest/CN=tactest server sub", ca=True)
        leaf = self.ca.issue("sub-server", "/O=tactest/CN=localhost", server=True, san="IP:127.0.0.1, IP:::1, DNS:localhost",
                             issuer=sub)
        bundle = self.ca.path("root-and-sub.crt")
        with open(bundle, "w") as out, open(self.ca.cert) as root, open(sub[0]) as f:
            out.write(root.read() + f.read())
        other = tls.CA(type(self).__name__ + "-chain-ca")
        self.addCleanup(other.remove)
        other_cert = other.issue("certnas", "/CN=certnas.tactest")
        child = '\t\ttls ca-file = "%s"\n\t\trealm grandchild {\n\t\t\ttls ca-file = "%s"\n\t\t}\n' % (other.cert, other.cert)
        d = self.start(tls_realm(cert=leaf[0], key=leaf[1], ca=bundle), child,
                       {"tls": "tls = yes", "child": "tls = yes realm = child", "grandchild": "tls = yes realm = grandchild"})
        for listener, cert in (("tls", self.certs["certnas"]), ("child", other_cert), ("grandchild", other_cert)):
            with self.subTest(listener=listener):
                c = self.connect(daemon=d, listener=listener, tls=self.ca.context(cert), server_hostname="localhost", timeout=10.0)
                self.assertTrue(c.pap("alice", "alicepw").ok)


class RecordSizeLimitCase(TlsTestCase):
    """record_size_limit (RFC 8449) through the custom extension of enable_server_record_size_limit().

    tactest/rslclient.c sends the extension, and max_fragment_length if
    asked; it reports the limit of the server, the negotiated
    max_fragment_length and the largest encrypted record it received.
    """

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        try:
            cc = shlex.split(os.environ.get("CC", "")) or ["cc"]
            if not shutil.which(cc[0]):
                raise unittest.SkipTest("no C compiler %s for tactest/rslclient.c" % cc[0])
            p = subprocess.run(cc + ["-E", "-x", "c", "-"], input=b"#include <openssl/ssl.h>\n",
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            if p.returncode:
                raise unittest.SkipTest("no OpenSSL headers (openssl/ssl.h) for %s" % " ".join(cc))
            cls.client = cls.ca.path("rslclient")
            p = subprocess.run(cc + ["-o", cls.client, os.path.join(TACTEST, "rslclient.c"), "-lssl", "-lcrypto"],
                               stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.returncode:
                raise AssertionError("%s does not compile tactest/rslclient.c:\n%s" % (" ".join(cc), p.stdout.decode()))
        except BaseException:
            super().tearDownClass()
            raise

    def handshake(self, version, limit, mfl=0):
        crt, key = self.certs["certnas"]
        port = self.daemon.ports["dtls" if version == "d12" else "tls"]
        out = subprocess.run([self.client, self.daemon.address, str(port), str(version), str(limit), str(mfl), crt, key],
                             stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=20).stdout.decode()
        fields = dict(f.split("=", 1) for f in out.split("\n", 1)[0].split() if "=" in f)
        self.assertEqual(fields.get("handshake"), "ok", out)
        self.assertIn(fields.get("server_ext"), ("0", "1"), out)     # "bad": malformed or below 64
        return {k: int(v) for k, v in fields.items() if k != "handshake"}


class RecordSizeLimit(RecordSizeLimitCase):
    LISTEN = {"tls": "tls = yes"}
    BODY = TLS_REALM + "\ttls min version = TLSv1.2\n" + POLICY
    AEAD_TAG = 16       # TLS 1.3: the record holds the inner plaintext and the tag; rslclient offers AES-GCM only

    def test_no_limit_without_the_extension(self):
        self.assertEqual(self.handshake(13, 0)["server_ext"], 0)

    def test_tls12_limit(self):
        r = self.handshake(12, 1024)
        self.assertEqual(r["server_ext"], 1, r)
        self.assertEqual(r["mfl"], 0, r)

    def test_not_with_max_fragment_length(self):
        """A client that gets both extensions must abort (RFC 8449 section 5), and OpenSSL always answers max_fragment_length."""
        r = self.handshake(12, 1024, mfl=2)
        self.assertEqual(r["mfl"], 2, r)
        self.assertEqual(r["server_ext"], 0, r)

    def test_tls13_limit_holds_for_the_encrypted_handshake(self):
        """The limit holds from EncryptedExtensions on (RFC 8449 section 4); the Certificate record was larger than 600 bytes."""
        r = self.handshake(13, 600)
        self.assertEqual(r["server_ext"], 1, r)
        self.assertGreater(r["max_record"], self.AEAD_TAG, r)    # the client saw encrypted records
        self.assertLessEqual(r["max_record"] - self.AEAD_TAG, 600, r)

    def test_limit_that_openssl_cannot_keep_is_not_acknowledged(self):
        """SSL_set_max_send_fragment() takes no value below 512; in TLS 1.3 the limit includes the content type byte."""
        for version, limit in ((13, 256), (12, 256), (13, 512)):
            with self.subTest(version=version, limit=limit):
                self.assertEqual(self.handshake(version, limit)["server_ext"], 0)
        self.assertEqual(self.handshake(12, 512)["server_ext"], 1)

    def test_limit_of_the_server(self):
        """The server takes records of 2^14 bytes of content; in TLS 1.3 its limit counts the content type byte (RFC 8449 section 4)."""
        self.assertEqual(self.handshake(12, 1024)["server_limit"], 16384)
        self.assertEqual(self.handshake(13, 1024)["server_limit"], 16385)


class RecordSizeLimitDtls(RecordSizeLimitCase):
    """No record_size_limit on DTLS: a DTLS record is not split, so with a limit of 600 OpenSSL refuses to write
    an 800-byte RADIUS answer. Without the extension the client takes records of the usual size (RFC 8449 section 4).
    """

    UDP = True
    LISTEN = {"dtls": "protocol = UDP tls = yes aaa.protocol = radius.dtls"}
    BODY = TLS_REALM + DEVICES.replace("key = ipkey", "key = ipkey\n\t\tradius.key = radsecret") + RADSEC

    def test_no_limit_for_dtls(self):
        self.assertEqual(self.handshake("d12", 0)["server_ext"], 0)
        self.assertEqual(self.handshake("d12", 600)["server_ext"], 0)


class TlsCrlBackend(TlsTestCase):
    """crl backend = mavis: the back-end gets the peer certificate after the handshake, in a CRL request.

    A connection without a peer certificate (plain TCP, a TLS client without one) gets no request.
    Only OK keeps the configured device; FAIL, ERROR, NOTFOUND and an answer without a result refuse.
    """

    LISTEN = {"tls": "tls = yes"}  # noqa: RUF012
    BODY = Stub.module(childs=(1, 1)) + TLS_REALM + "\tcrl backend = mavis\n" + POLICY
    LOOKUP = {}  # noqa: RUF012  (the answers to the requests before the certificate check)

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)

    def login_tls(self, result):
        self.stub.set(result=dict(self.LOOKUP, CRL=result))
        try:
            return self.connect_tls().pap("alice", "alicepw").ok
        except (OSError, tacacs.Closed):
            return False

    def assertRefusedAfterCheck(self, result):
        before = len(self.stub.requests())
        self.assertFalse(self.login_tls(result))
        reqs = self.stub.requests()[before:]
        self.assertEqual([r["type"] for r in reqs], [*self.LOOKUP, "CRL"])
        self.assertIn("sha256=", reqs[-1]["certdata"] or "")

    def test_no_client_certificate_gets_no_request(self):
        self.stub.set(result={"CRL": "NAK"})
        before = len(self.stub.requests(type="CRL"))
        self.assertTrue(self.connect_tls(client=None, source="127.0.0.9").pap("alice", "alicepw").ok)
        self.assertEqual(self.stub.requests(type="CRL")[before:], [])

    def test_plain_tcp_gets_no_request(self):
        before = len(self.stub.requests(type="CRL"))
        with self.daemon.connect() as c:
            self.assertTrue(c.pap("alice", "alicepw").ok)
        self.assertEqual(self.stub.requests(type="CRL")[before:], [])

    def test_certificate_goes_to_the_backend(self):
        before = len(self.stub.requests())
        self.assertTrue(self.login_tls("ACK"))
        reqs = self.stub.requests()[before:]
        self.assertEqual([r["type"] for r in reqs], [*self.LOOKUP, "CRL"])
        self.assertIn("sha256=", reqs[-1]["certdata"] or "")

    def test_fail_refuses(self):
        self.assertRefusedAfterCheck("NAK")

    def test_error_refuses(self):
        self.assertRefusedAfterCheck("ERROR")

    def test_notfound_refuses(self):
        self.assertRefusedAfterCheck("NOTFOUND")

    def test_no_result_refuses(self):
        self.assertRefusedAfterCheck("DOWN")


class TlsCrlBackendMavisDevice(TlsCrlBackend):
    """As TlsCrlBackend, for a device with mavis backend = yes: the CRL request comes after the HOST request.

    An OK answer to the HOST request does not let the certificate pass.
    """

    BODY = (Stub.module(childs=(1, 1)) + TLS_REALM + "\tcrl backend = mavis\n"
            + DEVICES.replace('welcome banner = "certnas\\n"', 'welcome banner = "certnas\\n"\n\t\tmavis backend = yes') + policy())
    LOOKUP = {"HOST": "ACK"}  # noqa: RUF012

    def test_host_fail_sends_no_crl_request(self):
        before = len(self.stub.requests())
        self.stub.set(result={"HOST": "NAK", "CRL": "ACK"})
        try:
            ok = self.connect_tls().pap("alice", "alicepw").ok
        except (OSError, tacacs.Closed):
            ok = False
        self.assertFalse(ok)
        self.assertEqual([r["type"] for r in self.stub.requests()[before:]], ["HOST"])


class TlsCrlBackendErrorStartsFallback(TlsTestCase):
    """crl backend = mavis: an ERROR on the certificate check of a device starts the fallback period."""

    LISTEN = {"tls": "tls = yes"}  # noqa: RUF012
    DEVICES = DEVICES
    LOOKUP = {}  # noqa: RUF012  (the answers to the requests before the certificate check)
    FALLBACK = "\tauthentication fallback = permit\n\tuser rescue {\n\t\tfallback-only\n\t\tpassword pap = clear rescuepw\n\t}\n"

    @classmethod
    def setUpClass(cls):
        cls.BODY = Stub.module(childs=(1, 1)) + TLS_REALM + "\tcrl backend = mavis\n" + cls.FALLBACK + cls.DEVICES + policy()
        super().setUpClass()

    def test_error_starts_the_fallback_period(self):
        stub = Stub(self.daemon)
        self.assertEqual(self.connect().pap("rescue", "rescuepw").status_name, "FAIL")
        stub.set(result=dict(self.LOOKUP, CRL="ERROR"))
        self.assertRefused(lambda: self.connect_tls())
        self.assertEqual([r["type"] for r in stub.requests()], [*self.LOOKUP, "CRL"])
        self.assertEqual(self.connect().pap("rescue", "rescuepw").status_name, "PASS")


class TlsCrlBackendErrorStartsFallbackMavisDevice(TlsCrlBackendErrorStartsFallback):
    """As TlsCrlBackendErrorStartsFallback, for a device with mavis backend = yes: HOST, then CRL."""

    DEVICES = DEVICES.replace('welcome banner = "certnas\\n"', 'welcome banner = "certnas\\n"\n\t\tmavis backend = yes')
    LOOKUP = {"HOST": "ACK"}  # noqa: RUF012


class TlsCrlBackendLongChain(TlsTestCase):
    """crl backend = mavis: a device chain too long for a MAVIS request is refused without a request."""

    LISTEN = {"tls": "tls = yes"}  # noqa: RUF012
    FALLBACK = "\tauthentication fallback = permit\n\tuser rescue {\n\t\tfallback-only\n\t\tpassword pap = clear rescuepw\n\t}\n"

    @classmethod
    def setUpClass(cls):
        cls.BODY = Stub.module(childs=(1, 1)) + TLS_REALM + "\tcrl backend = mavis\n" + cls.FALLBACK + DEVICES + policy()
        super().setUpClass()

    def test_chain_longer_than_half_the_buffer_passes(self):
        stub = Stub(self.daemon)
        stub.set(result={"CRL": "ACK"})
        before = len(stub.requests())
        crt, key = self.certs["certnas"]
        self.certs["halfchain"] = (chain_file(self.ca, crt, 70), key)
        self.assertTrue(self.connect_tls(client="halfchain").pap("alice", "alicepw").ok)
        reqs = stub.requests()[before:]
        self.assertEqual([r["type"] for r in reqs], ["CRL"])
        self.assertGreater(len(reqs[0]["certdata"]), 32767)

    def test_long_chain_is_refused(self):
        stub = Stub(self.daemon)
        stub.set(result={"CRL": "ACK"})
        crt, key = self.certs["certnas"]
        self.certs["longchain"] = (chain_file(self.ca, crt, 120), key)
        before = len(stub.requests())
        self.assertRefused(lambda: self.connect_tls(client="longchain"))
        self.assertEqual(stub.requests()[before:], [])
        self.assertEqual(self.connect().pap("rescue", "rescuepw").status_name, "FAIL")


class TlsCrlBackendNoModule(TlsTestCase):
    """crl backend = mavis without a MAVIS module: no answer approves the certificate."""

    LISTEN = {"tls": "tls = yes"}  # noqa: RUF012
    BODY = TLS_REALM + "\tcrl backend = mavis\n" + POLICY

    def test_certificate_refused(self):
        self.assertRefused(lambda: self.connect_tls())


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class TlsCrlBackendPsk(TlsTestCase):
    """crl backend = mavis: a TLS PSK connection has no peer certificate, so it gets no request."""

    LISTEN = {"psk": "tls = yes tls psk = yes"}  # noqa: RUF012
    BODY = Stub.module(childs=(1, 1)) + PSK + "\tcrl backend = mavis\n" + policy(("psknas", "localhost"))
    CLIENTS = {}  # noqa: RUF012
    connect_psk = Psk.connect_psk

    def test_psk_gets_no_request(self):
        stub = Stub(self.daemon)
        self.assertTrue(self.connect_psk().pap("alice", "alicepw").ok)  # the stub answers NOTFOUND to a CRL request
        self.assertEqual(stub.requests(), [])


class TlsCrlBackendLatency(TlsTestCase):
    """crl backend = mavis: ${mavis.latency} of a device has the time of the CRL answer."""

    LISTEN = {"tls": "tls = yes"}  # noqa: RUF012
    LATENCY_LOG = """
\tlog latencylog {
\t\tdestination = "$tmp/latency.log"
\t\tconnection format = "latency=$${mavis.latency}\\n"
\t}
\tconnection log = latencylog
"""

    @classmethod
    def setUpClass(cls):
        cls.BODY = (Stub.module(childs=(1, 1), script='\t\tscript out { if ($$RESULT == "NAK") set $$TACTYPE = "INFO" }')
                    + cls.LATENCY_LOG + TLS_REALM + "\tcrl backend = mavis\n" + DEVICES + policy())
        super().setUpClass()

    def latencies(self, result):
        """The ${mavis.latency} values of the connection log, with a CRL answer that the stub holds for 0.5 s."""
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
        try:
            with self.connect_tls() as c:
                ok = c.pap("alice", "alicepw").ok
        except (tacacs.Closed, ssl.SSLError, ConnectionError):
            ok = False
        t.join()
        deadline = time.monotonic() + 5
        values = []
        while time.monotonic() < deadline:
            if os.path.exists(path):
                with open(path) as f:
                    f.seek(offset)
                    values = [int(v) for v in re.findall(r"latency=(\d+)", f.read())]
            if values and max(values) >= 400:
                break
            time.sleep(0.05)
        return ok, values

    def test_latency_of_the_crl_answer(self):
        ok, values = self.latencies("ACK")
        self.assertTrue(ok)
        self.assertGreaterEqual(max(values, default=0), 400, values)

    def test_latency_of_an_answer_without_a_valid_result(self):
        ok, values = self.latencies("NAK")  # the script out makes it an INFO answer: the CRL request gets no valid result
        self.assertFalse(ok)
        self.assertGreaterEqual(max(values, default=0), 400, values)


@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class TlsMavisDevicePskQuote(TlsTestCase):
    """mavis backend = yes: a PSK identity with a quote does not go into CERTDATA (the quote would end the field).

    The PSK identity selects the device by its name.
    """

    LISTEN = {"psk": "tls = yes tls psk = yes"}  # noqa: RUF012
    BODY = (Stub.module(childs=(1, 1)) + "\ttls psk = yes\n\ttls cipher-suites = TLS_AES_128_GCM_SHA256\n"
            "\tdevice \"q\\\"x\" {\n\t\ttls psk id = \"q\\\"x\"\n\t\ttls psk key = hex %s\n\t\tmavis backend = yes\n\t}\n"
            "\tdevice pskp {\n\t\ttls psk id = pskp\n\t\ttls psk key = hex %s\n\t\tmavis backend = yes\n\t}\n"
            % (PSK_KEY, PSK_KEY) + policy(("pskp", "localhost")))
    CLIENTS = {}  # noqa: RUF012
    connect_psk = Psk.connect_psk

    def certdata(self, identity):
        stub = Stub(self.daemon)
        stub.set(result={"HOST": "ACK"})
        before = len(stub.requests(type="HOST"))
        self.assertTrue(self.connect_psk(identity=identity).pap("alice", "alicepw").ok)
        reqs = stub.requests(type="HOST")[before:]
        self.assertTrue(reqs, "no HOST request went out")
        return reqs[0]["certdata"]

    def test_identity_without_quote(self):
        self.assertEqual(self.certdata("pskp"), 'pskid="pskp"')

    def test_identity_with_quote(self):
        self.assertIsNone(self.certdata('q"x'))


@unittest.skipIf(crl_perl_missing(), crl_perl_missing())
class TlsCrlPerlModule(CrlPerlModuleBasedir, TlsTestCase):
    """crl backend = mavis with the shipped mavis_tacplus-ng_crl.pl: the CRL request checks the device certificate.

    The device has no mavis backend = yes. The stub before the module records each request and gives it to the module
    without a result.
    """

    LISTEN = {"tls": "tls = yes"}  # noqa: RUF012
    BODY = Stub.module(childs=(1, 1)) + CRL_PL_MODULE + TLS_REALM + "\tcrl backend = mavis\n" + POLICY
    CLIENTS = {"certnas": "/CN=certnas.tactest", "revoked": "/CN=certnas.tactest"}  # noqa: RUF012

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(result={"*": "DOWN"})

    def crl_requests(self, before):
        reqs = self.stub.requests()[before:]
        self.assertEqual([r["type"] for r in reqs], ["CRL"])
        self.assertIn("serial=", reqs[0]["certdata"] or "")

    def test_unrevoked_certificate_passes(self):
        before = len(self.stub.requests())
        self.assertTrue(self.connect_tls().pap("alice", "alicepw").ok)
        self.crl_requests(before)

    def test_revoked_certificate_is_refused(self):
        revoke(self, self.certs["revoked"])
        before = len(self.stub.requests())
        self.assertRefused(lambda: self.connect_tls(client="revoked"))
        self.crl_requests(before)


@unittest.skipIf(crl_perl_missing(), crl_perl_missing())
@unittest.skipUnless("psk" in features(), "the build has no TLS PSK")
class TlsCrlPerlModulePsk(CrlPerlModuleBasedir, TlsTestCase):
    """crl backend = mavis with mavis_tacplus-ng_crl.pl: a TLS PSK connection has no certificate and gets no request."""

    LISTEN = {"psk": "tls = yes tls psk = yes"}  # noqa: RUF012
    BODY = Stub.module(childs=(1, 1)) + CRL_PL_MODULE + PSK + "\tcrl backend = mavis\n" + policy(("psknas", "localhost"))
    CLIENTS = {}  # noqa: RUF012
    connect_psk = Psk.connect_psk

    def test_psk_gets_no_request(self):
        stub = Stub(self.daemon)
        stub.set(result={"*": "DOWN"})
        self.assertTrue(self.connect_psk().pap("alice", "alicepw").ok)
        self.assertEqual(stub.requests(), [])


class TlsCrlBackendNoAnswer(TlsTestCase):
    """crl backend = mavis with a remote module that does not answer: the certificate does not pass."""

    LISTEN = {"tls": "tls = yes"}  # noqa: RUF012
    DEVICES = DEVICES

    @classmethod
    def setUpClass(cls):
        cls.silent = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        cls.silent.bind(("127.0.0.1", 0))
        cls.BODY = ("\tmavis module = remote {\n\t\ttimeout = 1\n\t\ttries = 2\n"
                    "\t\tserver { address = 127.0.0.1 port = %d }\n\t}\n" % cls.silent.getsockname()[1]
                    + TLS_REALM + "\tcrl backend = mavis\n" + cls.DEVICES + policy())
        super().setUpClass()

    @classmethod
    def tearDownClass(cls):
        super().tearDownClass()
        cls.silent.close()

    def test_timeout_refuses_the_certificate(self):
        self.assertRefused(lambda: self.connect_tls())


class TlsCrlBackendNoAnswerMavisDevice(TlsCrlBackendNoAnswer):
    """As TlsCrlBackendNoAnswer, for a device with mavis backend = yes: the certificate check still needs an answer."""

    DEVICES = DEVICES.replace('welcome banner = "certnas\\n"', 'welcome banner = "certnas\\n"\n\t\tmavis backend = yes')


class TlsMavisDeviceNoClientCert(TlsTestCase):
    """mavis backend = yes, a TLS client without a certificate: the HOST request after the handshake has no CERTDATA."""

    LISTEN = {"tls": "tls = yes"}  # noqa: RUF012
    BODY = Stub.module(childs=(1, 1)) + TLS_REALM + """
	device ipnas {
		address = 127.0.0.9
		key = ipkey
		tls.peer.cert.validation = none
		mavis backend = yes
	}
""" + policy(devices=("ipnas", "localhost"))

    def test_host_lookup_without_certificate(self):
        stub = Stub(self.daemon)
        stub.set(hosts={"127.0.0.9": "{ }"})
        c = self.connect_tls(client=None, source="127.0.0.9")
        self.assertTrue(c.pap("alice", "alicepw").ok)
        reqs = stub.requests(type="HOST")
        self.assertTrue(reqs)
        self.assertEqual([r["certdata"] for r in reqs], [None] * len(reqs))

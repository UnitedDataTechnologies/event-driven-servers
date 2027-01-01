"""The warning at the start for a listener that takes TACACS+ and RADIUS only because nothing limits it."""

import os
import re
import select
import socket
import syslog
import time
import unittest

from tactest import LINUX, DaemonTestCase, Syslog, config, detect, features, needs_loopback_net, needs_syslog, syslog_outside
from tactest.daemon import alive
from test_radius import POLICY, ProtocolProbes
from test_radius_udp_queue import SpawndHook, c_compiler

SCM_MAX = 5     # mavis/scm.h

# "users min = 1": a second connection that the first worker still holds goes to the second worker
TWO_WORKERS = config.BASE.replace("spawn { instances min = 1 instances max = 1 }",
                                  "spawn { instances min = 2 instances max = 2 users min = 1 users max = 10 }")
DROPPED = re.compile(rb"spawnd did not send (\d+) of (\d+) listeners to the worker for its checks")
ANY_PROTOCOL = re.compile(r'listener \[127\.0\.0\.1\]:(\d+) accepts TACACS\+ and RADIUS; set "aaa\.protocol" to limit it$')


class ListenerProtocolWarning(ProtocolProbes, DaemonTestCase):
    """A TCP listener that takes TACACS+ and RADIUS only because nothing limits it: one warning at the start.

    spawnd gives its listeners to the first worker that it starts, and that worker logs the warning once
    for each such listener. "aaa.protocol" on the listener or "aaa.protocol.allowed" in its realm limits
    it. A UDP or DTLS listener takes RADIUS only. Without a RADIUS dictionary, no listener takes RADIUS.
    """

    CONFIG = None
    LISTEN = {
        "tacacs": "aaa.protocol = tacacs.tcp",
        "tacacs-realm": "realm = tacacs-only",
        "radius-tls-realm": "realm = radius-tls",
        "radius-realm": "realm = radius-only",
        "mixed-realm": "realm = mixed",
        "udp": "protocol = UDP",
    }
    TLS_LISTEN = {
        "tls": "tls = yes",
        "tls-mixed": "tls = yes realm = mixed",             # TLS only: the realm allows neither protocol on TLS
        "auto-split": "tls = auto realm = radius-tls",      # TACACS+ on plain TCP, RADIUS on TLS
        "dtls": "protocol = UDP tls = yes",
    }
    REALMS = """
	realm tacacs-only { aaa.protocol.allowed = tacacs }
	realm radius-tls { aaa.protocol.allowed = tacacs.tcp, radius.tls }
	realm radius-only { aaa.protocol.allowed = radius }
	realm mixed { aaa.protocol.allowed = tacacs.tcp, radius.tcp }
"""

    def listen(self):
        return dict(self.LISTEN, **(self.TLS_LISTEN if "openssl" in features() else {}))

    def start(self, body=POLICY + REALMS, start=None, **kw):
        kw.setdefault("listen", self.listen())
        kw.setdefault("template", TWO_WORKERS)
        return (start or self.start_daemon)(body, debug=1 << 14, **kw)     # the warnings to stderr

    def stderr(self, d):
        with open(d.stderr_path) as f:
            return f.read()

    def warnings(self, d):
        return [int(m.group(1)) for m in map(ANY_PROTOCOL.search, self.stderr(d).splitlines()) if m]

    def warned_ports(self, d):
        """The ports of the warnings; both workers have read their spawnd messages when each answered a request."""
        with d.connect() as first, d.connect() as second:
            self.assertTrue(first.pap("alice", "alicepw").ok)
            self.assertTrue(second.pap("alice", "alicepw").ok)
        return self.warnings(d)

    def synced(self, log):
        """The syslog messages, with all that the daemon sent before the call: a marker comes after them."""
        marker = b"tactest-marker-%d-%d" % (os.getpid(), len(log.messages))
        with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as s:
            s.sendto(marker, log.sock.getsockname())
        deadline = time.monotonic() + 5
        while marker not in log.messages and time.monotonic() < deadline:
            time.sleep(0.02)
        self.assertIn(marker, log.messages)
        return list(log.messages)

    def wait_gone(self, pids, timeout=10.0):
        deadline = time.monotonic() + timeout
        while any(alive(pid) for pid in pids) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertFalse([pid for pid in pids if alive(pid)], "workers did not exit")

    def test_one_warning_for_each_listener_that_takes_both(self):
        d = self.start()
        expected = [d.port, d.ports["mixed-realm"]] + [d.ports[n] for n in ("tls", "auto-split") if n in d.ports]
        self.assertEqual(sorted(self.warned_ports(d)), sorted(expected))
        if LINUX:
            self.assertEqual(len(d.workers()), 2, "the test needs two workers")

    @needs_loopback_net
    def test_listener_without_limits_still_takes_radius(self):
        d = self.start()
        self.assertEqual(self.radius_tcp(daemon=d), "Access-Accept")
        self.assertEqual(self.radius_tcp("mixed-realm", daemon=d), "Access-Accept")
        for listener in ("tacacs", "tacacs-realm", "radius-tls-realm"):
            self.assertTrue(self.tacacs_answers(listener, daemon=d), listener)     # the listener is there
            with self.assertRaises(ConnectionError, msg=listener):     # reject_conn() closes it
                self.radius_tcp(listener, daemon=d)

    def test_no_warning_without_a_radius_dictionary(self):
        d = self.start("""
	user alice { password pap = clear alicepw }
	ruleset { rule { script { permit } } }
""" + self.REALMS)
        self.assertEqual(self.warned_ports(d), [])

    def test_warning_names_the_bound_port_of_port_zero(self):
        d = self.start(spawnd="\tlisten { address = 127.0.0.1 port = 0 }\n")
        ports = set(self.warned_ports(d)) - {d.port, d.ports["mixed-realm"], d.ports.get("tls"), d.ports.get("auto-split")}
        self.assertEqual(len(ports), 1, self.stderr(d))
        d.ports["zero"] = ports.pop()
        self.assertNotEqual(d.ports["zero"], 0)
        self.assertTrue(self.tacacs_answers("zero", daemon=d))

    def test_one_warning_again_after_sighup(self):
        """A SIGHUP starts spawnd again, and its first new worker logs the warning again."""
        d = self.start()
        self.assertEqual(self.warned_ports(d).count(d.port), 1)
        retired = d.workers()
        d.reload()
        self.wait_gone(retired)     # the retired workers have no connections: a new baseline after they exit
        d.baseline = detect.Baseline(d, since=d.baseline)
        self.assertEqual(self.warned_ports(d).count(d.port), 2)

    def test_warning_for_a_listener_with_a_host_name(self):
        """getaddrinfo() gives the address of the listener: spawnd copies only the bytes of its family."""
        d = self.start(spawnd="\tlisten { address = localhost port = 0 }\n")
        named = re.compile(r'listener \[([^]]+)\]:(\d+) accepts TACACS\+ and RADIUS; set "aaa\.protocol" to limit it$')
        self.warned_ports(d)
        ports = {int(m.group(2)) for m in map(named.search, self.stderr(d).splitlines()) if m}
        self.assertEqual(len(ports - {d.port, d.ports["mixed-realm"], d.ports.get("tls"), d.ports.get("auto-split")}), 1, self.stderr(d))

    def test_no_check_in_single_process_mode(self):
        """As the manual tells: without a worker, no process gets the listeners for the check."""
        d = self.start(spawnd="\tsingle process = yes\n", template=config.BASE)
        with d.connect() as c:
            self.assertTrue(c.pap("alice", "alicepw").ok)
        self.assertTrue(d.single_process)
        self.assertIn("login for 'alice'", self.stderr(d))     # the debug output of the daemon is there
        self.assertEqual(self.warnings(d), [])

    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    def test_warning_has_the_syslog_priority_warning(self):
        """Without a debug mask the warning goes to syslog, with the priority LOG_WARNING."""
        if syslog_outside(self):
            return
        log = Syslog(self)
        d = self.start_daemon(POLICY + self.REALMS, listen=self.listen(), template=TWO_WORKERS)
        with d.connect() as first, d.connect() as second:     # the workers log before they reply
            self.assertTrue(first.pap("alice", "alicepw").ok)
            self.assertTrue(second.pap("alice", "alicepw").ok)
        text = b"listener [127.0.0.1]:%d accepts TACACS+ and RADIUS; " % d.port
        lines = [m for m in self.synced(log) if text in m]
        self.assertEqual(len(lines), 1, log.messages)
        self.assertEqual(int(re.match(rb"<(\d+)>", lines[0]).group(1)) & 7, syslog.LOG_WARNING, lines[0])

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    @needs_syslog
    def test_full_socket_to_the_first_worker_does_not_stop_spawnd(self):
        """The first worker reads its listeners after its configuration: spawnd does not wait for that.

        The socket to the worker takes only some of the 17 listeners; spawnd drops the rest after the first
        send that fails, and logs that once.
        """
        if not c_compiler():    # before the namespace: a skip in it fails the test
            self.skipTest("no C compiler for the LD_PRELOAD hook")
        if syslog_outside(self):
            return
        log = Syslog(self)
        hook = SpawndHook(self)
        hook.arm("pause-send-%d" % SCM_MAX)
        many = {"l%d" % i: "" for i in range(16)}
        d = self.start(start=hook.start_daemon, listen=many, spawnd="\ttcp bufsize = 2048\n")
        hook.wait(True)
        deadline = time.monotonic() + 5
        while len(d.workers()) < 2 and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertEqual(len(d.workers()), 2, "spawnd did not start the second worker")
        hook.go()
        warned = self.warned_ports(d)
        self.assertTrue(0 < len(warned) < 17, warned)
        self.assertEqual(len(warned), len(set(warned)), warned)
        dropped = [m for m in map(DROPPED.search, self.synced(log)) if m]
        self.assertEqual([(int(m.group(1)), int(m.group(2))) for m in dropped], [(17 - len(warned), 17)], log.messages)

if __name__ == "__main__":
    unittest.main()

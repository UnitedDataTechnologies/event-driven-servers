"""Signal handlers: the daemons do the work of SIGTERM and SIGHUP in the event loop, not in the handler."""

import errno
import os
import select
import signal
import socket
import subprocess
import threading
import time
import unittest

from tactest import Daemon, DaemonTestCase, Syslog, config, needs_syslog, needs_wchan, program, syslog_outside, wchan
from tactest.daemon import STOP_TIMEOUT, catches_sigterm, free_udp_port, prefix, sanitizer_env

TAC_PLUS = os.access(os.path.join(prefix(), "sbin", "tac_plus"), os.X_OK)

POLICY = """
	user alice { password pap = clear alicepw }
	ruleset {
		rule { script { permit } }
	}
"""


def wait_for(test, condition, message, timeout=10):
    deadline = time.monotonic() + timeout
    while not condition():
        test.assertLess(time.monotonic(), deadline, message)
        select.select([], [], [], 0.02)


def in_syslog(pid):
    """True if pid waits to send to /dev/log: the queue of the socket is full."""
    try:
        return wchan(pid) == "unix_wait_for_peer"
    except FileNotFoundError:
        return False


def voluntary_switches(pid):
    with open("/proc/%d/status" % pid) as f:
        return next(int(line.split()[1]) for line in f if line.startswith("voluntary_ctxt_switches:"))


class SigtermWhileStarting(DaemonTestCase):
    """SIGTERM while a daemon with "single process = yes" logs its start: it exits.

    The test lets one message to /dev/log through at a time, until the daemon catches SIGTERM and waits in syslog().
    A handler that logs then waits for the lock that the interrupted syslog() call holds.
    """

    CONFIG = None

    def start_in_syslog(self, log, body, **kw):
        d = Daemon(body, name=self.id().split(".")[-1], spawnd="\tsingle process = yes\n", **kw)
        self._scratch.append(d)
        self.addCleanup(self._finish_daemon, d, False)
        log.pause()
        # start() waits until the daemon catches SIGTERM; it waits in syslog() before that
        starting = threading.Thread(target=d.start, kwargs={"may_exit": True})
        starting.start()
        self.addCleanup(starting.join)
        deadline = time.monotonic() + 20
        while d.proc is None or not in_syslog(d.pid):
            self.assertLess(time.monotonic(), deadline, "the daemon did not wait in syslog()")
            select.select([], [], [], 0.01)
        while not catches_sigterm(d.pid):
            switches = voluntary_switches(d.pid)
            log.sock.recv(1 << 16)  # one free place in the queue: one syslog() call of the daemon goes through
            # the daemon waits again, in its next syslog() call
            while not (voluntary_switches(d.pid) > switches and in_syslog(d.pid)):
                self.assertIsNone(d.proc.poll(), "the daemon exited")
                self.assertLess(time.monotonic(), deadline, "the daemon did not wait in syslog() again")
                select.select([], [], [], 0.01)
        return d

    def check(self, body, **kw):
        if syslog_outside(self):
            return
        log = Syslog(self)
        d = self.start_in_syslog(log, body, **kw)
        os.kill(d.pid, signal.SIGTERM)
        select.select([], [], [], 0.2)
        log.resume()
        try:
            self.assertEqual(d.proc.wait(10), 0)
        except subprocess.TimeoutExpired:
            self.fail("the daemon did not exit after SIGTERM (wchan %s)" % wchan(d.pid))

    @needs_syslog
    @needs_wchan
    def test_tac_plus_ng(self):
        self.check(POLICY)

    @program("tac_plus")
    @unittest.skipUnless(TAC_PLUS, "no tac_plus in the installation under test")
    @needs_syslog
    @needs_wchan
    def test_tac_plus(self):
        self.check("", program="tac_plus", template=config.TAC_PLUS)


def refuses(address):
    """True if a TCP connect to address is refused: nothing listens there."""
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.settimeout(2)
        try:
            s.connect(address)
        except ConnectionRefusedError:
            return True
        return False


def udp_free(address):
    """True if this test can bind address: no UDP socket of the daemon holds it."""
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        try:
            s.bind(address)
        except OSError as e:
            if e.errno == errno.EADDRINUSE:
                return False
            raise
        return True


class SingleProcessStop(DaemonTestCase):
    """SIGTERM or SIGHUP to a daemon with "single process = yes": it closes its listeners, ends the connections that
    it has, and then exits."""

    CONFIG = None
    SPAWND = "\tsingle process = yes\n"

    def check(self, signum):
        d = self.start_daemon(POLICY, spawnd=self.SPAWND, udp=True, check=False)  # the daemon exits
        held = self.connect(daemon=d)
        self.assertEqual(held.pap("alice", "alicepw").status_name, "PASS")
        os.kill(d.pid, signum)
        # the daemon takes the signal in periodics(), each 2 s
        # spawnd_close_listeners() closes one listener after the other
        wait_for(self, lambda: refuses(d.addr) and udp_free(d.udp_addr), "a listener is still open after the signal")
        self.assertIsNone(d.proc.poll(), "the daemon exited before its last connection ended")
        self.assertEqual(held.pap("alice", "alicepw").status_name, "PASS", "the held connection ended")
        held.close()
        try:
            self.assertEqual(d.proc.wait(STOP_TIMEOUT), 0)
        except subprocess.TimeoutExpired:
            self.fail("the daemon did not exit after its last connection ended")

    def test_sigterm(self):
        self.check(signal.SIGTERM)

    def test_sighup(self):
        self.check(signal.SIGHUP)


MAVISD = os.path.join(prefix(), "sbin", "mavisd")


@unittest.skipUnless(os.path.exists(MAVISD), "no installed mavisd")
class MavisdSigterm(DaemonTestCase):
    """SIGTERM while mavisd logs: mavisd logs "SIGTERM: Terminating" and exits.

    mavisd logs its statistics each second. The test stops reading /dev/log, so the next syslog() call of mavisd waits
    with the lock of syslog() held, and then sends SIGTERM.
    """

    CONFIG = None

    @needs_syslog
    @needs_wchan
    def test_sigterm_while_mavisd_logs(self):
        if syslog_outside(self):
            return
        log = Syslog(self)
        cfg = self.scratch_file("mavisd.cfg", """id = mavisd {
	listen = { address = 127.0.0.1 port = %d }
	stat period = 1
	mavis module = null { }
}
""" % free_udp_port("127.0.0.1"))
        tmp = os.path.dirname(cfg)
        with open(os.path.join(tmp, "mavisd.log"), "wb") as out:
            p = subprocess.Popen([MAVISD, cfg], stdin=subprocess.DEVNULL, stdout=out, stderr=out,
                                 env=sanitizer_env(tmp))
        self.addCleanup(p.wait)
        self.addCleanup(p.kill)
        wait_for(self, lambda: catches_sigterm(p.pid), "mavisd did not catch SIGTERM")
        log.pause()
        wait_for(self, lambda: in_syslog(p.pid), "mavisd did not wait in syslog()")
        os.kill(p.pid, signal.SIGTERM)
        select.select([], [], [], 0.2)
        log.resume()
        try:
            self.assertEqual(p.wait(10), 0)
        except subprocess.TimeoutExpired:
            self.fail("mavisd did not exit after SIGTERM (wchan %s)" % wchan(p.pid))
        wait_for(self, lambda: any(b"SIGTERM: Terminating" in m for m in log.messages), "no log line of the exit")

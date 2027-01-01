"""MAVIS: the external and external-mt modules end a request that the back-end does not answer in "timeout" seconds.

The request gets MAVIS_TIMEOUT, as from the remote module. The external module stops the child of the request and
starts a new one; the external-mt module drops a late answer. tac_plus-ng handles the timeout as for the remote module
(test_mavis_unsent.py): the classes at the end run those tests with a back-end that does not answer.
"""

import json
import os
import signal
import subprocess
import sys
import time
import unittest

import test_mavis_unsent as unsent
from tactest import DaemonTestCase, concurrently, config, tacacs
from tactest import mavis_timeout_backend as backend
from tactest.daemon import parse_only, prefix, sanitizer_env
from test_mavis import BACKEND, PERMIT

HAS_MT = os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so"))
MT_ONLY = unittest.skipUnless(HAS_MT, "configure builds external-mt only if it finds pthread")
TIMEOUT = 2
assert backend.SLOW < TIMEOUT < backend.LATE


def module(name, behaviour, journal, timeout, extra=""):
    """A "mavis module" block for the back-end of tactest/mavis_timeout_backend.py."""
    mode = "plain" if name == "external" else "mt"
    return f"""
	mavis module = {name} {{
{extra}		exec = "{sys.executable}" "{sys.executable}" "-I" "{backend.__file__}" "{mode}" "{behaviour}" "{journal}"
		timeout = {timeout}
	}}
"""


def journal(path):
    """The requests that the back-end got: (pid, attributes)."""
    try:
        with open(path) as f:
            return [(e["pid"], e["av"]) for e in map(json.loads, f)]
    except FileNotFoundError:
        return []


class ExternalTimeout(DaemonTestCase):
    """The external module with one child: a request that the child does not answer in time ends, and the module
    starts a new child."""

    CONFIG = None
    MODULE = "external"

    def setUp(self):
        super().setUp()
        self.journal = os.path.join(os.path.dirname(self.scratch_file("x", "")), "journal")
        childs = "\t\tchilds min = 1\n\t\tchilds max = 1\n" if self.MODULE == "external" else ""
        self.d = self.start_daemon(module(self.MODULE, "users", self.journal, TIMEOUT, childs) + BACKEND + PERMIT)

    def requests(self):
        """(pid, user) of each request."""
        return [(pid, av.get("4")) for pid, av in journal(self.journal)]

    def pap(self, user):
        """The status of a PAP login and the seconds until the reply."""
        with self.d.connect(timeout=TIMEOUT + 8) as c:
            start = time.monotonic()
            status = c.pap(user, "pw").status_name
        return status, time.monotonic() - start

    def forget_stopped(self, user):
        """external stops the child that has the request of user: the detectors do not count it."""
        for pid, name in self.requests():
            if name == user:
                self.d.baseline.forget(pid)

    def test_no_answer(self):
        """The login fails after the timeout; the next login gets the answer of the back-end."""
        status, seconds = self.pap("hang")
        self.forget_stopped("hang")
        self.assertEqual(status, "FAIL")
        self.assertGreaterEqual(seconds, TIMEOUT - 0.5)
        self.assertEqual(self.pap("alice")[0], "PASS")
        self.assertEqual([user for _, user in self.requests()], ["hang", "alice"])

    def test_slow_answer(self):
        """An answer before the timeout applies, and the answer stops the timer: the child stays."""
        status, seconds = self.pap("slow")
        self.assertEqual(status, "PASS")
        self.assertGreaterEqual(seconds, backend.SLOW - 0.5)
        time.sleep(TIMEOUT)
        self.assertEqual(self.pap("alice")[0], "PASS")
        self.assertEqual(len({pid for pid, _ in self.requests()}), 1)

    def test_dropped_request(self):
        """The client closes the connection while the back-end holds the request. After the timeout, the module
        takes the next request."""
        with self.d.connect() as c:
            c.send(tacacs.Packet.authen_start(user="hang", data="pw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                              version=tacacs.VERSION_ONE))
            deadline = time.monotonic() + 10
            while not self.requests():
                self.assertLess(time.monotonic(), deadline, "the back-end got no request")
                time.sleep(0.02)
        self.forget_stopped("hang")
        # the timer of the dropped request runs out before the next request
        time.sleep(TIMEOUT + 0.5)
        self.assertEqual(self.pap("alice")[0], "PASS")
        self.assertEqual([user for _, user in self.requests()], ["hang", "alice"])

    def test_late_answer(self):
        """The NAK that comes after the timeout does not apply to the next request: bob gets the ACK of his own
        answer before his timeout."""
        self.assertEqual(self.pap("late")[0], "FAIL")
        self.forget_stopped("late")
        self.assertEqual(self.pap("bob")[0], "PASS")
        self.assertEqual(self.pap("alice")[0], "PASS")
        self.check_late_child()

    def check_late_child(self):
        """external: the module stopped the child of "late", and a new child answered the next requests."""
        (late_pid, _), (bob_pid, _), (alice_pid, _) = self.requests()
        self.assertNotEqual(late_pid, bob_pid)
        self.assertEqual(bob_pid, alice_pid)
        self.assertFalse(os.path.exists(self.journal + ".late"))

    def test_timeout_below_1(self):
        """timeout = 0 is a parse error."""
        cfg = self.scratch_file("zero.cfg", config.render(body=module(self.MODULE, "users", self.journal, 0)))
        code, out = parse_only(cfg)
        self.assertGreater(code, 0, out)
        self.assertIn("timeout must be at least 1 second", out)


@MT_ONLY
class ExternalMtTimeout(ExternalTimeout):
    """The external-mt module: its back-end gets the next requests while one request has no answer."""

    MODULE = "external-mt"

    def forget_stopped(self, user):
        """external-mt does not stop its back-end."""

    def check_late_child(self):
        """external-mt: the back-end sent the late NAK while it had the request of bob, and it stays."""
        self.assertTrue(os.path.exists(self.journal + ".late"))
        self.assertEqual(len({pid for pid, _ in self.requests()}), 1)


LARGE_REQUEST = 5000        # bytes of a custom attribute; more than 8000 give an empty value (LOG_LINE_MAX)


@MT_ONLY
@unittest.skipUnless(sys.platform.startswith("linux"), "F_SETPIPE_SZ and FIONREAD of a pipe")
@unittest.skipUnless(os.sysconf("SC_PAGE_SIZE") < LARGE_REQUEST, "the one-page pipe must be smaller than a request")
class ExternalMtQueuedRequestTimeout(DaemonTestCase):
    """external-mt: a request that times out while it waits in the output queue of the worker does not go to the
    back-end later. A request that the back-end got a part of goes on, so that the stream stays whole."""

    CONFIG = None
    # each request is larger than the one-page pipe of the stalled back-end, so that the pipe takes only a part of it
    LARGE = '\tmavis format custom_0 = "%s"\n' % ("x" * LARGE_REQUEST)

    def test_queued_request(self):
        path = os.path.join(os.path.dirname(self.scratch_file("x", "")), "journal")
        d = self.start_daemon(module("external-mt", "stall", path, TIMEOUT) + BACKEND + PERMIT + self.LARGE)
        plug = d.connect(timeout=TIMEOUT + 8)
        self.addCleanup(plug.close)
        # the connection starts the worker and its back-end: the pipe must be small before the first request
        deadline = time.monotonic() + 10
        while not os.path.exists(path + ".ready"):
            self.assertLess(time.monotonic(), deadline, "the back-end did not start")
            time.sleep(0.02)
        s = plug.session()
        s.send(tacacs.Packet.authen_start(user="plug", data="pw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                          version=tacacs.VERSION_ONE))
        deadline = time.monotonic() + 10
        while not self.level(path):
            self.assertLess(time.monotonic(), deadline, "no request in the pipe to the back-end")
            time.sleep(0.02)
        with d.connect(timeout=TIMEOUT + 8) as c:
            self.assertEqual(c.pap("dave", "pw").status_name, "FAIL")
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        open(path + ".go", "w").close()
        with d.connect(timeout=TIMEOUT + 8) as c:
            self.assertEqual(c.pap("carol", "pw").status_name, "PASS")
        self.assertEqual([av.get("4") for _, av in journal(path)], ["plug", "carol"])

    @staticmethod
    def level(path):
        """The bytes in the stdin pipe of the stalled back-end."""
        try:
            with open(path + ".level") as f:
                return int(f.read() or 0)
        except FileNotFoundError:
            return 0


class StoppedChildrenAreNotThrottled(DaemonTestCase):
    """external starts no new child for some seconds after 30 children ended at their first request in 30 seconds.
    A child that the module stopped after the timeout does not count, so a request after many timeouts gets a child."""

    CONFIG = None
    CHILDS = 4
    STOPPED = 30 + CHILDS   # with a count, the last CHILDS children get no new child

    def test_request_after_many_timeouts(self):
        path = os.path.join(os.path.dirname(self.scratch_file("x", "")), "journal")
        childs = f"\t\tchilds min = 1\n\t\tchilds max = {self.CHILDS}\n"
        d = self.start_daemon(module("external", "users", path, 1, childs) + BACKEND + PERMIT)

        def hang(_):
            with d.connect(timeout=30) as c:
                return c.pap("hang", "pw").status_name

        self.assertEqual(concurrently(hang, range(self.STOPPED)), ["FAIL"] * self.STOPPED)
        for pid, _ in journal(path):
            d.baseline.forget(pid)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")


def running(pid):
    """The back-end process pid has not ended (the worker ignores SIGCHLD, so no zombie stays)."""
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


class StoppedChildEnds(DaemonTestCase):
    """external stops a child that does not answer in time with SIGKILL. A back-end that ignores SIGTERM ends too, so
    the children that time out do not add up next to the children of "childs max"."""

    CONFIG = None

    def test_child_that_ignores_sigterm(self):
        path = os.path.join(os.path.dirname(self.scratch_file("x", "")), "journal")
        childs = "\t\tchilds min = 1\n\t\tchilds max = 1\n"
        d = self.start_daemon(module("external", "users", path, 1, childs) + BACKEND + PERMIT)
        for _ in range(3):
            with d.connect(timeout=10) as c:
                self.assertEqual(c.pap("deaf", "pw").status_name, "FAIL")
        pids = [pid for pid, _ in journal(path)]
        self.assertEqual(len(pids), 3)
        live = pids
        try:
            deadline = time.monotonic() + 5
            while live and time.monotonic() < deadline:
                time.sleep(0.05)
                live = [pid for pid in live if running(pid)]
            self.assertEqual(live, [])
        finally:
            for pid in pids:
                d.baseline.forget(pid)
            for pid in live:
                os.kill(pid, signal.SIGKILL)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")


class MavistestTimeout(DaemonTestCase):
    """mavistest (no event loop): the module gives the request back after the timeout. mavistest shows only an answer
    with MAVIS_FINAL, so it shows none."""

    CONFIG = None

    def mavistest(self, name):
        path = os.path.join(os.path.dirname(self.scratch_file("x", "")), "journal")
        cfg = self.scratch_file("mavistest.cfg", "id = test {" + module(name, "silent", path, 1) + "}\n")
        start = time.monotonic()
        p = subprocess.run([os.path.join(prefix(), "bin", "mavistest"), cfg, "test", "TACPLUS", "bob", "pw"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=30, env=sanitizer_env(),
                           check=False)
        seconds = time.monotonic() - start
        stderr = p.stderr.decode(errors="replace")
        self.assertEqual(p.returncode, 0, stderr)
        self.assertIn("\nInput ", stderr)
        self.assertNotIn("\nOutput ", stderr)
        self.assertGreaterEqual(seconds, 0.5)
        self.assertEqual([av.get("4") for _, av in journal(path)], ["bob"])

    def test_external(self):
        self.mavistest("external")

    @MT_ONLY
    def test_external_mt(self):
        self.mavistest("external-mt")


# tac_plus-ng with a back-end that does not answer: the tests of test_mavis_unsent.py for a request that times out

class SilentBackend:
    """The back-end gets each request and does not answer; replaces unsent.SilentServer in its subclasses."""

    MODULE = "external"

    @classmethod
    def silent_module(cls, script=""):
        return module(cls.MODULE, "silent", "$tmp/journal", 1, script)

    def setUp(self):
        self.seen = 0
        super().setUp()
        # external stops the children of the requests; the back-end of external-mt stays
        if self.MODULE == "external":
            self.baseline.forget_mavis_children()

    def requests(self):
        """The requests since the last call, as {attribute number: value}."""
        got = journal(os.path.join(self.daemon.tmp, "journal"))
        new, self.seen = got[self.seen:], len(got)
        return [av for _, av in new]


class ExternalNoAnswer(SilentBackend, unsent.NoAnswer):
    pass


class ExternalCachedUser(SilentBackend, unsent.CachedUser):
    pass


class ExternalCachedPasswordTimeout(SilentBackend, unsent.CachedPasswordTimeout):
    pass


class ExternalDaclNameTimeout(SilentBackend, unsent.DaclNameTimeout):
    pass


class ExternalHostLookupAfterAPermitTimeout(SilentBackend, unsent.HostLookupAfterAPermitTimeout):
    pass


@MT_ONLY
class ExternalMtNoAnswer(ExternalNoAnswer):
    MODULE = "external-mt"


@MT_ONLY
class ExternalMtCachedUser(ExternalCachedUser):
    MODULE = "external-mt"


@MT_ONLY
class ExternalMtCachedPasswordTimeout(ExternalCachedPasswordTimeout):
    MODULE = "external-mt"


@MT_ONLY
class ExternalMtDaclNameTimeout(ExternalDaclNameTimeout):
    MODULE = "external-mt"


@MT_ONLY
class ExternalMtHostLookupAfterAPermitTimeout(ExternalHostLookupAfterAPermitTimeout):
    MODULE = "external-mt"


if __name__ == "__main__":
    unittest.main()

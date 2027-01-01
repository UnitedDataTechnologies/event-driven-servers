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

"""The harness checks itself: a green run must prove that crashes are seen.

Each test starts its own daemon, breaks it on purpose and asserts that the
detectors (tactest/detect.py) notice. Without these, a green run would not
show that a crash had been looked for.
"""

import ast
import contextlib
import errno
import glob
import io
import json
import os
import re
import resource
import select
import shlex
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import unittest
from unittest import mock
from xml.etree import ElementTree

import program_of_change
import tactest
from tactest import (LINUX, SUPPRESSIONS, Closed, DaemonTestCase, ProtocolError, Syslog, config, detect,
                     needs_loopback_net, needs_syslog, needs_udp_diag, needs_unix_diag, needs_wchan, sanitizers,
                     syslog_outside, tls, wchan)
from tactest import daemon, mavis_stub
from tactest.daemon import SYSCALL_MACHINE, Daemon, endpoint, features_from_output, fstat_bound, proc_stat, sockstat_listening
from tactest.failing_alloc import FailingAlloc
import test_process

POLICY = """
	device single {
		address = 127.0.0.3
		key = tactest
		single-connection = yes
	}
	user alice {
		password login = clear alicepw
		password pap = clear alicepw
	}
	ruleset {
		rule { script { permit } }
	}
"""

UBSAN_WAIT = 5.0

# UBSan check name in ubsan.supp: the text of its runtime error
UBSAN_MESSAGES = {
    "bounds": "out of bounds for type",
    "nonnull-attribute": "null pointer passed as argument",
    "vla-bound": "variable length array bound evaluates to non-positive value",
    "signed-integer-overflow": "cannot be represented in type",
}


def _pap(d):
    with d.connect(timeout=2.0) as c:
        c.pap("alice", "alicepw")


def _author(d):
    with d.connect(timeout=2.0) as c:
        c.author("alice", ["service=shell", "cmd="])


def _acct(d):
    with d.connect(timeout=2.0) as c:
        c.acct("alice", ["task_id=1", "service=shell"])


def _two_sessions(d):
    """Two open sessions on one connection whose ids differ by more than INT_MAX.

    The ids read the same in either byte order, so the daemon compares
    0x7f00007f with (int) 0x80000080 on any host.
    """
    with d.connect(timeout=2.0, source="127.0.0.3", single_connect=True) as c:
        c.session(0x7F00007F).start(user="alice")
        c.session(0x80000080).start(user="alice")


# every reply type, and a connection with two sessions: each has its own findings
REQUESTS = (_pap, _author, _acct, _two_sessions)


def poll(fn, timeout):
    """Call fn() until it returns something true or the deadline passes."""
    deadline = time.monotonic() + timeout
    while True:
        value = fn()
        if value or time.monotonic() > deadline:
            return value
        select.select([], [], [], 0.05)


def suppressions(path=SUPPRESSIONS):
    """[(check, function)] of the active lines of a UBSan suppressions file."""
    out = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line and not line.startswith("#"):
                check, function = line.split(":", 1)
                out.append((check, function))
    return out


class Harness(DaemonTestCase):
    CONFIG = None       # every test starts and breaks its own daemon

    def start(self, body=POLICY, **kw):
        """A daemon this test is about to break: no crash detectors at the end, but no leftovers either."""
        d = self.start_daemon(body, check=False, **kw)
        with daemon.cpu_bound_connection(d) as c:     # a worker serves this daemon; the reply can be slow under load
            self.assertTrue(c.pap("alice", "alicepw").ok)
        return d

    def only_worker(self, d):
        if not LINUX:
            self.skipTest("worker discovery needs /proc")
        # a worker on its way out may still be listed for a moment
        workers = poll(lambda: len(d.workers()) == 1 and d.workers(), 5)
        self.assertTrue(workers, "expected exactly one worker, got %s" % d.workers())
        return next(iter(workers))

    def test_harness_clean_daemon_has_no_problems(self):
        d = self.start()
        self.assertEqual(detect.Baseline(d).check(), [])

    def test_harness_detects_crash(self):
        """kill -SEGV of a worker: the debug-cmd marker sees it, or with ASan the sanitizer report."""
        d = self.start()
        base = detect.Baseline(d)
        os.kill(self.only_worker(d), signal.SIGSEGV)
        # ASan owns SIGSEGV (allow_user_segv_handler=0); otherwise the daemon's handler runs debug-cmd
        if "address" in sanitizers("tac_plus-ng"):
            detector, name = base.sanitizer, "sanitizer report"
        else:
            detector, name = base.marker, "debug-cmd marker"
        problems = poll(detector, 10)
        self.assertTrue(problems, "SIGSEGV of a worker went unnoticed by the %s" % name)
        print("\n  detected: %s" % problems[0].splitlines()[0], end=" ", flush=True)

    def test_harness_detects_abort(self):
        """SIGABRT is blocked in the worker and acted on in periodics: census, with polling."""
        d = self.start()
        base = detect.Baseline(d)
        os.kill(self.only_worker(d), signal.SIGABRT)
        self.assertTrue(poll(base.census, 15), "SIGABRT of a worker went unnoticed")

    def test_harness_forget_mavis_children_keeps_a_worker_gone_between_the_scans(self):
        """A worker that exits after snapshot() and before workers() stays in the census."""
        d = self.start()
        worker = self.only_worker(d)
        snapshot = d.snapshot

        def snapshot_then_kill():
            found = snapshot()
            os.kill(worker, signal.SIGKILL)
            # not "worker not in d.workers()": /proc/<pid>/exe goes before the process ends, and the
            # exit of a sanitizer build with its large mappings is long enough for census() to see it alive
            self.assertTrue(poll(lambda: not detect.alive(worker), 10), "the worker did not exit")
            return found

        d.snapshot = snapshot_then_kill
        base = detect.Baseline(d)
        del d.snapshot
        self.assertIn(worker, base.processes)
        base.forget_mavis_children()
        self.assertEqual(base.census(), ["process %d below the master died during the test" % worker])

    def test_harness_detects_hang(self):
        d = self.start()
        base = detect.Baseline(d)
        worker = self.only_worker(d)
        os.kill(worker, signal.SIGSTOP)
        self.addCleanup(self._cont, worker)
        problems = base.hang()
        self.assertTrue(problems and "hung" in problems[0], problems)

    @staticmethod
    def _cont(pid):
        try:
            os.kill(pid, signal.SIGCONT)
        except OSError:
            pass

    def test_harness_detects_socket_held(self):
        d = self.start()
        worker = self.only_worker(d)
        # the worker closes the connection of start() after the client: a Baseline before that counts it
        self.assertTrue(poll(lambda: detect.tcp_sockets(worker) == 0, 5), daemon.tcp_fds(worker))
        base = detect.Baseline(d)
        c = d.connect()
        self.addCleanup(c.close)
        self.assertTrue(c.pap("alice", "alicepw").ok)
        problems = base.sockets_held()
        self.assertTrue(problems and "TCP sockets" in problems[0], problems)
        c.close()
        self.assertEqual(base.sockets_held(), [])

    def test_harness_reads_the_findings_of_the_start(self):
        """A crash marker and a sanitizer report that the daemon writes during its start are findings of the test."""
        def write_findings():   # in spawnd before its execve(); start_daemon() adds the daemon to _scratch first
            tmp = self._scratch[-1].tmp
            with open(os.path.join(tmp, detect.CRASH_FILE), "a") as f:
                f.write("4242\n")
            with open(os.path.join(tmp, "ubsan.4242"), "a") as f:
                f.write("runtime error: during the start\n")
        d = self.start_daemon(POLICY, preexec_fn=write_findings)
        marker, sanitizer = d.baseline.marker(), d.baseline.sanitizer()
        d.baseline = None       # the findings are the subject of this test, not a failure of it
        self.assertEqual(marker, ["worker crashed (SIGSEGV handler ran for pid 4242)"])
        self.assertEqual([p.splitlines()[0] for p in sanitizer], ["sanitizer report ubsan.4242:"])

    def test_harness_log_offset_after_a_record_in_progress(self):
        """A record that is not complete when a test starts belongs to the earlier test: the log offset of the Baseline
        is after its line feed. A log in Daemon unterminated (its format writes no line feed) gets its size."""
        d = self.start_daemon(POLICY, unterminated=("eol",))
        path, eol = os.path.join(d.tmp, "authorization.log"), os.path.join(d.tmp, "eol.log")
        for name, text in ((path, "earlier line\nhalf of a rec"), (eol, "record without a line feed")):
            with open(name, "a") as f:
                f.write(text)

        def complete():
            with open(path, "a") as f:
                f.write("ord\n")
        writer = threading.Timer(0.5, complete)
        writer.start()
        self.addCleanup(writer.join)
        base = detect.Baseline(d, since=d.baseline)
        writer.join()
        with open(path, "a") as f:
            f.write("line of the test\n")
        self.assertEqual(d.read_log("authorization", base.logs["authorization"]), "line of the test\n")
        self.assertEqual(base.logs["eol"], os.path.getsize(eol))

    def test_harness_detects_report_between_tests(self):
        """A report written after one test's check is the next test's finding, not lost."""
        d = self.start()
        first = detect.Baseline(d)
        self.assertEqual(first.check(), [])
        with open(os.path.join(d.tmp, detect.CRASH_FILE), "a") as f:
            f.write("4242\n")
        second = detect.Baseline(d, since=first)
        self.assertEqual(len(second.marker()), 1, "lost between two tests")
        self.assertEqual(len(first.shutdown()), 1, "lost at shutdown")
        second.check()
        self.assertEqual(detect.Baseline(d, since=second).marker(), [], "reported twice")

    @unittest.skipUnless(LINUX, "worker discovery needs /proc")
    def test_harness_finds_the_workers_of_a_program_that_is_a_link(self):
        """sbin/<program> links to a file of another name: spawnd execs the link, so the workers have its name."""
        real = daemon.binary(self.PROGRAM)
        top = daemon.scratch_dir("link-prefix")
        self.addCleanup(shutil.rmtree, top)
        os.makedirs(os.path.join(top, "prefix", "sbin"))
        os.makedirs(os.path.join(top, "other"))
        for name in os.listdir(daemon.prefix()):
            if name != "sbin":
                os.symlink(os.path.join(daemon.prefix(), name), os.path.join(top, "prefix", name))
        for name in os.listdir(os.path.dirname(real)):
            os.symlink(os.path.join(os.path.dirname(real), name), os.path.join(top, "prefix", "sbin", name))
        os.unlink(os.path.join(top, "prefix", "sbin", self.PROGRAM))
        shutil.copy2(real, os.path.join(top, "other", "other-name"))
        os.symlink(os.path.join(top, "other", "other-name"), os.path.join(top, "prefix", "sbin", self.PROGRAM))
        env = mock.patch.dict(os.environ, {"TACTEST_PREFIX": os.path.join(top, "prefix")})
        env.start()
        self.addCleanup(env.stop)
        d = self.start()
        self.assertEqual(len(d.workers()), 1, d.descendants())

    @unittest.skipUnless(LINUX, "process discovery needs /proc")
    def test_harness_descendants_without_children_files(self):
        """Without children files (no CONFIG_PROC_CHILDREN), descendants() reads all of /proc once and finds the same tree."""
        body = POLICY + """
	mavis module = external {
		exec = %s sleep 3600
		childs min = 2
		childs max = 2
	}
""" % shutil.which("sleep")
        d = self.start(body)
        self.only_worker(d)
        tree = poll(lambda: len(d.descendants()) >= 3 and d.descendants(), 5)
        self.assertTrue(tree, "expected a worker and two MAVIS children, got %s" % d.descendants())
        scans, scan = [], daemon.all_processes

        def counted():
            scans.append(1)
            return scan()
        with mock.patch.object(daemon, "PROC_CHILDREN", False), mock.patch.object(daemon, "all_processes", counted):
            self.assertEqual(d.descendants(), tree)
        self.assertEqual(len(scans), 1)

    @unittest.skipUnless(LINUX, "process discovery needs /proc")
    def test_harness_census_leaves_out_llvm_symbolizer(self):
        """A sanitizer runtime starts llvm-symbolizer as a child of a worker; it ends with the worker. Not a crash.

        A MAVIS child with that name stands in for it; a MAVIS child with another name that dies is still reported.
        The stand-in is a link with that name to Python, which reads its input to the end: the worker keeps the pipe
        open. Not a link to sleep: a multi-call coreutils (uutils) exits at once when it does not know the name.
        """
        links = daemon.scratch_dir("symbolizer")
        self.addCleanup(shutil.rmtree, links)
        script = os.path.join(links, "read-input.py")
        with open(script, "w") as f:
            f.write("import sys\nsys.stdin.buffer.read()\n")
        for name in ("llvm-symbolizer", "other"):
            with self.subTest(name=name):
                path = os.path.join(links, name)
                os.symlink(sys.executable, path)
                # argv[0] is the path of the Python of the tests: Python finds its library from it
                d = self.start(POLICY + "\tmavis module = external {\n\t\texec = \"%s\" \"%s\" \"%s\"\n"
                               "\t\tchilds min = 1\n\t\tchilds max = 1\n\t}\n"
                               % tuple(p.replace("$", "$$") for p in (path, sys.executable, script)))
                worker = self.only_worker(d)
                child = poll(lambda: [p for p in daemon.children(worker) if daemon.proc_name(p) == name], 5)
                self.assertTrue(child, "no MAVIS child %s" % name)
                base = detect.Baseline(d)
                os.kill(child[0], signal.SIGKILL)
                self.assertTrue(poll(lambda: not detect.alive(child[0]), 10), "the MAVIS child did not exit")
                died = ["process %d below the master died during the test" % child[0]]
                self.assertEqual(base.census(), [] if name == "llvm-symbolizer" else died)

    def test_harness_teardown_kills_detached_processes(self):
        """Workers setsid() and spawn MAVIS children: all must be gone after stop()."""
        if not LINUX:
            self.skipTest("process discovery needs /proc")
        # "exec = <path> <argv0> <args>": two children that never answer
        body = POLICY + """
	mavis module = external {
		exec = %s sleep 3600
		childs min = 2
		childs max = 2
	}
""" % shutil.which("sleep")
        d = self.start(body)
        worker = self.only_worker(d)
        procs = poll(lambda: len(d.descendants()) >= 3 and d.descendants(), 5)
        self.assertTrue(procs, "expected a worker and two MAVIS children, got %s" % d.descendants())
        # stop() has to find the children itself, as when a worker dies between two looks
        for pid in procs:
            if pid != worker:
                d.seen.pop(pid, None)
        # orphan the MAVIS children the way a crashing worker would
        os.kill(worker, signal.SIGKILL)
        children = [p for p in procs if p != worker]
        orphaned = poll(lambda: all((proc_stat(p) or ("X", 0))[1] != worker for p in children), 5)
        self.assertTrue(orphaned, "the MAVIS children were not reparented")
        self.assertEqual(d.stop(remove=False), [])
        survivors = [p for p, s in procs.items() if detect.alive(p, s)]
        self.assertEqual(survivors, [])

    @unittest.skipUnless(LINUX, "process discovery needs /proc")
    def test_harness_teardown_kills_a_process_that_forks_all_the_time(self):
        """A MAVIS child starts a chain: each process forks and exits at once. stop() ends the chain.

        A process of the chain lives for one fork, so a look at /proc rarely sees it, and a kill by PID after a look
        comes too late. Each process adds a byte to a file; the chain ends by itself after 300 s if stop() misses it.
        After stop(), no process of the session of the MAVIS child may be left, also not a stopped one.
        """
        count = self.scratch_file("chain.count", "")
        script = self.scratch_file("chain.py", textwrap.dedent("""\
            import os, sys, time
            end = time.monotonic() + 300
            if os.fork() == 0:
                fd = os.open(%r, os.O_WRONLY | os.O_APPEND)
                while time.monotonic() < end:
                    os.write(fd, b".")
                    if os.fork():
                        os._exit(0)
                os._exit(0)
            sys.stdin.buffer.read()
            """ % count))
        d = self.start(POLICY + "\tmavis module = external {\n\t\texec = \"%s\" \"%s\" \"%s\"\n"
                       "\t\tchilds min = 1\n\t\tchilds max = 1\n\t}\n"
                       % tuple(p.replace("$", "$$") for p in (sys.executable, sys.executable, script)))
        self.assertTrue(poll(lambda: os.path.getsize(count) > 100, 10), "the chain did not start")
        (child,) = [pid for pid in d.descendants() if (proc_stat(pid) or ("X", 0))[1] in d.workers()]
        session = proc_stat(child)[3]
        self.assertEqual(d.stop(remove=False), [])
        size = os.path.getsize(count)
        time.sleep(1)
        self.assertEqual(os.path.getsize(count), size, "the chain survived stop()")
        left = [pid for pid, (state, _, _, sid) in daemon.all_processes().items()
                if sid == session and state not in ("Z", "X")]
        self.assertEqual(left, [], "processes of the session of the MAVIS child after stop()")

    def test_harness_reload_waits_for_new_generation(self):
        d = self.start()
        d.reload(POLICY.replace("alicepw", "newpw"))
        with d.connect() as c:
            self.assertTrue(c.pap("alice", "newpw").ok)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "FAIL")

    def _ubsan_run(self, path):
        """Start a daemon with the suppressions in path, send requests, wait for UBSan reports."""
        d = self.start_daemon(POLICY, check=False, suppressions=path,
                              name="ubsan-%s" % os.path.basename(path))
        base = detect.Baseline(d)
        for request in REQUESTS:
            try:
                request(d)
            except (OSError, Closed, ProtocolError):
                pass                    # halt_on_error=1 may stop the worker mid-reply
        # a finding outside the request path (io_poll) needs a periodic tick
        return poll(base.sanitizer, UBSAN_WAIT)

    @needs_loopback_net
    def test_harness_ubsan_suppressions_are_needed(self):
        """Every line of ubsan.supp still fires without it, and none fires with the whole file.

        An unused suppression is silently ignored, so a fixed finding would
        otherwise leave a line behind that hides the next one.
        """
        if "undefined" not in sanitizers("tac_plus-ng"):
            self.skipTest("built without UBSan")
        lines = suppressions()
        self.assertTrue(lines)
        self.assertEqual(self._ubsan_run(SUPPRESSIONS), [], "a finding ubsan.supp does not cover")
        for check, function in lines:
            with self.subTest(suppression="%s:%s" % (check, function)):
                path = os.path.join(self._scratch[0].tmp, "without-%s.supp" % function)
                with open(path, "w") as f:
                    f.writelines("%s:%s\n" % line for line in lines if line != (check, function))
                reports = "\n".join(self._ubsan_run(path))
                self.assertIn(check, UBSAN_MESSAGES, "add the runtime error text of %s to UBSAN_MESSAGES" % check)
                self.assertIn(UBSAN_MESSAGES[check], reports,
                              "drop %s:%s from ubsan.supp, it no longer fires" % (check, function))
                if "#0 " in reports:        # some reports come without a stack trace
                    self.assertIn(" in %s " % function, reports)


class SyslogPause(DaemonTestCase):
    CONFIG = None

    @needs_syslog
    @needs_wchan
    def test_failure_while_paused(self):
        """A test fails while Syslog is paused: its cleanups resume the reading, and its daemon stops on SIGTERM."""
        if syslog_outside(self):
            return
        daemons = []

        class Paused(DaemonTestCase):
            CONFIG = None

            def runTest(test):
                log = Syslog(test)
                d = test.start_daemon(test_process.POLICY, check=False)
                daemons.append(d)
                test_process.wait_for(test, d.workers, "no worker")
                (worker,) = d.workers()
                log.pause()
                # the master logs the end of the worker
                os.kill(worker, signal.SIGKILL)
                test_process.wait_for(test, lambda: wchan(d.pid) == "unix_wait_for_peer",
                                      "the master did not wait in syslog()")
                test.fail("failed on purpose")

        result = unittest.TestResult()
        Paused().run(result)
        self.assertEqual(result.errors, [])
        self.assertEqual([err.splitlines()[-1] for _, err in result.failures], ["AssertionError: failed on purpose"])
        # SIGTERM: terminate() exits with 0
        self.assertEqual([d.proc.returncode for d in daemons], [0])
        # kept for an unexpected failure
        for d in daemons:
            d.remove()


def quoted_source_values(source, name="TLS_OPTIONS"):
    """The lines of f-strings for name (a dict key or a keyword) that put a value in quotes.

    The LDAP back-ends evaluate TLS_OPTIONS as Perl or Python source: a
    quote in the value ends such a string. Make the literal of the value
    with repr() or perl_string().
    """
    found = set()
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Dict):
            values = [v for k, v in zip(node.keys, node.values) if isinstance(k, ast.Constant) and k.value == name]
        elif isinstance(node, ast.keyword) and node.arg == name:
            values = [node.value]
        else:
            continue
        for value in values:
            parts = value.values if isinstance(value, ast.JoinedStr) else []
            for before, part in zip(parts, parts[1:]):
                if (isinstance(part, ast.FormattedValue) and isinstance(before, ast.Constant)
                        and before.value.endswith(("'", '"'))):
                    found.add(value.lineno)
    return sorted(found)


class ListenerPorts(DaemonTestCase):
    """Each listener of a daemon start gets its own port."""

    CONFIG = None
    LISTEN = {"a": "", "b": "", "c": "", "u1": "protocol = UDP", "u2": "protocol = UDP"}

    def test_distinct_ports(self):
        d = self.start_daemon(POLICY, udp=True, listen=self.LISTEN)
        tcp = [d.port] + [d.ports[n] for n in ("a", "b", "c")]
        udp = [d.udp_port] + [d.ports[n] for n in ("u1", "u2")]
        self.assertEqual(len(set(tcp)), len(tcp), tcp)
        self.assertEqual(len(set(udp)), len(udp), udp)

    def unbound_only(self):
        """The template with its listener on an address that is not local (EADDRNOTAVAIL).

        spawnd binds all listeners before it exits: no listener may bind, or the readiness check can see it first.
        """
        if daemon.local_address("192.0.2.1"):    # an address of the host, or ip_nonlocal_bind
            self.skipTest("192.0.2.1 can bind on this host")
        first = "\tlisten { address = $address port = $port }\n"
        self.assertIn(first, config.BASE)
        return config.BASE.replace(first, "\tlisten { address = 192.0.2.1 port = $port }\n")

    def test_may_exit(self):
        """may_exit: start() returns a spawnd that exited at its start, with its exit code."""
        d = Daemon(POLICY, name=self.id().split(".")[-1], template=self.unbound_only())
        self._scratch.append(d)
        self.addCleanup(self._finish_daemon, d, False)
        d.start(may_exit=True)
        self.assertEqual((d.proc.returncode, d.exit_code), (daemon.EX_TEMPFAIL, daemon.EX_TEMPFAIL))

    def test_exit_at_the_start_fails(self):
        """Without may_exit, an exit at the start is a DaemonError with the bind error of one start, and exit_code has the code."""
        with self.assertRaisesRegex(daemon.DaemonError, "exited with code %d during startup" % daemon.EX_TEMPFAIL) as e:
            self.start_daemon(POLICY, template=self.unbound_only())
        d = self._scratch[-1]
        self.assertEqual(d.exit_code, daemon.EX_TEMPFAIL)
        with open(d.stderr_path, errors="replace") as f:
            binds = re.findall(r"bind to \[192\.0\.2\.1\]:\d+ failed: .*", f.read())
        self.assertEqual(len(binds), 1, binds)     # one start of spawnd
        self.assertIn(binds[0], str(e.exception))

    @unittest.skipUnless(LINUX, "reads /proc/<pid>/fd")
    def test_stdin_goes_to_spawnd(self):
        r, w = os.pipe()
        self.addCleanup(os.close, r)
        self.addCleanup(os.close, w)
        d = self.start_daemon(POLICY, stdin=r)
        self.assertEqual(os.stat("/proc/%d/fd/0" % d.pid).st_ino, os.fstat(r).st_ino)


def process_with_a_child(test):
    """(pid, child pid, start time of the child): a shell with a child, a new process with a reused PID in the tests."""
    other = subprocess.Popen(["sh", "-c", "sleep 60 & echo $!; wait"], stdout=subprocess.PIPE, text=True)
    test.addCleanup(other.wait)     # the shell reaps its child and exits
    test.addCleanup(other.stdout.close)
    child = int(other.stdout.readline())
    start = daemon.proc_stat(child)[2]
    test.addCleanup(lambda: daemon.alive(child, start) and os.kill(child, signal.SIGKILL))
    return other.pid, child, start


@unittest.skipUnless(LINUX, "Daemon.descendants() reads /proc")
class StopAfterReap(DaemonTestCase):
    """Daemon.stop() kills no process through a PID that it saw before the reap of the master: the PID can be reused."""

    CONFIG = None

    def test_no_kill_in_a_second_stop(self):
        """A test can stop its daemon before the cleanup stops it again; the second stop() kills nothing."""
        d = self.start_daemon(POLICY, check=False)     # check=False: the test stops the daemon
        self.assertEqual(d.stop(remove=False), [])
        pid, child, start = process_with_a_child(self)
        # new processes with the PID of the master and of a worker
        d.proc.pid = pid
        d.seen[child] = start
        self.assertEqual(d.stop(remove=False), [])
        self.assertTrue(daemon.alive(child, start), "the second stop() killed a process with a reused PID")

    def test_no_search_below_a_reaped_master(self):
        """stop() does not look for descendants of a master that start() reaped: its PID can name another process now."""
        d = Daemon(POLICY, name=self.id().split(".")[-1], template=ListenerPorts.unbound_only(self))
        self._scratch.append(d)
        self.addCleanup(self._finish_daemon, d, False)
        d.start(may_exit=True)
        self.assertEqual(d.proc.returncode, daemon.EX_TEMPFAIL)
        pid, child, start = process_with_a_child(self)
        d.proc.pid = pid
        self.assertEqual(d.stop(remove=False), [])
        self.assertTrue(daemon.alive(child, start), "stop() killed a child of the new process with the PID of the master")


@needs_udp_diag
class UdpSockets(unittest.TestCase):
    """daemon.udp_sockets() shows the UDP sockets of one port, also while other UDP sockets of the host close."""

    CHURN = """import socket, time
end = time.monotonic() + %f
while time.monotonic() < end:
    socks = [socket.socket(socket.AF_INET, socket.SOCK_DGRAM) for _ in range(200)]
    for s in socks:
        s.bind(("127.0.0.1", 0))
    for s in socks:
        s.close()
"""

    # the BSDs share a UDP port only between SO_REUSEPORT sockets, as spawnd sets them
    SHARE = (socket.SO_REUSEADDR,) if LINUX else (socket.SO_REUSEADDR, socket.SO_REUSEPORT)

    def test_remote_and_receive_queue(self):
        for address in ("127.0.0.1", "::1") if daemon.ipv6_available() else ("127.0.0.1",):
            family = socket.AF_INET6 if ":" in address else socket.AF_INET
            with self.subTest(address=address), socket.socket(family, socket.SOCK_DGRAM) as listener, \
                    socket.socket(family, socket.SOCK_DGRAM) as client:
                daemon.bind_shared(listener, address, options=self.SHARE)
                port = listener.getsockname()[1]
                client.bind((address, 0))
                client.sendto(b"x", (address, port))
                with socket.socket(family, socket.SOCK_DGRAM) as reply:
                    daemon.bind_shared(reply, address, port, self.SHARE)
                    reply.connect(client.getsockname()[:2])
                    found = sorted(daemon.udp_sockets(address, port), key=lambda s: s[0] is not None)
                self.assertEqual([remote for remote, _ in found], [None, client.getsockname()[:2]])
                self.assertGreater(found[0][1], 0, "the datagram waits on the listener")
                self.assertEqual(found[1][1], 0)

    def test_each_spelling_of_the_address(self):
        if not daemon.ipv6_available():
            self.skipTest("no IPv6")
        with socket.socket(socket.AF_INET6, socket.SOCK_DGRAM) as listener:
            listener.bind(("::1", 0))
            self.assertEqual(daemon.udp_sockets("0:0:0:0:0:0:0:1", listener.getsockname()[1]), [(None, 0)])

    @unittest.skipUnless(LINUX, "sock_diag")
    def test_error_of_the_dump(self):
        """The kernel reports a protocol without sock_diag in NLMSG_DONE, as for UDP without CONFIG_INET_UDP_DIAG."""
        with self.assertRaises(OSError) as e:
            daemon.sock_diag("127.0.0.1", 1, 253)    # 253: RFC 3692 experiment, no sock_diag handler
        self.assertEqual(e.exception.errno, errno.ENOENT)

    @unittest.skipUnless(LINUX, "sock_diag")
    def test_missing_protocol(self):
        self.assertIsNone(daemon.sock_diag_missing(socket.IPPROTO_UDP))
        self.assertIn("protocol 253", daemon.sock_diag_missing(253))

    def bind_one_port(self, count):
        """count sockets on one port of 127.0.0.1, closed at cleanup."""
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        if soft < count + 100:
            if hard != resource.RLIM_INFINITY and hard < count + 100:
                self.skipTest("open file limit %d" % hard)
            resource.setrlimit(resource.RLIMIT_NOFILE, (count + 100, hard))
            self.addCleanup(resource.setrlimit, resource.RLIMIT_NOFILE, (soft, hard))
        socks, port = [], 0
        for _ in range(count):
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self.addCleanup(s.close)
            daemon.bind_shared(s, "127.0.0.1", port, self.SHARE)
            port = s.getsockname()[1]
            socks.append(s)
        return socks

    def test_port_with_many_sockets(self):
        """The sockets of one port fill more than one sock_diag message on Linux."""
        count = 200
        port = self.bind_one_port(count)[0].getsockname()[1]
        self.assertEqual(daemon.udp_sockets("127.0.0.1", port), [(None, 0)] * count)

    # two ports to bind, one with a socket that shares its port: the sockets of bind_one_port() must get the other
    SHARED_PORT = """import socket, subprocess, sys
sys.path.insert(0, %r)
import test_harness
from tactest import daemon
subprocess.run(["ip", "link", "set", "lo", "up"], check=True)
with open("/proc/sys/net/ipv4/ip_local_port_range", "w") as f:
    f.write("40000 40001")
other = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
other.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
other.bind(("127.0.0.1", 40000))
case = test_harness.UdpSockets("test_port_with_many_sockets")
for _ in range(20):
    port = case.bind_one_port(3)[0].getsockname()[1]
    print(port, len(daemon.udp_sockets("127.0.0.1", port)))
    case.doCleanups()
"""

    @unittest.skipUnless(LINUX and shutil.which("unshare") and shutil.which("ip"), "Linux, unshare(1) and ip(8)")
    def test_port_that_another_socket_shares(self):
        """Port 0 with SO_REUSEADDR can give the port of another such socket: bind_one_port() takes a free port."""
        unshare = ["unshare", "--user", "--net", "--map-root-user"]
        if subprocess.run(unshare + ["true"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30,
                          check=False).returncode:
            self.skipTest("no user and network namespace here")
        p = subprocess.run(unshare + [sys.executable, "-c", self.SHARED_PORT % daemon.TESTS], stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=60, check=False)
        self.assertEqual(p.stdout.decode("utf-8", "replace"), "40001 3\n" * 20, p.stderr.decode("utf-8", "replace"))

    def test_receive_queue_that_changes(self):
        """Datagrams that arrive and are read between two dumps change only the receive queue, not the sockets."""
        for count in (1, 200):
            with self.subTest(count=count), socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as client:
                socks = self.bind_one_port(count)
                port = socks[0].getsockname()[1]
                client.sendto(b"x", ("127.0.0.1", port))
                receiver = next(s for s in socks if s in select.select(socks, [], [], 5.0)[0])
                receiver.setblocking(False)
                stop = threading.Event()

                def flow():
                    while not stop.is_set():
                        for _ in range(8):
                            client.sendto(b"x", ("127.0.0.1", port))
                        with contextlib.suppress(BlockingIOError):
                            while True:
                                receiver.recv(1)
                thread = threading.Thread(target=flow)
                thread.start()
                try:
                    deadline = time.monotonic() + 0.5
                    while time.monotonic() < deadline:
                        found = daemon.udp_sockets("127.0.0.1", port)
                        self.assertEqual([remote for remote, _ in found], [None] * count)
                finally:
                    stop.set()
                    thread.join()

    def test_each_listener_while_other_sockets_close(self):
        """/proc/net/udp comes in parts: a socket that closes before the read position moves the rest, and a row is lost."""
        seconds = 1.5
        churn = [subprocess.Popen([sys.executable, "-c", self.CHURN % seconds]) for _ in range(4)]
        for p in churn:
            self.addCleanup(p.wait)
            self.addCleanup(p.kill)
        listeners = []
        for _ in range(8):
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self.addCleanup(s.close)
            s.bind(("127.0.0.1", 0))
            listeners.append(s.getsockname()[1])
        deadline = time.monotonic() + seconds
        while time.monotonic() < deadline:
            for port in listeners:
                self.assertEqual(daemon.udp_sockets("127.0.0.1", port), [(None, 0)], "port %d" % port)


@unittest.skipUnless(LINUX, "sock_diag")
class UdpDiagProbe(unittest.TestCase):
    """The probe for UDP sock_diag runs for the tests that list UDP sockets, and only for them."""

    DENIED = """import errno, socket, sys
class Denied(socket.socket):
    def __init__(self, family=-1, *args, **kw):
        if family == socket.AF_NETLINK:     # as in a sandbox without netlink
            raise PermissionError(errno.EPERM, "netlink denied")
        super().__init__(family, *args, **kw)
socket.socket = Denied
sys.path.insert(0, %r)
import %s
"""

    FULL_PORT = """import socket, sys
socks = []
for _ in range(100):     # more than one sock_diag message
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    s.bind(("0.0.0.0", 1))  # no local address: in a new namespace, lo is down
    socks.append(s)
sys.path.insert(0, %r)
from tactest import daemon
print(daemon.sock_diag_missing(socket.IPPROTO_UDP))
"""

    def test_import_without_netlink(self):
        for module in ("tactest", "test_radius"):    # test_radius: the sock_diag decorators of its tests
            with self.subTest(module=module):
                p = subprocess.run([sys.executable, "-c", self.DENIED % (daemon.TESTS, module)], stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, timeout=60, check=False)
                self.assertEqual(p.returncode, 0, p.stdout.decode("utf-8", "replace"))

    def test_skip_without_udp_diag(self):
        """needs_udp_diag skips a test method and a test class where the kernel has no UDP sock_diag."""
        ran = []

        class Method(unittest.TestCase):
            @needs_udp_diag
            def test(self):
                ran.append(self)

        @needs_udp_diag
        class Class(unittest.TestCase):
            def test(self):
                ran.append(self)

        no_handler = daemon.sock_diag_missing(253)  # the answer of the kernel for a protocol without a handler
        result = unittest.TestResult()
        with mock.patch.object(daemon, "sock_diag_missing", lambda protocol: no_handler):
            unittest.TestSuite([Method("test"), Class("test")]).run(result)
        self.assertEqual(ran, [])
        self.assertEqual([reason for _, reason in result.skipped], [no_handler] * 2)

    @unittest.skipUnless(shutil.which("unshare"), "no unshare(1)")
    def test_probe_of_a_full_port(self):
        """The sockets of the probed port can fill more than one sock_diag message."""
        unshare = ["unshare", "--user", "--net", "--map-root-user"]
        if subprocess.run(unshare + ["true"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30,
                          check=False).returncode:
            self.skipTest("no user and network namespace here")
        p = subprocess.run(unshare + [sys.executable, "-c", self.FULL_PORT % daemon.TESTS], stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=60, check=False)
        self.assertEqual(p.stdout.decode("utf-8", "replace"), "%s\n" % daemon.sock_diag_missing(socket.IPPROTO_UDP),
                         p.stderr.decode("utf-8", "replace"))


@needs_unix_diag
class UnixSockets(unittest.TestCase):
    """daemon.unix_socket() gives the peer and the receive queue of a Unix socket, as spawnd_queue() reads them."""

    def test_peer_and_receive_queue(self):
        a, b = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
        with a, b:
            ia, ib = os.fstat(a.fileno()).st_ino, os.fstat(b.fileno()).st_ino
            self.assertEqual(daemon.unix_socket(ib), (ia, 0))
            a.send(b"12345")
            self.assertEqual(daemon.unix_socket(ib), (ia, 5))
            self.assertEqual(daemon.unix_socket(ia), (ib, 0))

    def test_no_unix_socket(self):
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            self.assertIsNone(daemon.unix_socket(os.fstat(s.fileno()).st_ino))


@unittest.skipUnless(LINUX, "sock_diag")
class UnixDiagProbe(unittest.TestCase):
    """The tests that read Unix sockets through sock_diag skip where the kernel has no CONFIG_UNIX_DIAG."""

    def test_probe(self):
        """The probe gives a reason exactly where unix_socket() cannot find a live Unix socket."""
        a, b = socket.socketpair(socket.AF_UNIX, socket.SOCK_STREAM)
        with a, b:
            found = daemon.unix_socket(os.fstat(a.fileno()).st_ino) is not None
        self.assertEqual(daemon.unix_diag_missing() is None, found)

    def test_skip_without_unix_diag(self):
        result = unittest.TestResult()
        # without a unix_diag handler the kernel answers ENOENT for each inode: unix_socket() gives None
        with mock.patch.object(daemon, "unix_socket", lambda inode: None):
            unittest.TestSuite([UnixDiagProbe("test_probe"), UnixSockets("test_peer_and_receive_queue"),
                                test_process.DyingWorker("test_connection_while_the_free_worker_may_die")]).run(result)
        self.assertEqual(result.failures + result.errors, [])
        self.assertEqual([reason for _, reason in result.skipped],
                         ["the kernel has no sock_diag for Unix sockets: it needs CONFIG_UNIX_DIAG"] * 2)



@unittest.skipUnless(LINUX, "sock_diag")
class NetlinkDenied(unittest.TestCase):
    """One rule for the sock_diag probes: an error of a missing kernel option or of a denied socket gives a reason
    with the error text, and each other error of the query raises. The tests that need sock_diag skip, and the
    namespace runner of test_reply_queue (it calls unix_diag_missing() before its other tests) runs the others."""

    PROBES = """
import unittest
class Tcp(unittest.TestCase):
    @tactest.needs_tcp_diag
    def test(self):
        pass
result = unittest.TestResult()
Tcp("test").run(result)
print(tactest.udp_diag_missing())
print(tactest.daemon.unix_diag_missing())
print([reason for _, reason in result.skipped], len(result.errors))
"""

    QUERY_FAILS = """import errno, socket, sys
class Failing(socket.socket):
    def __init__(self, family=-1, *args, **kw):
        self.failing = family == socket.AF_NETLINK
        if self.failing:    # no real netlink socket: the test runs also where a sandbox denies it
            family, args, kw = socket.AF_UNIX, (socket.SOCK_DGRAM,), {}
        super().__init__(family, *args, **kw)
    def send(self, data, *args):
        if self.failing:
            raise OSError(errno.%s, "query failed")
        return super().send(data, *args)
socket.socket = Failing
sys.path.insert(0, %r)
import tactest
"""

    RAISED = """
for probe in (tactest.udp_diag_missing, tactest.daemon.unix_diag_missing):
    try:
        print(probe())
    except OSError as e:
        print(repr(e))
"""

    def check(self, script, error):
        p = subprocess.run([sys.executable, "-c", script], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=60, check=False)
        reason = "no sock_diag for %s here (" + str(error) + "): it needs %s and a netlink socket"
        tcp = reason % ("IP protocol 6", "CONFIG_INET_TCP_DIAG")
        self.assertEqual(p.stdout.decode("utf-8", "replace"), "%s\n%s\n[%r] 0\n" % (
            reason % ("IP protocol 17", "CONFIG_INET_UDP_DIAG"), reason % ("Unix sockets", "CONFIG_UNIX_DIAG"), tcp))

    def test_probes_where_netlink_is_denied(self):
        self.check(UdpDiagProbe.DENIED % (daemon.TESTS, "tactest") + self.PROBES,
                   PermissionError(errno.EPERM, "netlink denied"))

    def test_probes_where_the_query_fails(self):
        self.check(self.QUERY_FAILS % ("EPROTONOSUPPORT", daemon.TESTS) + self.PROBES,
                   OSError(errno.EPROTONOSUPPORT, "query failed"))

    def test_other_error_of_the_query_raises(self):
        """A defect of the query (EINVAL) fails the tests that need sock_diag: no probe gives a reason for it."""
        p = subprocess.run([sys.executable, "-c", self.QUERY_FAILS % ("EINVAL", daemon.TESTS) + self.RAISED],
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60, check=False)
        self.assertEqual(p.stdout.decode("utf-8", "replace"), "%r\n" % OSError(errno.EINVAL, "query failed") * 2)

    def test_skip_without_unix_diag_where_netlink_is_denied(self):
        """test_skip_without_unix_diag replaces unix_socket(): no other netlink access comes before it."""
        script = UdpDiagProbe.DENIED % (daemon.TESTS, "test_harness") + (
            "import unittest\nr = unittest.TestResult()\n"
            "test_harness.UnixDiagProbe('test_skip_without_unix_diag').run(r)\n"
            "print(r.wasSuccessful(), r.failures, r.errors)\n")
        p = subprocess.run([sys.executable, "-c", script], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=60, check=False)
        self.assertEqual(p.stdout.decode("utf-8", "replace"), "True [] []\n")


@unittest.skipUnless(LINUX, "epoll")
class EpollProbe(unittest.TestCase):
    """epoll_missing() reads the imports of the daemon and of libmavis.so."""

    def test_imports_of_an_elf_file(self):
        self.assertIn("malloc", tactest.elf_imports(os.path.join(daemon.prefix(), "lib", "libmavis.so")))

    @staticmethod
    def prefix(tmp, binary, libs):
        """A test prefix in tmp: sbin/tac_plus-ng is a copy of binary, libs maps a directory to its libmavis.so."""
        os.mkdir(os.path.join(tmp, "sbin"))
        shutil.copy(binary, os.path.join(tmp, "sbin", "tac_plus-ng"))
        for name, lib in libs.items():
            os.mkdir(os.path.join(tmp, name))
            os.symlink(lib, os.path.join(tmp, name, "libmavis.so"))
        return mock.patch.dict(os.environ, TACTEST_PREFIX=tmp)

    def test_library_of_another_directory(self):
        """Only <prefix>/lib counts, as in test_mavis_list.py: a libmavis.so with epoll in lib64 does not."""
        real = os.path.join(daemon.prefix(), "lib", "libmavis.so")
        if "epoll_wait" not in tactest.elf_imports(real):
            self.skipTest("this build has no epoll")
        with tempfile.TemporaryDirectory() as tmp, self.prefix(tmp, "/bin/true", {"lib": "/bin/true", "lib64": real}):
            self.assertEqual(tactest.epoll_missing(), "tac_plus-ng was built without epoll (configure --without-epoll)")

    def test_no_library_in_lib(self):
        """A test prefix without <prefix>/lib/libmavis.so fails the probe: no skip for a reason that is not true."""
        with tempfile.TemporaryDirectory() as tmp, self.prefix(tmp, "/bin/true", {"lib64": "/bin/true"}):
            self.assertRaises(FileNotFoundError, tactest.epoll_missing)

    def test_epoll_wait_that_is_no_import(self):
        """The bytes "epoll_wait" in the binary, as in the syscall hooks of a sanitizer runtime: no epoll."""
        with tempfile.TemporaryDirectory() as tmp, self.prefix(tmp, "/bin/true", {"lib": "/bin/true"}):
            with open(os.path.join(tmp, "sbin", "tac_plus-ng"), "ab") as f:
                f.write(b"__sanitizer_syscall_pre_impl_epoll_wait\0")
            self.assertEqual(tactest.epoll_missing(), "tac_plus-ng was built without epoll (configure --without-epoll)")


SYS_EXIT = {"x86_64": 60, "aarch64": 93}.get(SYSCALL_MACHINE)


class ProcessTitle(unittest.TestCase):
    """process_title() of a process that ends during the read."""

    @unittest.skipUnless(LINUX, "/proc")
    def test_process_reaped_between_open_and_read(self):
        """The read of /proc/<pid>/cmdline after the end of the process gives ESRCH: process_title() gives b""."""
        p = subprocess.Popen(["sleep", "30"])
        self.addCleanup(p.wait)
        self.addCleanup(p.kill)
        real_open = open

        def open_then_reap(path, *args, **kwargs):
            f = real_open(path, *args, **kwargs)
            p.kill()
            p.wait()
            return f

        with mock.patch("builtins.open", open_then_reap):
            self.assertEqual(daemon.process_title(p.pid), b"")

    @unittest.skipUnless(LINUX, "/proc")
    def test_child_before_its_execve(self):
        """A child before its execve() has the title of its parent: process_title() gives b"" until the new image."""
        # a child of a helper: fork() in this process, which has threads, gives a DeprecationWarning
        code = ("import os\npid = os.fork()\n"
                "if pid == 0:\n    os.read(0, 1)\n    os.execv('/bin/sleep', ['sleep', '30'])\n"
                "print(pid, flush=True)\nos.waitpid(pid, 0)\n")
        helper = subprocess.Popen([sys.executable, "-c", code], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.addCleanup(helper.wait)
        self.addCleanup(helper.stdout.close)
        self.addCleanup(helper.stdin.close)
        pid = int(helper.stdout.readline())
        self.addCleanup(os.kill, pid, signal.SIGKILL)
        with open("/proc/%d/cmdline" % pid, "rb") as f:
            self.assertEqual(f.read(), daemon.process_title(helper.pid))
        self.assertEqual(daemon.process_title(pid), b"")
        helper.stdin.write(b"x")    # the child calls execve()
        helper.stdin.flush()
        self.assertEqual(poll(lambda: daemon.process_title(pid), 5), b"sleep\x0030\x00")


class Exiting(unittest.TestCase):
    """exiting(pid, starttime) is True only for a process that is not the one with this pid and starttime any more."""

    @staticmethod
    def environ(pid):
        with open("/proc/%d/environ" % pid, "rb") as f:
            return f.read()

    def process(self):
        p = subprocess.Popen(["sleep", "30"], env={"TACTEST": "1"})
        self.addCleanup(p.wait)
        self.addCleanup(p.kill)
        # a read during execve() can give b"", or the environment of this process before the new memory map
        poll(lambda: self.environ(p.pid) == b"TACTEST=1\0", 5)
        self.assertEqual(self.environ(p.pid), b"TACTEST=1\0")
        return p, proc_stat(p.pid)[2]

    @unittest.skipUnless(LINUX, "/proc")
    @unittest.skipIf(os.geteuid() == 0, "root opens the /proc files of each process")
    def test_zombie(self):
        """Root owns the /proc files of a zombie, so the open of its environ gets EACCES: exiting() is True."""
        p, start = self.process()     # process() read its environ
        self.assertFalse(daemon.exiting(p.pid, start))
        os.kill(p.pid, signal.SIGKILL)      # not reaped: a zombie
        self.assertTrue(poll(lambda: proc_stat(p.pid)[0] == "Z", 5))
        with self.assertRaises(PermissionError):
            open("/proc/%d/environ" % p.pid, "rb").close()
        self.assertTrue(daemon.exiting(p.pid, start))

    @unittest.skipUnless(LINUX, "/proc")
    def test_other_starttime(self):
        """A live process with another starttime has a reused pid."""
        p, start = self.process()
        self.assertFalse(daemon.exiting(p.pid, start))
        self.assertTrue(daemon.exiting(p.pid, start + 1))


@unittest.skipUnless(LINUX, "the processes are found through /proc")
class ParseOnlyEnd(unittest.TestCase):
    """parse_only() ends the parser that "-P" forks on each path: a parse that does not end left it running."""

    def config(self):
        """A configuration whose parse waits without end: the include of a FIFO without a writer."""
        tmp = tempfile.mkdtemp(prefix="tactest-parse-end-")
        self.addCleanup(shutil.rmtree, tmp)
        os.mkfifo(os.path.join(tmp, "fifo"))
        path = os.path.join(tmp, "main.cfg")
        with open(path, "w") as f:
            f.write('id = spawnd { listen = { port = 4949 } }\nid = tac_plus-ng {\n\tinclude = "%s/fifo"\n}\n' % tmp)
        self.addCleanup(self.kill_left, path)
        return path

    @staticmethod
    def parsers(path):
        """The pids of the processes with "-P" and path in their arguments; also those that forked without execve()."""
        found = []
        for pid in daemon.all_processes():
            try:
                with open("/proc/%d/cmdline" % pid, "rb") as f:
                    args = f.read().split(b"\0")
            except (FileNotFoundError, ProcessLookupError):
                continue
            if path.encode() in args and b"-P" in args and not daemon.exiting(pid):
                found.append(pid)
        return found

    def kill_left(self, path):
        for pid in self.parsers(path):    # a failed test must not leave a parser behind
            with contextlib.suppress(ProcessLookupError):
                os.kill(pid, signal.SIGKILL)

    def assert_no_parser(self, path):
        poll(lambda: not self.parsers(path), 5)
        self.assertEqual(self.parsers(path), [], "the parser of -P runs on after parse_only()")

    def test_timeout(self):
        path = self.config()
        with self.assertRaises(subprocess.TimeoutExpired):
            daemon.parse_only(path, timeout=1)
        self.assert_no_parser(path)

    @unittest.skipUnless(threading.current_thread() is threading.main_thread(), "signal handlers need the main thread")
    def test_exception(self):
        """An exception in the wait, as from a failed test or a KeyboardInterrupt."""
        class Interrupted(Exception):
            pass
        path = self.config()

        def waits(frame):     # in the communicate() of run_marked(), inside its try
            inside = False
            while frame is not None:
                if frame.f_code.co_name == "communicate" and frame.f_globals.get("__name__") == "subprocess":
                    inside = True
                elif frame.f_code.co_name == "run_marked":
                    return inside
                frame = frame.f_back
            return False

        def interrupt(signum, frame):
            if self.parsers(path) and waits(frame):
                raise Interrupted
            signal.setitimer(signal.ITIMER_REAL, 0.05)     # not yet forked, or not yet in the wait: once more
        old = signal.signal(signal.SIGALRM, interrupt)
        self.addCleanup(signal.signal, signal.SIGALRM, old)
        self.addCleanup(signal.setitimer, signal.ITIMER_REAL, 0)
        signal.setitimer(signal.ITIMER_REAL, 0.2)
        with self.assertRaises(Interrupted):
            daemon.parse_only(path, timeout=30)
        signal.setitimer(signal.ITIMER_REAL, 0)
        self.assert_no_parser(path)

    def test_not_dumpable(self):
        """A daemon file without read access gives a process that is not dumpable: its environment cannot be read."""
        path = self.config()
        program = os.path.join(os.path.dirname(path), "tac_plus-ng")
        shutil.copy(daemon.binary(), program)
        os.chmod(program, 0o111)
        code = ("import subprocess, sys\nfrom tactest import daemon\ntry:\n"
                "    daemon.run_marked([sys.argv[1], '-P', sys.argv[2]], 1, daemon.sanitizer_env())\n"
                "except subprocess.TimeoutExpired:\n    print('timeout')\n")
        p = subprocess.run([sys.executable, "-c", code, program, path], cwd=os.path.dirname(os.path.abspath(__file__)),
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                           timeout=30)
        self.assertEqual(p.stdout, "timeout\n")
        self.assert_no_parser(path)

    def test_group_end(self):
        """run-tests ends the test run through the process group (timeout(1)): the parser is in that group too."""
        path = self.config()
        code = "import sys\nfrom tactest import daemon\ndaemon.parse_only(sys.argv[1], timeout=60)\n"
        p = subprocess.Popen([sys.executable, "-c", code, path], cwd=os.path.dirname(os.path.abspath(__file__)),
                             stdin=subprocess.DEVNULL, start_new_session=True)
        self.addCleanup(p.wait)
        self.addCleanup(lambda: p.returncode is None and p.kill())
        self.assertTrue(poll(lambda: self.parsers(path), 30), "no parser")
        os.killpg(p.pid, signal.SIGTERM)
        p.wait(10)
        self.assert_no_parser(path)

    def test_lower_cpu_limit(self):
        """A hard CPU time limit below the timeout stays: an unprivileged process cannot raise it."""
        tmp = tempfile.mkdtemp(prefix="tactest-parse-end-")
        self.addCleanup(shutil.rmtree, tmp)
        path = os.path.join(tmp, "main.cfg")
        with open(path, "w") as f:
            f.write("id = spawnd { listen = { port = 4949 } }\nid = tac_plus-ng {\n}\n")
        code = ("import resource, sys\nresource.setrlimit(resource.RLIMIT_CPU, (20, 20))\nfrom tactest import daemon\n"
                "print(*daemon.parse_only(sys.argv[1], timeout=30))\n")
        p = subprocess.run([sys.executable, "-c", code, path], cwd=os.path.dirname(os.path.abspath(__file__)),
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                           timeout=60)
        self.assertEqual((p.returncode, p.stdout.strip()), (0, "0"), p.stdout)


class SigStop(unittest.TestCase):
    """sigstop() of a process that it does not see stop."""

    @unittest.skipUnless(LINUX and SYS_EXIT, "/proc, and the number of the exit system call")
    def test_process_goes_on_when_the_stop_is_not_seen(self):
        """sigstop() raises, and the process goes on: a shared test daemon does not stay stopped for the next tests."""
        # the first thread ends: /proc/<pid>/stat shows "Z", and the other thread stops and goes on
        code = ("import ctypes, os, threading, time\n"
                "def tick():\n    while True:\n        os.write(1, b'.')\n        time.sleep(0.05)\n"
                "threading.Thread(target=tick).start()\nctypes.CDLL(None).syscall(%d, 0)" % SYS_EXIT)
        p = subprocess.Popen([sys.executable, "-c", code], stdout=subprocess.PIPE)
        self.addCleanup(p.stdout.close)
        self.addCleanup(p.wait)
        self.addCleanup(p.kill)

        def states():
            found = {}
            for t in os.listdir("/proc/%d/task" % p.pid):
                with open("/proc/%d/task/%s/stat" % (p.pid, t)) as f:
                    data = f.read()
                found[t] = data[data.rindex(")") + 2]
            return found

        deadline = time.monotonic() + 5
        while sorted((found := states()).values()) != ["S", "Z"]:     # the writer can run at a later read
            self.assertLess(time.monotonic(), deadline, found)
            time.sleep(0.02)
        (writer,) = [t for t, state in found.items() if state == "S"]
        stopped, done = [], threading.Event()

        def watch():    # the thread is in state T before sigstop() gives up and sends SIGCONT
            while not done.is_set() and not stopped:
                if states().get(writer) == "T":
                    stopped.append(writer)
                time.sleep(0.005)

        watcher = threading.Thread(target=watch)
        watcher.start()
        try:
            with self.assertRaises(AssertionError):
                daemon.sigstop(p.pid, timeout=0.5)
        finally:
            done.set()
            watcher.join()
        self.assertTrue(stopped, "sigstop() did not stop the thread")
        # the thread writes again after the end of sigstop(): it was not stopped or ended
        fd = p.stdout.fileno()
        os.set_blocking(fd, False)
        with contextlib.suppress(BlockingIOError):
            while os.read(fd, 4096):
                pass
        self.assertEqual(select.select([fd], [], [], 2)[0], [fd], "the thread that stopped did not go on")
        self.assertNotEqual(os.read(fd, 1), b"", "the process ended")


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
class SpawndHookMarker(unittest.TestCase):
    """tactest/spawnd_hook.c publishes a marker file only with its whole text."""

    def run_child(self, hook, code):
        """Run the Python code with the hook: (pid, return code, stderr)."""
        with subprocess.Popen([sys.executable, "-c", code], stdin=subprocess.DEVNULL, stderr=subprocess.PIPE,
                              env=dict(os.environ, LD_PRELOAD=hook.lib, TACTEST_SPAWND_HOOK=hook.dir)) as p:
            try:
                err = p.communicate(timeout=30)[1]
            except subprocess.TimeoutExpired:   # the end of the with block waits for the process
                p.kill()
                p.communicate()
                raise
        return p.pid, p.returncode, err

    def test_short_write_publishes_no_marker(self):
        """A marker write that the file size limit cuts short leaves no marker: the next write publishes the whole one."""
        from test_radius_udp_queue import SpawndHook
        hook = SpawndHook(self)
        hook.arm("full-write-udp")
        code = ("import os, resource, signal, socket\n"
                "signal.signal(signal.SIGXFSZ, signal.SIG_IGN)\n"
                "s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)\n"
                "s.connect(('127.0.0.1', 9))\n"
                "soft, hard = resource.getrlimit(resource.RLIMIT_FSIZE)\n"
                "for limit in (4, soft):\n"
                "    resource.setrlimit(resource.RLIMIT_FSIZE, (limit, hard))\n"
                "    try:\n"
                "        os.write(s.fileno(), b'x')\n"
                "    except BlockingIOError:\n"
                "        pass\n"
                "    else:\n"
                "        raise SystemExit('no EAGAIN')\n"
                "    if limit == 4 and os.path.exists(%r):\n"
                "        raise SystemExit('a marker after the short write')\n" % hook.path("full-written-udp"))
        pid, returncode, err = self.run_child(hook, code)
        self.assertEqual(returncode, 0, err)
        with open(hook.path("full-written-udp")) as f:
            text = f.read()
        self.assertRegex(text, r"^%d \d+\.\d{9}$" % pid)

    def test_pause_without_its_marker_does_not_wait(self):
        """connect() does not wait for "go" when the file size limit stops "paused": the test never sends "go"."""
        from test_radius_udp_queue import SpawndHook
        hook = SpawndHook(self)
        hook.arm("pause-before")
        code = ("import resource, signal, socket\n"
                "signal.signal(signal.SIGXFSZ, signal.SIG_IGN)\n"
                "s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)\n"
                "s.bind(('127.0.0.1', 0))\n"
                "resource.setrlimit(resource.RLIMIT_FSIZE, (1, resource.getrlimit(resource.RLIMIT_FSIZE)[1]))\n"
                "s.connect(('127.0.0.1', 9))\n")
        returncode, err = self.run_child(hook, code)[1:]
        self.assertEqual(returncode, 0, err)
        self.assertFalse(os.path.exists(hook.path("pause-before")), "connect() did not take pause-before")
        self.assertEqual(os.listdir(hook.dir), ["spawnd_hook.so"])

    def test_pause_whose_marker_can_not_replace_its_path_leaves_no_file(self):
        """connect() does not wait for "go" when "paused" is a directory, and it removes its temporary marker."""
        from test_radius_udp_queue import SpawndHook
        hook = SpawndHook(self)
        os.mkdir(hook.path("paused"))
        hook.arm("pause-before")
        code = ("import socket\n"
                "s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)\n"
                "s.bind(('127.0.0.1', 0))\n"
                "s.connect(('127.0.0.1', 9))\n")
        returncode, err = self.run_child(hook, code)[1:]
        self.assertEqual(returncode, 0, err)
        self.assertEqual(sorted(os.listdir(hook.dir)), ["paused", "spawnd_hook.so"])


class WchanProbe(unittest.TestCase):
    """The tests that read where a process waits skip where the kernel gives no function names."""

    @unittest.skipUnless(LINUX, "wchan() reads /proc")
    def test_skip_without_wchan(self):
        ran = []

        class Method(unittest.TestCase):
            @needs_wchan
            def test(self):
                ran.append(self)

        def no_file(pid):
            raise FileNotFoundError(errno.ENOENT, "No such file or directory", "/proc/%d/wchan" % pid)

        def denied(pid):
            raise PermissionError(errno.EACCES, "Permission denied", "/proc/%d/wchan" % pid)

        result = unittest.TestResult()
        # without CONFIG_KALLSYMS there is no wchan file; without access to the symbols, it gives "0"
        for fake in (no_file, lambda pid: "0", denied):
            with mock.patch.object(tactest, "wchan", fake):
                Method("test").run(result)
        self.assertEqual(ran, [])
        self.assertEqual([reason for _, reason in result.skipped],
                         ["no /proc/<pid>/wchan: the kernel needs CONFIG_KALLSYMS",
                          "/proc/<pid>/wchan gives no function names: no access to the kernel symbols",
                          "cannot read /proc/<pid>/wchan: Permission denied"])

    @unittest.skipUnless(LINUX, "wchan() reads /proc")
    def test_one_function_name_is_enough(self):
        """The probe child gives a name once and then runs again ("0"): the test runs."""
        ran = []

        class Method(unittest.TestCase):
            @needs_wchan
            def test(self):
                ran.append(self)

        names = iter(["0", "do_wait", "0"])
        result = unittest.TestResult()
        with mock.patch.object(tactest, "wchan", lambda pid: next(names, "0")):
            Method("test").run(result)
        self.assertEqual(result.skipped, [])
        self.assertEqual(len(ran), 1)


class Sanitizers(unittest.TestCase):
    """sanitizers(name) reads the file of that program or library: a back-end or libmavis.so can have other sanitizers than the daemon."""

    def test_each_program_has_its_own_sanitizers(self):
        tmp = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, tmp)
        os.mkdir(os.path.join(tmp, "sbin"))
        for name, data in (("tac_plus-ng", b"plain"), ("ldapmavis-mt", b"__asan_init")):
            path = os.path.join(tmp, "sbin", name)
            with open(path, "wb") as f:
                f.write(data)
            os.chmod(path, 0o755)
        with mock.patch.dict(os.environ, TACTEST_PREFIX=tmp):
            self.assertEqual(sanitizers("tac_plus-ng"), set())
            self.assertEqual(sanitizers("ldapmavis-mt"), {"address"})

    def test_program_is_required(self):
        with self.assertRaises(TypeError):
            sanitizers()

    def test_libmavis_has_its_own_sanitizers(self):
        tmp = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, tmp)
        for directory, name, data in (("sbin", "tac_plus-ng", b"__asan_init"), ("lib", "libmavis.so", b"plain")):
            os.mkdir(os.path.join(tmp, directory))
            path = os.path.join(tmp, directory, name)
            with open(path, "wb") as f:
                f.write(data)
            os.chmod(path, 0o755)
        with mock.patch.dict(os.environ, TACTEST_PREFIX=tmp):
            self.assertEqual(sanitizers("tac_plus-ng"), {"address"})
            self.assertEqual(sanitizers("lib/libmavis.so"), set())


class HarnessScans(unittest.TestCase):
    """The harness reads directives and features from text, not from comments."""

    def test_commented_out_single_process_is_ignored(self):
        cases = [
            ("# single process = yes", False),
            ("\t#single process = yes", False),
            ("\t# single process = yes\n\tlisten { port = 49 }", False),
            ("\t# single process = yes\n\t# single process = yes", False),
            ("\tsingle process = yes", True),
            ("single process=yes", True),
            ("\t# single process = yes\n\tsingle process = yes", True),
        ]
        for spawnd, expected in cases:
            with self.subTest(spawnd=spawnd):
                d = Daemon(spawnd=spawnd)
                self.addCleanup(d.remove)
                self.assertIs(d.single_process, expected)

    def test_single_process_parse_bool_forms_and_last_assignment(self):
        cases = [
            ("single process = true", True),
            ("single process = permit", True),
            ('single process = "yes"', True),
            ("single process = deny", False),
            ("single process = false", False),
            ("single process = yes\n\tsingle process = no", False),
            ("single process = no\n\tsingle process = true", True),
            ("single process = yes}", True),
            ("single process = yes\n\tlisten { port = 49 }", True),
        ]
        for spawnd, expected in cases:
            with self.subTest(spawnd=spawnd):
                d = Daemon(spawnd=spawnd)
                self.addCleanup(d.remove)
                self.assertIs(d.single_process, expected)

    def test_single_process_in_custom_template(self):
        """The flag is scanned from the rendered config, so a template counts too."""
        cases = [
            (config.BASE.replace("$spawnd", "$spawnd\n\tsingle process = yes"), True),
            (config.BASE.replace("$spawnd", "$spawnd\n\t# single process = yes"), False),
            (config.BASE, False),
        ]
        for template, expected in cases:
            with self.subTest(expected=expected):
                d = Daemon(template=template)
                self.addCleanup(d.remove)
                d.port = daemon.free_port(d.address)  # start() assigns the ports before write_config()
                self.assertIs(d.single_process, expected)

    def test_single_process_stop_uses_sigterm(self):
        """A single-process daemon exits through its SIGTERM handler, not SIGKILL."""
        d = Daemon(spawnd="single process = yes")
        self.addCleanup(d.remove)
        d.start()
        problems = d.stop(remove=False)
        self.assertEqual(problems, [])
        proc = d.proc
        assert proc is not None
        self.assertEqual(proc.returncode, 0,
                         "single process daemon was killed instead of exiting on SIGTERM")

    def test_libressl_counts_as_openssl(self):
        for out, expected in (
                ("tac_plus-ng version x/PCRE2/ARES 1.27.0/OpenSSL 3.0.13/CRYPTO",
                 {"pcre2", "openssl", "openssl3", "dtls-cookie", "ares", "crypto"}),
                ("tac_plus-ng version x/PCRE2/LibreSSL 3.3.6/CRYPTO", {"pcre2", "openssl", "dtls-cookie", "libressl", "crypto"}),
                ("tac_plus-ng version x/PCRE2/OpenSSL 1.1.1 (compatible; BoringSSL)/CRYPTO", {"pcre2", "openssl", "crypto"}),
                ("tac_plus-ng version x", set())):
            with self.subTest(out=out):
                self.assertEqual(features_from_output(out), expected)


def eku_from_x509_text(text):
    """The value of the "X509v3 Extended Key Usage" section of "openssl x509 -text", or "".

    OpenSSL and LibreSSL print an extension as a header line followed by
    its value on more-indented lines, so the section ends at the next
    header or at a line indented no deeper. The value text can also occur
    in another extension: read the section, not the whole dump.
    """
    lines = text.splitlines()
    for i, line in enumerate(lines):
        if line.strip().startswith("X509v3 Extended Key Usage:"):
            indent = len(line) - len(line.lstrip())
            values = []
            for value in lines[i + 1:]:
                if not value.strip():
                    continue
                if len(value) - len(value.lstrip()) <= indent:
                    break
                values.append(value.strip())
            # OpenSSL puts several values on one line; LibreSSL puts each on its own line.
            return ", ".join(values)
    return ""


class EkuSection(unittest.TestCase):
    """eku_from_x509_text() reads the section of the -text output of OpenSSL and LibreSSL."""

    def test_eku_sections(self):
        cases = [
            # OpenSSL 3.0: one value, then the next extension
            ("OpenSSL", "        X509v3 extensions:\n"
                        "            X509v3 Basic Constraints: \n"
                        "                CA:FALSE\n"
                        "            X509v3 Extended Key Usage: \n"
                        "                TLS Web Client Authentication\n"
                        "            X509v3 Authority Key Identifier: \n"
                        "                AA:BB:CC\n",
             "TLS Web Client Authentication"),
            # LibreSSL: no trailing space after the colon, the same indented value
            ("LibreSSL", "        X509v3 extensions:\n"
                         "            X509v3 Key Usage: \n"
                         "                Digital Signature\n"
                         "            X509v3 Extended Key Usage:\n"
                         "                TLS Web Server Authentication\n",
             "TLS Web Server Authentication"),
            # LibreSSL prints several values on separate lines
            ("LibreSSL two values", "            X509v3 Extended Key Usage:\n"
                                    "                TLS Web Server Authentication\n"
                                    "                TLS Web Client Authentication\n",
             "TLS Web Server Authentication, TLS Web Client Authentication"),
            # two values on one line, as both print them
            ("two values", "            X509v3 Extended Key Usage: \n"
                           "                TLS Web Server Authentication, TLS Web Client Authentication\n",
             "TLS Web Server Authentication, TLS Web Client Authentication"),
            # the value in another extension must not count
            ("decoy elsewhere", "            X509v3 Subject Alternative Name: \n"
                                "                DNS:TLS Web Server Authentication.example\n"
                                "            X509v3 Extended Key Usage: \n"
                                "                TLS Web Client Authentication\n",
             "TLS Web Client Authentication"),
            # no section: an empty result, also with the value elsewhere
            ("no section", "            X509v3 Basic Constraints: \n"
                           "                CA:FALSE\n"
                           "            1.2.3.4: \n"
                           "                TLS Web Server Authentication\n",
             ""),
        ]
        for name, text, expected in cases:
            with self.subTest(name=name):
                self.assertEqual(eku_from_x509_text(text), expected)


class CaEku(unittest.TestCase):
    """CA.issue() tells an omitted eku from an explicit one, also on a server fixture."""

    def setUp(self):
        if not tls.openssl_available():
            self.skipTest("no openssl command to make certificates")
        self.ca = tls.CA("ca-eku")
        self.addCleanup(self.ca.remove)

    def eku(self, name, **kw):
        """The extendedKeyUsage of an issued certificate, from the \"X509v3 Extended Key Usage\" section of -text."""
        crt, _ = self.ca.issue(name, "/CN=" + name, **kw)
        p = subprocess.run(["openssl", "x509", "-noout", "-text", "-in", crt],
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, timeout=60)
        self.assertEqual(p.returncode, 0, p.stdout.decode("utf-8", "replace"))
        return eku_from_x509_text(p.stdout.decode("utf-8", "replace"))

    def test_explicit_client_auth_eku_on_a_server_fixture(self):
        self.assertEqual(self.eku("server-client-eku", server=True, eku="clientAuth"),
                         "TLS Web Client Authentication")

    def test_omitted_eku_on_a_server_fixture_is_server_auth(self):
        self.assertEqual(self.eku("server-default-eku", server=True), "TLS Web Server Authentication")

    def test_none_eku_omits_the_extension(self):
        self.assertEqual(self.eku("server-no-eku", server=True, eku=None), "")


class Features(unittest.TestCase):
    """features() of a build: the "-v" texts are those of real builds, "-P" answers as their parsers do."""

    NO_PSK = "echo \"probe.cfg:5: Expected 'accept', ... 'sni' or 'verify-depth', but got 'psk'\"; exit 78"

    def features(self, version, psk, parse=None):
        with tempfile.TemporaryDirectory() as tmp:
            os.mkdir(os.path.join(tmp, "sbin"))
            path = os.path.join(tmp, "sbin", "tac_plus-ng")
            with open(path, "w") as f:
                f.write("#!/bin/sh\n[ \"$1\" = -v ] && { echo '%s' >&2; exit 0; }\n" % version)
                f.write((parse or ("exit 0" if psk else self.NO_PSK)) + "\n")     # "-P": the answer of the parser
            os.chmod(path, 0o755)
            with mock.patch.dict(os.environ, {"TACTEST_PREFIX": tmp}):
                return daemon.features()

    OPENSSL = "tac_plus-ng version 1/PCRE2/ARES 1.34.5/CURL 8.14.1/OpenSSL 3.5.7 9 Jun 2026"

    def test_openssl(self):
        self.assertEqual(self.features(self.OPENSSL, True), {"ares", "curl", "dtls-cookie", "openssl", "openssl3", "pcre2", "psk"})

    def test_openssl_without_psk(self):
        self.assertEqual(self.features(self.OPENSSL, False), {"ares", "curl", "dtls-cookie", "openssl", "openssl3", "pcre2"})

    def test_minimum(self):
        self.assertEqual(self.features("tac_plus-ng version 1", True), set())

    def test_psk_probe_crash_is_an_error(self):
        for parse in ("kill -SEGV $$", "echo 'probe.cfg:5: no memory'; exit 1"):
            with self.subTest(parse=parse), self.assertRaisesRegex(daemon.DaemonError, "PSK probe"):
                self.features("tac_plus-ng version 1/OpenSSL 3.5.7 9 Jun 2026", None, parse)

    def test_psk_probe_of_the_build(self):
        """The probe configuration parses exactly when the build has TLS PSK."""
        if "openssl" not in daemon.features():
            self.skipTest("built without OpenSSL")
        with tempfile.TemporaryDirectory() as tmp:
            cfg = os.path.join(tmp, "probe.cfg")
            with open(cfg, "w") as f:
                f.write(daemon.PSK_PROBE)
            code, out = daemon.parse_only(cfg)
        if "psk" in daemon.features():
            self.assertEqual((code, out), (0, ""))
        else:
            self.assertEqual(code, 78)
            self.assertIn("but got 'psk'", out)
            self.assertNotIn("'psk', 'sni'", out)


class TestFiles(unittest.TestCase):
    """A worker reads its configuration when it starts, which can be after the test removed a file in it."""

    def test_no_daemon_starts_inside_a_temporary_directory(self):
        found = []
        for path in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_*.py"))):
            with open(path) as f:
                tree = ast.parse(f.read())
            for node in ast.walk(tree):
                if isinstance(node, ast.With) and any(
                        isinstance(i.context_expr, ast.Call) and getattr(i.context_expr.func, "attr", "") == "TemporaryDirectory"
                        for i in node.items):
                    found += ["%s:%d" % (os.path.basename(path), call.lineno) for call in ast.walk(node)
                              if isinstance(call, ast.Call) and getattr(call.func, "attr", "") == "start_daemon"]
        self.assertEqual(found, [], "write the files of the daemon with self.scratch_file()")

    def test_tls_options_quote_with_a_function(self):
        found = []
        for path in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_*.py"))):
            with open(path) as f:
                found += ["%s:%d" % (os.path.basename(path), n) for n in quoted_source_values(f.read())]
        self.assertEqual(found, [], "TLS_OPTIONS is source code: use repr() or perl_string() for a value in it")

    def test_quoted_source_values(self):
        for source, lines in (("{'TLS_OPTIONS': f\"cafile => '{ca}'\"}", [1]),
                              ("f(TLS_OPTIONS=f'ca_certs_file=\"{ca}\"')", [1]),
                              ("{'TLS_OPTIONS': f'cafile => {perl_string(ca)}, {names}'}", []),
                              ("{'OTHER': f\"x='{ca}'\"}", [])):
            with self.subTest(source=source):
                self.assertEqual(quoted_source_values(source), lines)


# the formats of FreeBSD sockstat.c formataddr() and OpenBSD fstat.c print_inet6_details()
SOCKSTAT = """root     tac_plus-n 1234  5  tcp4   127.0.0.1:49000       *:*
root     tac_plus-n 1234  6  tcp6   ::1:49000             *:*
root     sshd       99    3  tcp6   *:22                  *:*
"""
FSTAT = """USER     CMD          PID   FD MOUNT        INUM  MODE         R/W    SZ|DV
root     tac_plus-ng  1234    5* internet stream tcp 0x0 127.0.0.1:49000
root     tac_plus-ng  1234    6* internet6 stream tcp 0x0 [::1]:49000
root     tac_plus-ng  1234    7* internet stream tcp 0x0 127.0.0.1:49000 <-- 127.0.0.1:5555
root     tac_plus-ng  1234    8* internet dgram udp 127.0.0.1:1812
"""


# the format of FreeBSD netstat(1) "-an -W -p udp" (inet.c protopr()), written from the source, not captured
NETSTAT = """Active Internet connections (including servers)
Proto Recv-Q Send-Q Local Address                                 Foreign Address                               (state)
udp4       0      0 127.0.0.1.1812                                127.0.0.6.51234
udp4     300      0 127.0.0.1.1812                                *.*
udp4       0      0 127.0.0.2.1812                                *.*
udp4       0      0 127.0.0.1.18120                               *.*
udp6       0      0 ::1.1812                                      *.*
udp6       0      0 fe80::1%lo0.1812                              *.*
udp46      0      0 *.1812                                        *.*
"""


class BsdListeners(unittest.TestCase):
    """Off Linux, Daemon._listening() reads the TCP sockets of spawnd from sockstat (FreeBSD) or fstat (OpenBSD)."""

    @staticmethod
    def rows(text):
        return [line.split() for line in text.splitlines()]

    def test_endpoint(self):
        self.assertEqual(endpoint("127.0.0.1:49"), ("127.0.0.1", 49))
        self.assertEqual(endpoint("::1:49"), ("::1", 49))
        self.assertEqual(endpoint("[::1]:49"), ("::1", 49))

    def test_sockstat_ipv6_without_brackets(self):
        self.assertEqual(sockstat_listening(self.rows(SOCKSTAT), 1234), {("127.0.0.1", 49000), ("::1", 49000)})

    def test_fstat_without_connected_sockets(self):
        self.assertEqual(fstat_bound(self.rows(FSTAT)), {("127.0.0.1", 49000), ("::1", 49000)})

    def test_netstat_udp(self):
        """FreeBSD udp_sockets(): only the sockets bound to this address and port, any spelling of the address."""
        rows = self.rows(NETSTAT)
        self.assertEqual(daemon.netstat_udp(rows, "127.0.0.1", 1812), [(("127.0.0.6", 51234), 0), (None, 300)])
        self.assertEqual(daemon.netstat_udp(rows, "0:0:0:0:0:0:0:1", 1812), [(None, 0)])
        self.assertEqual(daemon.netstat_udp(rows, "fe80::1", 1812), [(None, 0)])
        self.assertEqual(daemon.netstat_udp(rows, "127.0.0.3", 1812), [])


@unittest.skipUnless(LINUX, "process state from /proc")
class Children(unittest.TestCase):
    """children() finds the same processes as a look at every process of /proc."""

    def child_of_a_thread(self):
        """A second thread starts a child and waits: (the thread, its task directory, a release event, the child)."""
        started, done, procs = threading.Event(), threading.Event(), []

        def start_child():
            procs.append(subprocess.Popen(["sleep", "30"]))
            started.set()
            done.wait(30)
        t = threading.Thread(target=start_child)
        t.start()
        self.addCleanup(t.join)
        self.addCleanup(done.set)
        self.assertTrue(started.wait(10))
        self.addCleanup(procs[0].wait)
        self.addCleanup(procs[0].kill)
        return t, "/proc/%d/task/%d" % (os.getpid(), t.native_id), done, procs[0]

    def test_child_of_a_thread(self):
        """Each thread has its own children file: a child that a second thread started is in the file of that thread."""
        _, _, _, child = self.child_of_a_thread()
        found = daemon.children(os.getpid())
        self.assertIn(child.pid, found)
        scan = {p: st for p, st in daemon.all_processes().items() if st[1] == os.getpid()}
        self.assertEqual(found.keys(), scan.keys())

    @unittest.skipUnless(daemon.PROC_CHILDREN, "a kernel without children files")
    def test_thread_that_exits_during_the_read(self):
        """A thread exits after its file was opened: its child moves to the main thread and is still found."""
        t, task, done, child = self.child_of_a_thread()

        def open_then_exit(path, *args, **kw):
            f = open(path, *args, **kw)
            if path == task + "/children":
                done.set()
                t.join()
                self.assertTrue(poll(lambda: not os.path.exists(task), 5), "the thread did not exit")
            return f
        with mock.patch.object(daemon, "open", open_then_exit, create=True):
            found = daemon.children(os.getpid())
        self.assertIn(child.pid, found)

    @unittest.skipUnless(daemon.PROC_CHILDREN, "a kernel without children files")
    def test_child_that_exits_during_the_read(self):
        """A child ends after the read gave its pid: the kernel can then leave out the next child (proc_tid_children(5))."""
        kids = [subprocess.Popen(["sleep", "30"]) for _ in range(3)]
        for k in kids:
            self.addCleanup(k.wait)
            self.addCleanup(k.kill)
        main = "/proc/%d/task/%d/children" % (os.getpid(), threading.main_thread().native_id)

        class SplitRead:
            """Reads the pid of the first child, ends that child, then reads the rest."""

            def __init__(self, path):
                self.fd = os.open(path, os.O_RDONLY)

            def __enter__(self):
                return self

            def __exit__(self, *exc):
                os.close(self.fd)

            def read(self):
                data = os.read(self.fd, len("%d " % kids[0].pid))
                kids[0].kill()
                kids[0].wait()
                while chunk := os.read(self.fd, 4096):
                    data += chunk
                return data.decode()

        def open_split(path, *args, **kw):
            return SplitRead(path) if path == main else open(path, *args, **kw)
        with mock.patch.object(daemon, "open", open_split, create=True):
            found = daemon.children(os.getpid())
        self.assertLessEqual({kids[1].pid, kids[2].pid}, found.keys())

    @unittest.skipUnless(daemon.PROC_CHILDREN, "a kernel without children files")
    def test_task_directory_that_cannot_be_read(self):
        """An error on the task directory of a live process: children() reads all processes, it does not give none."""
        child = subprocess.Popen(["sleep", "30"])
        self.addCleanup(child.wait)
        self.addCleanup(child.kill)
        task, listdir = "/proc/%d/task" % os.getpid(), os.listdir

        def denied(path):
            if path == task:
                raise PermissionError("no access to " + path)
            return listdir(path)
        with mock.patch.object(daemon.os, "listdir", denied):
            found = daemon.children(os.getpid())
        self.assertIn(child.pid, found)


# clears its dumpable flag (prctl(PR_SET_DUMPABLE, 0)) for each line it reads, then writes "x" ("e" if the flag stays
# set); it listens on a TCP port
NOT_DUMPABLE_ON_REQUEST = """
import ctypes, socket, sys
s = socket.socket()
s.bind(("127.0.0.1", 0))
s.listen()
sys.stdout.write("x")
sys.stdout.flush()
libc = ctypes.CDLL(None)
for line in sys.stdin:
    libc.prctl(4, 0, 0, 0, 0)
    sys.stdout.write("e" if libc.prctl(3, 0, 0, 0, 0) else "x")
    sys.stdout.flush()
"""

SPLICE_LEN = 0x5EED     # finds the splice() of PipeMutex in /proc/<tid>/syscall


class PipeMutex:
    """A thread holds the mutex of a pipe: splice() from an empty socket keeps it until the socket gets EOF.

    A process with the last reference to the read end then stops in its exit, in pipe_release(), after exit released
    its memory and closed its fds and before the zombie: state D, PF_EXITING, and /proc/<pid>/fd belongs to root.
    """

    def __init__(self):
        self.r, self.w = os.pipe()
        self.sock, self.peer = socket.socketpair()
        self.tid = None
        self.thread = threading.Thread(target=self._splice, daemon=True)

    def _splice(self):
        self.tid = threading.get_native_id()
        with contextlib.suppress(OSError):
            os.splice(self.sock.fileno(), self.w, SPLICE_LEN)

    def _asleep_in_splice(self):
        if self.tid is None:
            return False
        with open("/proc/self/task/%d/syscall" % self.tid) as f:
            call = f.read().split()     # number, 6 arguments, sp, pc; or "running"
        return (proc_stat(self.tid)[0] == "S" and len(call) > 5
                and [int(call[i], 16) for i in (1, 3, 5)] == [self.sock.fileno(), self.w, SPLICE_LEN])

    def hold(self):
        self.thread.start()
        if not poll(self._asleep_in_splice, 10):
            raise AssertionError("the thread does not sleep in splice()")

    def release(self):
        self.peer.close()       # EOF: splice() returns and unlocks the pipe
        if self.thread.ident is not None:
            self.thread.join()
        self.sock.close()
        for fd in (self.r, self.w):
            if fd is not None:
                os.close(fd)
        self.r = self.w = None


def in_its_exit(pid):
    """pid sleeps in its exit after exit released its memory: state D, PF_EXITING, and vsize 0."""
    with open("/proc/%d/stat" % pid) as f:
        data = f.read()
    fields = data[data.rindex(")") + 2:].split()
    return fields[0] == "D" and bool(int(fields[6]) & daemon.PF_EXITING) and fields[20] == "0"


@unittest.skipUnless(LINUX, "/proc/<pid>/fd")
class TcpFds(unittest.TestCase):
    """tcp_fds() and socket_inodes() raise for a live process whose fds they cannot read, not for a process in its exit.

    PipeMutex holds a child in its exit. A live child clears its dumpable flag, which gives the same EACCES. A test
    skips where /proc/<pid>/fd stays readable then, for example for root.
    """

    def skip_where_fds_readable(self, child):
        try:
            os.readlink("/proc/%d/fd/0" % child.pid)
        except PermissionError:
            return
        except FileNotFoundError:   # in its exit: fd 0 is closed, but this user can search /proc/<pid>/fd
            pass
        self.skipTest("this user reads /proc/<pid>/fd of a process that is not dumpable or in its exit")

    def child(self):
        child = subprocess.Popen([sys.executable, "-c", NOT_DUMPABLE_ON_REQUEST],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.addCleanup(child.wait)
        self.addCleanup(child.kill)
        self.addCleanup(child.stdin.close)
        self.addCleanup(child.stdout.close)
        self.assertEqual(child.stdout.read(1), b"x")
        self.assertEqual(len(daemon.tcp_fds(child.pid)), 1, "no TCP socket in the child while it is dumpable")
        return child

    def not_dumpable(self, child):
        child.stdin.write(b"\n")
        child.stdin.flush()
        self.assertEqual(child.stdout.read(1), b"x")
        self.skip_where_fds_readable(child)

    def held_child(self):
        """(a child with the last reference to the read end of a pipe, the PipeMutex of that pipe)."""
        mutex = PipeMutex()
        child = subprocess.Popen([sys.executable, "-c", "import signal; signal.pause()"], pass_fds=(mutex.r,))
        os.close(mutex.r)
        mutex.r = None
        self.addCleanup(child.wait)
        self.addCleanup(child.kill)
        self.addCleanup(mutex.release)      # first: the child cannot end its exit before
        mutex.hold()
        return child, mutex

    def stop_in_its_exit(self, child):
        child.kill()
        self.assertTrue(poll(lambda: in_its_exit(child.pid), 10), "the child does not sleep in its exit")
        self.skip_where_fds_readable(child)

    def hidden_after_the_list(self, child, hide):
        """os.listdir() of /proc/<pid>/fd of child succeeds, then hide(child) runs before the readlink()."""
        path, real = "/proc/%d/fd" % child.pid, os.listdir

        def listdir(name):
            out = real(name)
            if name == path:
                hide(child)
            return out
        return mock.patch.object(daemon.os, "listdir", listdir)

    def test_live_process_that_is_not_dumpable(self):
        child = self.child()
        self.not_dumpable(child)
        with self.assertRaises(PermissionError):
            daemon.tcp_fds(child.pid)

    def test_process_in_its_exit(self):
        child, mutex = self.held_child()
        self.stop_in_its_exit(child)
        self.assertEqual(daemon.tcp_fds(child.pid), [])
        self.assertTrue(in_its_exit(child.pid), "the child left the state during the call")
        mutex.release()
        self.assertEqual(child.wait(10), -signal.SIGKILL)

    def test_live_process_that_hides_its_fds_after_the_list(self):
        for function in (daemon.tcp_fds, daemon.socket_inodes):
            with self.subTest(function=function.__name__):
                child = self.child()
                with self.hidden_after_the_list(child, self.not_dumpable), self.assertRaises(PermissionError):
                    function(child.pid)

    def test_process_that_enters_its_exit_after_the_list(self):
        for function in (daemon.tcp_fds, daemon.socket_inodes):
            with self.subTest(function=function.__name__):
                child, mutex = self.held_child()
                with self.hidden_after_the_list(child, self.stop_in_its_exit):
                    self.assertFalse(function(child.pid))
                self.assertTrue(in_its_exit(child.pid), "the child left the state during the call")
                mutex.release()
                self.assertEqual(child.wait(10), -signal.SIGKILL)


# loads every test module of the directory argv[1] and writes the load errors
LOAD_ALL_MODULES = """
import sys, unittest
loader = unittest.TestLoader()
loader.discover(sys.argv[1])
sys.stdout.write("".join(loader.errors))
sys.exit(1 if loader.errors else 0)
"""


class ModuleLoad(unittest.TestCase):
    """The test modules load where /proc has not all Linux files.

    A tmpfs on /proc holds no files (LINUX is false, as on FreeBSD and OpenBSD), or only self/task (LINUX is true,
    and /proc/self/uid_map is absent, as on a kernel without CONFIG_USER_NS).
    """

    @unittest.skipUnless(LINUX and shutil.which("unshare") and shutil.which("mount"),
                         "a user and mount namespace (Linux, unshare, mount)")
    @unittest.skipIf("address" in daemon.sanitizers("tac_plus-ng"),
                     "the modules run tac_plus-ng when they load, and AddressSanitizer needs /proc")
    def test_tmpfs_proc(self):
        tactest.skip_without_namespace(self)
        for setup in ("mount -t tmpfs none /proc", "mount -t tmpfs none /proc && mkdir -p /proc/self/task"):
            with self.subTest(setup=setup):
                p = subprocess.run(tactest.UNSHARE + ["sh", "-c", setup + ' && exec "$@"', "sh",
                                                      sys.executable, "-c", LOAD_ALL_MODULES,
                                                      os.path.dirname(os.path.abspath(__file__))],
                                   env={**os.environ, "TACTEST_PREFIX": daemon.prefix()}, stdin=subprocess.DEVNULL,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300, check=False)
                self.assertEqual(p.returncode, 0, p.stdout.decode("utf-8", "replace"))


class TcpFdsInANamespace(unittest.TestCase):
    """A TcpFds test that runs for the test user also runs for uid 0 of a namespace that maps to the test user."""

    @unittest.skipUnless(LINUX and shutil.which("unshare"), "a user namespace (Linux, unshare)")
    def test_process_in_its_exit_in_a_nested_namespace(self):
        """The map of the inner namespace is 0 0 1, and uid 0 of the parent is the test user."""
        result = unittest.TestResult()
        TcpFds("test_process_in_its_exit").run(result)
        self.assertEqual(result.failures + result.errors, [])
        if result.skipped:
            self.skipTest(result.skipped[0][1])
        tactest.run_in_namespace(self, "test_harness.TcpFds.test_process_in_its_exit", {}, None,
                                 unshare=tactest.UNSHARE + ["unshare", "--user", "--map-root-user"])


@unittest.skipUnless(LINUX, "process state from /proc")
class Sigstop(unittest.TestCase):
    """sigstop() returns only when the process is stopped, and fails for a process that is gone."""

    def test_returns_when_stopped(self):
        p = subprocess.Popen(["sleep", "30"])
        self.addCleanup(p.wait)
        self.addCleanup(p.kill)
        daemon.sigstop(p.pid)
        self.assertEqual(proc_stat(p.pid)[0], "T")

    def test_process_gone(self):
        p = subprocess.Popen(["true"])
        p.wait()
        with self.assertRaises(ProcessLookupError):
            daemon.sigstop(p.pid)


class PartialLastLine(unittest.TestCase):
    """A reader of a file that another process appends to sees only the lines that end with a line feed."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="tactest-partial-")
        self.addCleanup(shutil.rmtree, self.tmp)
        self.daemon = Daemon.__new__(Daemon)    # only the methods that read the files of tmp
        self.daemon.tmp = self.tmp

    def append(self, name, text):
        with open(os.path.join(self.tmp, name), "a") as f:
            f.write(text)

    def test_stub_journal(self):
        stub = mavis_stub.Stub(self.daemon)
        first = {"pid": 1, "n": 8, "type": "CRL", "user": "mavis-user", "result": "ACK"}
        self.append("stub.log", json.dumps(first) + "\n" + '{"pid": 1, "n": 9, "type": "CRL", "user": "mavis-user", "')
        self.assertEqual(stub.requests(), [first])
        self.append("stub.log", 'result": "NAK"}\n')
        self.assertEqual([e["n"] for e in stub.requests(type="CRL")], [8, 9])

    def test_wait_log(self):
        d = self.daemon
        self.append("masked.log", "first line\n\tusername secret 0 *** xx")
        with self.assertRaises(AssertionError):
            d.wait_log("masked", "\tusername secret 0 ***", timeout=0.1)
        self.assertTrue(d.wait_log("masked", "\tusername secret 0 ***", timeout=0.1, whole_lines=False).endswith("xx"))
        self.append("masked.log", "x end\n")
        self.assertEqual(d.wait_log("masked", "\tusername secret 0 ***", timeout=0.1),
                         "first line\n\tusername secret 0 *** xxx end\n")

    def test_failing_alloc_log(self):
        alloc = FailingAlloc.__new__(FailingAlloc)  # only the reader of the wrapper log
        alloc.log = os.path.join(self.tmp, "alloc.log")
        self.append("alloc.log", "fail 1234\nexit 12")
        self.assertEqual(alloc.lines(), ["fail 1234"])
        self.append("alloc.log", "34 71\n")
        self.assertEqual(alloc.lines(), ["fail 1234", "exit 1234 71"])


class ScratchFiles(unittest.TestCase):
    """A failed test keeps its scratch files, also when run() makes its own result."""

    def test_run_without_a_result_keeps_the_files_of_a_failed_test(self):
        paths = []

        class Failing(DaemonTestCase):
            CONFIG = None

            def test_fails(self):
                paths.append(self.scratch_file("hosts", "127.0.0.9 nas\n"))
                self.fail("on purpose")

        with contextlib.redirect_stderr(io.StringIO()):
            out = Failing("test_fails").run()
        self.addCleanup(shutil.rmtree, os.path.dirname(paths[0]), True)
        self.assertEqual(len(out.failures), 1)
        self.assertTrue(os.path.exists(paths[0]), "run() removed the files of a failed test")

    def test_result_without_subtests(self):
        """A result without addSubTest() (pytest before 9 without pytest-subtests): unittest runs the subtests in the
        test, a failed subtest fails the test, and the test keeps its files."""
        paths = []

        class Subtests(DaemonTestCase):
            CONFIG = None

            def test_fails(self):
                paths.append(self.scratch_file("hosts", "127.0.0.9 nas\n"))
                with self.subTest(case="passing"):
                    pass
                with self.subTest(case="failing"):
                    self.fail("on purpose")

        class Result:
            """A result with the methods of the result of pytest before 9 for a unittest test."""

            def __init__(self):
                self.calls = []

            def startTest(self, test):
                pass

            def stopTest(self, test):
                pass

            def addSuccess(self, test):
                self.calls.append(("addSuccess", None))

            def addDuration(self, test, elapsed):
                pass

            def addFailure(self, test, err):
                self.calls.append(("addFailure", str(err[1])))

            def addError(self, test, err):
                self.calls.append(("addError", repr(err[1])))

            def addSkip(self, test, reason):
                self.calls.append(("addSkip", reason))

        result = Result()
        with contextlib.redirect_stderr(io.StringIO()):
            Subtests("test_fails").run(result)
        self.addCleanup(shutil.rmtree, os.path.dirname(paths[0]), True)
        self.assertEqual(result.calls, [("addFailure", "on purpose")])
        self.assertTrue(os.path.exists(paths[0]), "run() removed the files of a failed test")


    def test_pytest_keeps_only_the_failed_tests_scratch_files(self):
        cases = """\
from tactest import DaemonTestCase

class ScratchProbe(DaemonTestCase):
    CONFIG = None

    def test_fail(self):
        self.scratch_file("failed", "failure")
        self.fail("intentional failure")

    def test_subtest(self):
        self.scratch_file("subtest", "subtest failure")
        with self.subTest(case="failing subtest"):
            self.fail("intentional subtest failure")

    def test_pass(self):
        self.scratch_file("passed", "success")
        with self.subTest(case="passing subtest"):
            self.assertTrue(True)
"""
        with tempfile.TemporaryDirectory() as tmp:
            module = os.path.join(tmp, "test_scratch_probe.py")
            with open(module, "w") as f:
                f.write(cases)
            env = dict(os.environ, TACTEST_WORKDIR=tmp, TACTEST_KEEP="", PYTEST_ADDOPTS="")
            proc = subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", module],
                                  cwd=os.path.dirname(__file__), env=env, capture_output=True, text=True, timeout=30, check=False)
            self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
            self.assertIn("intentional failure", proc.stdout)
            self.assertIn("intentional subtest failure", proc.stdout)
            self.assertEqual(sorted(os.path.basename(path) for path in glob.glob(os.path.join(tmp, "tactest-*", "*"))),
                             ["failed", "subtest"], proc.stdout)


class ScratchPathCharacters(DaemonTestCase):
    """A scratch directory path with a character that glob or string.Template reads as syntax."""

    CONFIG = None

    def test_sanitizer_report_in_a_path_with_glob_characters(self):
        """The crash detectors find a sanitizer report in a scratch directory that has "[" in its path."""
        def write_report():     # in spawnd before its execve(); start_daemon() adds the daemon to _scratch first
            with open(os.path.join(self._scratch[-1].tmp, "ubsan.4242"), "a") as f:
                f.write("runtime error: during the start\n")
        d = self.start_daemon(POLICY, name="glob-[x]", preexec_fn=write_report)
        sanitizer = d.baseline.sanitizer()
        d.baseline = None       # the report is the subject of this test, not a failure of it
        self.assertIn("[x]", d.tmp)
        self.assertEqual([p.splitlines()[0] for p in sanitizer], ["sanitizer report ubsan.4242:"])

    def test_template_and_string_characters_are_refused(self):
        """A "$", '"' or "\\" in TACTEST_WORKDIR, or a "$" in the name: scratch_dir() fails before it makes a directory.
        A name may have the others: the tests that take such a path escape it."""
        base = daemon.scratch_dir("refused")
        self.addCleanup(shutil.rmtree, base)
        cases = [(workdir, "probe") for c in '$"\\' for workdir in (os.path.join(base, "work" + c), "work" + c)]
        for workdir, name in cases + [(base, "probe$x")]:
            with self.subTest(workdir=workdir, name=name), mock.patch.dict(os.environ, TACTEST_WORKDIR=workdir), \
                    self.assertRaisesRegex(daemon.DaemonError, "must not contain"):
                daemon.scratch_dir(name)
            self.assertEqual(os.listdir(base), [])
        with mock.patch.dict(os.environ, TACTEST_WORKDIR=base):
            os.rmdir(daemon.scratch_dir('probe"\\x'))     # a name may have them
        # a relative TACTEST_WORKDIR in a current directory with a "$"
        cwd = os.path.join(base, "cwd$x")
        os.mkdir(cwd)
        proc = subprocess.run([sys.executable, "-c", "from tactest import daemon; daemon.scratch_dir('probe')"],
                              cwd=cwd, env=dict(os.environ, TACTEST_WORKDIR="work", PYTHONPATH=os.path.dirname(os.path.abspath(__file__))),
                              capture_output=True, text=True, timeout=30, check=False)
        self.assertIn("must not contain", proc.stderr)
        self.assertEqual(os.listdir(cwd), [])


class FailedReadiness(DaemonTestCase):
    """A readiness check of start() fails after spawnd has a child: stop() still ends that child."""

    CONFIG = None

    def _start_with_detached_child(self, listening, error):
        tmp = daemon.scratch_dir("failed-readiness")
        self.addCleanup(shutil.rmtree, tmp, ignore_errors=True)
        pidfile = os.path.join(tmp, "child.pid")

        def fork_child():   # in spawnd before its execve(): the child stays in a session of its own when spawnd dies
            pid = os.fork()
            if pid == 0:
                os.setsid()
                os.execvp("sleep", ["sleep", "300"])
            with open(pidfile, "w") as f:
                f.write(str(pid))

        class Probe(daemon.Daemon):
            def _listening(self):
                return listening()

        d = Probe(POLICY, name="failed-readiness", preexec_fn=fork_child)
        self.addCleanup(d.stop)
        with self.assertRaisesRegex(daemon.DaemonError, error):
            d.start()
        child = int(open(pidfile).read())
        start = daemon.proc_stat(child)[2]
        self.addCleanup(lambda: daemon.alive(child, start) and os.kill(child, signal.SIGKILL))
        self.assertEqual(d.stop(remove=False), [])
        self.assertFalse(daemon.alive(child, start), "a child of spawnd outlived stop() after a failed start()")

    def test_error_of_a_readiness_check(self):
        """A readiness check raises."""
        def listening():
            raise daemon.DaemonError("probe: the readiness check fails")
        self._start_with_detached_child(listening, "probe: the readiness check fails")

    def test_readiness_timeout(self):
        """spawnd does not get ready within READY_TIMEOUT."""
        with mock.patch.object(daemon, "READY_TIMEOUT", 1.0):
            self._start_with_detached_child(lambda: False, "did not accept connections")

    def test_snapshot_error_keeps_the_readiness_error(self):
        """snapshot() raises in the error path: start() raises the readiness error, and spawnd is reaped."""
        class Probe(daemon.Daemon):
            def _listening(self):
                raise daemon.DaemonError("probe: the readiness check fails")

            def snapshot(self):
                raise OSError("probe: the snapshot fails")

        d = Probe(POLICY, name="failed-readiness")
        self.addCleanup(d.stop)
        with self.assertRaisesRegex(daemon.DaemonError, "probe: the readiness check fails") as cm:
            d.start()
        self.assertIn("probe: the snapshot fails", "\n".join(getattr(cm.exception, "__notes__", [])))
        self.assertIsNotNone(d.proc.returncode, "spawnd was not reaped")


# argv: script, "opened" marker, "release" FIFO, python, directory of mavis.py; only shell builtins, so no
# process of the wrapper dies during the test
SLOW_START = """\
#!/bin/sh
exec 3<"$1"
: >"$2"
read -r _ <"$3"
exec "$4" -u /dev/fd/3 "$5"
"""


class ScratchFileRewrite(DaemonTestCase):
    """A later daemon of a test writes a scratch file again; a back-end of an earlier daemon still reads it."""

    CONFIG = None

    def test_backend_reads_the_whole_script_it_opened(self):
        """The back-end opened its script, then the test writes it again: empty, as after a truncate."""
        with open(mavis_stub.HERE) as f:
            script = self.scratch_file("backend.py", f.read())
        start = self.scratch_file("start.sh", SLOW_START, mode=0o755)
        opened, release = (os.path.join(os.path.dirname(script), name) for name in ("opened", "release"))
        os.mkfifo(release)
        argv = " ".join('"%s"' % a for a in (start, "start.sh", script, opened, release, sys.executable,
                                              os.path.join(daemon.prefix(), "lib", "mavis")))
        d = self.start_daemon("""
	mavis module = external {
		exec = %s
		setenv TACTEST_STUB_STATE = "$tmp/stub.json"
		setenv TACTEST_STUB_LOG = "$tmp/stub.log"
		childs min = 1
		childs max = 1
	}
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	ruleset { rule { script { permit } } }
""" % argv)
        mavis_stub.Stub(d).set(users={"alice": {"password": "pw"}})
        deadline = time.monotonic() + 10
        while not os.path.exists(opened):
            self.assertLess(time.monotonic(), deadline, "the back-end did not open its script")
            time.sleep(0.02)
        self.scratch_file("backend.py", "")
        while True:
            try:
                os.close(os.open(release, os.O_WRONLY | os.O_NONBLOCK))
                break
            except OSError as e:
                if e.errno != errno.ENXIO:
                    raise
            self.assertLess(time.monotonic(), deadline, "the back-end did not wait for the release")
            time.sleep(0.02)
        self.assertEqual(self.connect(d).pap("alice", "pw").status_name, "PASS")


class NamespaceCollection(unittest.TestCase):
    def collect(self, module, expression):
        runner = os.path.join(os.path.dirname(__file__), "run-tests")
        with tempfile.TemporaryDirectory() as workdir:
            env = dict(os.environ, TACTEST_PREFIX=daemon.prefix(), TACTEST_WORKDIR=workdir, PYTEST_ADDOPTS="")
            return subprocess.run([runner, module, "-k", expression, "--collect-only", "-qq"],
                                  env=env, capture_output=True, text=True, timeout=30, check=False)

    def test_selecting_a_namespace_runner_by_its_name(self):
        for module, name in (("test_pammavis.py", "test_pam_tests_in_a_mount_namespace"),
                             ("test_vrf.py", "test_vrf_tests_in_a_network_namespace")):
            with self.subTest(module=module):
                proc = self.collect(module, name)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
                nodes = [line for line in proc.stdout.splitlines() if "::" in line]
                self.assertEqual(nodes, [f"{module}::Namespace::{name}"])

    def test_selecting_an_inner_case_collects_its_namespace_runner(self):
        proc = self.collect("test_vrf.py", "test_listener_binds_into_the_vrf_once_it_exists")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        nodes = [line for line in proc.stdout.splitlines() if "::" in line]
        self.assertEqual(nodes, ["test_vrf.py::Namespace::test_vrf_tests_in_a_network_namespace"])

    def test_excluding_all_inner_cases_leaves_no_namespace_runner(self):
        proc = self.collect("test_pammavis.py",
                            "not ascii and not pap and not LegacyRequests and not LockedAccount and not Credentials")
        self.assertEqual(proc.returncode, 5, proc.stdout + proc.stderr)
        self.assertNotIn("::Namespace::", proc.stdout)


class RunTestsCollection:
    """Collect through run-tests with the arguments of a test."""

    def collect(self, *args):
        runner = os.path.join(os.path.dirname(__file__), "run-tests")
        with tempfile.TemporaryDirectory() as workdir:
            env = dict(os.environ, TACTEST_PREFIX=daemon.prefix(), TACTEST_WORKDIR=workdir, PYTEST_ADDOPTS="")
            return subprocess.run([runner, *args, "--collect-only", "-qq"],
                                  env=env, capture_output=True, text=True, timeout=120, check=False)

    def nodes(self, *args):
        proc = self.collect(*args)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        return [line for line in proc.stdout.splitlines() if "::" in line]



class SanitizerEnv(unittest.TestCase):
    """sanitizer_env() without tmp sends the reports to stderr, also when the environment sets log_path."""

    def env(self, tmp):
        asan, ubsan = (daemon._quote(os.path.join(tmp, name)) for name in ("asan", "ubsan"))
        with mock.patch.dict(os.environ, ASAN_OPTIONS="verbosity=1:log_path=" + asan, UBSAN_OPTIONS="log_path=" + ubsan):
            return daemon.sanitizer_env()

    def test_last_log_path_is_stderr(self):
        """The sanitizer runtimes use the last value of an option."""
        with tempfile.TemporaryDirectory(dir=os.environ.get("TACTEST_WORKDIR")) as tmp:
            env = self.env(tmp)
        for name in ("ASAN_OPTIONS", "UBSAN_OPTIONS"):
            with self.subTest(name):
                self.assertEqual(re.findall(r"(?:^|:)log_path=([^:]*)", env[name])[-1], "stderr", env[name])

    @unittest.skipUnless("address" in sanitizers("tac_plus-ng"), "a build without AddressSanitizer")
    def test_output_goes_to_stderr(self):
        """With verbosity=1, AddressSanitizer writes lines that start with ==<pid>== to its log."""
        with tempfile.TemporaryDirectory(dir=os.environ.get("TACTEST_WORKDIR")) as tmp:
            p = subprocess.run([daemon.binary(), "-v"], env=self.env(tmp), stdout=subprocess.DEVNULL,
                               stderr=subprocess.PIPE, timeout=60, check=False)
            files = os.listdir(tmp)
        self.assertEqual(files, [])
        self.assertRegex(p.stderr.decode(errors="replace"), r"(?m)^==\d+==")


class ShardCollection(RunTestsCollection, unittest.TestCase):
    """run-tests --shard K/N (conftest.py): the shards of a selection hold each test once."""

    def test_two_shards_hold_the_whole_suite_once(self):
        full = self.nodes()
        shards = [self.nodes("--shard", f"{k}/2") for k in (1, 2)]
        self.assertEqual(sorted(shards[0] + shards[1]), sorted(full))
        files = [{node.split("::")[0] for node in shard} for shard in shards]
        self.assertEqual(files[0] & files[1], set())
        self.assertNotEqual("test_ldapmavis.py" in files[0], "test_mavis.py" in files[0], "the 2 slowest files share a shard")

    def test_a_shard_outside_the_range_stops_the_run(self):
        for value in ("3/2", "0/2", "1"):
            with self.subTest(value=value):
                proc = self.collect("--shard", value, "test_time.py")
                self.assertEqual(proc.returncode, 4, proc.stdout + proc.stderr)
                self.assertIn("use K/N with 1 <= K <= N", proc.stderr)


class ProgramSelection(RunTestsCollection, unittest.TestCase):
    """run-tests --program (conftest.py): each selection leaves out the tests of the other daemon only."""

    def test_the_selections_hold_the_whole_suite(self):
        full = self.nodes()
        tac_plus = self.nodes("--program", "tac_plus")
        ng = self.nodes("--program", "tac_plus-ng")
        self.assertEqual(sorted(set(tac_plus) | set(ng)), sorted(full))
        self.assertEqual(len(set(full)), len(full))
        marked = "test_ldapmavis.py::LdapMt::test_legacy_password_change_with_an_expired_ldap_password"
        self.assertIn(marked, tac_plus)
        self.assertNotIn(marked, ng)
        self.assertIn("test_ldapmavis.py::LdapMt::test_ad_filter_after_a_failed_start", ng)
        self.assertNotIn("test_ldapmavis.py::LdapMt::test_ad_filter_after_a_failed_start", tac_plus)
        self.assertEqual([n for n in ng if n.startswith("test_tac_plus.py::")], ["test_tac_plus.py::FollowProbe::test_answers"])
        shards = [self.nodes("--program", "tac_plus-ng", "--shard", f"{k}/2") for k in (1, 2)]
        self.assertEqual(sorted(shards[0] + shards[1]), sorted(ng))


# each way of the tests to start a daemon, unmarked (test_<way>) and marked (test_<way>_marked)
PROGRAM_GUARD_CASES = r"""
import os
import subprocess
import sys
import threading
import unittest
from unittest import mock

import tactest
from tactest import DaemonTestCase, config, daemon, program
from tactest.daemon import Daemon, binary, features, parse_only, prefix, sanitizer_env

TAC_PLUS = dict(program="tac_plus", template=config.TAC_PLUS)


def version(path):
    p = subprocess.run([path, "-v"], env=sanitizer_env(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    return p.returncode


class Ways:
    def start_daemon_(self):
        self.start_daemon("", **TAC_PLUS)

    def daemon_start(self):
        d = Daemon("", name=self.id().split(".")[-1], **TAC_PLUS)
        self._scratch.append(d)
        self.addCleanup(d.stop, remove=False)
        d.start()

    def parse_only_(self):
        code, out = parse_only(self.scratch_file("tac_plus.cfg", config.render(config.TAC_PLUS)), program="tac_plus")
        self.assertEqual(code, 0, out)

    def built_path(self):
        self.assertEqual(version(os.path.join(prefix(), "sbin", "tac_plus")), 0)

    def python_child(self, start):  # a Python process of the test that imports tactest and clears its environment
        script = ("import os, subprocess\nfrom tactest.daemon import binary, sanitizer_env\n"
                  "path, env = binary('tac_plus'), sanitizer_env()\nos.environ.clear()\n" + start)
        p = subprocess.run([sys.executable, "-c", script], cwd=os.path.dirname(os.path.dirname(tactest.__file__)),
                           capture_output=True, text=True, check=False)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)

    def child_with_a_cleared_environment(self):
        self.python_child("subprocess.run([path, '-v'], env=env, capture_output=True, check=True)\n")

    def exec_of_a_descriptor(self):
        self.python_child("os.dup2(os.open(os.devnull, os.O_WRONLY), 1)\n"
                          "os.execve(os.open(path, os.O_RDONLY), ['tac_plus', '-v'], env)\n")

    def link_of_another_name(self):
        link = os.path.join(os.path.dirname(self.scratch_file("x", "")), "alias")
        os.symlink(binary("tac_plus"), link)
        self.assertEqual(version(link), 0)

    def posix_spawn(self):
        pid = os.posix_spawn(binary("tac_plus"), [binary("tac_plus"), "-v"], sanitizer_env(),
                             file_actions=[(os.POSIX_SPAWN_OPEN, 1, os.devnull, os.O_WRONLY, 0)])
        self.assertEqual(os.waitpid(pid, 0)[1], 0)

    def thread(self):
        errors = []

        def run():
            try:
                self.parse_only_()
            except Exception as e:
                errors.append(e)
        t = threading.Thread(target=run)
        t.start()
        t.join()
        self.assertEqual(errors, [])

    def namespace(self):
        if tactest.run_in_pid_namespace(self):
            return
        self.parse_only_()

    def skip_after_the_start(self):
        self.parse_only_()
        self.skipTest("after the start")

    def cleared_environment(self):
        path, env = binary("tac_plus"), sanitizer_env()
        with mock.patch.dict(os.environ, clear=True):
            p = subprocess.run([path, "-v"], env=env, capture_output=True, check=False)
        self.assertEqual(p.returncode, 0)


class Starts(DaemonTestCase, Ways):
    CONFIG = None


for way in ("start_daemon_", "daemon_start", "parse_only_", "built_path", "link_of_another_name",
            "posix_spawn", "thread", "namespace", "skip_after_the_start", "cleared_environment",
            "child_with_a_cleared_environment", "exec_of_a_descriptor"):
    name = "test_" + way.rstrip("_")
    setattr(Starts, name, lambda self, way=way: getattr(self, way)())
    setattr(Starts, name + "_marked", program("tac_plus")(lambda self, way=way: getattr(self, way)()))


class ClassSetup(DaemonTestCase):
    CONFIG = None

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        version(binary("tac_plus"))

    @program("tac_plus")    # the setup of the class daemon uses the PROGRAM of the class, not of the test
    def test_class(self):
        pass


class ClassSetupMarked(ClassSetup):
    PROGRAM = "tac_plus"


class ClassSetupOfBoth(DaemonTestCase):
    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        version(binary("tac_plus"))

    def test_class(self):
        pass


class ClassSetupOfBothWithoutProgram(DaemonTestCase):
    PROGRAM = None
    CONFIG = None

    @classmethod
    def setUpClass(cls):
        super().setUpClass()
        for program in ("tac_plus", "tac_plus-ng"):
            version(binary(program))

    def test_class(self):
        pass


class ClassTeardown(DaemonTestCase):
    CONFIG = None

    @classmethod
    def tearDownClass(cls):
        version(binary("tac_plus"))
        super().tearDownClass()

    @program("tac_plus")
    def test_class(self):
        pass


class ClassTeardownMarked(ClassTeardown):
    PROGRAM = "tac_plus"


class MarkedTestOfAClassDaemon(DaemonTestCase):
    @program("tac_plus")
    def test_marked(self):
        self.assertIsNone(self.daemon.proc.poll())
        self.start_daemon("", **TAC_PLUS)


class MarkWithoutAClassProgram(unittest.TestCase):
    @program("tac_plus-ng")
    def test_marked(self):
        self.assertEqual(version(binary("tac_plus")), 0)


class MarkedInANamespace(DaemonTestCase):
    @program("tac_plus")
    def test_marked(self):
        if tactest.run_in_pid_namespace(self):
            return
        self.start_daemon("", **TAC_PLUS)


class Both(DaemonTestCase):
    CONFIG = None

    def test_both(self):
        self.start_daemon("")
        self.start_daemon("", **TAC_PLUS)


class BothWithoutProgram(DaemonTestCase):
    CONFIG = None

    def test_both(self):
        self.start_daemon("")
        self.start_daemon("", **TAC_PLUS)

    test_both.PROGRAM = None


class SubTests(unittest.TestCase):
    PROGRAM = "tac_plus-ng"

    def test_start_in_the_first_subtest(self):
        for i in range(2):
            with self.subTest(i=i):
                if i == 0:
                    version(binary("tac_plus"))


class NoStartInATestOfTacPlus(unittest.TestCase):
    PROGRAM = "tac_plus"

    def test_features(self):     # "-v" and, with OpenSSL, the "-P" probe for TLS PSK
        daemon._features.pop(binary("tac_plus-ng"), None)
        features("tac_plus-ng")


class NoStart(unittest.TestCase):
    PROGRAM = "tac_plus-ng"

    def test_features(self):
        daemon._features.pop(binary("tac_plus"), None)
        features("tac_plus")

    def test_path_as_an_argument(self):
        self.assertEqual(subprocess.run(["test", "-x", binary("tac_plus")], check=False).returncode, 0)

    def test_missing_executable(self):
        with self.assertRaises(FileNotFoundError):
            subprocess.run([os.path.join(os.path.dirname(binary("tac_plus")), "missing", "tac_plus"), "-v"])
"""


@unittest.skipUnless(os.access(os.path.join(daemon.prefix(), "sbin", "tac_plus"), os.X_OK), "no tac_plus")
class ProgramGuard(unittest.TestCase):
    """A test that starts a daemon other than its PROGRAM fails, whatever way it starts it (conftest.py)."""

    @staticmethod
    def pytest(tmp, *args, cases=PROGRAM_GUARD_CASES):
        """pytest with conftest.py on a module of cases in tmp; a namespace of a case can import that module too."""
        shutil.copy(os.path.join(os.path.dirname(__file__), "conftest.py"), tmp)
        module = os.path.join(tmp, "test_program_guard_cases.py")
        with open(module, "w") as f:
            f.write(cases)
        env = dict(os.environ, TACTEST_WORKDIR=tmp, TACTEST_KEEP="", PYTEST_ADDOPTS="", TACTEST_PREFIX=daemon.prefix(),
                   PYTHONPATH=os.pathsep.join([tmp, os.path.dirname(os.path.abspath(__file__))]
                                              + [p for p in os.environ.get("PYTHONPATH", "").split(os.pathsep) if p]))
        return subprocess.run([sys.executable, "-m", "pytest", "-p", "no:cacheprovider", "--color=no", "--confcutdir", tmp,
                               module, *args],
                              cwd=os.path.dirname(__file__), env=env, capture_output=True, text=True, timeout=300,
                              check=False)

    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as tmp:
            report = os.path.join(tmp, "report.xml")
            cls.proc = cls.pytest(tmp, "-q", "--junitxml", report)
            cls.results = {}
            if os.path.exists(report):
                for case in ElementTree.parse(report).iter("testcase"):
                    outcomes = [(e.tag, e.get("message", "")) for e in case if e.tag in ("failure", "error", "skipped")]
                    cls.results[case.get("classname").split(".")[-1] + "." + case.get("name")] = outcomes

    def result(self, name):
        self.assertIn(name, self.results, self.proc.stdout + self.proc.stderr)
        return self.results[name]

    def assertFails(self, name, kind="failure", phase="call", fix="mark the test with @tactest.program('tac_plus')"):
        [(found, message)] = self.result(name)
        self.assertEqual(found, kind, message)
        self.assertIn(f"the {phase} of the test starts tac_plus, not only tac_plus-ng: {fix}", message)

    def assertPasses(self, name):
        self.assertEqual(self.result(name), [])

    def check_way(self, way, marked=()):
        """The unmarked case fails, the marked case has the outcomes marked (none: it passes)."""
        self.assertFails(f"Starts.test_{way}")
        self.assertEqual(self.result(f"Starts.test_{way}_marked"), list(marked))

    def test_start_daemon(self):
        self.check_way("start_daemon")

    def test_daemon_start(self):
        self.check_way("daemon_start")

    def test_parse_only(self):
        self.check_way("parse_only")

    def test_path_built_by_the_test(self):
        self.check_way("built_path")

    def test_link_of_another_name(self):
        self.check_way("link_of_another_name")

    def test_posix_spawn(self):
        self.check_way("posix_spawn")

    def test_thread(self):
        """A start in a thread fails the test too, also when the test does not wait for the thread to succeed."""
        self.check_way("thread")

    @unittest.skipUnless(LINUX and shutil.which("unshare"), "a user and pid namespace (Linux, unshare)")
    def test_namespace_runner(self):
        """run_in_namespace() runs the test in another process: its starts count for the test outside."""
        tactest.skip_without_namespace(self, tactest.UNSHARE_PID)
        self.check_way("namespace")

    def test_skip_after_the_start(self):
        """A test that skips after the start fails: the selection of the other daemon leaves it out too."""
        self.check_way("skip_after_the_start", [("skipped", "after the start")])

    def test_cleared_environment(self):
        """A test that clears os.environ does not stop the record of its process."""
        self.check_way("cleared_environment")

    def test_python_child_with_a_cleared_environment(self):
        self.check_way("child_with_a_cleared_environment")

    @unittest.skipUnless(LINUX and os.execve in os.supports_fd, "os.execve() of a descriptor, /proc/self/fd (Linux)")
    @unittest.skipUnless(os.path.basename(os.path.realpath(os.path.join(daemon.prefix(), "sbin", "tac_plus"))) == "tac_plus",
                         "the descriptor gives only the name of the file that sbin/tac_plus links to")
    def test_exec_of_a_file_descriptor(self):
        self.check_way("exec_of_a_descriptor")

    def test_subtests(self):
        """The report of the test fails once, not the report of each subtest after the start."""
        self.assertFails("SubTests.test_start_in_the_first_subtest")
        self.assertIn("_ SubTests.test_start_in_the_first_subtest _", self.proc.stdout)
        self.assertNotIn("SubTests.test_start_in_the_first_subtest (i=", self.proc.stdout)

    def test_mark_of_a_test_in_a_class_without_program(self):
        self.assertFails("MarkWithoutAClassProgram.test_marked")

    def test_class_setup(self):
        self.assertFails("ClassSetup.test_class", "error", "setup", "set PROGRAM = 'tac_plus' in the class")
        self.assertPasses("ClassSetupMarked.test_class")

    def test_class_setup_of_both_daemons(self):
        [(found, message)] = self.result("ClassSetupOfBoth.test_class")
        self.assertEqual(found, "error", message)
        self.assertIn("the setup of the test starts tac_plus and tac_plus-ng, not only tac_plus-ng: a class that starts"
                      " both daemons needs PROGRAM = None, and CONFIG = None in a DaemonTestCase", message)
        self.assertPasses("ClassSetupOfBothWithoutProgram.test_class")

    def test_class_teardown(self):
        self.assertFails("ClassTeardown.test_class", "error", "teardown", "set PROGRAM = 'tac_plus' in the class")
        self.assertPasses("ClassTeardownMarked.test_class")

    def test_marked_test_of_a_class_with_a_daemon(self):
        """The setup of the test starts the class daemon: the PROGRAM of the class counts, not the mark."""
        self.assertPasses("MarkedTestOfAClassDaemon.test_marked")

    def test_both_daemons(self):
        [(found, message)] = self.result("Both.test_both")
        self.assertEqual(found, "failure", message)
        self.assertIn("the call of the test starts tac_plus and tac_plus-ng, not only tac_plus-ng: a test that starts"
                      " both daemons needs PROGRAM = None on the test method", message)
        self.assertPasses("BothWithoutProgram.test_both")

    @unittest.skipUnless(LINUX and shutil.which("unshare"), "a user and pid namespace (Linux, unshare)")
    def test_marked_test_of_a_class_with_a_daemon_in_a_namespace(self):
        """The namespace runner starts the class daemon in the call: the PROGRAM of the class counts there too."""
        tactest.skip_without_namespace(self, tactest.UNSHARE_PID)
        self.assertPasses("MarkedInANamespace.test_marked")

    def test_features_is_no_start(self):
        """features() runs a daemon only to read its build options: a test of the other daemon can read them."""
        self.assertPasses("NoStart.test_features")
        self.assertPasses("NoStartInATestOfTacPlus.test_features")

    def test_path_as_an_argument_is_no_start(self):
        self.assertPasses("NoStart.test_path_as_an_argument")

    def test_failed_start_is_no_start(self):
        self.assertPasses("NoStart.test_missing_executable")

    def test_unknown_program(self):
        """A PROGRAM that is not a daemon: each selection keeps the test, and the test fails, also with xdist."""
        cases = textwrap.dedent("""\
            import unittest
            from tactest import program


            class Typo(unittest.TestCase):
                PROGRAM = "tac_plus_ng"

                def test_typo(self):
                    pass


            class List(unittest.TestCase):
                PROGRAM = ["tac_plus"]

                def test_list(self):
                    pass


            class TypoWithAMark(unittest.TestCase):
                PROGRAM = "tac_plus_ng"

                @program("tac_plus")
                def test_marked(self):
                    pass


            class EmptyMark(unittest.TestCase):
                PROGRAM = "tac_plus-ng"

                def test_empty(self):
                    pass

                test_empty.PROGRAM = ""
            """)
        for selection in ("all", "tac_plus", "tac_plus-ng"):
            with self.subTest(selection=selection), tempfile.TemporaryDirectory() as tmp:
                proc = self.pytest(tmp, "-n", "2", "--program", selection, cases=cases)
                self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
                for name, program in (("Typo.test_typo", repr("tac_plus_ng")), ("List.test_list", "of type list"),
                                      ("TypoWithAMark.test_marked", "'tac_plus_ng'"), ("EmptyMark.test_empty", "''")):
                    self.assertRegex(proc.stdout, f"ERROR at setup of {re.escape(name)} _+\n.*\nPROGRAM {re.escape(program)}"
                                     r" is not one of \('tac_plus', 'tac_plus-ng'\)\n", proc.stdout)
        with self.assertRaisesRegex(ValueError, r"program\('tac_plus_ng'\): not one of \('tac_plus', 'tac_plus-ng'\)"):
            tactest.program("tac_plus_ng")


class ProgramOfChange(unittest.TestCase):
    """program_of_change.py: the --program value of the CI jobs for the paths of a pull request."""

    def test_paths(self):
        for paths, expected in (
                ([], "all"),
                (["tac_plus/main.c"], "tac_plus"),
                (["tac_plus/main.c", "tac_plus/doc/manual.xml", "tac_plus-ng/tests/test_tac_plus.py"], "tac_plus"),
                (["tac_plus-ng/main.c", "tac_plus-ng/doc/manual.xml"], "tac_plus-ng"),
                (["tac_plus-ng/main.c", "tac_plus/main.c"], "all"),
                (["tac_plus-ng/main.c", "tac_plus-ng/tests/test_mavis.py"], "all"),
                (["tac_plus-ng/tests/tactest/daemon.py"], "all"),
                (["tac_plus-ng/tests/conftest.py"], "all"),
                (["tac_plus-ng/tests/run-tests"], "all"),
                (["mavis/mavis.h"], "all"),
                (["misc/net.c", "tac_plus-ng/main.c"], "all"),
                (["tactester/main.c"], "all"),
                (["configure"], "all"),
                ([".github/workflows/tac_plus-ng.yml"], "all")):
            with self.subTest(paths=paths):
                self.assertEqual(program_of_change.program(paths), expected)

    @unittest.skipUnless(shutil.which("git"), "no git")
    def test_pull_request_against_the_first_parent(self):
        script = os.path.join(os.path.dirname(__file__), "program_of_change.py")
        with tempfile.TemporaryDirectory() as repo:
            def git(*args):
                subprocess.run(["git", "-C", repo, "-c", "user.name=t", "-c", "user.email=t@t", *args], check=True,
                               capture_output=True, timeout=30)
            git("init", "-q")
            for name, text in (("tac_plus-ng/main.c", "1"), ("tac_plus/main.c", "1"), ("tac_plus/main.c", "2")):
                os.makedirs(os.path.join(repo, os.path.dirname(name)), exist_ok=True)
                with open(os.path.join(repo, name), "w") as f:
                    f.write(text)
                git("add", "-A")
                git("commit", "-q", "-m", name)
            for event, expected in (("pull_request", "tac_plus"), ("push", "all"), ("workflow_dispatch", "all")):
                with self.subTest(event=event):
                    proc = subprocess.run([sys.executable, script], cwd=repo, env=dict(os.environ, GITHUB_EVENT_NAME=event),
                                          capture_output=True, text=True, timeout=30, check=True)
                    self.assertEqual(proc.stdout, expected + "\n")


class NamespaceRunner(unittest.TestCase):
    """tactest.run_in_namespace(): the runs of run_in_pid_namespace() and syslog_outside()."""

    @unittest.skipUnless(LINUX and shutil.which("unshare"), "a user and pid namespace (Linux, unshare)")
    def test_pid_namespace_ends_with_unshare(self):
        """A timeout kills unshare: the processes in its pid namespace end too."""
        tactest.skip_without_namespace(self, tactest.UNSHARE_PID)
        r, w = os.pipe()
        try:
            # sleep keeps w open while it runs
            with self.assertRaises(subprocess.TimeoutExpired):
                subprocess.run(tactest.UNSHARE_PID + ["sleep", "60"], pass_fds=(w,), stdin=subprocess.DEVNULL,
                               timeout=1)
            os.close(w)
            w = -1
            self.assertEqual(select.select([r], [], [], 10)[0], [r], "a process in the namespace still runs")
            self.assertEqual(os.read(r, 1), b"")
        finally:
            os.close(r)
            if w > -1:
                os.close(w)

    def run_script(self, test):
        """"python test_mavis.py <test>": the namespace gets the test by the name of its module, not __main__."""
        p = subprocess.run([sys.executable, "test_mavis.py", "-v", test],
                           cwd=os.path.dirname(os.path.abspath(__file__)),
                           env=dict(os.environ, TACTEST_PREFIX=daemon.prefix()), stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300, check=False)
        out = p.stdout.decode("utf-8", "replace")
        self.assertEqual(p.returncode, 0, out)
        self.assertRegex(out, r"\nRan 1 test in [^\n]+\n\nOK\s*\Z", out)

    @unittest.skipUnless(LINUX and shutil.which("unshare"), "a user and pid namespace (Linux, unshare)")
    @unittest.skipIf(os.geteuid() == 0, "the test skips as root")
    def test_pid_namespace_test_run_as_a_script(self):
        tactest.skip_without_namespace(self, tactest.UNSHARE_PID)
        self.run_script("CacheDirectory.test_probe_file_in_a_directory_that_the_daemon_cannot_write_to")

    @needs_syslog
    def test_syslog_test_run_as_a_script(self):
        tactest.skip_without_namespace(self)
        self.run_script("CacheDirectory.test_refusal_is_logged")


    @unittest.skipUnless(LINUX and shutil.which("unshare"), "a user and mount namespace (Linux, unshare)")
    def test_bind_mount_and_hidden_directory(self):
        """run_in_namespace() with a bind mount and a hidden directory (run_with_group_db() hides the nscd socket)."""
        tactest.skip_without_namespace(self)
        tmp = tempfile.mkdtemp(prefix="tactest-hide-")
        self.addCleanup(shutil.rmtree, tmp)
        hidden, source, target = (os.path.join(tmp, name) for name in ("nscd", "source", "target"))
        os.mkdir(hidden)
        open(os.path.join(hidden, "socket"), "w").close()
        for path, text in ((source, "from the test\n"), (target, "")):
            with open(path, "w") as f:
                f.write(text)
        tactest.run_in_namespace(self, "test_harness.HiddenInNamespace.test_mounts",
                                 {HiddenInNamespace.ENV: hidden, HiddenInNamespace.TARGET: target}, (source, target),
                                 hide=[hidden])
        self.assertEqual(os.listdir(hidden), ["socket"])


@unittest.skipUnless(os.environ.get("TACTEST_HIDE_CHECK"), "runs in the namespace of NamespaceRunner")
class HiddenInNamespace(unittest.TestCase):
    ENV = "TACTEST_HIDE_CHECK"
    TARGET = "TACTEST_HIDE_TARGET"

    def test_mounts(self):
        hidden, target = os.environ[self.ENV], os.environ[self.TARGET]
        self.assertEqual(os.listdir(hidden), [])
        with open(target) as f:
            self.assertEqual(f.read(), "from the test\n")


class SambaDcStart(unittest.TestCase):
    """samba-dc/start, its README commands and its CI steps, with stand-ins for docker and openssl."""

    here = os.path.dirname(os.path.abspath(__file__))
    # the DC is up at once on port 1636; each call of docker is logged
    DOCKER = 'echo "$*" >> "$TACTEST_DOCKER_LOG"; case $1 in port) echo 127.0.0.1:1636;; cp) : > "$3";; inspect) echo true;; esac'
    OPENSSL = "case $1 in rand) echo 0123456789abcdef01234567;; esac"
    # without the deadline: the tests do not need timeout(1) on the host
    TIMEOUT = 'while [ "${1#-}" != "$1" ]; do case $1 in -k|-s) shift;; esac; shift; done; shift; exec "$@"'
    RUN_TESTS = 'printf "%s\\n" "$TACTEST_SAMBA_DC" "$TACTEST_SAMBA_CA"'

    def checkout(self, tmp, name, docker=DOCKER, openssl=OPENSSL, timeout=TIMEOUT, run_tests=RUN_TESTS):
        """A checkout <tmp>/<name> with samba-dc/start and a run-tests that prints two settings; returns its run().

        timeout=None: the timeout(1) of the host.
        """
        top = os.path.join(tmp, name)
        tests = os.path.join(top, "tac_plus-ng", "tests")
        os.makedirs(os.path.join(tests, "samba-dc"))
        shutil.copy(os.path.join(self.here, "samba-dc", "start"), os.path.join(tests, "samba-dc"))
        bin_dir = os.path.join(top, "bin")
        os.mkdir(bin_dir)
        stubs = [(os.path.join(bin_dir, "docker"), docker), (os.path.join(bin_dir, "openssl"), openssl),
                 (os.path.join(tests, "run-tests"), run_tests)]
        if timeout is not None:
            stubs.append((os.path.join(bin_dir, "timeout"), timeout))
        for path, body in stubs:
            with open(path, "w") as f:
                f.write("#!/bin/sh\n" + body + "\n")
            os.chmod(path, 0o755)
        # the settings of a DC of the caller must not reach the commands
        env = dict({k: v for k, v in os.environ.items() if not k.startswith("TACTEST_SAMBA_")},
                   PATH=bin_dir + os.pathsep + os.environ["PATH"],
                   TACTEST_DOCKER_LOG=os.path.join(top, "docker.log"))

        def run(script, timeout=60):
            return subprocess.run(["sh", "-c", script], cwd=top, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  text=True, timeout=timeout, check=False)
        return top, run

    def readme_commands(self):
        with open(os.path.join(self.here, "README")) as f:
            blocks = [b for b in f.read().split("\n\n") if "tac_plus-ng/tests/samba-dc/start" in b]
        self.assertEqual(len(blocks), 1, "the README has no single command block for samba-dc/start")
        return "\n".join(line.strip() for line in blocks[0].splitlines())

    def test_readme_import_keeps_the_path(self):
        """A blank and a backslash in the checkout path: the echo of dash would make a tab of "\\t"."""
        for name in ("ad tests", "ad\\tests"):
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                top, run = self.checkout(tmp, name)
                p = run(self.readme_commands())
                self.assertEqual(p.stdout.splitlines(),
                                 ["ldaps://127.0.0.1:1636", os.path.join(top, "build", "samba-dc", "ca.pem")], p.stderr)

    def test_readme_commands_keep_the_settings_out_of_the_shell(self):
        """The README commands remove the container also when the tests fail, and exit with the status of the tests."""
        with tempfile.TemporaryDirectory() as tmp:
            top, run = self.checkout(tmp, "ad", run_tests="exit 7")
            p = run(self.readme_commands() + '\nrc=$?; echo "DC=${TACTEST_SAMBA_DC-unset}"; exit $rc')
            self.assertEqual((p.returncode, p.stdout), (7, "DC=unset\n"), p.stderr)
            with open(os.path.join(top, "docker.log")) as f:
                log = f.read().splitlines()
            self.assertEqual([line.split()[0] for line in log if line.split()[0] in ("run", "rm")], ["rm", "run", "rm"])

    def test_readme_commands_stop_when_start_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            _, run = self.checkout(tmp, "ad", docker="exit 1")
            p = run(self.readme_commands())
            self.assertEqual(p.stdout, "", "run-tests ran without a DC, so the AD tests skip and the run can pass")

    def test_each_checkout_has_its_own_container(self):
        names = []
        with tempfile.TemporaryDirectory() as tmp:
            for checkout in ("a", "b"):
                top, run = self.checkout(tmp, checkout)
                p = run("tac_plus-ng/tests/samba-dc/start")
                self.assertEqual(p.returncode, 0, p.stderr)
                name = dict(line.split("=", 1) for line in p.stdout.splitlines())["TACTEST_SAMBA_CONTAINER"]
                with open(os.path.join(top, "docker.log")) as f:
                    log = f.read().splitlines()
                self.assertIn("rm -f " + name, log)
                self.assertEqual([line for line in log if line.startswith("rm ")], ["rm -f " + name])
                names.append(name)
        self.assertNotEqual(names[0], names[1], "a start in one checkout removes the DC of the other")

    @unittest.skipUnless(shutil.which("timeout"), "no timeout(1)")
    def test_tls_probe_has_a_deadline(self):
        """A DC that accepts but does not answer the TLS handshake: start gives up, prints the logs, removes the DC."""
        docker = self.DOCKER.replace("inspect) echo true", "inspect) echo false")
        openssl = "case $1 in rand) echo 0123456789abcdef01234567;; s_client) exec sleep 120;; esac"
        with tempfile.TemporaryDirectory() as tmp:
            top, run = self.checkout(tmp, "ad", docker=docker, openssl=openssl, timeout=None)
            try:
                p = run("tac_plus-ng/tests/samba-dc/start", timeout=30)
            except subprocess.TimeoutExpired:
                self.fail("start waits for the TLS handshake without a deadline")
            self.assertEqual(p.returncode, 1)
            self.assertIn("the DC does not answer", p.stderr)
            with open(os.path.join(top, "docker.log")) as f:
                log = [line.split() for line in f.read().splitlines()]
            name = next(words[words.index("--name") + 1] for words in log if words[0] == "run")
            self.assertEqual([words for words in log if words[0] in ("run", "rm")][-1], ["rm", "-f", name],
                             "a failed start leaves its container")

    def workflow_steps(self):
        """The command of the start step and of the "wait for the DC" step of each job of the CI workflow."""
        with open(os.path.join(self.here, "..", "..", ".github", "workflows", "tac_plus-ng.yml")) as f:
            lines = f.read().splitlines()
        start = [line.split("- run: ", 1)[1] for line in lines if "samba-dc/start > build/samba-dc.env" in line]
        wait = [lines[i + 1].split("run: ", 1)[1] for i, line in enumerate(lines) if line.strip() == "- name: wait for the DC"]
        self.assertEqual(len(start), len(wait))
        self.assertTrue(start)
        return start, wait

    def test_ci_has_one_deadline_for_the_dc(self):
        """timeout around start is the only deadline: the wait step then always gets the status and prints the log."""
        start, wait = self.workflow_steps()
        for line in start:
            self.assertRegex(line, r"\(set \+e; timeout( -k \d+)? \d+ tac_plus-ng/tests/samba-dc/start ")
        for line in wait:
            with self.subTest(line=line):
                self.assertNotIn("timeout", line, "the wait step can stop before start, and then without the log")
                for rc, env in (("124", ""), ("0", "TACTEST_SAMBA_DC=x\n")):
                    with tempfile.TemporaryDirectory() as tmp:
                        _, run = self.checkout(tmp, "ci")
                        build = os.path.join(tmp, "ci", "build")
                        os.mkdir(build)
                        for name, text in (("samba-dc.rc", rc + "\n"), ("samba-dc.log", "the log\n"),
                                           ("samba-dc.env", "TACTEST_SAMBA_DC=x\n"), ("github.env", "")):
                            with open(os.path.join(build, name), "w") as f:
                                f.write(text)
                        # -e: a run step of GitHub Actions stops at the first failed command
                        p = run(f"GITHUB_ENV=build/github.env sh -e -c {shlex.quote(line)}")
                        self.assertEqual((p.returncode == 0, p.stdout.startswith("the log\n")), (rc == "0", True), p)
                        with open(os.path.join(build, "github.env")) as f:
                            self.assertEqual(f.read(), env)

    def test_ci_publishes_the_dc_status_in_one_step(self):
        """The wait step must never read an empty samba-dc.rc: the status goes to another file, then mv."""
        start, _ = self.workflow_steps()
        for line in start:
            with self.subTest(line=line):
                self.assertRegex(line, r"echo \$\? > (build/samba-dc\.rc\.\w+); mv \1 build/samba-dc\.rc\)")
                with tempfile.TemporaryDirectory() as tmp:
                    _, run = self.checkout(tmp, "ci", docker="exit 3")
                    run(line.rstrip("&").rstrip())
                    self.assertEqual(sorted(os.listdir(os.path.join(tmp, "ci", "build"))),
                                     ["samba-dc", "samba-dc.env", "samba-dc.log", "samba-dc.rc"])
                    with open(os.path.join(tmp, "ci", "build", "samba-dc.rc")) as f:
                        self.assertEqual(f.read(), "3\n")

# An external MAVIS back-end that answers ACK. For the first request, a child of it uses argv[1] s of CPU time and
# stays (with argv[3] "zombie": exits, and the back-end does not wait for it); for the next request, the back-end
# stops the child and uses argv[2] s itself. With no arguments, it only answers.
CHILD_WORK_BACKEND = r"""
import os, signal, sys, time


def proc_state(pid):
    with open("/proc/%d/stat" % pid) as f:
        return f.read().rsplit(")", 1)[1].split()[0]


def burn(seconds):
    end = time.process_time() + seconds
    while time.process_time() < end:
        pass


lines, child, zombie = [], None, sys.argv[3:] == ["zombie"]
if not zombie:
    signal.signal(signal.SIGCHLD, signal.SIG_IGN)
for line in sys.stdin.buffer:
    if line != b"=\n":
        lines.append(line.rstrip(b"\n"))
        continue
    av = dict(a.split(b" ", 1) for a in lines if b" " in a)
    lines = []
    if len(sys.argv) == 1:
        pass
    elif child is None:
        r, w = os.pipe()
        child = os.fork()
        if child == 0:
            burn(float(sys.argv[1]))
            os.write(w, b"x")
            os._exit(0) if zombie else signal.pause()
        os.read(r, 1)
        while zombie and proc_state(child) != "Z":
            time.sleep(0.01)
    else:
        os.kill(child, signal.SIGKILL)
        while os.path.exists("/proc/%d" % child):
            time.sleep(0.01)
        burn(float(sys.argv[2]))
    av[b"6"] = b"ACK"
    sys.stdout.buffer.write(b"".join(b"%s %s\n" % kv for kv in av.items()) + b"=0\n")
    sys.stdout.buffer.flush()
"""


@unittest.skipUnless(LINUX, "the CPU-time clock of another process")
class CpuSeconds(unittest.TestCase):
    BURN = ("import threading, time\n"
            "def burn(seconds):\n"
            "    end = time.thread_time() + seconds\n"
            "    while time.thread_time() < end:\n"
            "        pass\n"
            "t = threading.Thread(target=burn, args=(0.2,))\n"
            "t.start()\n"
            "t.join()\n"
            "burn(0.2)\n")

    def test_zombie_counts_the_threads_that_ended(self):
        """cpu_seconds() of a zombie: its main thread and a thread that ended; after the wait, ProcessLookupError."""
        p = subprocess.Popen([sys.executable, "-c", self.BURN])
        deadline = time.monotonic() + 30
        while proc_stat(p.pid)[0] != "Z":
            self.assertLess(time.monotonic(), deadline, "the child did not exit")
            time.sleep(0.01)
        used = daemon.cpu_seconds(p.pid)
        p.wait()
        self.assertGreaterEqual(used, 0.4)
        with self.assertRaises(ProcessLookupError):
            daemon.cpu_seconds(p.pid)


class CpuBoundConnection(DaemonTestCase):
    CONFIG = None
    POLICY = "\tuser backend = mavis\n\tpap backend = mavis\n\truleset {\n\t\trule { script { permit } }\n\t}\n"

    def child_work_daemon(self, *args):
        backend = self.scratch_file("backend.py", CHILD_WORK_BACKEND)
        argv = " ".join('"%s"' % a for a in (sys.executable, sys.executable, "-u", backend) + args)
        return self.start_daemon("\tmavis module = external {\n\t\texec = %s\n\t}\n" % argv + self.POLICY)

    @unittest.skipUnless(LINUX, "CPU time from /proc")
    def test_cpu_time_of_the_back_ends(self):
        """A new process counts from 0; a process that exits counts neither its earlier time nor its time after."""
        d = self.child_work_daemon(1.0, 0.6)
        with self.assertRaisesRegex(AssertionError, r"used 1\.\d+ s of CPU time, the limit is 0\.5 s"):
            with tactest.cpu_bound_connection(d, budget=0.5) as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        with self.assertRaisesRegex(AssertionError, r"used 0\.[5-9]\d+ s of CPU time, the limit is 0\.5 s"):
            with tactest.cpu_bound_connection(d, budget=0.5) as c:
                self.assertEqual(c.pap("bob", "pw").status_name, "PASS")

    @unittest.skipUnless(LINUX, "CPU time from /proc")
    def test_cpu_time_of_a_zombie(self):
        """A child that exited and that its parent did not wait for yet counts until the parent waits for it."""
        d = self.child_work_daemon(1.0, 0, "zombie")
        with self.assertRaisesRegex(AssertionError, r"used 1\.\d+ s of CPU time, the limit is 0\.5 s"):
            with tactest.cpu_bound_connection(d, budget=0.5) as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "PASS")

    @unittest.skipUnless(LINUX, "CPU time from /proc")
    def test_cpu_time_of_a_single_process(self):
        """With "single process = yes", the master does the work of a worker: its CPU time counts."""
        d = self.start_daemon("\truleset {\n\t\trule { script { permit } }\n\t}\n", spawnd="\tsingle process = yes\n")
        user = "tactest-generation-%d" % d.generation
        # logins that pass have no delay: enough of them use some clock ticks of the master
        deadline = time.monotonic() + 30
        while daemon.cpu_seconds(d.pid) < 0.05 and time.monotonic() < deadline:
            with d.connect() as c:
                self.assertEqual(c.pap(user, "tactest").status_name, "PASS")
        master = daemon.cpu_seconds(d.pid)
        self.assertGreaterEqual(master, 0.05)
        self.assertGreaterEqual(daemon.tree_cpu(d)[d.pid, None], master)

    @unittest.skipUnless(LINUX, "processes are found through /proc")
    def test_exit_of_a_single_process(self):
        """With "single process = yes", there is no worker: the exit of the master fails the check."""
        # check=False: the test stops the master
        d = self.start_daemon(spawnd="\tsingle process = yes\n", check=False)
        with self.assertRaisesRegex(AssertionError, "tac_plus-ng exited with code -9"):
            with tactest.cpu_bound_connection(d) as c:
                c.pap("nobody", "x")
                os.kill(d.pid, signal.SIGKILL)
                while proc_stat(d.pid)[0] != "Z":
                    time.sleep(0.01)

    def test_wait_is_the_bound_without_cpu_time(self):
        """Without CPU times (off Linux), the bound is the wait for the reply."""
        d = self.child_work_daemon()
        with mock.patch.object(daemon, "LINUX", False), tactest.cpu_bound_connection(d, budget=2.5) as c:
            self.assertEqual(c.timeout, 2.5)
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")

if __name__ == "__main__":
    unittest.main()

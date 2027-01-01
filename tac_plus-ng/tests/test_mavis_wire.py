"""MAVIS wire replies and external-mt child recovery."""

import ctypes
import os
import re
import select
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from unittest import mock

from tactest import (LINUX, DaemonTestCase, Stub, Syslog, concurrently, cpu_bound_connection, detect,
                     needs_loopback_net, needs_syslog, prefix, syslog_outside, tacacs)
from tactest.daemon import sanitizer_env, sanitizers
import test_mavis
from test_mavis import BACKEND, PERMIT, TEE_IDS, worker_leaks

# answers ACK with TACMEMBER admins and a MEMBEROF that a deny rule matches, in a form the wire format cannot
# carry; argv[1]: "mt" for the framing of external-mt, argv[2]: the form
MALFORMED_BACKEND = r"""
import fcntl, os, struct, sys, termios, time

def exact(n):
    buf = b""
    while len(buf) < n:
        part = os.read(0, n - len(buf))
        if not part:
            sys.exit(0)
        buf += part
    return buf

def answer(lines):
    av = dict(line.split(b" ", 1) for line in lines if line)
    av[b"6"], av[b"47"] = b"ACK", b"admins"
    if sys.argv[2] == "nul":
        av[b"1"] = b'"cn=blocked,dc=example"\0'
    elif sys.argv[2] == "nul-before-serial":
        # the attributes in numeric order, as the backends send them: the NUL comes before the serial (21)
        av = {b"1": b'"cn=blocked,dc=example"\0', **av}
    elif sys.argv[2] == "nul-serial-in-value":
        # after the serial: the rest of the value after the NUL is not a second serial
        av[b"1"] = b'"cn=blocked,dc=example"\0' + b"21 bogus"
    elif sys.argv[2] == "nul-in-serial-header":
        # after the serial: a NUL in place of the blank of "21 bogus" does not make a second serial
        av[b"1"] = b'"cn=blocked,dc=example"\n21\0bogus'
    elif sys.argv[2] == "serial-last-no-lf":
        serial = av.pop(b"21")
        av[b"1"] = b'"cn=blocked,dc=example"'
        return b"".join(b"%s %s\n" % kv for kv in av.items()) + b"21 " + serial
    elif sys.argv[2] == "split-trailer":
        # the last line, TACMEMBER, ends in "=<digits>", and the trailer comes in a later write
        av.pop(b"47")
        av[b"47"] = b"admins,o=1"
    elif sys.argv[2] == "nul-in-timestamp":
        # the serial first: only what comes after the NUL is lost
        av = {b"21": av.pop(b"21"), **av}
        av[b"3"] += b"\0"
        av[b"1"] = b'"cn=blocked,dc=example"'
    elif sys.argv[2] == "line-break":
        av[b"1"] = b'"cn=other,dc=example",\n"cn=blocked,dc=example"'
    elif sys.argv[2] == "stray-equal":
        # a line that starts with "=" in the body is not an attribute; without it the list is well-formed
        av[b"1"] = b'"cn=other,dc=example"\n=0 "cn=blocked,dc=example"'
    body = b"".join(b"%s %s\n" % kv for kv in av.items())
    if sys.argv[2] == "no-final-lf":
        body += b'1 "cn=blocked,dc=example"'
    return body

if sys.argv[1] == "mt":
    while True:
        magic, length, _ = struct.unpack("!III", exact(12))
        out = answer(exact(length).split(b"\n"))
        out = struct.pack("!III", magic, len(out), 0) + out
        while out:
            out = out[os.write(1, out):]
else:
    lines = []
    for line in sys.stdin.buffer:
        if line == b"=\n":
            sys.stdout.buffer.write(answer(lines) + (b"\n" if sys.argv[2] == "no-final-lf" else b""))
            if sys.argv[2] == "split-trailer":
                sys.stdout.buffer.flush()
                # the trailer only after the daemon has read the rest of the answer
                deadline = time.monotonic() + 10
                while struct.unpack("i", fcntl.ioctl(1, termios.FIONREAD, b"\0" * 4))[0]:
                    if time.monotonic() >= deadline:
                        sys.exit("the daemon did not read the answer")
                    time.sleep(0.01)
                time.sleep(0.2)
            sys.stdout.buffer.write(b"=0\n")
            sys.stdout.buffer.flush()
            lines = []
        else:
            lines.append(line.rstrip(b"\n"))
"""


# The first child answers each request with a malformed answer for serial "stale" (no request has it) and,
# for external-mt, then with the answer. argv[1]: "mt" or "plain", argv[2]: a file with one line for each child;
# <argv[2]>.stale gets one line before each stale answer.
STALE_SERIAL_BACKEND = r"""
import os, struct, sys

with open(sys.argv[2], "a") as f:
    f.write("%d\n" % os.getpid())
try:
    os.close(os.open(sys.argv[2] + ".first", os.O_CREAT | os.O_EXCL))
    first = True
except FileExistsError:
    first = False

def exact(n):
    buf = b""
    while len(buf) < n:
        part = os.read(0, n - len(buf))
        if not part:
            sys.exit(0)
        buf += part
    return buf

def body(av):
    return b"".join(b"%s %s\n" % kv for kv in av.items())

def answers(lines):
    av = dict(line.split(b" ", 1) for line in lines if line)
    av[b"6"], av[b"47"] = b"ACK", b"admins"
    stale = dict(av)
    stale[b"21"], stale[b"1"] = b"stale", b'"cn=blocked,dc=example"\0'
    if not first:
        return [body(av)]
    with open(sys.argv[2] + ".stale", "a") as f:
        f.write("%d\n" % os.getpid())
    return [body(stale), body(av)]

if sys.argv[1] == "mt":
    while True:
        magic, length, _ = struct.unpack("!III", exact(12))
        for out in answers(exact(length).split(b"\n")):
            out = struct.pack("!III", magic, len(out), 0) + out
            while out:
                out = out[os.write(1, out):]
else:
    lines = []
    for line in sys.stdin.buffer:
        if line == b"=\n":
            sys.stdout.buffer.write(answers(lines)[0] + b"=0\n")
            sys.stdout.buffer.flush()
            lines = []
        else:
            lines.append(line.rstrip(b"\n"))
"""

@needs_loopback_net
class MalformedAnswer(DaemonTestCase):
    """An answer that the wire format cannot carry is the request, refused: no part of it is used.

    It is not a backend error, so "authentication fallback" and "permit if-authenticated" do not authorize it.
    """

    CONFIG = None

    def start(self, module, mode, arg, script=MALFORMED_BACKEND, options="", check=True):
        backend = self.scratch_file("backend.py", script)
        return self.start_daemon(f"""
	mavis module = {module} {{
		exec = "{sys.executable}" "{sys.executable}" "-u" "{backend}" "{mode}" "{arg}"{options}
	}}
""" + BACKEND + """
	device trusting {
		address = 127.0.10.1
		key = tactest
		permit if-authenticated = yes
		authentication fallback = yes
	}
	group admins { }
	ruleset {
		rule blocked { script { if (memberof == "cn=blocked,dc=example") { deny } } }
		rule admins { script { if (member == admins) { permit } } }
	}
""", check=check)

    def check(self, module, mode, forms):
        def requests(d):
            with d.connect() as c:
                pap = c.pap("alice", "pw").status_name
            with d.connect(source="127.0.10.1") as c:
                return pap, c.author("alice", ["service=shell", "cmd="], authen_method=5).status_name

        daemons = [self.start(module, mode, form) for form in forms]
        for form, statuses in zip(forms, concurrently(requests, daemons)):
            with self.subTest(form=form):
                self.assertEqual(statuses, ("FAIL", "FAIL"))

    def test_external(self):
        self.check("external", "plain",
                   ("nul", "nul-before-serial", "nul-serial-in-value", "nul-in-serial-header", "nul-in-timestamp",
                    "line-break", "stray-equal"))

    def test_external_request_with_an_error_result(self):
        """A "script in" that sets RESULT = ERR in the request: the malformed answer is still not a backend error."""
        d = self.start("external", "plain", "nul", options="\n\t\tscript in { set $$RESULT = ERR }")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        with d.connect(source="127.0.10.1") as c:
            r = c.author("alice", ["service=shell", "cmd="], authen_method=5)
        self.assertEqual(r.status_name, "FAIL")

    def stale_serial(self, module, mode, options="", check=True):
        """Log in through a first child that sends a malformed answer for serial "stale"; give the children and
        the stale answers."""
        children = self.scratch_file("children", "")
        d = self.start(module, mode, children, STALE_SERIAL_BACKEND, options, check)
        with d.connect() as c:
            # the answer for the request is used: the malformed one is for no request and does not refuse it
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        with open(children) as f, open(children + ".stale") as g:
            return len(f.read().split()), len(g.read().split())

    def test_external_stale_serial(self):
        # out of sync: the module stops the only child, and a new child answers
        # check=False: the module stops the first child of the backend
        self.assertEqual(self.stale_serial("external", "plain", "\n\t\tchilds min = 1\n\t\tchilds max = 1", False), (2, 1))

    @unittest.skipUnless(os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so")),
                         "configure builds external-mt only if it finds pthread")
    def test_external_mt_stale_serial(self):
        # ignored: the same child answers
        self.assertEqual(self.stale_serial("external-mt", "mt"), (1, 1))

    def test_external_trailer_in_a_later_read(self):
        """A value that ends in "=<digits>" at the end of a read is not the trailer: the whole answer is used."""
        d = self.start("external", "plain", "split-trailer")
        with d.connect() as c:
            # member admins (the last line) permits: neither lost nor refused
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")

    @unittest.skipUnless(os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so")),
                         "configure builds external-mt only if it finds pthread")
    def test_external_mt(self):
        self.check("external-mt", "mt",
                   ("nul", "nul-before-serial", "nul-serial-in-value", "nul-in-serial-header", "nul-in-timestamp",
                    "line-break", "stray-equal", "no-final-lf", "serial-last-no-lf"))


# The first child takes a small stdin pipe and waits for a release marker before answering without a serial.
# The next child answers each request. argv[1] is the first child marker prefix. argv[2] is the pipe size.
RESTART_BACKEND = r"""
import fcntl, os, select, signal, struct, sys, termios, time

def exact(n):
    buf = b""
    while len(buf) < n:
        part = os.read(0, n - len(buf))
        if not part:
            sys.exit(0)
        buf += part
    return buf

first = not os.path.exists(sys.argv[1] + ".ready")
if first:
    # Allow the daemon to stop this child after the malformed reply.
    signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGTERM})
    # The kernel can give more than the size asked for (one page at least): .ready holds the size it gives.
    with open(sys.argv[1] + ".tmp", "w") as f:
        # Python adds the name in 3.10; 1031 is its Linux value
        f.write("%d" % fcntl.fcntl(0, getattr(fcntl, "F_SETPIPE_SZ", 1031), int(sys.argv[2])))
    os.rename(sys.argv[1] + ".tmp", sys.argv[1] + ".ready")
    deadline = time.monotonic() + 30
    while not os.path.exists(sys.argv[1] + ".release"):
        if time.monotonic() >= deadline:
            sys.exit("timed out waiting for queued requests")
        time.sleep(0.05)
    if not select.select([0], [], [], 10)[0]:
        sys.exit("timed out waiting for the first request")
    in_pipe = struct.unpack("i", fcntl.ioctl(0, termios.FIONREAD, b"\0" * 4))[0]
while True:
    magic, length, _ = struct.unpack("!III", exact(12))
    av = dict(line.split(b" ", 1) for line in exact(length).split(b"\n") if line)
    if first:
        with open(sys.argv[1], "w") as f:
            f.write("%d %d" % (in_pipe, 12 + length))
        out = b"6 ACK\n"
    else:
        av[b"6"] = b"ACK"
        out = b"".join(b"%s %s\n" % kv for kv in av.items())
    out = struct.pack("!III", magic, len(out), 0) + out
    while out:
        out = out[os.write(1, out):]
    if first:
        signal.pause()
"""


@unittest.skipUnless(LINUX, "F_SETPIPE_SZ is Linux only")
@unittest.skipUnless(os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so")),
                     "configure builds external-mt only if it finds pthread")
class ExternalMtRestartWithQueue(DaemonTestCase):
    """external-mt restarts a child that answers without a serial; the new child gets the requests that were queued."""

    CONFIG = None
    LOGINS = 40
    PIPE_SIZE = 4096

    def test_first_backend_records_one_request(self):
        backend = self.scratch_file("backend.py", RESTART_BACKEND)
        marker = os.path.join(os.path.dirname(backend), "first")
        self.scratch_file("first.release", "")

        def frame(body):
            return struct.pack("!III", 0x4d610001, len(body), 0) + body

        first = frame(b"4 first\n21 serial-first\n")
        second = frame(b"4 second-user\n21 serial-second\n")
        requests = first + second
        expected_reply = frame(b"6 ACK\n")
        # The daemon worker blocks SIGTERM before it starts the backend.
        mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})
        try:
            child = subprocess.Popen([sys.executable, "-u", backend, marker, str(self.PIPE_SIZE)],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, mask)
        with child:
            try:
                self.assertEqual(os.write(child.stdin.fileno(), requests), len(requests))
                stdout_fd = child.stdout.fileno()
                reply = b""
                deadline = time.monotonic() + 10
                while len(reply) < len(expected_reply):
                    readable, _, _ = select.select([stdout_fd], [], [], max(0, deadline - time.monotonic()))
                    self.assertTrue(readable, "the first child did not send a complete reply")
                    part = os.read(stdout_fd, len(expected_reply) - len(reply))
                    self.assertTrue(part, "the first child closed stdout before a complete reply")
                    reply += part
                self.assertEqual(reply, expected_reply)
                readable, _, _ = select.select([stdout_fd], [], [], 0.1)
                self.assertFalse(readable, "the first child sent more than one reply or closed stdout")
                child.terminate()
                stdout, stderr = child.communicate(timeout=10)
                self.assertEqual(child.returncode, -signal.SIGTERM, stderr)
                self.assertEqual((stdout, stderr), (b"", b""))
            finally:
                if child.poll() is None:
                    child.kill()
                    child.wait()

        with open(marker) as f:
            in_pipe, length = map(int, f.read().split())
        self.assertEqual((in_pipe, length), (len(requests), len(first)))

    def test_queued_requests(self):
        backend = self.scratch_file("backend.py", RESTART_BACKEND)
        marker = os.path.join(os.path.dirname(backend), "first")
        requests = self.scratch_file("requests.log", "")
        # check=False: the first child of the backend is killed on purpose
        d = self.start_daemon(f"""
	mavis module = tee {{ path in = "{requests}" {TEE_IDS} }}
	mavis module = external-mt {{
		exec = "{sys.executable}" "{sys.executable}" "-u" "{backend}" "{marker}" "{self.PIPE_SIZE}"
	}}
""" + BACKEND + PERMIT, check=False)
        # the first child sets the pipe size before the first request: F_SETPIPE_SZ fails on a fuller pipe
        deadline = time.monotonic() + 10
        while not os.path.exists(marker + ".ready"):
            self.assertLess(time.monotonic(), deadline, "the first child did not start")
            time.sleep(0.05)
        with open(marker + ".ready") as f:
            capacity = int(f.read())
        if capacity > self.PIPE_SIZE:
            open(marker + ".release", "w").close()
            self.skipTest(f"the pipe holds {capacity} bytes, not {self.PIPE_SIZE}: the requests fit in it")

        def login(i):
            with d.connect(timeout=30) as c:
                return c.pap(f"user{i}", "pw").status_name

        with ThreadPoolExecutor(self.LOGINS) as pool:
            results = pool.map(login, range(self.LOGINS))
            try:
                deadline = time.monotonic() + 10
                while True:
                    with open(requests, "rb") as f:
                        frames = f.read().split(b"\n=\n")[:-1]
                    if len(frames) >= self.LOGINS:
                        break
                    self.assertLess(time.monotonic(), deadline, f"only {len(frames)} requests reached MAVIS")
                    time.sleep(0.05)
                users = [line for frame in frames for line in frame.splitlines() if line.startswith(b"4 ")]
                self.assertCountEqual(users, [b"4 user%d" % i for i in range(self.LOGINS)])
                # Restore the last line feed and add the external-mt header to each body.
                wire_bytes = sum(len(frame) + 1 + 12 for frame in frames)
                self.assertGreater(wire_bytes, self.PIPE_SIZE)
            finally:
                open(marker + ".release", "w").close()
            self.assertEqual(list(results), ["PASS"] * self.LOGINS)
        # The pipe held few requests when the first child answered. The others waited in the module queue.
        with open(marker) as f:
            in_pipe, length = map(int, f.read().split())
        self.assertGreater(in_pipe, 0, (in_pipe, length))
        self.assertLess(in_pipe, wire_bytes // 2, (in_pipe, wire_bytes))


# answers each request with a malformed answer (a NUL) without a serial; argv[1]: a file with one line for each answer
NO_SERIAL_BACKEND = r"""
import os, struct, sys

def exact(n):
    buf = b""
    while len(buf) < n:
        part = os.read(0, n - len(buf))
        if not part:
            sys.exit(0)
        buf += part
    return buf

while True:
    magic, length, _ = struct.unpack("!III", exact(12))
    exact(length)
    out = b"6 ACK\n1 \"cn=blocked,dc=example\"\0\n"
    # before the answer: the daemon can throttle before this child runs again
    with open(sys.argv[1], "a") as f:
        f.write("%d\n" % os.getpid())
    os.write(1, struct.pack("!III", magic, len(out), 0) + out)
"""

@unittest.skipUnless(os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so")),
                     "configure builds external-mt only if it finds pthread")
class ExternalMtThrottled(DaemonTestCase):
    """external-mt answers a request with a backend error while it cannot start a child; it does not keep it.

    Each child exits at the first byte of a request, so the module starts new children until it throttles.
    """

    CONFIG = None

    def test_throttled_respawn(self):
        # check=False: the children of the backend exit on purpose
        d = self.start_daemon(f"""
	mavis module = external-mt {{
		exec = "{sys.executable}" "{sys.executable}" "-c" "import os; os.read(0, 1)"
	}}
""" + BACKEND + PERMIT, check=False)
        # the first request is in the queue when the respawn throttles, the second comes in after it
        for login in ("queued", "after"):
            with self.subTest(login=login), d.connect(timeout=20) as c:
                r = c.pap("alice", "pw")
                self.assertEqual((r.status_name, r.server_msg), ("ERROR", "Authentication backend failure."), r)

    def test_throttled_after_answers_without_a_serial(self):
        # each answer restarts the child; the request is a backend error when the restarts throttle
        backend = self.scratch_file("backend.py", NO_SERIAL_BACKEND)
        answers = self.scratch_file("answers", "")
        # check=False: the module stops the children of the backend
        d = self.start_daemon(f"""
	mavis module = external-mt {{
		exec = "{sys.executable}" "{sys.executable}" "{backend}" "{answers}"
	}}
""" + BACKEND + PERMIT, check=False)
        with d.connect(timeout=20) as c:
            r = c.pap("alice", "pw")
            self.assertEqual((r.status_name, r.server_msg), ("ERROR", "Authentication backend failure."), r)
        # the error comes from the throttle: 30 children in 30 seconds, each with one malformed answer
        with open(answers) as f:
            pids = f.read().split()
        self.assertEqual((len(pids), len(set(pids))), (30, 30))


# What a backend writes to stderr before each answer. argv[1]: "mt" or "plain", argv[2]: a file that gets
# "<pid> <result of the last stderr write>" for each answer, argv[3]: the stderr output:
#   long: a line longer than the stderr buffer of the module and a short line in one write, then a last line
#   nul: a line with a NUL, then a short line
#   partial-<n>: the first child writes <n> bytes without a line end and a wrong answer, the next child a short line
STDERR_BACKEND = r"""
import errno, fcntl, os, select, struct, sys, termios, time

def exact(n):
    buf = b""
    while len(buf) < n:
        part = os.read(0, n - len(buf))
        if not part:
            sys.exit(0)
        buf += part
    return buf

def write_err(data):
    try:
        while data:
            data = data[os.write(2, data):]
        return "ok"
    except OSError as e:
        return errno.errorcode[e.errno]

def drained():
    # until the daemon has read all of stderr, or has closed its end of the pipe
    poll = select.poll()
    poll.register(2, select.POLLOUT)
    deadline = time.monotonic() + 10
    while struct.unpack("i", fcntl.ioctl(2, termios.FIONREAD, b"\0" * 4))[0]:
        if any(ev & select.POLLERR for _, ev in poll.poll(0)) or time.monotonic() >= deadline:
            return
        time.sleep(0.01)

def record(result):
    with open(sys.argv[2], "a") as f:
        f.write("%d %s\n" % (os.getpid(), result))

first = False
if sys.argv[3].startswith("partial-"):
    try:
        os.close(os.open(sys.argv[2] + ".first", os.O_CREAT | os.O_EXCL))
        first = True
    except FileExistsError:
        pass

def stderr_output():
    if sys.argv[3] == "long":
        # more than two buffers: the module reads a part of the rest of the line without the line end;
        # only the first 8191 bytes are "x", and a NUL in the rest does not hide its line end
        write_err(b"x" * 8191 + b"y" * 11000 + b"\0" + b"y" * 808 + b"\nafter the long line\n")
        drained()
        record(write_err(b"last line\n"))
    elif sys.argv[3] == "nul":
        record(write_err(b"a\0b\nafter the NUL\n"))
    elif first:
        write_err(b"p" * int(sys.argv[3].split("-")[1]))
        drained()
        record("first")
        # a header with a wrong magic stops this child, and the module gives the request to the next child
        os.write(1, struct.pack("!III", 0, 0, 0))
        while os.read(0, 4096):
            pass
        sys.exit(0)
    else:
        record(write_err(b"next child\n"))

def answer(lines):
    stderr_output()
    av = dict(line.split(b" ", 1) for line in lines if line)
    av[b"6"] = b"ACK"
    return b"".join(b"%s %s\n" % kv for kv in av.items())

if sys.argv[1] == "mt":
    while True:
        magic, length, _ = struct.unpack("!III", exact(12))
        out = answer(exact(length).split(b"\n"))
        out = struct.pack("!III", magic, len(out), 0) + out
        while out:
            out = out[os.write(1, out):]
else:
    lines = []
    for line in sys.stdin.buffer:
        if line == b"=\n":
            sys.stdout.buffer.write(answer(lines) + b"=0\n")
            sys.stdout.buffer.flush()
            lines = []
        else:
            lines.append(line.rstrip(b"\n"))
"""

HAVE_EXTERNAL_MT = os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so"))


class BackendStderr(DaemonTestCase):
    """The module reads all stderr output of a backend and logs each line; of a line longer than its buffer, the start.

    The *_log tests run again in a user and mount namespace where /dev/log is a socket of the test.
    """

    CONFIG = None
    LONG = ["[truncated] " + "x" * 8191, "after the long line", "last line"]

    def start(self, module, mode, output, check=True):
        """A daemon with STDERR_BACKEND; the file of its results."""
        backend = self.scratch_file("backend.py", STDERR_BACKEND)
        results = self.scratch_file("results", "")
        options = "\n\t\tchilds min = 1\n\t\tchilds max = 1" if module == "external" else ""
        d = self.start_daemon(f"""
	mavis module = {module} {{
		exec = "{sys.executable}" "{sys.executable}" "-u" "{backend}" "{mode}" "{results}" "{output}"{options}
	}}
""" + BACKEND + PERMIT, check=check)
        return d, results

    @staticmethod
    def results(path):
        with open(path) as f:
            return [tuple(line.split()) for line in f]

    def long_line(self, module, mode):
        """Two logins; the pid of the child."""
        d, results = self.start(module, mode, "long")
        for user in ("alice", "bob"):
            with d.connect() as c:
                self.assertEqual(c.pap(user, "pw").status_name, "PASS")
        results = self.results(results)
        # the same child answers both requests, and its stderr writes do not fail
        self.assertEqual((len({pid for pid, _ in results}), [r for _, r in results]), (1, ["ok", "ok"]), results)
        return results[0][0]

    def logged(self, count):
        """The stderr lines of the backend that the module logs, as (pid, text), when there are count of them,
        and 0.5 s later."""
        pattern = re.compile(rb": %s: (\d+): (.*)\Z" % re.escape(sys.executable.encode()), re.S)

        def lines():
            found = [pattern.search(message) for message in list(self.log.messages)]
            # the module also logs the end of a child with the name and pid of the child
            return [(m.group(1).decode(), m.group(2).decode()) for m in found
                    if m and not m.group(2).startswith((b"terminated ", b"read error. "))]

        deadline = time.monotonic() + 10
        while len(lines()) < count and time.monotonic() < deadline:
            time.sleep(0.05)
        time.sleep(0.5)
        return lines()

    def test_external_long_line(self):
        self.long_line("external", "plain")

    @unittest.skipUnless(HAVE_EXTERNAL_MT, "configure builds external-mt only if it finds pthread")
    def test_external_mt_long_line(self):
        self.long_line("external-mt", "mt")

    @needs_syslog
    def test_external_long_line_log(self):
        if syslog_outside(self):
            return
        self.log = Syslog(self)
        pid = self.long_line("external", "plain")
        self.assertEqual(self.logged(6), [(pid, text) for text in self.LONG * 2])

    @needs_syslog
    @unittest.skipUnless(HAVE_EXTERNAL_MT, "configure builds external-mt only if it finds pthread")
    def test_external_mt_long_line_log(self):
        if syslog_outside(self):
            return
        self.log = Syslog(self)
        pid = self.long_line("external-mt", "mt")
        self.assertEqual(self.logged(6), [(pid, text) for text in self.LONG * 2])

    def nul(self, module, mode):
        self.log = Syslog(self)
        d, results = self.start(module, mode, "nul")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        ((pid, result),) = self.results(results)
        self.assertEqual(result, "ok")
        # the log line ends at the NUL
        self.assertEqual(self.logged(2), [(pid, "a"), (pid, "after the NUL")])

    @needs_syslog
    def test_external_line_with_a_nul_log(self):
        if syslog_outside(self):
            return
        self.nul("external", "plain")

    @needs_syslog
    @unittest.skipUnless(HAVE_EXTERNAL_MT, "configure builds external-mt only if it finds pthread")
    def test_external_mt_line_with_a_nul_log(self):
        if syslog_outside(self):
            return
        self.nul("external-mt", "mt")

    def partial(self, length):
        """external-mt: a first child that stops after <length> stderr bytes without a line end; the log."""
        self.log = Syslog(self)
        d, results = self.start("external-mt", "mt", "partial-%d" % length)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        results = self.results(results)
        self.assertEqual([r for _, r in results], ["first", "ok"], results)
        # the first child stops on purpose
        d.baseline.forget(int(results[0][0]))
        return [pid for pid, _ in results], self.logged(2)

    @needs_syslog
    @unittest.skipUnless(HAVE_EXTERNAL_MT, "configure builds external-mt only if it finds pthread")
    def test_external_mt_partial_line_of_a_stopped_child(self):
        # the bytes go to the log with the pid of the child that wrote them, not before the next line of the next child
        if syslog_outside(self):
            return
        (first, second), log = self.partial(7)
        self.assertEqual(log, [(first, "p" * 7), (second, "next child")])

    @needs_syslog
    @unittest.skipUnless(HAVE_EXTERNAL_MT, "configure builds external-mt only if it finds pthread")
    def test_external_mt_long_line_of_a_stopped_child(self):
        # the next child does not continue the long line of the first child: its first line is logged
        if syslog_outside(self):
            return
        (first, second), log = self.partial(9000)
        self.assertEqual(log, [(first, "[truncated] " + "p" * 8191), (second, "next child")])
# a child of the external module that exits at the first byte of a request, after the test created argv[2]
THROTTLED_BACKEND = r"""
import os, sys, time
with open(sys.argv[1], "a") as f:
    f.write("x")
os.read(0, 1)
while not os.path.exists(sys.argv[2]):
    time.sleep(0.01)
time.sleep(0.1)
"""

# a child of the external module that answers its first request and exits at the first byte of the next one
ONE_ANSWER_BACKEND = r"""
import os, sys
with open(sys.argv[1], "a") as f:
    f.write("x")
buf = b""
while not (buf == b"=\n" or buf.endswith(b"\n=\n")):
    part = os.read(0, 4096)
    if not part:
        sys.exit(0)
    buf += part
av = dict(line.split(b" ", 1) for line in buf.split(b"\n")[:-2] if line)
av[b"6"] = b"ACK"
os.write(1, b"".join(b"%s %s\n" % kv for kv in av.items()) + b"=0\n")
os.read(0, 1)
"""


class ExternalRequests(DaemonTestCase):
    """Logins through a tee module, which records each request in self.requests, ahead of external."""

    CONFIG = None

    def login(self, name):
        with self.d.connect(timeout=20) as c:
            r = c.pap(name, "pw")
            return r.status_name, r.server_msg

    LONG_USER = "u" * 65000

    def forget_children(self):
        """The children of the backend exit on purpose."""
        self.d.baseline.forget_mavis_children()

    def long_login(self):
        """A login with a request too long for the buffer of a child: the user of the GETUSER answer and the
        password of the GETPASS answer each fill a packet."""
        with self.d.connect(timeout=20) as c:
            r = c.ascii_login(self.LONG_USER, "p" * 65000, user_in_start=False)
            return r.status_name, r.server_msg

    def wait_requests(self, *users):
        """Wait until the requests of these users reached the module."""
        deadline = time.monotonic() + 10
        while True:
            with open(self.requests, "rb") as f:
                seen = [line[2:].decode() for line in f.read().splitlines() if line.startswith(b"4 ")]
            if seen == list(users):
                return
            self.assertLess(time.monotonic(), deadline, f"requests of {seen}, expected {users}")
            time.sleep(0.01)

    def wait_read(self, c):
        """Wait until the daemon read all that was sent on connection c: the request of a packet that the tee
        module cannot record is then in the module (Linux, IPv4; /proc/net/tcp prints the address in host order)."""
        def end(addr):
            return "%08X:%04X" % (struct.unpack("=I", socket.inet_aton(addr[0]))[0], addr[1])

        mine, peer = end(c.sock.getsockname()), end(c.sock.getpeername())
        deadline = time.monotonic() + 10
        while True:
            with open("/proc/net/tcp") as f:
                queues = {tuple(fields[1:3]): fields[4] for fields in (line.split() for line in f.readlines()[1:])}
            # tx_queue:rx_queue; the client: nothing to acknowledge; the daemon: nothing to read
            sent, unread = queues.get((mine, peer), ""), queues.get((peer, mine), "")
            if sent.startswith("00000000:") and unread.endswith(":00000000"):
                return
            self.assertLess(time.monotonic(), deadline, "the daemon did not read the packet")
            time.sleep(0.01)

    def leave(self, user, *seen):
        """Send a login of user, close the connection when its request reached the module (after the requests of
        seen), and wait until the worker closed its end, which cancels the request."""
        def sockets():
            return sum(detect.tcp_sockets(pid) for pid in self.d.workers())

        before = sockets()
        with self.d.connect(timeout=20) as c:
            c.session().send(tacacs.Packet.authen_start(user=user, data="pw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                        version=tacacs.VERSION_ONE))
            self.wait_requests(*seen, user)
        deadline = time.monotonic() + 10
        while sockets() > before:
            self.assertLess(time.monotonic(), deadline, "the worker did not close the connection")
            time.sleep(0.01)


class ExternalThrottled(ExternalRequests):
    """external answers a request with a backend error while it cannot start a child; it does not keep it.

    One child at most, and each child exits at the first byte of a request, so the module starts new children
    until 30 early exits in 30 seconds throttle the respawn.
    """

    ERROR = ("ERROR", "Authentication backend failure.")
    RESPAWN_LIMIT = 30

    def start(self, script=THROTTLED_BACKEND):
        backend = self.scratch_file("backend.py", script)
        self.starts = self.scratch_file("starts", "")
        self.requests = self.scratch_file("requests.log", "")
        self.release = os.path.join(os.path.dirname(backend), "release")
        self.d = self.start_daemon(f"""
	mavis module = tee {{ path in = "{self.requests}" {TEE_IDS} }}
	mavis module = external {{
		childs min = 1
		childs max = 1
		exec = "{sys.executable}" "{sys.executable}" "-u" "{backend}" "{self.starts}" "{self.release}"
	}}
""" + BACKEND + PERMIT)
        self.addCleanup(self.release_children)

    def release_children(self):
        open(self.release, "w").close()

    def started(self):
        """The number of children the module started."""
        with open(self.starts) as f:
            return len(f.read())

    def test_throttled_respawn(self):
        self.start()
        self.release_children()
        # the first request is in a child when the respawn throttles, the second comes in after it
        self.assertEqual(self.login("first"), self.ERROR)
        self.assertEqual(self.started(), self.RESPAWN_LIMIT)
        self.assertEqual(self.login("after"), self.ERROR)
        self.assertEqual(self.started(), self.RESPAWN_LIMIT, "the module started a child while it throttles")
        self.forget_children()

    def test_child_that_answered_is_no_early_exit(self):
        """A child that answered a request, also the request of a child that died, does not count for the throttle."""
        self.start(ONE_ANSWER_BACKEND)
        for i in range(self.RESPAWN_LIMIT + 5):
            with self.subTest(login=i):
                self.assertEqual(self.login(f"user{i}")[0], "PASS")
        self.assertGreater(self.started(), self.RESPAWN_LIMIT)
        self.forget_children()

    def test_too_long_request(self):
        """A too long request that the child did not get does not count as a request of the child: when the child
        exits at its next request, the respawn throttle counts that exit."""
        self.start()
        self.release_children()
        self.assertEqual(self.long_login(), self.ERROR)
        self.assertEqual(self.login("first"), self.ERROR)
        self.assertEqual(self.started(), self.RESPAWN_LIMIT)
        self.forget_children()

    def test_queued_request(self):
        """A request that waits in the backlog gets the backend error too."""
        self.start()
        with ThreadPoolExecutor(2) as pool:
            first = pool.submit(self.login, "first")
            self.wait_requests("first")
            # the only child holds the first request: this one goes to the backlog
            queued = pool.submit(self.login, "queued")
            self.wait_requests("first", "queued")
            self.release_children()
            self.assertEqual(first.result(), self.ERROR)
            self.assertEqual(queued.result(), self.ERROR)
        self.assertEqual(self.started(), self.RESPAWN_LIMIT)
        self.forget_children()

    @unittest.skipUnless(LINUX, "TCP sockets of the worker from /proc")
    def test_canceled_request(self):
        """The request of a client that left gets no answer, also after a respawn moved it to a new child."""
        self.start()
        self.leave("gone")
        self.release_children()
        deadline = time.monotonic() + 20
        while self.started() < self.RESPAWN_LIMIT:
            self.assertLess(time.monotonic(), deadline, f"only {self.started()} children started")
            time.sleep(0.05)
        self.assertEqual(self.login("after"), self.ERROR)
        self.forget_children()

    @unittest.skipUnless(LINUX, "process census and TCP sockets of the worker from /proc")
    def test_forget_children_keeps_the_worker_checks(self):
        """forget_children() forgets only the backend children: a worker that died and a socket a worker holds
        stay problems."""
        self.start()
        self.release_children()
        self.assertEqual(self.login("first"), self.ERROR)
        self.assertEqual(self.d.baseline.sockets_held(), [])
        with self.d.connect(timeout=20):
            # connect() returns before the master gives the connection to the worker
            deadline = time.monotonic() + 10
            while not any(detect.tcp_sockets(pid) > n for pid, n in self.d.baseline.sockets.items()):
                self.assertLess(time.monotonic(), deadline, "the worker did not get the connection")
                time.sleep(0.01)
            self.forget_children()
            self.assertEqual(len(self.d.baseline.sockets_held()), 1)
        self.assertEqual(self.d.baseline.sockets_held(), [])
        (worker,) = self.d.workers()
        os.kill(worker, signal.SIGKILL)
        deadline = time.monotonic() + 10
        # until the process is gone or a zombie: /proc/<pid>/exe goes before that, and the exit of a
        # sanitizer build with its large mappings is long enough for census() to see it alive
        while detect.alive(worker):
            self.assertLess(time.monotonic(), deadline, "the worker did not exit")
            time.sleep(0.05)
        self.forget_children()
        self.assertEqual(self.d.baseline.census(), [f"process {worker} below the master died during the test"])
        self.d.baseline.forget(worker)


# a child of the external module that answers ACK to the request of user U when the file release-U or
# release-all is in the directory argv[1]; it copies the memory map of the module's process to argv[1]/maps.
# The first child that reads a request of a user "exit..." exits without an answer.
HELD_BACKEND = r"""
import os, sys, time
parent = os.getppid()
lines = []
for line in sys.stdin.buffer:
    if line != b"=\n":
        lines.append(line.rstrip(b"\n"))
        continue
    if os.path.exists("/proc/%d/maps" % parent):
        with open("/proc/%d/maps" % parent) as src, open(os.path.join(sys.argv[1], "maps"), "w") as dst:
            dst.write(src.read())
    av = dict(l.split(b" ", 1) for l in lines)
    lines = []
    user = av[b"4"].decode()
    if user.startswith("exit") and not os.path.exists(os.path.join(sys.argv[1], "exited-" + user)):
        open(os.path.join(sys.argv[1], "exited-" + user), "w").close()
        sys.exit(0)
    release = [os.path.join(sys.argv[1], "release-" + n) for n in (user, "all")]
    while not any(map(os.path.exists, release)):
        if os.getppid() != parent:
            sys.exit(0)
        time.sleep(0.01)
    av[b"6"] = b"ACK"
    sys.stdout.buffer.write(b"".join(b"%s %s\n" % kv for kv in av.items()) + b"=0\n")
    sys.stdout.buffer.flush()
"""


def leaked_xcallocs(blocks, maps, module="libmavis_external.so"):
    """The LeakSanitizer reports of an Xcalloc() of module (libmavis_external.so); mavis_drop_in() frees the rest.

    The module is unloaded when the report is made, so its frames have no symbols: maps, the memory map of the
    process, gives its addresses.
    """
    ranges = [tuple(int(a, 16) for a in line.split()[0].split("-")) for line in maps.splitlines()
              if line.endswith("/" + module)]
    if not ranges:
        raise AssertionError(module + " is not in the memory map")

    def from_module(block):
        m = re.search(r" in XXcalloc .*\n +#\d+ 0x([0-9a-f]+) ", block)
        return m and any(lo <= int(m.group(1), 16) < hi for lo, hi in ranges)
    return [b for b in blocks if from_module(b)]


class ExternalHeld(ExternalRequests):
    """external with children that hold each request until the test releases it."""

    PASS = ("PASS", "")

    def start(self, childs, **kw):
        backend = self.scratch_file("held.py", HELD_BACKEND)
        self.dir = os.path.dirname(backend)
        self.requests = self.scratch_file("requests.log", "")
        self.d = self.start_daemon(f"""
	mavis module = tee {{ path in = "{self.requests}" {TEE_IDS} }}
	mavis module = external {{
		childs min = {childs}
		childs max = {childs}
		exec = "{sys.executable}" "{sys.executable}" "-u" "{backend}" "{self.dir}"
	}}
""" + BACKEND + PERMIT, **kw)
        self.addCleanup(self.release, "all")

    def release(self, *users):
        for user in users:
            open(os.path.join(self.dir, "release-" + user), "w").close()

    def read(self, name):
        with open(os.path.join(self.dir, name)) as f:
            return f.read()

    @unittest.skipUnless(LINUX, "TCP sockets of the worker from /proc")
    def test_canceled_queued_request(self):
        """A client leaves while its request waits in the backlog: the requests before and after it get answers."""
        self.start(1)
        with ThreadPoolExecutor(2) as pool:
            first = pool.submit(self.login, "first")
            self.wait_requests("first")
            # the only child holds the first request: this one goes to the backlog
            self.leave("gone", "first")
            queued = pool.submit(self.login, "queued")
            self.wait_requests("first", "gone", "queued")
            self.release("first", "queued")
            self.assertEqual(first.result(), self.PASS)
            self.assertEqual(queued.result(), self.PASS)

    @unittest.skipUnless(LINUX, "TCP sockets of the worker from /proc")
    def test_canceled_twice_at_one_address(self):
        """Two clients leave one after the other while a child holds the request of each.

        The second session can take the address of the first, so the module finds two children for one address
        (quarantine_size_mb=0 lets AddressSanitizer reuse it, as the C library does). The answer of the second
        child must go to no session.
        """
        with mock.patch.dict(os.environ, {"ASAN_OPTIONS": "quarantine_size_mb=0"}):
            self.start(2)
        self.leave("first")
        self.leave("second", "first")
        self.release("second", "after")
        self.assertEqual(self.login("after"), self.PASS)

    def test_exit_at_a_request_from_the_backlog(self):
        """A child that exits at a request it took from the backlog after it answered one does not count as a child
        that exited at its first request: 30 such exits in 30 seconds do not throttle the respawn."""
        self.start(1)
        seen = []
        start = time.monotonic()
        with ThreadPoolExecutor(2) as pool:
            for k in range(30):
                self.release(f"exit{k}")
                first = pool.submit(self.login, f"first{k}")
                seen.append(f"first{k}")
                self.wait_requests(*seen)
                # the child holds the first request: this one goes to the backlog, and the child exits at it
                queued = pool.submit(self.login, f"exit{k}")
                seen.append(f"exit{k}")
                self.wait_requests(*seen)
                self.release(f"first{k}")
                self.assertEqual(first.result(), self.PASS)
                # a new child answers it
                self.assertEqual(queued.result(), self.PASS, f"exit {k + 1}")
        self.forget_children()
        if time.monotonic() - start >= 30:
            self.skipTest("the 30 exits took longer than the 30 seconds of the throttle")

    @unittest.skipUnless(LINUX and "address" in sanitizers("tac_plus-ng"), "LeakSanitizer needs an AddressSanitizer build on Linux")
    def test_answers_free_their_query(self):
        """The answers of a child and of the backlog free the struct query that carried them to the application."""
        with mock.patch.dict(os.environ, {"ASAN_OPTIONS": "detect_leaks=1:fast_unwind_on_malloc=0"}):
            self.start(1, check=False)
        (worker,) = self.d.workers().items()
        with ThreadPoolExecutor(2) as pool:
            first = pool.submit(self.login, "first")
            self.wait_requests("first")
            queued = pool.submit(self.login, "queued")
            self.wait_requests("first", "queued")
            self.release("first", "queued")
            self.assertEqual(first.result(), self.PASS)
            self.assertEqual(queued.result(), self.PASS)
        self.assertEqual(leaked_xcallocs(worker_leaks(self, self.d, worker), self.read("maps")), [])

    def test_too_long_request(self):
        """A request too long for the buffer of a child gets a backend error, and the child stays free."""
        self.start(1)
        self.assertEqual(self.long_login(), ("ERROR", "Authentication backend failure."))
        self.release("after")
        self.assertEqual(self.login("after"), self.PASS)

    @unittest.skipUnless(LINUX, "TCP queues from /proc")
    def test_too_long_queued_request(self):
        """The child takes the request after a too long one from the backlog."""
        self.start(1)
        with ThreadPoolExecutor(2) as pool:
            first = pool.submit(self.login, "first")
            self.wait_requests("first")
            with self.d.connect(timeout=20) as c:
                s = c.session()
                self.assertEqual(s.start(user="", authen_type=tacacs.AUTHEN_TYPE_ASCII).status_name, "GETUSER")
                self.assertEqual(s.cont(self.LONG_USER).status_name, "GETPASS")
                s.send(tacacs.Packet.authen_continue("p" * 65000))
                self.wait_read(c)
                queued = pool.submit(self.login, "queued")
                self.wait_requests("first", "queued")
                self.release("first", "queued")
                r = tacacs.AuthenReply(s.recv())
            self.assertEqual((r.status_name, r.server_msg), ("ERROR", "Authentication backend failure."))
            self.assertEqual(first.result(), self.PASS)
            self.assertEqual(queued.result(), self.PASS)


@unittest.skipUnless(LINUX and "address" in sanitizers("tac_plus-ng"), "LeakSanitizer needs an AddressSanitizer build on Linux")
class RemoteCanceled(ExternalRequests):
    """remote with a peer that answers each request; the answer for user "gone" waits until the test releases it."""

    def peer(self):
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.bind(("127.0.0.1", 0))
        sock.settimeout(0.1)
        stop, release, self.gone_answered = threading.Event(), threading.Event(), threading.Event()
        self.peer_users, held = [], []

        def answer(av, addr):
            av[b"6"] = b"ACK"
            sock.sendto(b"".join(b"%s %s\n" % kv for kv in av.items()), addr)

        def serve():
            while not stop.is_set():
                if release.is_set() and held:
                    answer(*held.pop())
                    self.gone_answered.set()
                try:
                    data, addr = sock.recvfrom(65536)
                except TimeoutError:
                    continue
                av = dict(line.split(b" ", 1) for line in data.split(b"\n") if b" " in line)
                self.peer_users.append(av.get(b"4", b"").decode())
                if av.get(b"4") == b"gone":
                    held.append((av, addr))
                else:
                    answer(av, addr)

        t = threading.Thread(target=serve, daemon=True)
        t.start()
        self.addCleanup(sock.close)
        self.addCleanup(t.join)
        self.addCleanup(stop.set)
        self.release_gone = release.set
        return sock.getsockname()[1]

    @unittest.skipUnless(LINUX, "TCP sockets of the worker from /proc")
    def test_canceled_request_frees_its_query(self):
        """A client leaves while its request waits for the peer: the cancel frees the struct query, as an answer does.

        The late answer for the canceled request must find no query.
        """
        port = self.peer()
        self.requests = self.scratch_file("requests.log", "")
        with mock.patch.dict(os.environ, {"ASAN_OPTIONS": "detect_leaks=1:fast_unwind_on_malloc=0"}):
            self.d = self.start_daemon(f"""
	mavis module = tee {{ path in = "{self.requests}" {TEE_IDS} }}
	mavis module = remote {{
		server {{ address = 127.0.0.1 port = {port} }}
		timeout = 30
		tries = 1
	}}
""" + BACKEND + PERMIT, check=False)
        (worker,) = self.d.workers().items()
        self.leave("gone")
        # the request was in the module: the peer got it
        deadline = time.monotonic() + 10
        while not self.peer_users:
            self.assertLess(time.monotonic(), deadline, "the peer got no request")
            time.sleep(0.01)
        self.assertEqual(self.peer_users, ["gone"])
        # leave() compares with a count taken before; the worker holds no TCP socket once it closed the connection
        while detect.tcp_sockets(worker[0]):
            self.assertLess(time.monotonic(), deadline, "the worker did not close the connection")
            time.sleep(0.01)
        # the late answer reaches the worker before the next request
        self.release_gone()
        self.assertTrue(self.gone_answered.wait(10), "the peer did not answer gone")
        self.assertEqual(self.login("after")[0], "PASS")
        self.assertEqual(self.peer_users, ["gone", "after"])
        with open("/proc/%d/maps" % worker[0]) as f:
            maps = f.read()
        self.assertEqual(leaked_xcallocs(worker_leaks(self, self.d, worker), maps, "libmavis_remote.so"), [])


@unittest.skipUnless(LINUX, "TCP sockets of the worker from /proc")
class RemoteCancelGoesDown(ExternalRequests):
    """remote answers NOTFOUND, so the request goes on to external below it: a cancel must reach external.

    A remote module without a server at the end of the chain gets the cancel too.
    """

    def test_canceled_request_in_the_next_module(self):
        """A client leaves while external holds its request; the late answer of external must not reach the session."""
        module, peer_requests = test_mavis.TimedOutPasswordChange.remote_peer(
            self, {"password": b"pw", "notfound": ("AUTH",)})
        self.d = self.start_daemon(module + Stub.module(childs=(1, 1)) + "\tmavis module = remote { }\n"
                                   + BACKEND + PERMIT)
        stub = Stub(self.d)
        stub.set(users={"gone": {"password": "pw"}, "after": {"password": "pw"}}, hold=1)
        (worker,) = self.d.workers()
        with self.d.connect(timeout=20) as c:
            c.session().send(tacacs.Packet.authen_start(user="gone", data="pw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                        version=tacacs.VERSION_ONE))
            deadline = time.monotonic() + 10
            while stub.count() < 1:
                self.assertLess(time.monotonic(), deadline, "external got no request")
                time.sleep(0.01)
        while detect.tcp_sockets(worker):
            self.assertLess(time.monotonic(), deadline, "the worker did not close the connection")
            time.sleep(0.01)
        stub.release(1)
        self.assertEqual(self.login("after")[0], "PASS")
        self.assertEqual((peer_requests, [(e["user"], e["n"]) for e in stub.requests()]),
                         (["AUTH", "AUTH"], [("gone", 1), ("after", 2)]))


@unittest.skipUnless(os.path.exists(os.path.join(prefix(), "bin", "mavistest")), "no installed mavistest")
class ExternalWithoutEventLoop(unittest.TestCase):
    """mavistest calls the external module without an event loop."""

    def mavistest(self, password, env=None):
        """The exit code and the standard error of mavistest, and the memory map that the child copied."""
        with tempfile.TemporaryDirectory() as tmp:
            backend = os.path.join(tmp, "held.py")
            with open(backend, "w") as f:
                f.write(HELD_BACKEND)
            cfg = os.path.join(tmp, "mavistest.cfg")
            with open(cfg, "w") as f:
                f.write(f"""id = test {{
	mavis module = external {{
		exec = "{sys.executable}" "{sys.executable}" "-u" "{backend}" "{tmp}"
	}}
}}
""")
            open(os.path.join(tmp, "release-alice"), "w").close()
            p = subprocess.run([os.path.join(prefix(), "bin", "mavistest"), cfg, "test", "TACPLUS", "alice", password],
                               stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=30, check=False,
                               env=sanitizer_env() if env is None else env)
            maps = os.path.join(tmp, "maps")
            with open(maps) if os.path.exists(maps) else open(os.devnull) as f:
                return p.returncode, p.stderr.decode(), f.read()

    def assert_result(self, password, result):
        code, out, _ = self.mavistest(password)
        self.assertRegex(out, r"\nOutput attribute-value-pairs:\n(.*\n)*RESULT +%s\n" % result)
        self.assertEqual(code, 0, out)

    def test_answer(self):
        self.assert_result("pw", "ACK")

    def test_too_long_request(self):
        """A request too long for the buffer of the child is a backend error, not a wait without end."""
        self.assert_result("p" * 70000, "ERR")

    @unittest.skipUnless(LINUX and os.path.exists(os.path.join(prefix(), "bin", "mavistest")) and "address" in sanitizers("bin/mavistest"),
                         "LeakSanitizer needs an AddressSanitizer build on Linux")
    def test_answer_frees_its_query(self):
        env = sanitizer_env()
        env["ASAN_OPTIONS"] += ":detect_leaks=1:fast_unwind_on_malloc=0"
        _, report, maps = self.mavistest("pw", env=env)
        # a complete, symbolized report has the leaks of the configuration
        for text in ("ERROR: LeakSanitizer", " in main ", "SUMMARY: AddressSanitizer"):
            self.assertIn(text, report)
        self.assertEqual(leaked_xcallocs(re.split(r"\n(?=(?:Direct|Indirect) leak)", report), maps), [])


LIBMAVIS = os.path.join(prefix(), "lib", "libmavis.so")
AV_A_MEMBEROF, AV_A_RESULT, AV_A_SERIAL, AV_A_TACMEMBER, AV_A_ARRAYSIZE = 1, 6, 21, 47, 56


# av_char_to_array() with a fd_set of 128 bytes that ends where a page without access starts
SET_AT_PAGE_END = r"""
import ctypes, mmap, sys
lib = ctypes.CDLL(sys.argv[1])
libc = ctypes.CDLL(None, use_errno=True)
lib.av_new.restype = ctypes.c_void_p
lib.av_new.argtypes = (ctypes.c_void_p, ctypes.c_void_p)
lib.av_get.restype = ctypes.c_char_p
lib.av_get.argtypes = (ctypes.c_void_p, ctypes.c_int)
lib.av_char_to_array.argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p)
libc.mprotect.argtypes = (ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int)
m = mmap.mmap(-1, 2 * mmap.PAGESIZE)
base = ctypes.addressof(ctypes.c_char.from_buffer(m))
if libc.mprotect(base + mmap.PAGESIZE, mmap.PAGESIZE, 0):
    raise OSError(ctypes.get_errno(), "mprotect")
fds = base + mmap.PAGESIZE - 128
ctypes.memset(fds, 0xFF, 128)
ac = lib.av_new(None, None)
text = b"6 ACK\n%d x\n100 x\n2000 x\n21 s1\n" % int(sys.argv[2])
lib.av_char_to_array(ac, ctypes.create_string_buffer(text), fds)
print([(i, lib.av_get(ac, i)) for i in range(int(sys.argv[2])) if lib.av_get(ac, i) is not None])
"""


# argv[2] "pop": three timers that are due, in the order 1, 2, 3; the callback of timer 1 removes timer 2.
# "again": timers 1 and 2; the callback of timer 1 sets timer 2 again to now, then adds timer 5 10 ms later.
# "far": no due timer. Then timer 4 follows, in 100 s ("far": in argv[3] s and argv[4] us, added in the second half
# of a second, so that a sum of the microseconds above 1 s moves to the seconds). Each callback removes its own timer.
# Prints the timers that ran and the poll timeout of two io_sched_exec() calls.
NEXT_TIMER = r"""
import ctypes, sys, time
lib = ctypes.CDLL(sys.argv[1])
lib.io_init.restype = ctypes.c_void_p
lib.io_sched_add.argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_long, ctypes.c_long)
lib.io_sched_pop.argtypes = (ctypes.c_void_p, ctypes.c_void_p)
lib.io_sched_pop.restype = ctypes.c_void_p
lib.io_sched_drop.argtypes = (ctypes.c_void_p, ctypes.c_void_p)
lib.io_sched_exec.argtypes = (ctypes.c_void_p,)
io = lib.io_init()
ran = []

@ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_int)
def timer(data, cur):
    ran.append(data)
    lib.io_sched_drop(io, data)
    if data == 1 and sys.argv[2] == "pop":
        lib.io_sched_pop(io, 2)
    elif data == 1:
        lib.io_sched_add(io, 2, timer, 0, 0)
        time.sleep(0.01)
        lib.io_sched_add(io, 5, timer, 100, 0)

for data, usec in {"pop": ((1, 0), (2, 1000), (3, 2000)), "again": ((1, 0), (2, 1000)), "far": ()}[sys.argv[2]]:
    lib.io_sched_add(io, data, timer, 0, usec)
time.sleep(0.05)
if sys.argv[2] == "far":
    while not 0.6 < time.time() % 1 < 0.9:
        time.sleep(0.01)
# io_sched_add() sets io_now, which io_sched_exec() compares the timers with
lib.io_sched_add(io, 4, timer, *(map(int, sys.argv[3:5]) if sys.argv[2] == "far" else (100, 0)))
first = lib.io_sched_exec(io)
print(ran, first, lib.io_sched_exec(io))
"""


@unittest.skipUnless(os.path.exists(LIBMAVIS), "no installed libmavis.so")
@unittest.skipIf(os.path.exists(LIBMAVIS) and sanitizers("lib/libmavis.so"),
                 "a sanitizer build of libmavis.so needs the sanitizer runtime of the daemon; the daemon tests use it")
@unittest.skipUnless(ctypes.sizeof(ctypes.c_long) == 8, "io_sched_add() takes a time_t, which is a long only on LP64")
class TimerCallbacks(unittest.TestCase):
    """io_sched_exec() of the installed libmavis.so, which runs the timers of the daemon and of its MAVIS modules."""

    def next_timer(self, mode, *args):
        """The timers that ran, and the poll timeouts of the two passes."""
        p = subprocess.run([sys.executable, "-c", NEXT_TIMER, LIBMAVIS, mode, *map(str, args)], stdout=subprocess.PIPE,
                           timeout=30, check=True)
        ran, first, second = p.stdout.decode().rsplit(" ", 2)
        return ran, int(first), int(second)

    def test_callback_removes_the_next_timer(self):
        """A timer callback that removes the next timer does not stop the timers after it."""
        ran, first, _ = self.next_timer("pop")
        self.assertEqual(ran, "[1, 3]")
        # no timer that is due is left: the next one is timer 4, in 100 s
        self.assertGreater(first, 90000)

    def test_callback_sets_the_next_timer_again(self):
        """A due timer that a callback sets again and the pass leaves behind gives a poll timeout of at least 0,
        not a negative one, which makes poll() wait without end."""
        ran, first, second = self.next_timer("again")
        self.assertGreaterEqual(first, 0)
        self.assertEqual(ran, "[1, 2]")
        self.assertGreater(second, 90000)

    def test_far_timer(self):
        """A timer more than INT_MAX ms ahead gives the longest poll timeout, not 0 (a poll without wait)."""
        for seconds in (30 * 86400, 10**16):
            with self.subTest(seconds=seconds):
                ran, first, _ = self.next_timer("far", seconds, 0)
                self.assertEqual(ran, "[]")
                self.assertEqual(first, 2**31 - 1)

    def test_timer_below_int_max(self):
        """A timer whose timeout fits in an int gets it in full, also with more than INT_MAX / 1000 seconds and a
        negative difference of the microseconds."""
        for seconds, usec in ((2147482, 0), (2147483, 500000)):
            with self.subTest(seconds=seconds, usec=usec):
                self.assertEqual(self.next_timer("far", seconds, usec)[1], 1 + seconds * 1000 + usec // 1000)


@unittest.skipUnless(os.path.exists(LIBMAVIS), "no installed libmavis.so")
@unittest.skipIf(os.path.exists(LIBMAVIS) and sanitizers("lib/libmavis.so"),
                 "a sanitizer build of libmavis.so needs the sanitizer runtime of the daemon; the daemon tests use it")
class WireToArray(unittest.TestCase):
    """av_wire_to_array() of the installed libmavis.so: of a malformed answer, only the serial is taken."""

    @classmethod
    def setUpClass(cls):
        lib = cls.lib = ctypes.CDLL(LIBMAVIS)
        lib.av_new.restype = ctypes.c_void_p
        lib.av_new.argtypes = (ctypes.c_void_p, ctypes.c_void_p)
        lib.av_get.restype = ctypes.c_char_p
        lib.av_get.argtypes = (ctypes.c_void_p, ctypes.c_int)
        lib.av_free.argtypes = (ctypes.c_void_p,)
        lib.av_wire_to_array.argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t)
        lib.av_char_to_array.argtypes = (ctypes.c_void_p, ctypes.c_char_p, ctypes.c_void_p)

    def serial_of(self, text):
        """The serial that av_char_to_array() reads from text."""
        ac = self.lib.av_new(None, None)
        self.addCleanup(self.lib.av_free, ac)
        self.lib.av_char_to_array(ac, ctypes.create_string_buffer(text), None)
        return self.lib.av_get(ac, AV_A_SERIAL)

    def parse(self, answer, after=b""):
        """The result and the attributes that are set; after: bytes behind the answer in the buffer."""
        buf = ctypes.create_string_buffer(answer + after, len(answer + after) + 1)
        ac = self.lib.av_new(None, None)
        self.addCleanup(self.lib.av_free, ac)
        res = self.lib.av_wire_to_array(ac, buf, len(answer))
        return res, {i: self.lib.av_get(ac, i) for i in range(AV_A_ARRAYSIZE) if self.lib.av_get(ac, i) is not None}

    def test_whole_lines(self):
        self.assertEqual(self.parse(b"6 ACK\n21 s1\n"), (0, {AV_A_RESULT: b"ACK", AV_A_SERIAL: b"s1"}))

    def test_the_text_ends_at_len(self):
        self.assertEqual(self.parse(b"6 ACK\n21 s1\n", after=b"47 admins\n"), (0, {AV_A_RESULT: b"ACK", AV_A_SERIAL: b"s1"}))

    def test_malformed_answer_gives_only_its_serial(self):
        for name, answer in (("NUL before the serial", b'1 "cn=x"\0\n21 s1\n6 ACK\n'),
                             ("NUL and 21 in a value", b'21 s1\n1 "cn=x"\x0021 bogus\n'),
                             ("NUL after 21", b"21 s1\n21\0bogus\n"),
                             ("attribute out of range", b"21 s1\n1 a\0\n%d x\n" % AV_A_ARRAYSIZE),
                             ("serial without its LF", b"6 ACK\n47 admins\n1 a\0\n21 s1")):
            with self.subTest(answer=name):
                self.assertEqual(self.parse(answer), (-1, {AV_A_SERIAL: b"s1"}))

    def test_malformed_answer_serial_as_av_char_to_array_reads_it(self):
        """Of a malformed answer, the serial line is decoded as in a well-formed answer."""
        for name, line, serial in (("zero-padded attribute", b"021 s1", b"s1"),
                                   ("CR for a LF of the value", b"21 s\r1", b"s\n1"),
                                   ("empty value", b"21 ", b"")):
            with self.subTest(line=name):
                self.assertEqual(self.serial_of(line + b"\n"), serial)
                self.assertEqual(self.parse(line + b"\n1 a\0\n"), (-1, {AV_A_SERIAL: serial}))
                self.assertEqual(self.parse(b"1 a\0\n" + line), (-1, {AV_A_SERIAL: serial}))

    def test_malformed_answer_with_two_serials_has_none(self):
        # av_char_to_array() reads "21x" as attribute 21
        for second, serial in ((b"21 s2\n", b"s2"), (b"21x bogus\n", b"bogus")):
            with self.subTest(second=second):
                self.assertEqual(self.serial_of(second), serial)
                self.assertEqual(self.parse(b"21 s1\n1 a\0\n" + second), (-1, {}))

    def test_attribute_number_above_int(self):
        """An attribute number out of the range of int is not an attribute (sscanf("%d") of glibc read 2^32 + 21 as 21)."""
        line = b"%d x\n" % (2**32 + AV_A_SERIAL)
        self.assertIsNone(self.serial_of(line))
        self.assertEqual(self.parse(b"21 s1\n6 ACK\n" + line), (0, {AV_A_RESULT: b"ACK", AV_A_SERIAL: b"s1"}))
        self.assertEqual(self.parse(b"21 s1\n1 a\0\n" + line), (-1, {AV_A_SERIAL: b"s1"}))

    def test_attribute_out_of_range_with_a_set(self):
        """av_char_to_array() with a set: an attribute number out of range is skipped, also above FD_SETSIZE.

        The set ends at a page without access, so a FD_ISSET() before the range check stops the process.
        """
        p = subprocess.run([sys.executable, "-I", "-c", SET_AT_PAGE_END, LIBMAVIS, str(AV_A_ARRAYSIZE)],
                           capture_output=True, timeout=30, check=False)
        self.assertEqual((p.returncode, p.stdout), (0, b"[(6, b'ACK'), (21, b's1')]\n"), p.stderr)


class Blowfish:
    """The datagram encryption of av_send() (remote module, mavisd), through libmavis.so."""

    def __init__(self, key):
        lib = self.lib = ctypes.CDLL(LIBMAVIS)
        lib.blowfish_init.restype = ctypes.c_void_p
        lib.blowfish_init.argtypes = (ctypes.c_char_p, ctypes.c_size_t)
        for f in (lib.blowfish_enc, lib.blowfish_dec):
            f.restype = ctypes.c_size_t
            f.argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t)
        self.ctx = lib.blowfish_init(key, len(key))

    def run(self, f, data):
        # blowfish_enc() writes up to 8 bytes past data (blowfish_len())
        buf = (ctypes.c_uint * (len(data) // 4 + 3))()
        ctypes.memmove(buf, data, len(data))
        return buf, f(self.ctx, buf, len(data))

    def encrypt(self, text):
        """The datagram of text, as av_send() makes it: text and its NUL."""
        buf, n = self.run(self.lib.blowfish_enc, text + b"\0")
        return ctypes.string_at(buf, n)

    def decrypt(self, data):
        buf, _ = self.run(self.lib.blowfish_dec, data)
        return ctypes.string_at(buf, len(data)).split(b"\0")[0]


@needs_loopback_net
class MalformedRemoteAnswer(DaemonTestCase):
    """The remote module refuses a reply datagram that is not whole attribute lines, as external and external-mt do.

    The module waits MODULE_TIMEOUT for a reply with a known serial, the client REPLY_WAIT: a reply after that wait
    is not one that the module took at once. Under load, the first request of a daemon also waits for its worker.
    """

    CONFIG = None
    MODULE_TIMEOUT = 60
    REPLY_WAIT = 30.0
    # the old test required each reply within 3.5 s, and a FAIL reply has a 1 s delay without CPU time
    CPU_BUDGET = 2.5
    OFF_LINUX_WAIT = 3.5     # without CPU times, the wait of the old test

    def peer(self, last_line, result=b"ACK", first_line=b"", serial_line=None, key=None, block_end=None):
        """A MAVIS peer on UDP that answers first_line, result (None: no RESULT), TACMEMBER admins and last_line.

        serial_line: the serial line in this form (%s: the serial), after last_line. key: the blowfish key.
        block_end: a CLASS line after last_line makes the length of the text and its NUL this value modulo 8.
        """
        bf = Blowfish(key) if key else None
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.bind(("127.0.0.1", 0))
        sock.settimeout(0.2)
        stop = threading.Event()

        def serve():
            while not stop.is_set():
                try:
                    data, addr = sock.recvfrom(65536)
                except TimeoutError:
                    continue
                if bf:
                    data = bf.decrypt(data)
                av = dict(line.split(b" ", 1) for line in data.split(b"\n") if b" " in line)
                serial = av.pop(b"21") if serial_line else None
                av[b"47"] = b"admins"
                av.pop(b"1", None)
                av.pop(b"6", None)
                if result:
                    av[b"6"] = result
                reply = first_line + b"".join(b"%s %s\n" % kv for kv in av.items()) + last_line
                if block_end is not None:
                    # the echoed TIMESTAMP changes the length of the text: the filler is from the real length
                    reply += b"34 %s\n" % (b"x" * ((block_end - len(reply) - len(b"34 \n\0")) % 8))
                if serial_line:
                    reply += serial_line % serial
                sock.sendto(bf.encrypt(reply) if bf else reply, addr)

        t = threading.Thread(target=serve, daemon=True)
        t.start()
        self.addCleanup(sock.close)
        self.addCleanup(t.join)
        self.addCleanup(stop.set)
        return sock.getsockname()[1]

    def remote_daemon(self, port, key=None):
        blowfish = f"blowfish key = {key.decode()}" if key else ""
        return self.start_daemon(f"""
	mavis module = remote {{
		server {{ address = 127.0.0.1 port = {port} {blowfish} }}
		timeout = {self.MODULE_TIMEOUT}
		tries = 1
	}}
""" + BACKEND + """
	group admins { }
	ruleset {
		rule blocked { script { if (memberof == "cn=blocked,dc=example") { deny } } }
		rule admins { script { if (member == admins) { permit } } }
	}
""")

    def answer(self, d):
        """The PAP status of alice, or "no reply" if the module did not take the reply before REPLY_WAIT.

        The daemon must use less than CPU_BUDGET s of CPU time (cpu_bound_connection()). A reply after REPLY_WAIT
        is "late reply" (also the FAIL of the module timeout); off Linux, after OFF_LINUX_WAIT.
        """
        budget = self.CPU_BUDGET if LINUX else self.OFF_LINUX_WAIT     # off Linux, budget is the wait
        with cpu_bound_connection(d, budget=budget, timeout=self.REPLY_WAIT) as c:
            start = time.monotonic()
            try:
                status = c.pap("alice", "pw").status_name
            except TimeoutError:
                return "no reply"
            took = time.monotonic() - start
        late = self.REPLY_WAIT if LINUX else self.OFF_LINUX_WAIT    # for the whole reply, not for each recv
        return status if took < late else "late reply"

    def assert_answers(self, cases):
        """cases: (subtest name, daemon, status); the requests go at the same time."""
        for (name, _, status), got in zip(cases, concurrently(lambda case: self.answer(case[1]), cases)):
            with self.subTest(reply=name):
                self.assertEqual(got, status)

    def test_truncated_reply(self):
        other = b'1 "cn=other,dc=example"\n'
        cases = []
        for name, kw, status in (("whole", {"last_line": other}, "PASS"),
                                 ("no final LF", {"last_line": b'1 "cn=blocked,dc=example"'}, "FAIL"),
                                 ("NUL", {"last_line": other + b"\0ignored\n"}, "FAIL"),
                                 ("NUL before the serial", {"last_line": other, "first_line": b"48 x\0y\n"}, "FAIL"),
                                 ("serial last without its LF", {"last_line": other, "serial_line": b"21 %s"}, "FAIL"),
                                 ("zero-padded serial", {"last_line": other, "serial_line": b"021 %s\n"}, "PASS"),
                                 ("zero-padded serial, NUL",
                                  {"last_line": other + b"48 x\0y\n", "serial_line": b"021 %s\n"}, "FAIL"),
                                 ("byte above 0x7F", {"last_line": other + b"\xb9 x\n"}, "FAIL")):
            cases.append((name, self.remote_daemon(self.peer(**kw)), status))
        self.assert_answers(cases)

    @unittest.skipUnless(os.path.exists(LIBMAVIS), "no installed libmavis.so")
    @unittest.skipIf(os.path.exists(LIBMAVIS) and sanitizers("lib/libmavis.so"),
                     "a sanitizer build of libmavis.so needs the sanitizer runtime of the daemon")
    def test_blowfish_reply(self):
        """With blowfish, only the padding of av_send() may follow the NUL of the text."""
        key = b"tactest"
        other = b'1 "cn=other,dc=example"\n'
        cases = [(f"whole, block end {n}", self.remote_daemon(self.peer(other, key=key, block_end=n), key), "PASS")
                 for n in range(8)]
        port = self.peer(other + b'\0\n1 "cn=blocked,dc=example"\n', key=key)
        cases.append(("whole lines after a NUL", self.remote_daemon(port, key), "FAIL"))
        self.assert_answers(cases)

    def test_sync_reply_without_a_final_lf(self):
        """mavistest calls the remote module without an event loop: a reply with "6 ACK" and no final LF is refused."""
        port = self.peer(b"6 ACK", result=None)
        cfg = self.scratch_file("mavistest.cfg", f"""id = test {{
	mavis module = remote {{
		server {{ address = 127.0.0.1 port = {port} }}
		timeout = 2
		tries = 1
	}}
}}
""")
        p = subprocess.run([os.path.join(prefix(), "bin", "mavistest"), cfg, "test", "TACPLUS", "alice", "pw"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=30, env=sanitizer_env(), check=False)
        # the answer is the request with RESULT NAK, not a timeout (which mavistest does not print)
        self.assertRegex(p.stderr.decode(), r"\nOutput attribute-value-pairs:\n(.*\n)*RESULT +NAK\n")


@needs_loopback_net
@unittest.skipUnless(os.path.exists(LIBMAVIS), "no installed libmavis.so")
@unittest.skipIf(os.path.exists(LIBMAVIS) and sanitizers("lib/libmavis.so"),
                 "a sanitizer build of libmavis.so needs the sanitizer runtime of the daemon")
class BlowfishRequestPadding(DaemonTestCase):
    """The blowfish padding of a request datagram of the remote module is zero bytes, not bytes of an earlier request."""

    CONFIG = None

    def test_padding_is_zero(self):
        key = b"tactest"
        bf = Blowfish(key)
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.bind(("127.0.0.1", 0))
        self.addCleanup(sock.close)
        sock.settimeout(10)
        datagrams = []

        def serve(n):
            for _ in range(n):
                data, addr = sock.recvfrom(65536)
                datagrams.append(data)
                av = dict(line.split(b" ", 1) for line in bf.decrypt(data).split(b"\n") if b" " in line)
                av[b"6"] = b"ACK"
                sock.sendto(bf.encrypt(b"".join(b"%s %s\n" % kv for kv in av.items())), addr)

        # a long request first: av_send() of the next one puts its text on the same stack buffer;
        # the passwords of one to eight bytes give the last block different lengths
        logins = [("a" * 200, "pw")] + [("u%d" % n, "p" * n) for n in range(1, 9)]
        t = threading.Thread(target=serve, args=(len(logins),), daemon=True)
        t.start()
        self.addCleanup(t.join, 10)
        d = self.start_daemon(f"""
	mavis module = remote {{
		server {{ address = 127.0.0.1 port = {sock.getsockname()[1]} blowfish key = {key.decode()} }}
		timeout = 5
		tries = 1
	}}
""" + BACKEND + PERMIT)
        for user, password in logins:
            with d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, "PASS")
        t.join(10)
        self.assertEqual(len(datagrams), len(logins))
        # at least one datagram has padding
        self.assertTrue(any(len(data) > len(bf.decrypt(data)) + 1 for data in datagrams))
        for (user, _), data in zip(logins, datagrams):
            with self.subTest(user=user, length=len(bf.decrypt(data)) + 1):
                # Blowfish.encrypt() pads with zero bytes
                self.assertEqual(data.hex(), bf.encrypt(bf.decrypt(data)).hex())


@needs_loopback_net
class RemoteSocketPort(DaemonTestCase):
    """The UDP port of the remote module is its own: another socket cannot take it and get the replies."""

    CONFIG = None

    def test_reply_after_another_socket_binds_the_port(self):
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.bind(("127.0.0.1", 0))
        sock.settimeout(0.2)
        self.addCleanup(sock.close)
        stop = threading.Event()
        sources = []

        def serve():
            while not stop.is_set():
                try:
                    data, addr = sock.recvfrom(65536)
                except TimeoutError:
                    continue
                sources.append(addr)
                av = dict(line.split(b" ", 1) for line in data.split(b"\n") if b" " in line)
                av.update({b"47": b"admins", b"6": b"ACK"})
                sock.sendto(b"".join(b"%s %s\n" % kv for kv in av.items()), addr)

        t = threading.Thread(target=serve, daemon=True)
        t.start()
        self.addCleanup(t.join)
        self.addCleanup(stop.set)
        d = self.start_daemon(f"""
	mavis module = remote {{
		server {{ address = 127.0.0.1 port = {sock.getsockname()[1]} }}
		timeout = 2
		tries = 1
	}}
""" + BACKEND + """
	group admins { }
	ruleset {
		rule admins { script { if (member == admins) { permit } } }
	}
""")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        # a socket with SO_REUSEADDR, as the remote module of another worker or daemon opens it
        other = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(other.close)
        other.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        with self.assertRaises(OSError):
            other.bind(("0.0.0.0", sources[0][1]))
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        self.assertEqual(len(sources), 2)


@needs_loopback_net
@unittest.skipUnless(os.path.exists(os.path.join(prefix(), "bin", "mavistest")), "no installed mavistest")
class RemoteSyncOtherDatagrams(DaemonTestCase):
    """mavistest calls the remote module without an event loop; it waits for the reply with the serial of its request."""

    CONFIG = None

    def test_reply_after_another_serial_and_an_unknown_peer(self):
        """A reply with another serial, then a datagram from an unknown peer, then the reply: mavistest gets the reply."""
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        other = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        for s in (sock, other):
            s.bind(("127.0.0.1", 0))
            self.addCleanup(s.close)
        port = sock.getsockname()[1]

        requests = []

        def serve():
            # each datagram takes one try: the module sends the request again before it reads the next one
            sock.settimeout(10)
            for s, result, serial in ((sock, b"NAK", b"x"), (other, b"NAK", b""), (sock, b"ACK", b"")):
                data, addr = sock.recvfrom(65536)
                requests.append(data)
                av = dict(line.split(b" ", 1) for line in data.split(b"\n") if b" " in line)
                av.update({b"6": result, b"21": serial + av[b"21"]})
                s.sendto(b"".join(b"%s %s\n" % kv for kv in av.items()), addr)

        t = threading.Thread(target=serve, daemon=True)
        t.start()
        self.addCleanup(t.join, 10)
        cfg = self.scratch_file("mavistest.cfg", f"""id = test {{
	mavis module = remote {{
		server {{ address = 127.0.0.1 port = {port} }}
		timeout = 5
		tries = 3
	}}
}}
""")
        p = subprocess.run([os.path.join(prefix(), "bin", "mavistest"), cfg, "test", "TACPLUS", "alice", "pw"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=30, env=sanitizer_env(), check=False)
        out = p.stderr.decode()
        self.assertRegex(out, r"\nOutput attribute-value-pairs:\n(.*\n)*RESULT +ACK\n")
        self.assertEqual(p.returncode, 0, out)
        t.join(10)
        self.assertEqual(len(requests), 3)


# blowfish_enc() and blowfish_dec() of each length, with the data at the end of a page that a page without access follows
BLOWFISH_AT_PAGE_END = r"""
import ctypes, mmap, sys
lib = ctypes.CDLL(sys.argv[1])
libc = ctypes.CDLL(None, use_errno=True)
lib.blowfish_init.restype = ctypes.c_void_p
lib.blowfish_init.argtypes = (ctypes.c_char_p, ctypes.c_size_t)
lib.blowfish_len.restype = ctypes.c_size_t
lib.blowfish_len.argtypes = (ctypes.c_size_t,)
for f in (lib.blowfish_enc, lib.blowfish_dec):
    f.restype = ctypes.c_size_t
    f.argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t)
libc.mprotect.argtypes = (ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int)
size = (0x10000 // mmap.PAGESIZE + 1) * mmap.PAGESIZE
m = mmap.mmap(-1, size + mmap.PAGESIZE)
end = ctypes.addressof(ctypes.c_char.from_buffer(m)) + size
if libc.mprotect(end, mmap.PAGESIZE, 0):
    raise OSError(ctypes.get_errno(), "mprotect")
ctx = lib.blowfish_init(b"tactest", 7)
for n in (*range(41), *range(0xffff - 16, 0xffff)):
    text = bytes(i % 255 + 1 for i in range(n))
    k = lib.blowfish_len(n)
    ctypes.memmove(end - k, text, n)
    assert lib.blowfish_enc(ctx, end - k, n) == k, n
    data = ctypes.string_at(end - k, k)
    lib.blowfish_dec(ctx, end - k, k)
    assert ctypes.string_at(end - k, n) == text, n
    ctypes.memmove(end - n, data, n)
    lib.blowfish_dec(ctx, end - n, n)
ctypes.memmove(end - 16, b"0123456789abcde\0", 16)
lib.blowfish_enc(ctx, end - 16, 16)
print(ctypes.string_at(end - 16, 16).hex())
"""


@unittest.skipUnless(os.path.exists(LIBMAVIS), "no installed libmavis.so")
@unittest.skipIf(os.path.exists(LIBMAVIS) and sanitizers("lib/libmavis.so"),
                 "a sanitizer build of libmavis.so needs the sanitizer runtime of the daemon; BlowfishSizeLimit tests it")
class BlowfishBuffer(unittest.TestCase):
    """blowfish_enc() writes blowfish_len() bytes, and blowfish_dec() the length of the datagram, not more."""

    def test_data_at_page_end(self):
        p = subprocess.run([sys.executable, "-I", "-c", BLOWFISH_AT_PAGE_END, LIBMAVIS],
                           capture_output=True, timeout=60, check=False)
        self.assertEqual(p.returncode, 0, p.stderr)
        # the ciphertext of two blocks, as earlier versions made it on a little-endian host
        self.assertEqual(p.stdout, b"e5712ccdd71698789dad9dde2fe85dd0\n")


@unittest.skipUnless(os.path.exists(LIBMAVIS), "no installed libmavis.so")
@unittest.skipIf(os.path.exists(LIBMAVIS) and sanitizers("lib/libmavis.so"),
                 "a sanitizer build of libmavis.so needs the sanitizer runtime of the daemon")
class BlowfishKey(unittest.TestCase):
    """blowfish_init() makes the key of earlier versions on a little-endian host, on each byte order."""

    def test_vectors(self):
        # (key, plaintext, ciphertext): earlier versions on amd64; not standard Blowfish (4ef997456198dd78 for the first)
        for key, text, data in (("0000000000000000", "0000000000000000", "d3e6f7f19d8d151d"),
                                ("ffffffffffffffff", "ffffffffffffffff", "fad8a121ab802d96"),
                                ("3000000000000000", "1000000000000001", "f64a2d45a7b1cb14"),
                                ("fedcba9876543210", "0123456789abcdef", "2af067e4e008c1a5"),
                                (b"tactest".hex(), b"0123456789abcdef".hex(), "e5712ccdd7169878d13085ad76d19488"),
                                (b"secret-key".hex(), b"0123456789abcdef".hex(), "fef328343013a3c31aa60002db174792")):
            with self.subTest(key=key, text=text):
                bf = Blowfish(bytes.fromhex(key))
                buf, n = bf.run(bf.lib.blowfish_enc, bytes.fromhex(text))
                self.assertEqual(ctypes.string_at(buf, n).hex(), data)
                buf, _ = bf.run(bf.lib.blowfish_dec, bytes.fromhex(data))
                self.assertEqual(ctypes.string_at(buf, n).hex(), text)


@unittest.skipUnless(LINUX, "unix datagrams of 64 KiB")
class BlowfishSizeLimit(DaemonTestCase):
    """mavistest through the remote module with blowfish: a request or a reply at the size limit stays in the buffers."""

    CONFIG = None

    def setUp(self):
        super().setUp()
        # not in the work directory or TMPDIR: a unix socket path has at most 107 bytes
        self.tmp = tempfile.mkdtemp(prefix="tactest-", dir="/tmp")
        self.addCleanup(shutil.rmtree, self.tmp)
        self.sock = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
        self.addCleanup(self.sock.close)
        self.sock.bind(os.path.join(self.tmp, "s"))
        self.sock.settimeout(10)

    def mavistest(self, name, options="", password=b"pw", timeout=1, tries=1):
        # each client has its own local address: without one, all bind the same abstract address
        cfg = self.scratch_file(name + ".cfg", f"""id = test {{
	mavis module = remote {{
		local address = "{self.tmp}/{name}"
		server {{ path = "{self.tmp}/s" {options} }}
		timeout = {timeout}
		tries = {tries}
	}}
}}
""")
        return subprocess.run([os.path.join(prefix(), "bin", "mavistest"), cfg, "test", "TACPLUS", "alice", password],
                              stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=60, env=sanitizer_env(), check=False)

    def assert_clean_exit(self, p, what):
        err = p.stderr.decode(errors="replace")
        report = [line for line in err.splitlines() if "Sanitizer" in line or "runtime error" in line]
        self.assertEqual((p.returncode, report), (0, []), f"{what}: {err[-2000:]}")

    def test_request_at_the_size_limit(self):
        """av_send() of a request text up to BUFSIZE_MAVIS - 2 bytes (65533), which blowfish_enc() pads."""
        sizes = []
        stop = threading.Event()

        # no reply: each mavistest run waits for its timeout of 1 s
        def serve():
            while not stop.is_set():
                try:
                    sizes.append(len(self.sock.recv(0x20000)))
                except TimeoutError:
                    continue

        self.sock.settimeout(0.2)
        t = threading.Thread(target=serve, daemon=True)
        t.start()
        self.addCleanup(t.join)
        self.addCleanup(stop.set)
        self.assert_clean_exit(self.mavistest("plain", password=b"x"), "plain request")
        overhead = sizes.pop() - 1
        # the TIMESTAMP holds the process ID, so the length of the text can change a little from run to run
        lengths = range(65520, 65540)
        with ThreadPoolExecutor(8) as pool:
            runs = list(pool.map(lambda n: self.mavistest(f"bf{n}", "blowfish key = tactest", b"x" * (n - overhead)),
                                 lengths))
        for n, p in zip(lengths, runs):
            with self.subTest(text=n):
                self.assert_clean_exit(p, f"text of about {n} bytes")
        # a text of 65528 to 65530 bytes fills the buffer of av_send() (65536 bytes); a longer one is not sent
        self.assertEqual(max(sizes), 0x10000)

    def test_request_that_is_not_sent_ends_at_once(self):
        """A request that av_send() cannot send ends at once: mavistest does not wait for a reply to it."""
        senders = {}
        stop = threading.Event()

        def serve():
            while not stop.is_set():
                try:
                    data, addr = self.sock.recvfrom(0x20000)
                    senders[addr] = len(data)
                except TimeoutError:
                    continue

        self.sock.settimeout(0.2)
        t = threading.Thread(target=serve, daemon=True)
        t.start()
        self.addCleanup(t.join)
        self.addCleanup(stop.set)
        self.assert_clean_exit(self.mavistest("plain", password=b"x"), "plain request")
        overhead = senders.pop(f"{self.tmp}/plain") - 1

        def run(n):
            start = time.monotonic()
            p = self.mavistest(f"bf{n}", "blowfish key = tactest", b"x" * (n - overhead), timeout=2, tries=2)
            return p, time.monotonic() - start

        # 65531 to 65533 bytes: the padded datagram does not fit; a longer text does not fit av_array_to_char()
        lengths = range(65531, 65541)
        with ThreadPoolExecutor(8) as pool:
            runs = dict(zip(lengths, pool.map(run, lengths)))
        unsent = [n for n in lengths if f"{self.tmp}/bf{n}" not in senders]
        self.assertGreaterEqual(len(unsent), 8, senders)
        for n in unsent:
            with self.subTest(text=n):
                p, seconds = runs[n]
                self.assert_clean_exit(p, f"text of about {n} bytes")
                self.assertLess(seconds, 2, f"text of about {n} bytes")

    def test_reply_at_the_size_limit(self):
        """av_recv() of a reply up to BUFSIZE_MAVIS - 1 bytes (65534), which blowfish_dec() decrypts."""
        for n in range(65520, 65541):
            with self.subTest(reply=n), ThreadPoolExecutor(1) as pool:
                run = pool.submit(self.mavistest, f"r{n}", "blowfish key = tactest")
                _, addr = self.sock.recvfrom(0x20000)
                self.sock.sendto(bytes(i % 255 + 1 for i in range(n)), addr)
                self.assert_clean_exit(run.result(), f"reply of {n} bytes")

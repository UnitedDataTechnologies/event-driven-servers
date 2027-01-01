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

"""Test harness for tac_plus-ng: daemon control, crash detectors, clients.

A test class derives from DaemonTestCase and sets CONFIG to the policy
body (see config.BASE for what surrounds it). The daemon is started once
per class; the crash detectors run after every test, so a crash is pinned
to the test that caused it. A test that needs a daemon of its own (a
configuration the tree under test may not parse, a reload) sets CONFIG =
None and calls self.start_daemon(body): the same detectors run when the
test ends.

Environment:
  TACTEST_PREFIX   install prefix of the daemon under test
  TACTEST_WORKDIR  where scratch directories go (default: system temp); no "$", '"' or "\\" in it
  TACTEST_KEEP     keep scratch directories even if the tests pass
  TACTEST_DEBUG    debug mask, passed as "-d <mask> -D"
"""

import fcntl
import functools
import os
import platform
import pwd
import re
import select
import shlex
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

from . import portspace

portspace.enter()   # before the first socket and the first thread of the run

from . import config, daemon, detect, dns, mavis_stub, radius, sample, tacacs, tls
from .daemon import (
    LINUX,
    LOOPBACK_NET,
    SUPPRESSIONS,
    Daemon,
    DaemonError,
    binary,
    cpu_bound,
    cpu_bound_connection,
    cpu_seconds,
    features,
    alive,
    ipv6_available,
    local_address,
    prefix,
    proc_stat,
    sanitizers,
)
from .mavis_stub import Stub
from .tacacs import Closed, Connection, Packet, ProtocolError

__all__ = ["GROUP_DB", "LINUX", "LOOPBACK_NET", "PARSE_ERROR_FIRST_LINE", "SOURCE", "SUPPRESSIONS", "Closed",
           "Connection", "Daemon", "DaemonError", "DaemonTestCase", "Packet", "ProtocolError", "Stub", "Syslog",
           "binary", "blocked_wchan", "concurrently", "config", "cpu_bound", "cpu_bound_connection", "cpu_seconds",
           "detect", "dns", "elf_imports", "epoll_missing", "features", "ipv6_available", "local_address", "mavis_stub",
           "needs_epoll", "needs_loopback_net", "needs_syslog", "needs_tcp_diag", "needs_udp_diag", "needs_unix_diag",
           "needs_wchan", "prefix", "radius", "run_in_namespace", "run_in_pid_namespace", "run_with_group_db", "sample",
           "sanitizers", "skip_without_namespace", "stop_in_epoll_wait", "syslog_outside", "system_user", "tacacs",
           "tls", "udp_diag_missing", "wchan", "wchan_missing"]

# top of the source tree: the samples, the RADIUS dictionary
SOURCE = daemon.TOP

# the first line of the default MAVIS_PARSE_ERROR message (config.c), which the authentication log shows
PARSE_ERROR_FIRST_LINE = "An error occurred while parsing your user profile. Please ask your TACACS+"

# for a test that binds a 127.0.0.0/8 address other than 127.0.0.1
needs_loopback_net = unittest.skipUnless(
    LOOPBACK_NET, "not all 127.0.0.0/8 addresses of the tests are local: on FreeBSD and OpenBSD,"
    " run tests/loopback-aliases as root")


def udp_diag_missing():
    """Why daemon.udp_sockets() gets no sockets here (CONFIG_INET_UDP_DIAG is optional on Linux), or None."""
    if sys.platform.startswith("freebsd"):
        return None
    if not LINUX:
        return "no way to list the UDP sockets of a port on %s" % sys.platform
    return daemon.sock_diag_missing(socket.IPPROTO_UDP)


def _skip_where(missing):
    """A decorator that skips a test method or a test class where missing() gives a reason.

    The probe runs when the test starts.
    """
    def decorate(test):
        def check(case):
            reason = missing()
            if reason:
                case.skipTest(reason)
        if isinstance(test, type):
            set_up = test.setUp

            def setUp(case):
                check(case)
                set_up(case)
            test.setUp = setUp
            return test

        @functools.wraps(test)
        def run(case, *args, **kw):
            check(case)
            return test(case, *args, **kw)
        return run
    return decorate


needs_udp_diag = _skip_where(udp_diag_missing)
# for a test that reads the receive queue of a TCP connection through daemon.sock_diag()
needs_tcp_diag = _skip_where(lambda: daemon.sock_diag_missing(socket.IPPROTO_TCP))


def wchan(pid):
    """The kernel function where pid waits, or "0"."""
    with open("/proc/%d/wchan" % pid) as f:
        return f.read()


def wchan_missing():
    """Why wchan() gives no function names here (no CONFIG_KALLSYMS, or no access to the symbols), or None."""
    if not LINUX:
        return "no /proc/<pid>/wchan on %s" % sys.platform
    with subprocess.Popen(["sleep", "60"]) as p:
        try:
            deadline = time.monotonic() + 5
            # "0" also while the process runs
            while (name := wchan(p.pid)) == "0" and time.monotonic() < deadline:
                select.select([], [], [], 0.02)
        except FileNotFoundError:
            return "no /proc/<pid>/wchan: the kernel needs CONFIG_KALLSYMS"
        except PermissionError as e:
            return "cannot read /proc/<pid>/wchan: %s" % e.strerror
        finally:
            p.kill()
    return None if name != "0" else "/proc/<pid>/wchan gives no function names: no access to the kernel symbols"


def blocked_wchan(statement):
    """The wchan of a Python process that waits in statement: the name differs between kernel builds (inlined
    functions)."""
    script = "import select, sys\nsys.stdout.write('ready\\n')\nsys.stdout.flush()\n%s\n" % statement
    with subprocess.Popen([sys.executable, "-c", script], stdout=subprocess.PIPE) as p:
        try:
            p.stdout.readline()
            deadline = time.monotonic() + 5
            names = []
            # the same name twice in interruptible sleep: the helper waits there, not in a page fault on its way
            while len(names) < 2 or names[-1] != names[-2] or names[-1] == "0":
                if time.monotonic() > deadline:
                    raise AssertionError("no wchan of a process in %s: %s" % (statement, names))
                name = wchan(p.pid)
                names.append(name if proc_stat(p.pid)[0] == "S" else "0")
                select.select([], [], [], 0.02)
            return names[-1]
        finally:
            p.kill()


def stop_in_epoll_wait(pid, timeout=5):
    """Wait until pid waits in epoll_wait(), then SIGSTOP it (Linux).

    A process that waits in epoll_wait() has an empty ready list, so the sockets that get ready after this come in
    the order they got ready. A wake-up by a timer only does not add sockets to the ready list.
    """
    name = blocked_wchan("select.epoll().poll()")
    deadline = time.monotonic() + timeout
    while not (proc_stat(pid)[0] == "S" and wchan(pid) == name):
        if time.monotonic() > deadline:
            raise AssertionError("process %d does not wait in epoll_wait() (%s): %s" % (pid, name, wchan(pid)))
        select.select([], [], [], 0.01)
    daemon.sigstop(pid)


# for a test that reads where a process waits through wchan()
needs_wchan = _skip_where(wchan_missing)
# for a test that reads Unix sockets through daemon.unix_socket()
needs_unix_diag = _skip_where(daemon.unix_diag_missing)


def elf_imports(path):
    """The names of the undefined symbols in the dynamic symbol table of the ELF file path."""
    with open(path, "rb") as f:
        data = f.read()
    if data[:4] != b"\x7fELF":
        return set()
    order = "<" if data[5] == 1 else ">"
    if data[4] == 2:    # ELF64; section header: name, type, flags, addr, offset, size, link, ...
        shoff, = struct.unpack_from(order + "Q", data, 0x28)
        shentsize, shnum = struct.unpack_from(order + "HH", data, 0x3A)
        header, sym, symsize, shndx = order + "IIQQQQII", order + "IBBH", 24, 3
    else:
        shoff, = struct.unpack_from(order + "I", data, 0x20)
        shentsize, shnum = struct.unpack_from(order + "HH", data, 0x2E)
        header, sym, symsize, shndx = order + "IIIIIIII", order + "IIIBBH", 16, 5
    sections = [struct.unpack_from(header, data, shoff + i * shentsize) for i in range(shnum)]
    names = set()
    for _, kind, _, _, offset, size, link, _ in sections:
        if kind != 11:      # SHT_DYNSYM
            continue
        strings = sections[link][4]
        for entry in range(offset, offset + size, symsize):
            fields = struct.unpack_from(sym, data, entry)
            if fields[0] and fields[shndx] == 0:    # SHN_UNDEF: an import
                start = strings + fields[0]
                names.add(data[start:data.index(b"\0", start)].decode("ascii", "replace"))
    return names


def epoll_missing():
    """Why the daemon has no epoll (IO_POLL_MECHANISM=4 would abort it), or None."""
    if not LINUX:
        return "epoll is Linux only"
    # the event loop is in libmavis; run-tests installs it in <prefix>/lib, as test_mavis_list.py expects
    files = [daemon.binary(), os.path.join(daemon.prefix(), "lib", "libmavis.so")]
    # an import: a sanitizer runtime in the binary defines epoll_wait() and has other names that end with it
    if any("epoll_wait" in elf_imports(path) for path in files):
        return None
    return "tac_plus-ng was built without epoll (configure --without-epoll)"


# for a test that sets IO_POLL_MECHANISM=4: epoll gives the ready sockets in the order they got ready
needs_epoll = _skip_where(epoll_missing)


# set in the namespace of run_with_group_db()
GROUP_DB = "TACTEST_GROUP_DB"
NSCD_DIRS = ("/var/run/nscd", "/run/nscd")     # the socket of nscd: glibc has the first path
UNSHARE = ["unshare", "--user", "--mount", "--map-root-user"]
# the test user keeps its uid, and the processes get the first pids of a new pid namespace; they end with unshare
UNSHARE_PID = ["unshare", "--user", "--map-current-user", "--pid", "--fork", "--kill-child", "--mount-proc"]
# set in the namespace of run_in_pid_namespace()
PID_NAMESPACE = "TACTEST_PID_NAMESPACE"


def skip_without_namespace(test, unshare=UNSHARE):
    """test skips where the namespaces of unshare cannot be made."""
    probe = subprocess.run(unshare + ["true"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           stdin=subprocess.DEVNULL, timeout=30, check=False)
    if probe.returncode:
        test.skipTest("%s fails here: %s" % (" ".join(unshare), probe.stdout.decode("utf-8", "replace").strip()))


def run_in_namespace(test, name, env, mount, pass_fds=(), unshare=UNSHARE, hide=()):
    """Run the test name ("module.Class" or "module.Class.test") in the namespaces of unshare, with env set.

    mount: (source, target) of a bind mount in the namespace, or None. hide: directories that an empty tmpfs covers in
    the namespace. The run must have one test, and that test must pass: a skip fails. test skips where no such
    namespace can be made.
    """
    skip_without_namespace(test, unshare)
    if name.startswith("__main__."):
        # "python test_x.py": the namespace imports the module by its name
        name = os.path.splitext(os.path.basename(sys.modules["__main__"].__file__))[0] + name[len("__main__"):]
    command = [sys.executable, "-m", "unittest", "-v", name]
    steps = ["mount --bind %s %s" % tuple(map(shlex.quote, mount))] if mount else []
    steps += ["mount -t tmpfs -o mode=0755 tactest %s" % shlex.quote(path) for path in hide]
    if steps:
        command = ["sh", "-c", " && ".join(steps) + ' && exec "$@"', "sh"] + command
    p = subprocess.run(unshare + command,
                       cwd=os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                       env={**os.environ, **env, "TACTEST_PREFIX": prefix()}, stdin=subprocess.DEVNULL,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120, check=False, pass_fds=pass_fds)
    out = p.stdout.decode("utf-8", "replace")
    test.assertEqual(p.returncode, 0, out)
    test.assertRegex(out, r"\nRan 1 test in [^\n]+\n\nOK\s*\Z", out)


def run_in_pid_namespace(test):
    """Outside the namespace: run test again in a new pid namespace, and give True."""
    if os.environ.get(PID_NAMESPACE):
        return False
    run_in_namespace(test, test.id(), {PID_NAMESPACE: "1"}, None, unshare=UNSHARE_PID)
    return True


def run_with_group_db(test, lines, name):
    """Run the test class name ("module.Class") in a user and mount namespace, with lines added to /etc/group.

    That class skips unless GROUP_DB is set. test skips where no such namespace can be made.
    """
    skip_without_namespace(test)
    tmp = tempfile.mkdtemp(prefix="tactest-group-")
    test.addCleanup(shutil.rmtree, tmp)
    db = os.path.join(tmp, "group")
    with open("/etc/group") as f, open(db, "w") as g:
        g.write(f.read() + lines)
    # glibc asks nscd first, and nscd answers from the /etc/group of the host
    nscd = sorted({os.path.realpath(path) for path in NSCD_DIRS if os.path.isdir(path)})
    run_in_namespace(test, name, {GROUP_DB: "1"}, (db, "/etc/group"), hide=nscd)


def system_user():
    """The user that runs the tests, if it has a passwd entry and its name fits into the configuration."""
    try:
        name = pwd.getpwuid(os.getuid()).pw_name
    except KeyError:
        return None
    return name if re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", name) else None


# set in the namespace where /dev/log is a socket of the test
SYSLOG = "TACTEST_SYSLOG"
# musl cuts a syslog message to 1024 bytes
needs_syslog = unittest.skipUnless(LINUX and platform.libc_ver()[0] == "glibc" and shutil.which("unshare")
                                   and os.path.exists("/dev/log"),
                                   "a user and mount namespace (Linux, unshare) with a /dev/log to mount on, glibc")


def syslog_outside(test):
    """Outside the namespace: run test again in one where /dev/log is a socket of the test, and give True.

    The namespace gets the socket as the descriptor in SYSLOG, and the bind mount on /dev/log.
    """
    if os.environ.get(SYSLOG):
        return False
    skip_without_namespace(test)
    # /tmp: the path of an AF_UNIX socket has at most 107 bytes
    tmp = tempfile.mkdtemp(prefix="tactest-syslog-", dir="/tmp")
    test.addCleanup(shutil.rmtree, tmp)
    path = os.path.join(tmp, "log")
    with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as log:
        log.bind(path)
        # not 0, 1 or 2: the namespace command sets those again
        fd = fcntl.fcntl(log.fileno(), fcntl.F_DUPFD, 3)
        try:
            run_in_namespace(test, test.id(), {SYSLOG: str(fd)}, (path, "/dev/log"), (fd,))
        finally:
            os.close(fd)
    return True


def concurrently(fn, items):
    """fn(item) for each item, up to 16 at the same time; the results in the order of the items.

    Each FAIL reply of an authentication waits 1 s (authfail_delay in packet.c): requests on their own connections
    wait at the same time.
    """
    with ThreadPoolExecutor(16) as pool:
        return list(pool.map(fn, items))


class Syslog:
    """In the namespace of syslog_outside(), before the daemon starts: the messages to /dev/log from now on.

    A thread reads them all the time into messages, except between pause() and resume().
    """

    def __init__(self, test):
        self.test = test
        self.sock = socket.socket(fileno=int(os.environ[SYSLOG]))
        self.messages = []
        self.reading = threading.Event()
        self.reading.set()
        self.paused = threading.Event()
        stop = threading.Event()
        reader = threading.Thread(target=self._read, args=(stop,))
        reader.start()
        test.addCleanup(self.sock.close)
        test.addCleanup(reader.join)
        test.addCleanup(stop.set)

    def _read(self, stop):
        poll = select.poll()
        poll.register(self.sock, select.POLLIN)
        while not stop.is_set():
            if not self.reading.is_set():
                self.paused.set()
                self.reading.wait(0.05)
            elif poll.poll(50):
                self.messages.append(self.sock.recv(1 << 16))

    def pause(self):
        """Stop the reading; then fill the queue of the socket, so that the next syslog() call waits.

        The reading resumes before the cleanups registered until now, for example the stop of a daemon.
        """
        self.test.addCleanup(self.resume)
        self.paused.clear()
        self.reading.clear()
        self.paused.wait()
        path = self.sock.getsockname()
        senders = []
        try:
            # a sender can queue only its send buffer: add senders until a new one cannot queue a message
            while True:
                s = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
                senders.append(s)
                s.setblocking(False)
                sent = 0
                try:
                    while True:
                        s.sendto(b"-", path)
                        sent += 1
                except BlockingIOError:
                    if not sent:
                        return
        finally:
            for s in senders:
                s.close()

    def resume(self):
        self.reading.set()


class TrackingResult:
    """Forward result events and remember whether they report a test failure."""

    def __init__(self, result):
        self.result = result
        self.failed = False
        # unittest runs subtests on their own only with a result that has addSubTest()
        if hasattr(result, "addSubTest"):
            self.addSubTest = self._add_sub_test

    def __getattr__(self, name):
        return getattr(self.result, name)

    def addError(self, test, err):
        self.failed = True
        self.result.addError(test, err)

    def addFailure(self, test, err):
        self.failed = True
        self.result.addFailure(test, err)

    def addUnexpectedSuccess(self, test):
        self.failed = True
        self.result.addUnexpectedSuccess(test)

    def _add_sub_test(self, test, subtest, err):
        if err is not None:
            self.failed = True
        self.result.addSubTest(test, subtest, err)


def program(name):
    """Decorator for a test that starts the daemon name, not the PROGRAM of its class; run-tests --program reads it."""
    if type(name) is not str or name not in daemon.PROGRAMS:
        raise ValueError(f"program({name!r}): not one of {daemon.PROGRAMS}")

    def mark(test):
        test.PROGRAM = name
        return test
    return mark


class DaemonTestCase(unittest.TestCase):
    """A test class with a daemon per class (CONFIG) or per test (start_daemon).

    The crash detectors run after every test and once more after the
    daemon was stopped. Scratch directories of failed tests are kept.
    """

    CONFIG = ""             # policy body; None: the tests start their own daemons
    ADDRESS = "127.0.0.1"
    SPAWND = ""
    TOP = ""
    UDP = False             # also listen for RADIUS over UDP
    UDP_OPTIONS = ""        # more options of that listener
    TEMPLATE = config.BASE  # what surrounds CONFIG; sample.template() makes one of a shipped sample
    KEY = config.KEY        # key of the TACACS+ clients
    LISTEN = None           # more listeners, {name: options}; see Daemon
    PROGRAM = "tac_plus-ng"     # or "tac_plus", with TEMPLATE = config.TAC_PLUS
    UNTERMINATED = ()       # logs of the class daemon whose format writes no line feed (Daemon unterminated)

    daemon = None
    _failed = False
    _last = None            # Baseline of the latest test on the class daemon

    @classmethod
    def setUpClass(cls):
        cls._failed = False
        cls._last = None
        if cls.CONFIG is None:
            return
        cls.daemon = Daemon(cls.CONFIG, name=cls.__name__, address=cls.ADDRESS, spawnd=cls.SPAWND, top=cls.TOP,
                            udp=cls.UDP, udp_options=cls.UDP_OPTIONS, listen=cls.LISTEN, program=cls.PROGRAM,
                            template=cls.TEMPLATE, key=cls.KEY, unterminated=cls.UNTERMINATED)
        start = detect.Position(cls.daemon)
        try:
            cls.daemon.start()
            cls._last = detect.Baseline(cls.daemon, since=start)   # it can fail: log_end() of a log
        except Exception:
            cls.daemon.stop(remove=False)
            print(f"\nkept {cls.daemon.tmp}", file=sys.stderr)
            raise

    @classmethod
    def tearDownClass(cls):
        if cls.daemon is None:
            return
        problems = cls.daemon.stop(remove=False)
        if cls._last is not None:
            problems += ["after the last test: " + p for p in cls._last.shutdown()]
        if cls._failed or problems:
            print(f"\nkept {cls.daemon.tmp}", file=sys.stderr)
        else:
            cls.daemon.remove()
        cls.daemon = None
        if problems:
            raise AssertionError("teardown: " + "; ".join(problems))

    def run(self, result=None):
        self._scratch = []
        self._files = None
        if result is None:
            result = super().run()
            failed = not result.wasSuccessful()
        else:
            tracked = TrackingResult(result)
            super().run(tracked)
            failed = tracked.failed
        if failed:
            type(self)._failed = True
        for d in self._scratch:
            if failed:
                print(f"\nkept {d.tmp}", file=sys.stderr)
            else:
                d.remove()
        if self._files:
            if failed:
                print(f"\nkept {self._files}", file=sys.stderr)
            elif not os.environ.get("TACTEST_KEEP"):
                shutil.rmtree(self._files, ignore_errors=True)
        return result

    def scratch_file(self, name, text, mode=None):
        """Write a file for the configuration of a daemon of this test; it is removed after the daemons stopped.

        A worker reads the configuration when it starts, which can be long after start_daemon() returned.
        A new file with its mode replaces the old one, so a reader of the old file never sees it truncated,
        half written or without its mode.
        """
        if self._files is None:
            self._files = daemon.scratch_dir(self.id().split(".")[-1] + "-files")
        path = os.path.join(self._files, name)
        with open(path + ".new", "w") as f:
            f.write(text)
        if mode is not None:
            os.chmod(path + ".new", mode)
        os.replace(path + ".new", path)
        return path

    def setUp(self):
        if self.daemon is not None:
            self.rebaseline()
            # registered first, so it runs last: after every connection is closed
            self.addCleanup(self._check_daemon)

    def _check_daemon(self):
        problems = self.baseline.check()
        if problems:
            self.fail("daemon problems after the test:\n" + "\n".join(problems))

    def rebaseline(self):
        """Call after a deliberate change of the process set (reload, kill)."""
        self.baseline = detect.Baseline(self.daemon, since=type(self)._last)
        type(self)._last = self.baseline

    def start_daemon(self, body="", check=True, sockets=True, **kw):
        """Start a daemon for this test only; stopped and checked when the test ends.

        check=False skips the crash detectors (a test that breaks the
        daemon on purpose); leftover processes still fail the test.
        sockets=False skips only the TCP socket count (workers that are not dumpable).
        Keyword arguments go to Daemon.
        """
        kw.setdefault("name", self.id().split(".")[-1])
        kw.setdefault("program", self.PROGRAM)
        kw.setdefault("template", self.TEMPLATE)
        d = Daemon(body, **kw)
        d.baseline = None
        self._scratch.append(d)
        self.addCleanup(self._finish_daemon, d, check)
        start = detect.Position(d)
        d.start()
        if check:
            d.baseline = detect.Baseline(d, since=start, sockets=sockets)
        return d

    def _finish_daemon(self, d, check):
        base = d.baseline if check else None
        problems = base.check() if base else []
        problems += d.stop(remove=False)
        if base:
            problems += ["after stop: " + p for p in base.shutdown()]
        if problems:
            self.fail("daemon problems after the test:\n" + "\n".join(problems))

    def connect(self, daemon=None, **kw):
        c = (daemon or self.daemon).connect(**kw)
        self.addCleanup(c.close)
        return c

    def assertRejected(self, daemon=None, request=None, msg="the daemon kept the connection open", **kw):
        """A new connection (and request, a Packet) ends without a reply.

        reject_conn() resets a connection at accept, before the client sends:
        the reset can arrive before connect() or send() returns.
        """
        try:
            c = self.connect(daemon=daemon, **kw)
            if request is not None:
                c.send(request)
        except (ConnectionResetError, BrokenPipeError):
            return
        self.assertTrue(c.closed(), msg)

    def radius(self, secret, daemon=None, **kw):
        c = (daemon or self.daemon).radius(secret, **kw)
        self.addCleanup(c.close)
        return c

    def poll_with_select(self):
        """Daemons of this test use select(), which gives the ready descriptors in the order of their numbers."""
        previous = os.environ.get("IO_POLL_MECHANISM")
        os.environ["IO_POLL_MECHANISM"] = "16"
        if previous is None:
            self.addCleanup(os.environ.pop, "IO_POLL_MECHANISM")
        else:
            self.addCleanup(os.environ.__setitem__, "IO_POLL_MECHANISM", previous)

    def stop_in_select(self, pid, timeout=10.0):
        """SIGSTOP the worker while it sleeps in select(), and wait until it is stopped.

        A worker that waits for a reply (or for nothing) sleeps only in select(), so the timers that are due ran before.
        A datagram that comes before the stop can end select() with a result, and the worker reads it then.
        """
        deadline = time.monotonic() + timeout
        while proc_stat(pid)[0] != "S":
            if time.monotonic() >= deadline:
                self.fail("worker %d not in select() after %.0f s" % (pid, timeout))
            select.select([], [], [], 0.01)
        os.kill(pid, signal.SIGSTOP)
        self.addCleanup(lambda: alive(pid) and os.kill(pid, signal.SIGCONT))
        while proc_stat(pid)[0] != "T":
            if time.monotonic() >= deadline:
                self.fail("worker %d did not stop after %.0f s" % (pid, timeout))
            select.select([], [], [], 0.01)

    def wait_log(self, name, text, timeout=5.0, daemon=None, whole_lines=True):
        """Daemon.wait_log() on what the test itself caused: from log_offset() at its start."""
        d = daemon or self.daemon
        base = d.baseline if daemon is not None else self.baseline
        return d.wait_log(name, text, timeout, offset=base.logs.get(name, 0) if base else 0, whole_lines=whole_lines)

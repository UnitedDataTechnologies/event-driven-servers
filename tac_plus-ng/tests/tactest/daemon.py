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

"""Run tac_plus-ng (or the older tac_plus) under spawnd, the way users run it.

One Daemon = one master process with its own scratch directory, config and
port. Workers are found through /proc (Linux) because they leave the
master's process group with setsid(), so killpg() can't reach them.
"""

import contextlib
import ctypes
import errno
import fcntl
import functools
import glob
import os
import re
import resource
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
import uuid

from . import config, portspace, radius
from .tacacs import Closed, Connection, ProtocolError

EX_TEMPFAIL = 75        # spawnd at its start: a listener without "bind retry delay" did not bind
READY_TIMEOUT = 30.0
STOP_TIMEOUT = 5.0
# cpu_bound_connection(): a long wait for a reply, and a bound for the CPU time of the daemon in its place
REPLY_TIMEOUT = 60.0
CPU_BUDGET = 5.0

HERE = os.path.dirname(os.path.abspath(__file__))
TESTS = os.path.dirname(HERE)
TOP = os.path.dirname(os.path.dirname(TESTS))

LINUX = os.path.isdir("/proc/self/task")
# the machine for the 64-bit system call numbers in the tests; None in a 32-bit Python, which uses another table
SYSCALL_MACHINE = os.uname().machine if ctypes.sizeof(ctypes.c_void_p) == 8 else None


def line_end(path, timeout=5.0):
    """The size of file path (0 if it does not exist) once it ends with a line feed: an offset for the lines that come
    after it. A writer can still be in the middle of a line when the size is read."""
    deadline = time.monotonic() + timeout
    while True:
        try:
            with open(path, "rb") as f:
                data = f.read()
        except FileNotFoundError:
            return 0
        if data.endswith(b"\n") or not data:
            return len(data)
        if time.monotonic() > deadline:
            raise AssertionError("%s ends inside a line after %.0f s: %r" % (path, timeout, data[-200:]))
        select.select([], [], [], 0.02)


def complete_lines(text):
    """The lines of text that end with a line feed: a writer can still be in the middle of the last line."""
    return text[:text.rfind("\n") + 1]


class DaemonError(Exception):
    pass


def build_os():
    """build/<OS> directory name, computed like GNUmakefile does."""
    u = os.uname()
    release = u.release
    if "(" in release:
        release = release[:release.index("(")] + release[release.index(")") + 1:]

    def norm(s):
        return s.lower().replace("/", "-").replace(" ", "-")
    return "%s-%s-%s" % (norm(u.sysname), norm(release), norm(u.machine))


def prefix():
    p = os.environ.get("TACTEST_PREFIX")
    if not p:
        p = os.path.join(TOP, "build", build_os(), "tests-prefix")
    return os.path.abspath(p)


def binary(program="tac_plus-ng"):
    path = os.path.join(prefix(), "sbin", program)
    if not os.access(path, os.X_OK):
        raise DaemonError("%s not found; run tac_plus-ng/tests/run-tests or set TACTEST_PREFIX" % path)
    return path


# the daemons of run-tests --program; conftest.py gives each phase of a test a file of the daemons that it starts
PROGRAMS = ("tac_plus", "tac_plus-ng")
STARTS = "TACTEST_STARTS"       # the file, for the Python processes that the test starts
_starts = os.environ.get(STARTS)    # the file, for this process: a test can change os.environ
_probe = threading.local()      # set while features() runs a daemon only to read its build options


def record_starts(path):
    """From now on, write the daemons that a process start runs to path; None: stop."""
    global _starts
    _starts = path
    if path is None:
        os.environ.pop(STARTS, None)
    else:
        os.environ[STARTS] = path


def program_name(path):
    """The one of PROGRAMS that the executable file path is: the last such name on its chain of links; or None."""
    names = [os.path.basename(path)]
    try:
        for _ in range(40):
            if not os.path.islink(path):
                break
            path = os.path.join(os.path.dirname(path), os.readlink(path))
            names.append(os.path.basename(path))
        names.append(os.path.basename(os.path.realpath(path)))
    except OSError:     # the start can still work, e.g. relative to a removed working directory
        pass
    found = [name for name in names if name in PROGRAMS]
    return found[-1] if found else None


def program_of_executable(executable, cwd):
    """The one of PROGRAMS that a process start runs by a path, or None; the tests do not start a daemon by its name."""
    if isinstance(executable, int):     # os.execve() of a file descriptor
        executable = f"/proc/self/fd/{executable}"
    executable = os.fsdecode(executable)
    if os.sep not in executable:
        return None
    if cwd is not None:
        executable = os.path.join(os.fsdecode(cwd), executable)
    if not (os.path.isfile(executable) and os.access(executable, os.X_OK)):
        return None
    return program_name(executable)


def record_start(event, args):
    """Audit hook: write the daemon that a new process runs to the file of record_starts()."""
    if not _starts or getattr(_probe, "active", False):
        return
    if event == "subprocess.Popen":     # executable, args, cwd, env
        program = program_of_executable(args[0], args[2])
    elif event in ("os.exec", "os.posix_spawn"):    # path, argv, env; os.execvp() gives each path of its search
        program = program_of_executable(args[0], None)
    else:
        return
    if program is not None:
        with open(_starts, "a") as f:
            f.write(program + "\n")


sys.addaudithook(record_start)


SUPPRESSIONS = os.path.join(TESTS, "ubsan.supp")
# descendants() leaves out llvm-symbolizer: a sanitizer runtime starts it as a child of a process that matches a
# suppression or writes a report, and it lives as long as that process. The name is the same for llvm-symbolizer-<N>.
SYMBOLIZER = "llvm-symbolizer"


def symbolizer():
    """llvm-symbolizer for the stack traces of sanitizer reports.

    With the "clang" package alone, Ubuntu has it only as
    /usr/lib/llvm-<N>/bin/llvm-symbolizer, not on PATH; take the newest.
    """
    found = shutil.which("llvm-symbolizer")
    if found:
        return found
    candidates = glob.glob("/usr/lib/llvm-*/bin/llvm-symbolizer")
    candidates.sort(key=lambda p: int(re.search(r"llvm-(\d+)", p).group(1)))
    return candidates[-1] if candidates else None


def _quote(path):
    """A path as a sanitizer option value: the option parser splits at blanks."""
    return '"%s"' % path


def sanitizer_env(tmp=None, suppressions=SUPPRESSIONS):
    """Sanitizer runtime options; harmless for a binary built without them.

    allow_user_segv_handler=0: the daemon's own SIGSEGV handler would
    otherwise swallow the signal and ASan would print no report.
    detect_leaks=0: configuration pools live until the process exits, so
    LeakSanitizer reports them at every exit; leaks are a separate topic.
    report_error_type=1: the UBSan summary names the kind of error.

    ASAN_OPTIONS and UBSAN_OPTIONS from the environment come after these
    defaults, so they add to them and win where they set the same option.
    Only log_path is forced: reports go to files in tmp if given (the
    crash detectors read them there), else to stderr.
    """
    env = dict(os.environ)
    asan = ["allow_user_segv_handler=0", "detect_leaks=0", "abort_on_error=0"]
    ubsan = ["halt_on_error=1", "print_stacktrace=1", "report_error_type=1"]
    if suppressions:
        ubsan.append("suppressions=" + _quote(suppressions))
    path = symbolizer()
    if path:
        asan.append("external_symbolizer_path=" + _quote(path))
        ubsan.append("external_symbolizer_path=" + _quote(path))
    for options, name in ((asan, "ASAN_OPTIONS"), (ubsan, "UBSAN_OPTIONS")):
        if env.get(name):
            options.append(env[name])
    if tmp:
        asan.append("log_path=" + _quote(os.path.join(tmp, "asan")))
        ubsan.append("log_path=" + _quote(os.path.join(tmp, "ubsan")))
    else:
        asan.append("log_path=stderr")
        ubsan.append("log_path=stderr")
    env["ASAN_OPTIONS"] = ":".join(asan)
    env["UBSAN_OPTIONS"] = ":".join(ubsan)
    return env


_sanitizers = {}


def sanitizers(name):
    """{"address", "undefined"} as far as name was built with them: a program in sbin, or a path in the prefix such as "lib/libmavis.so"."""
    path = os.path.join(prefix(), name) if "/" in name else binary(name)
    if path not in _sanitizers:
        with open(path, "rb") as f:
            data = f.read()
        found = set()
        if b"__asan_init" in data:
            found.add("address")
        if b"__ubsan_handle_" in data:
            found.add("undefined")
        _sanitizers[path] = found
    return _sanitizers[path]


def scratch_dir(name):
    base = os.environ.get("TACTEST_WORKDIR")
    top = os.path.abspath(base or tempfile.gettempdir())
    path = os.path.join(top, name)
    # string.Template reads "$" in the test bodies that hold scratch paths; config.BASE puts $tmp into configuration
    # strings without escapes, so the directory of all scratch paths must not have a '"' or a "\\"
    if "$" in path or any(c in top for c in '"\\'):
        raise DaemonError('a scratch directory path must not contain "$", and its directory no \'"\' or "\\": %s'
                          % path)
    if base:
        os.makedirs(base, exist_ok=True)
    return tempfile.mkdtemp(prefix="tactest-%s-" % name, dir=base or None)


# --- ports -------------------------------------------------------------------

@functools.cache
def candidate_ports():
    """The port numbers of the run, in the order in which the run counter gives them (portspace.RANGES)."""
    text = os.environ.get(portspace.RANGES)
    if not text:
        raise DaemonError("%s is unset (%s)" % (portspace.RANGES, portspace.describe()))
    return tuple(port for part in text.split(",") for first, last in [map(int, part.split("-"))]
                 for port in range(first, last + 1))


class PortCounter:
    """Gives each port number of the run at most once: the size of the run's counter file is the next index."""

    def take(self, address, kind):
        ports = candidate_ports()
        family = socket.AF_INET6 if ":" in address else socket.AF_INET
        while True:
            index = self.next_index()
            if index >= len(ports):
                raise DaemonError("the run took all %d port numbers (%s)" % (len(ports), portspace.describe()))
            with socket.socket(family, kind) as s:
                try:
                    s.bind((address, ports[index]))
                except OSError as e:    # host mode: a service of the host has it
                    if e.errno not in (errno.EADDRINUSE, errno.EACCES):
                        raise
                    continue
            return ports[index]

    @staticmethod
    def next_index():
        path = os.environ.get(portspace.COUNTER)
        if not path:
            raise DaemonError("%s is unset (%s)" % (portspace.COUNTER, portspace.describe()))
        fd = os.open(path, os.O_WRONLY | os.O_APPEND)     # no O_CREAT: a new file would give the numbers again
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            index = os.fstat(fd).st_size
            os.write(fd, b".")
        finally:
            os.close(fd)
        return index


_counter = PortCounter()


def free_port(address):
    return _counter.take(address, socket.SOCK_STREAM)


def free_udp_port(address):
    return _counter.take(address, socket.SOCK_DGRAM)


def bind_shared(sock, address, port=0, options=(socket.SO_REUSEADDR,)):
    """Bind sock to (address, port) with the SOL_SOCKET options that let more sockets bind the port.

    Port 0 gets the options after bind(): with them set, Linux can give the port of another such socket.
    """
    def share():
        for option in options:
            sock.setsockopt(socket.SOL_SOCKET, option, 1)
    if port:
        share()
    sock.bind((address, port))
    if not port:
        share()


_features = {}


# parses only in a build with TLS PSK (not OPENSSL_NO_PSK)
PSK_PROBE = "id = spawnd {\n\tlisten { port = 49 }\n}\nid = tac_plus-ng {\n\ttls psk = yes\n}\n"


def features_from_output(out):
    """The feature set of a "tac_plus-ng -v" line: {"openssl", "openssl3", "dtls1.3", "dtls-cookie", "libressl", "ares", "crypto"}.

    "openssl" also covers LibreSSL builds: both print /OpenSSL or /LibreSSL
    after the version, and the EAP/TLS code is built against either.
    "openssl3": OpenSSL 3 or later (providers and property queries).
    "dtls1.3": OpenSSL 4.1 or later, the first version with DTLS 1.3.
    "dtls-cookie": the cookie exchange of a new DTLS client (DTLSv1_listen()), which BoringSSL does not have.
    "libressl": a LibreSSL build, without SSL_CTX_set_client_hello_cb().
    "crypto": WITH_CRYPTO (MS-CHAP, MS-MPPE keys); a build with SSL can omit it.
    "curl": WITH_CURL, URLs as configuration file names.
    """
    found = set()
    if "/PCRE2" in out:
        found.add("pcre2")
    if "/OpenSSL" in out or "/LibreSSL" in out:
        found.add("openssl")
        m = re.search(r"/OpenSSL (\d+)\.(\d+)", out)
        if m and int(m.group(1)) >= 3:
            found.add("openssl3")
        if m and (int(m.group(1)), int(m.group(2))) >= (4, 1):
            found.add("dtls1.3")
        if "/LibreSSL" in out:
            found.add("libressl")
        if "BoringSSL" not in out:
            found.add("dtls-cookie")
    if "/ARES" in out:
        found.add("ares")
    if "/CRYPTO" in out:
        found.add("crypto")
    if "/CURL" in out:
        found.add("curl")
    return found


def features(program="tac_plus-ng"):
    """What the daemon binary was built with: features_from_output() of "<program> -v", and "psk" for tac_plus-ng.

    "openssl" also means TLS;
    "openssl3": OpenSSL 3 or later (providers and property queries);
    "dtls1.3": OpenSSL 4.1 or later, the first version with DTLS 1.3;
    "dtls-cookie": the DTLS cookie exchange (DTLSv1_listen()), not in a BoringSSL build;
    "libressl": LibreSSL, without SSL_CTX_set_client_hello_cb();
    "psk" (TLS PSK) comes from a parse of PSK_PROBE;
    "ares" (c-ares) means the DNS code (WITH_DNS); "crypto" means MS-CHAP and
    MS-MPPE keys (WITH_CRYPTO); "curl" means URLs as file names (WITH_CURL).
    "configure --minimum" leaves them out.
    """
    path = binary(program)
    if path not in _features:
        _probe.active = True
        try:
            out = subprocess.run([path, "-v"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 env=sanitizer_env()).stdout.decode("utf-8", "replace")
            found = features_from_output(out)
            if program == "tac_plus-ng" and "openssl" in found and _psk_probe():
                found.add("psk")
        finally:
            _probe.active = False
        _features[path] = found
    return _features[path]


def _psk_probe():
    """True if PSK_PROBE parses, False for the parse error of a build without TLS PSK; DaemonError for other answers."""
    with tempfile.TemporaryDirectory() as tmp:
        cfg = os.path.join(tmp, "probe.cfg")
        with open(cfg, "w") as f:
            f.write(PSK_PROBE)
        code, out = parse_only(cfg)
    if code == 0:
        return True
    if code == 78 and "but got 'psk'" in out:
        return False
    raise DaemonError("PSK probe: tac_plus-ng -P exited with %d:\n%s" % (code, out))


def without_comments(text):
    """Configuration text with '#' comments removed, for scanning directives.

    The parser has its own comment handling; this is only for the harness's
    checks, so a commented-out directive cannot look active. A '#' inside a
    quoted value is stripped too, which is harmless for a directive scan.
    """
    return re.sub(r"(?m)#.*$", "", text)


def single_process_in(text):
    """True if the last "single process =" assignment enables it.

    spawnd uses the last assignment. parse_bool() accepts yes, permit and
    true (also as a quoted keyword); no, deny and false disable it. The
    parser treats braces as separate tokens, so "single process = yes}"
    is the same assignment as "single process = yes". Only an assignment
    counts: a bare "single process" is a parse error.
    """
    tokens = re.findall(r'"[^"]*"|[{}]|=|[^\s{}=]+', without_comments(text))
    value = None
    for i in range(len(tokens) - 3):
        if tokens[i] == "single" and tokens[i + 1] == "process" and tokens[i + 2] == "=":
            value = tokens[i + 3]
    if value is None:
        return False
    value = value.strip().strip('"').lower()
    return value in ("yes", "permit", "true")


def parse_only(path, cwd=None, timeout=30, program="tac_plus-ng", options=(), preexec_fn=None):
    """program -P path: (exit code, output); a negative code is the signal that killed the parser.

    Since #264 "-P" turns a parser killed by signal n into exit code 128 + n
    (mavis/spawnd_main.c), so a crashing configuration no longer hides behind
    exit code 0; map it back to the -n this returns for a signal.
    options go before "-P", e.g. ("-d", "1", "-D") for the messages of ssl_init().
    preexec_fn runs in the child before the exec, e.g. to set a resource limit.
    """
    code, out = run_marked([binary(program)] + list(options) + ["-P", path], timeout, sanitizer_env(),
                           stderr=subprocess.STDOUT, cwd=cwd, preexec_fn=preexec_fn)
    out = out.decode("utf-8", "replace")
    if code >= 128:
        return 128 - code, out
    return code, out


MARK = "TACTEST_MARK"   # in the environment of the processes of run_marked(), also of those that they fork


def marked_env(env):
    """(env with a new mark, the mark) for the processes that end_marked() ends."""
    mark = uuid.uuid4().hex
    return {**env, MARK: mark}, mark


def end_marked(proc, mark):
    """SIGKILL proc and its descendants, and each process with mark in its environment (Linux: also after the end of
    its parent). The descendants: also those whose environment cannot be read (not dumpable, or just after execve())."""
    if proc.returncode is None:
        tree, todo = [], [proc.pid] if LINUX else []
        while todo:
            found = list(children(todo.pop()))
            tree += found
            todo += found
        for pid in [proc.pid] + tree:
            with contextlib.suppress(ProcessLookupError):
                os.kill(pid, signal.SIGKILL)
    if not LINUX:
        return
    entry = ("%s=%s" % (MARK, mark)).encode()
    found, deadline = True, time.monotonic() + STOP_TIMEOUT
    while found:    # a process that a found one forked before its end comes in the next pass
        if time.monotonic() > deadline:
            raise DaemonError("a process with %s=%s did not end after SIGKILL" % (MARK, mark))
        found = False
        for name in filter(str.isdigit, os.listdir("/proc")):
            try:
                with open("/proc/%s/environ" % name, "rb") as f:
                    if entry not in f.read().split(b"\0"):
                        continue
            except OSError:     # gone, a zombie, or a process of another user
                continue
            with contextlib.suppress(ProcessLookupError):
                os.kill(int(name), signal.SIGKILL)
                found = True
        if found:
            time.sleep(0.01)


def run_marked(argv, timeout, env, preexec_fn=None, **kw):
    """(exit code, stdout) of argv; SIGKILL ends all its processes on each path that can leave one behind.

    "-P" forks the parser: a kill of the parent only left a parser that did not end. The processes stay in the
    process group of the caller, which timeout(1) of run-tests ends. The CPU time limit ends a parse that loops,
    also after an end of the caller without its cleanup. kw: more arguments for subprocess.Popen().
    """
    env, mark = marked_env(env)

    def setup():
        hard = resource.getrlimit(resource.RLIMIT_CPU)[1]
        limit = int(timeout) + 1 if hard == resource.RLIM_INFINITY else min(int(timeout) + 1, hard)
        resource.setrlimit(resource.RLIMIT_CPU, (limit, limit))    # at the hard limit: SIGKILL, not SIGXCPU
        if preexec_fn is not None:
            preexec_fn()
    with subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, env=env, preexec_fn=setup,
                          **kw) as p:
        try:
            out, _ = p.communicate(timeout=timeout)
        except BaseException:
            end_marked(p, mark)
            raise
        if p.returncode < 0:    # the parent ended by a signal: a process that it forked can still run
            end_marked(p, mark)
    return p.returncode, out


def ipv6_available():
    try:
        with socket.socket(socket.AF_INET6, socket.SOCK_STREAM) as s:
            s.bind(("::1", 0))
        return True
    except OSError:
        return False


def local_address(addr):
    """True if a socket can bind addr: on the BSDs, tests/loopback-aliases adds the 127.0.0.0/8 addresses."""
    try:
        with socket.socket(socket.AF_INET6 if ":" in addr else socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.bind((addr, 0))
        return True
    except OSError:
        return False


def loopback_addresses():
    """The addresses that tests/loopback-aliases adds: 127.0.0.2-254 and each other 127.x address of the tests."""
    p = subprocess.run(["sh", os.path.join(TESTS, "loopback-aliases"), "--list"], stdout=subprocess.PIPE,
                       stdin=subprocess.DEVNULL, check=True, universal_newlines=True)
    return p.stdout.split()


# all of 127.0.0.0/8 is local on Linux; elsewhere only after tests/loopback-aliases
LOOPBACK_NET = all(local_address(a) for a in loopback_addresses())


# --- /proc ------------------------------------------------------------------

def stat_fields(pid):
    """The fields of /proc/<pid>/stat after the name (the state is fields[0]), or None if the process is gone."""
    try:
        with open("/proc/%d/stat" % pid) as f:
            data = f.read()
    except OSError:
        return None
    return data[data.rindex(")") + 2:].split()


def proc_stat(pid):
    """(state, ppid, starttime, session id) or None if the process is gone."""
    fields = stat_fields(pid)
    if fields is None:
        return None
    return fields[0], int(fields[1]), int(fields[19]), int(fields[3])


def proc_name(pid):
    """The name of the program of pid (comm in /proc/<pid>/stat, 15 characters at most), or None if pid is gone."""
    try:
        with open("/proc/%d/stat" % pid) as f:
            data = f.read()
    except OSError:
        return None
    return data[data.index("(") + 1:data.rindex(")")]


PF_EXITING = 0x4    # include/linux/sched.h
PF_FORKNOEXEC = 0x40


def exiting(pid, starttime=None):
    """True if pid is gone, a zombie, has started to exit (PF_EXITING in /proc/<pid>/stat), or has not this starttime.

    Root owns the /proc files of a process past exit_mm() (task_dump_owner()): the open of a 0400 file gets EACCES.
    """
    fields = stat_fields(pid)
    if fields is None:
        return True
    return (fields[0] in ("Z", "X") or int(fields[6]) & PF_EXITING != 0
            or starttime is not None and int(fields[19]) != starttime)


def forked(pid):
    """True while pid has not called execve() since its fork() (PF_FORKNOEXEC): its /proc files show its parent.

    execve() clears it after the new memory map: a later read gives the new image, or b"" before create_elf_tables().
    """
    fields = stat_fields(pid)
    return fields is not None and int(fields[6]) & PF_FORKNOEXEC != 0


def process_title(pid):
    """The process title (/proc/<pid>/cmdline): b"" after the end of the process, and before its execve() (forked())."""
    if forked(pid):     # a worker before its execve() shows the title of spawnd
        return b""
    try:
        with open("/proc/%d/cmdline" % pid, "rb") as f:
            return f.read()
    except (FileNotFoundError, ProcessLookupError):    # ProcessLookupError: reaped after the open()
        return b""


def sigstop(pid, timeout=5):
    """SIGSTOP pid and wait until it is stopped (Linux). If it does not stop in time, it gets SIGCONT."""
    os.kill(pid, signal.SIGSTOP)
    deadline = time.monotonic() + timeout
    while (proc_stat(pid) or ("gone",))[0] != "T":
        if time.monotonic() > deadline:
            state = proc_stat(pid)
            with contextlib.suppress(ProcessLookupError):
                os.kill(pid, signal.SIGCONT)
            raise AssertionError("process %d did not stop: %s" % (pid, state))
        select.select([], [], [], 0.02)


def signal_masks(pid):
    """ShdPnd (the signals that wait for the process), SigBlk (blocked), SigIgn (ignored) and SigCgt (caught) of pid,
    as bit masks."""
    with open("/proc/%d/status" % pid) as f:
        fields = (line.split() for line in f if line.startswith(("ShdPnd:", "SigBlk:", "SigIgn:", "SigCgt:")))
        return {name.rstrip(":"): int(mask, 16) for name, mask in fields}


def catches_sigterm(pid):
    """True once pid has a SIGTERM handler; False also when pid is gone."""
    try:
        return bool(signal_masks(pid)["SigCgt"] & (1 << (signal.SIGTERM - 1)))
    except OSError:
        return False


def blocked_syscall(statement):
    """The number of the system call in which a Python process waits in statement (Linux)."""
    script = "import select, sys\nsys.stdout.write('ready\\n')\nsys.stdout.flush()\n%s\n" % statement
    with subprocess.Popen([sys.executable, "-c", script], stdout=subprocess.PIPE) as p:
        try:
            deadline = time.monotonic() + 5
            if not select.select([p.stdout], [], [], 5)[0]:
                raise AssertionError("the helper for %s did not start within 5 s" % statement)
            p.stdout.readline()
            numbers = []
            # the same number twice in interruptible sleep: the helper waits there, not in a page fault on its way
            while len(numbers) < 2 or numbers[-1] != numbers[-2] or numbers[-1] is None:
                if time.monotonic() > deadline:
                    raise AssertionError("no system call of a process in %s: %s" % (statement, numbers))
                number = waiting_syscall(p.pid)
                numbers.append(number if proc_stat(p.pid)[0] == "S" else None)
                select.select([], [], [], 0.02)
            return numbers[-1]
        finally:
            p.kill()


def waiting_syscall(pid):
    """The number of the system call of pid from /proc/<pid>/syscall, or None while pid runs or is gone."""
    try:
        with open("/proc/%d/syscall" % pid) as f:
            field = f.read().split(" ", 1)[0]
    except (FileNotFoundError, ProcessLookupError):
        if not os.path.exists("/proc/self/syscall"):
            raise RuntimeError("no /proc/<pid>/syscall: the kernel needs CONFIG_HAVE_ARCH_TRACEHOOK") from None
        return None
    return int(field) if field.lstrip("-").isdigit() else None


@functools.cache
def event_loop_waits():
    """The system calls in which the event loop of the daemon waits: epoll_wait(), poll() and select() of the C
    library, as their numbers differ between architectures and C libraries (Linux). None where the host denies the
    read of /proc/<pid>/syscall of a child (kernel.yama.ptrace_scope 2 or 3): then there is no such check."""
    try:
        return frozenset(blocked_syscall(s) for s in ("select.epoll().poll()", "select.poll().poll()",
                                                      "select.select([], [], [])"))
    except PermissionError:
        return None


def in_event_loop(pid):
    """True while pid waits in the event loop: its start is over, and the first poll found no failed watch (Linux).

    A failed watch makes the next poll use the timeout 0, so the process does not sleep there. Also True where
    event_loop_waits() is None.
    """
    waits = event_loop_waits()
    if waits is None:
        return True
    first = waiting_syscall(pid)
    return (first in waits and (proc_stat(pid) or ("gone",))[0] == "S" and waiting_syscall(pid) == first)


def all_processes():
    out = {}
    for name in os.listdir("/proc"):
        if name.isdigit():
            st = proc_stat(int(name))
            if st:
                out[int(name)] = st
    return out


# a kernel without CONFIG_PROC_CHILDREN has no children files: then children() reads the stat file of every process
PROC_CHILDREN = LINUX and os.path.exists("/proc/%d/task/%d/children" % (os.getpid(), os.getpid()))


def children(pid, procs=None):
    """{pid: proc_stat()} of the children of pid that are not gone (Linux); procs: an all_processes() to use for it."""
    if PROC_CHILDREN:
        found = children_files(pid)
        if found is not None:
            return found
    return {p: st for p, st in (all_processes() if procs is None else procs).items() if st[1] == pid}


def children_files(pid):
    """children() from the children file of each thread of pid; None if a file cannot be read or a child or thread exited.

    The files are reliable only while no child and no thread of pid exits (proc_tid_children(5)).
    """
    pids = []
    try:
        tasks = os.listdir("/proc/%d/task" % pid)
        for tid in tasks:
            with open("/proc/%d/task/%s/children" % (pid, tid)) as f:
                pids += [int(p) for p in f.read().split()]
        threads = os.listdir("/proc/%d/task" % pid)
    except OSError:
        return None
    if not set(threads).issuperset(tasks):
        return None
    out = {}
    for p in pids:
        st = proc_stat(p)
        if not st or st[1] != pid:
            return None
        out[p] = st
    return out


def tcp_table(pid):
    """{socket inode: (local port, state)} of the network namespace of pid."""
    out = {}
    for name in ("tcp", "tcp6"):
        try:
            with open("/proc/%d/net/%s" % (pid, name)) as f:
                next(f)
                for line in f:
                    fields = line.split()
                    out[fields[9]] = (int(fields[1].rsplit(":", 1)[1], 16), fields[3])
        except (OSError, StopIteration):
            pass
    return out


def tcp_fds(pid):
    """[(local port, state)] of the TCP sockets among the open fds of pid."""
    table = tcp_table(pid)
    out = []
    try:
        fds = os.listdir("/proc/%d/fd" % pid)
    except FileNotFoundError:   # pid is gone
        return out
    except PermissionError:     # not dumpable, or exiting: the kernel hides the fds once exit freed the memory
        if exiting(pid):
            return out
        raise
    for fd in fds:
        try:
            target = os.readlink("/proc/%d/fd/%s" % (pid, fd))
        except FileNotFoundError:   # the fd closed after the list
            continue
        except PermissionError:     # as above, after the list
            if exiting(pid):
                return []
            raise
        if target.startswith("socket:[") and target[8:-1] in table:
            out.append(table[target[8:-1]])
    return out


TCP_LISTEN = "0A"


NETLINK_SOCK_DIAG, SOCK_DIAG_BY_FAMILY, NLM_F_REQUEST, NLM_F_DUMP, NLMSG_ERROR, NLMSG_DONE = 4, 20, 1, 0x300, 2, 3


def udp_sockets(address, port):
    """[(remote (address, port) or None if not connected, receive queue)] of the UDP sockets on address and port.

    Linux: sock_diag lists the sockets of one port under one lock; /proc/net/udp can lose a row (see
    test_harness.UdpSockets). FreeBSD: netstat gets all sockets in one sysctl.
    """
    if LINUX:
        return sock_diag(address, port, socket.IPPROTO_UDP)
    if sys.platform.startswith("freebsd"):
        return netstat_udp(command_rows(["netstat", "-an", "-W", "-p", "udp"]), address, port)
    raise DaemonError("no way to list the UDP sockets of a port on %s" % sys.platform)


def netstat_udp(rows, address, port):
    """udp_sockets() from FreeBSD "netstat -an -W -p udp": Proto Recv-Q Send-Q Local Foreign, port after the last dot."""
    family = socket.AF_INET6 if ":" in address else socket.AF_INET
    packed = socket.inet_pton(family, address)

    def same(host):
        try:
            return socket.inet_pton(family, host.split("%")[0]) == packed
        except OSError:     # "*" or the other family
            return False
    found = []
    for f in rows:
        if len(f) < 5 or not f[0].startswith("udp"):
            continue
        local, _, local_port = f[3].rpartition(".")
        if local_port == str(port) and same(local):
            remote, _, remote_port = f[4].rpartition(".")
            found.append((None if f[4] == "*.*" else (remote, int(remote_port)), int(f[1])))
    return found


def sock_diag(address, port, protocol):
    """udp_sockets() for the IP protocol number protocol."""
    found, parts = _sock_diag_dump(address, port, protocol)
    if parts <= 1:
        return [(remote, rqueue) for remote, rqueue, _ in found]

    def remotes(dump):     # the receive queue can change between two dumps, the sockets must not
        return sorted((remote for remote, *_ in dump), key=repr)
    for _ in range(10):     # the kernel let go of the lock between two parts: dump until two dumps agree
        again, _ = _sock_diag_dump(address, port, protocol)
        if remotes(again) == remotes(found):
            return [(remote, rqueue) for remote, rqueue, _ in again]
        found = again
    raise DaemonError("the sockets of port %d changed in each of 10 sock_diag dumps" % port)


def udp_queues_by_inode(address, port):
    """{inode: receive queue} of the UDP sockets on address and port, from one sock_diag dump (Linux)."""
    return {inode: rqueue for _, rqueue, inode in _sock_diag_dump(address, port, socket.IPPROTO_UDP)[0]}


def _sock_diag_dump(address, port, protocol):
    """([(remote, receive queue, inode)], number of recv() parts with sockets of the port) of one dump."""
    family = socket.AF_INET6 if ":" in address else socket.AF_INET
    size = 4 if family == socket.AF_INET else 16
    packed = socket.inet_pton(family, address)     # inet_ntop() gives one spelling of an IPv6 address only
    # inet_diag_req_v2: all states, inet_diag_sockid with only the local port, no cookie
    req = struct.pack("=BBBBI", family, protocol, 0, 0, 0xFFFFFFFF) \
        + struct.pack("!HH16s16s", port, 0, b"", b"") + struct.pack("=III", 0, 0xFFFFFFFF, 0xFFFFFFFF)
    found, parts = [], 0
    with socket.socket(socket.AF_NETLINK, socket.SOCK_RAW, NETLINK_SOCK_DIAG) as nl:
        nl.send(struct.pack("=IHHII", 16 + len(req), SOCK_DIAG_BY_FAMILY, NLM_F_REQUEST | NLM_F_DUMP, 1, 0) + req)
        while True:
            data, offset, listed = nl.recv(65536), 0, False
            while offset < len(data):
                length, kind = struct.unpack_from("=IH", data, offset)
                if kind == NLMSG_DONE:
                    error = -struct.unpack_from("=i", data, offset + 16)[0]
                    if error:   # for example no sock_diag handler for protocol
                        raise OSError(error, "sock_diag: %s" % os.strerror(error))
                    return found, parts + listed
                if kind == NLMSG_ERROR:
                    error = -struct.unpack_from("=i", data, offset + 16)[0]
                    raise OSError(error, "sock_diag: %s" % os.strerror(error))
                # inet_diag_msg: family, state, timer, retrans, sockid, expires, rqueue
                src, dst = struct.unpack_from("16s16s", data, offset + 24)
                remote_port, = struct.unpack_from("!H", data, offset + 22)
                rqueue, = struct.unpack_from("=I", data, offset + 72)
                inode, = struct.unpack_from("=I", data, offset + 84)
                listed = True
                if src[:size] == packed:
                    remote = (socket.inet_ntop(family, dst[:size]), remote_port) if remote_port else None
                    found.append((remote, rqueue, inode))
                offset += (length + 3) & ~3
            parts += listed


DIAG_CONFIG = {socket.IPPROTO_TCP: "CONFIG_INET_TCP_DIAG", socket.IPPROTO_UDP: "CONFIG_INET_UDP_DIAG"}


# the errors of a sock_diag query that give a skip reason: a missing kernel option, a sandbox without netlink
DIAG_UNAVAILABLE = (errno.ENOENT, errno.EPROTONOSUPPORT, errno.EPERM, errno.EACCES)


def diag_failed(what, error, config):
    """The skip reason of a probe whose sock_diag query failed with an error of DIAG_UNAVAILABLE; each other error
    raises again: a defect of the query fails the tests."""
    if error.errno not in DIAG_UNAVAILABLE:
        raise error
    return "no sock_diag for %s here (%s): it needs %s and a netlink socket" % (what, error, config)


@functools.cache
def sock_diag_missing(protocol):
    """Why sock_diag cannot list the sockets of the IP protocol number protocol here, or None if it can."""
    if not LINUX:
        return "sock_diag is Linux only"
    try:
        _sock_diag_dump("127.0.0.1", 1, protocol)
    except OSError as e:
        return diag_failed("IP protocol %d" % protocol, e, DIAG_CONFIG.get(protocol, "CONFIG_INET_DIAG"))
    return None


UNIX_DIAG_PEER, UNIX_DIAG_RQLEN, UDIAG_SHOW_PEER, UDIAG_SHOW_RQLEN = 2, 4, 0x04, 0x10


def unix_socket(inode):
    """(peer inode, receive queue) of the Unix socket inode, or None if there is none (Linux sock_diag)."""
    # unix_diag_req: all states, this inode, no cookie
    req = struct.pack("=BBHIIIII", socket.AF_UNIX, 0, 0, 0xFFFFFFFF, inode, UDIAG_SHOW_PEER | UDIAG_SHOW_RQLEN,
                      0xFFFFFFFF, 0xFFFFFFFF)
    with socket.socket(socket.AF_NETLINK, socket.SOCK_RAW, NETLINK_SOCK_DIAG) as nl:
        nl.send(struct.pack("=IHHII", 16 + len(req), SOCK_DIAG_BY_FAMILY, NLM_F_REQUEST, 1, 0) + req)
        data = nl.recv(65536)
    length, kind = struct.unpack_from("=IH", data)
    if kind == NLMSG_ERROR:
        error = -struct.unpack_from("=i", data, 16)[0]
        if error == errno.ENOENT:
            return None
        raise OSError(error, "sock_diag: %s" % os.strerror(error))
    attrs, offset = {}, 32      # after nlmsghdr and unix_diag_msg
    while offset + 8 <= length:
        size, attr = struct.unpack_from("=HH", data, offset)
        attrs[attr] = struct.unpack_from("=I", data, offset + 4)[0]
        offset += (size + 3) & ~3
    return attrs.get(UNIX_DIAG_PEER, 0), attrs[UNIX_DIAG_RQLEN]


def unix_diag_missing():
    """Why unix_socket() cannot find a live Unix socket here, or None if it can."""
    if not LINUX:
        return "sock_diag is Linux only"
    a, b = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
    with a, b:
        try:
            found = unix_socket(os.fstat(a.fileno()).st_ino)
        except OSError as e:
            return diag_failed("Unix sockets", e, "CONFIG_UNIX_DIAG")
        if found is None:
            return "the kernel has no sock_diag for Unix sockets: it needs CONFIG_UNIX_DIAG"
    return None


def socket_inodes(pid):
    """Inodes of the sockets among the open fds of pid."""
    out = set()
    try:
        fds = os.listdir("/proc/%d/fd" % pid)
    except FileNotFoundError:   # pid is gone
        return out
    except PermissionError:     # as in tcp_fds()
        if exiting(pid):
            return out
        raise
    for fd in fds:
        try:
            target = os.readlink("/proc/%d/fd/%s" % (pid, fd))
        except FileNotFoundError:   # the fd closed after the list
            continue
        except PermissionError:     # not dumpable, or exiting (see tcp_fds())
            if exiting(pid):
                return set()
            raise
        if target.startswith("socket:["):
            out.add(int(target[8:-1]))
    return out


def spawnd_socket(master, worker):
    """(inode, receive queue) of the Unix socket of worker to spawnd (the master) (Linux)."""
    peers = socket_inodes(master)
    for inode in socket_inodes(worker):
        found = unix_socket(inode)
        if found and found[0] in peers:
            return inode, found[1]
    raise DaemonError("worker %d has no Unix socket to spawnd %d" % (worker, master))


def spawnd_queue(master, worker):
    """Bytes that spawnd (the master) sent to worker and the worker did not read yet (Linux)."""
    return spawnd_socket(master, worker)[1]


def connections(pid):
    """The connection count in the process title of spawnd or a worker."""
    deadline = time.monotonic() + 1
    while True:
        title = process_title(pid)
        m = re.search(rb": (\d+) connections?\b", title)
        if m:
            return int(m.group(1))
        if time.monotonic() > deadline:
            raise DaemonError("no connection count in the process title of %d: %r" % (pid, title.rstrip(b"\0")))
        select.select([], [], [], 0.001)   # a read while setproctitle() writes can get a NUL for the count


def command_rows(argv):
    """The output lines of a command, split into fields."""
    out = subprocess.run(argv, stdout=subprocess.PIPE, check=True).stdout.decode("utf-8", "replace")
    return [line.split() for line in out.splitlines()]


def endpoint(text):
    """("::1", 49) from "[::1]:49" (OpenBSD fstat) or "::1:49" (FreeBSD sockstat); IPv4 as "127.0.0.1:49"."""
    host, _, port = text.rpartition(":")
    return host[1:-1] if host.startswith("[") else host, int(port) if port.isdigit() else None


def sockstat_listening(rows, pid):
    """FreeBSD "sockstat -46 -l -q -P tcp": USER COMMAND PID FD PROTO LOCAL FOREIGN."""
    return {endpoint(f[5]) for f in rows if len(f) > 5 and f[2] == str(pid)}


def fstat_bound(rows):
    """OpenBSD "fstat -p": USER CMD PID FD internet[6] stream tcp PCB LOCAL; a connected socket has more fields.

    fstat shows no state: a socket that is bound but not yet listening looks the same.
    """
    return {endpoint(f[8]) for f in rows if len(f) == 9 and f[5:7] == ["stream", "tcp"]}


def listen_addresses(pid):
    """{("127.0.0.1", 49), ("::1", 49), ...}: the TCP sockets of pid that can listen, off Linux.

    subprocess.CalledProcessError: fstat found no process pid (OpenBSD).
    """
    if sys.platform.startswith("freebsd"):
        return sockstat_listening(command_rows(["sockstat", "-46", "-l", "-q", "-P", "tcp"]), pid)
    if sys.platform.startswith("openbsd"):
        return fstat_bound(command_rows(["fstat", "-p", str(pid)]))
    raise DaemonError("no way to find the listening sockets of a process on %s" % sys.platform)


_libc = ctypes.CDLL(None)


def cpu_seconds(pid):
    """The CPU time in s of process pid, all its threads (also the ones that ended), and of a zombie (Linux).

    It reads the CPU-time clock of the process, which counts in ns. /proc/<pid>/stat counts in clock ticks (10 ms),
    and /proc/<pid>/schedstat counts only the main thread. ProcessLookupError: pid is gone, or its parent waited for it.
    """
    clock = ctypes.c_int()
    rc = _libc.clock_getcpuclockid(pid, ctypes.byref(clock))
    if rc == errno.ESRCH:
        raise ProcessLookupError(rc, os.strerror(rc), pid)
    if rc:      # for example EPERM in a sandbox: not a process that is gone
        raise OSError(rc, os.strerror(rc), pid)
    try:
        return time.clock_gettime_ns(clock.value) / 1e9
    except OSError as e:
        if e.errno != errno.EINVAL:     # the parent waited for pid after clock_getcpuclockid()
            raise
        raise ProcessLookupError(errno.ESRCH, os.strerror(errno.ESRCH), pid) from e


def tree_cpu(d):
    """{(pid, start time): CPU time in s} of the master of d and its descendants, zombies too (Linux)."""
    out = {}
    # the master is a child of this process that is not waited for: its PID stays its own
    for pid, start in {d.pid: None, **d.descendants(zombies=True)}.items():
        try:
            used = cpu_seconds(pid)
        except ProcessLookupError:
            continue
        stat = proc_stat(pid)   # after the clock: the PID was not used again before the clock was read
        if stat is None or start is not None and stat[2] != start:
            continue        # the process exited after descendants() saw it, or another process has the PID
        out[pid, start] = used
    return out


@contextlib.contextmanager
def cpu_bound(d, budget=CPU_BUDGET):
    """A bound for the CPU time of the daemon d in the block (Linux); off Linux, no bound.

    In the block, the master, the workers and their back-ends must use less than budget s of CPU time, and neither
    the master nor a worker may exit. Limit: a process that exits in the block is not counted.
    """
    if not LINUX:
        yield
        return
    workers, before = d.workers(), tree_cpu(d)
    yield
    after, now = tree_cpu(d), d.workers()
    if d.proc.poll() is not None:
        raise AssertionError("%s exited with code %s" % (d.program, d.proc.returncode))
    if not workers.items() <= now.items():
        raise AssertionError("a worker exited: %s, then %s" % (sorted(workers), sorted(now)))
    used = sum(t - before.get(key, 0) for key, t in after.items())
    if used >= budget:
        raise AssertionError("the daemon and its back-ends used %.2f s of CPU time, the limit is %.1f s" % (used, budget))


@contextlib.contextmanager
def cpu_bound_connection(d, budget=CPU_BUDGET, timeout=REPLY_TIMEOUT, **kw):
    """A connection to d with a long wait (timeout s) for a reply, and cpu_bound(d, budget) while it is open.

    Under load, a reply takes much longer than the CPU time it needs. Off Linux, with no CPU times, the wait for the
    reply is the bound: budget s.
    """
    if not LINUX:
        with d.connect(timeout=budget, **kw) as c:
            yield c
        return
    c = None
    try:
        with cpu_bound(d, budget):     # the CPU time is read before the connection closes
            c = d.connect(timeout=timeout, **kw)
            yield c
    finally:
        if c is not None:
            c.close()


def stopped_or_gone(pid, starttime):
    """True if pid is stopped (SIGSTOP), a zombie, gone, or a recycled PID."""
    st = proc_stat(pid)
    return st is None or st[2] != starttime or st[0] in ("T", "t", "Z", "X")


def _signal(send, target, sig):
    """send(target, sig) (os.kill or os.killpg); a target that is gone is not an error."""
    try:
        send(target, sig)
    except ProcessLookupError:
        pass


def alive(pid, starttime=None):
    """True unless the process is gone, a zombie, or a recycled PID."""
    st = proc_stat(pid)
    if st is None or st[0] in ("Z", "X"):
        return False
    return starttime is None or st[2] == starttime


# --- the daemon -------------------------------------------------------------

class Daemon:
    def __init__(self, body="", name="daemon", key=config.KEY, address="127.0.0.1",
                 spawnd="", top="", template=config.BASE, suppressions=SUPPRESSIONS, udp=False, udp_options="", listen=None,
                 program="tac_plus-ng", debug=None, inherit=None, pass_fds=(), env=None, preexec_fn=None,
                 coredump=True, stdin=subprocess.DEVNULL, unterminated=()):
        """program: the daemon in sbin, tac_plus-ng or tac_plus (with template=config.TAC_PLUS).

        udp: also listen for RADIUS on a UDP port (udp_port) of the same address.
        udp_options: more options of that listener, e.g. "aaa.protocol = radius.udp".
        inherit: with udp, a bound UDP socket that spawnd takes over as at a SIGHUP
        (SPAWND_LISTEN_FDS); udp_port is its port.

        listen: more listeners on the same address, {name: options}, e.g.
        {"tls": "tls = yes", "radius": "protocol = UDP realm = r"}; each
        gets a port of its own, ports[name]. The first listener stays plain
        TACACS+, because the crash detectors probe it.

        debug: a debug mask for this daemon, as TACTEST_DEBUG gives one for all;
        the debug output, and the messages of the start, go to stderr_path.

        pass_fds: more fds that spawnd gets open, as from a shell redirect or a service manager.

        env: more environment variables for spawnd; preexec_fn: runs in the child before spawnd starts.

        stdin: the standard input of spawnd, e.g. a listening socket as from inetd.

        coredump: add "coredump directory" (the scratch directory), which keeps spawnd and the workers dumpable.
        The crash detectors and many tests read /proc/<pid>/fd, which a process that is not dumpable hides.

        unterminated: the names of the logs whose format writes no line feed at the end of a record (log_offset()).
        """
        self.body, self.key, self.address = body, key, address
        self.unterminated = frozenset(unterminated)
        self.debug = debug
        self.udp = udp
        self.udp_options = udp_options
        self.udp_port = None
        self.inherit = inherit
        self.pass_fds = tuple(pass_fds)
        self.env = dict(env or {})
        self.preexec_fn = preexec_fn
        self.stdin = stdin
        self.listen = dict(listen or {})
        self.ports = {}
        self.suppressions = suppressions
        self.spawnd, self.top, self.template = spawnd, top, template
        self.program = program
        self.coredump = coredump
        self.generation = 0
        self.tmp = scratch_dir(name)
        self.cfg = os.path.join(self.tmp, program + ".cfg")
        self.stderr_path = os.path.join(self.tmp, "stderr.log")
        self.proc = None
        self.port = None
        self.exit_code = None       # of a start that ended before spawnd accepted connections
        self.seen = {}              # pid -> starttime of every descendant ever seen
        self.stopped = False        # stop() ended all processes: a later stop() kills nothing (the PIDs can be reused)

    # configuration

    def config_text(self):
        spawnd = self.spawnd
        if self.udp:
            spawnd += "\tlisten { address = %s port = %d protocol = UDP %s }\n" % (self.address, self.udp_port, self.udp_options)
        for name, options in self.listen.items():
            spawnd += "\tlisten { address = %s port = %d %s }\n" % (self.address, self.ports[name], options)
        text = config.render(self.template, tmp=self.tmp, address=self.address, port=self.port, key=self.key,
                             generation=self.generation, spawnd=spawnd, top=self.top, body=self.body)
        if self.coredump:   # before the "id = " sections: a process stops to read after its own section
            text = 'coredump directory = "%s"\n' % self.tmp + text
        return text

    def write_config(self):
        tmp = self.cfg + ".new"
        with open(tmp, "w") as f:
            f.write(self.config_text())
        os.replace(tmp, self.cfg)

    @property
    def single_process(self):
        """True if the configuration written for the daemon enables single process mode.

        Before start() assigns the ports only the caller's spawnd string
        can be scanned. Afterwards the fully rendered configuration is
        scanned, so a custom template that sets the directive is seen too.
        """
        if self.port is None or (self.udp and self.udp_port is None) \
                or any(name not in self.ports for name in self.listen):
            return single_process_in(self.spawnd)
        return single_process_in(self.config_text())

    # lifecycle

    @property
    def addr(self):
        return (self.address, self.port)

    @property
    def udp_addr(self):
        return (self.address, self.udp_port)

    @property
    def pid(self):
        return self.proc.pid

    def start(self, may_exit=False):
        """Start the master and wait until it accepts connections.

        An exit before that is a failure, unless may_exit: then start()
        returns, and the test checks exit_code.
        """
        self.port = free_port(self.address)
        if self.udp:
            self.udp_port = self.inherit.getsockname()[1] if self.inherit else free_udp_port(self.address)
        for name, options in self.listen.items():
            udp = re.search(r"protocol\s*=\s*udp", options, re.I)
            self.ports[name] = (free_udp_port if udp else free_port)(self.address)
        self.write_config()
        stderr = open(self.stderr_path, "ab")
        argv = [binary(self.program)]
        debug = self.debug or os.environ.get("TACTEST_DEBUG")
        if debug:
            argv += ["-d", str(debug), "-D"]
        env = sanitizer_env(self.tmp, self.suppressions)
        env.update(self.env)
        fds = self.pass_fds
        if self.inherit:
            fds += (self.inherit.fileno(),)
            env["SPAWND_LISTEN_FDS"] = str(self.inherit.fileno())
        self.stopped = False
        self.proc = subprocess.Popen(argv + ["-f", self.cfg], stderr=stderr, stdout=stderr,
                                     stdin=self.stdin, pass_fds=fds, env=env,
                                     preexec_fn=self.preexec_fn)
        stderr.close()
        self.exit_code = self._wait_ready()
        if self.exit_code is None or may_exit:
            return self
        raise DaemonError("%s exited with code %s during startup\n%s"
                          % (self.program, self.exit_code, self.stderr_tail()))

    def _wait_ready(self):
        try:
            return self._wait_ready_loop()
        except BaseException as e:  # also an error of a readiness check: no daemon may stay after a failed start()
            if self.proc.poll() is None:
                try:
                    self.snapshot()     # before the reap: stop() finds the descendants only in seen
                except Exception as snap:   # start() raises the readiness error, with this one as a note
                    e.add_note("snapshot() before the kill of spawnd failed: %r" % snap)
                finally:
                    self.proc.kill()
                    self.proc.wait()
            raise

    def _wait_ready_loop(self):
        deadline = time.monotonic() + READY_TIMEOUT
        while time.monotonic() < deadline:
            code = self.proc.poll()
            if code is not None:
                return code
            # spawnd binds before it forks the first worker; with
            # "single process = yes" it serves the daemon itself, so there
            # is no worker child to wait for. That process listens before it
            # reads the configuration and sets its SIGTERM handler: a stop()
            # in between ends it by the default action, so wait for the handler.
            # The first turn of the event loop can still exit (a failed watch): wait for the loop too.
            if self._listening() and (not LINUX or (self.workers()
                                                    or (self.single_process and catches_sigterm(self.pid)))
                                      and self._in_event_loop()):
                self.snapshot()
                return None
            select.select([], [], [], 0.02)
        raise DaemonError("%s did not accept connections within %.0f s\n%s"
                          % (self.program, READY_TIMEOUT, self.stderr_tail()))

    def _in_event_loop(self):
        try:
            return in_event_loop(self.pid)
        except PermissionError as e:
            if exiting(self.pid):   # past exit_mm(): _wait_ready() takes the exit code
                return False
            if not self.coredump:   # spawnd is not dumpable: the check stops at the workers
                return True
            raise DaemonError("cannot read /proc/%d/syscall (%s): start() needs it to see the event loop of spawnd"
                              % (self.pid, e.strerror)) from None

    def _listening(self):
        # not just "something accepts on the port": the port may belong to someone else
        if LINUX:
            try:
                return (self.port, TCP_LISTEN) in tcp_fds(self.pid)
            except PermissionError:     # coredump=False: spawnd is not dumpable; connect as on other systems
                pass
        else:
            try:
                if (self.address, self.port) not in listen_addresses(self.pid):
                    return False
            except subprocess.CalledProcessError:
                if self.proc.poll() is not None:
                    return False    # spawnd exited: _wait_ready() takes its exit code
                raise
        # spawnd binds before it listens, and OpenBSD fstat shows no difference: connect too
        with socket.socket(socket.AF_INET6 if ":" in self.address else socket.AF_INET, socket.SOCK_STREAM) as s:
            s.settimeout(1)
            return s.connect_ex(self.addr) == 0

    def stderr_tail(self, lines=30):
        try:
            with open(self.stderr_path, errors="replace") as f:
                return "".join(f.readlines()[-lines:])
        except OSError:
            return ""

    LOGS = ("authentication", "authorization", "accounting")

    def log_size(self, name):
        try:
            return os.path.getsize(os.path.join(self.tmp, name + ".log"))
        except OSError:
            return 0

    def log_end(self, name, timeout=5.0):
        """line_end() of log <name>."""
        return line_end(os.path.join(self.tmp, name + ".log"), timeout)

    def log_offset(self, name):
        """The offset of log <name> for the checks of a test: log_end(), or the size for a log in unterminated."""
        return self.log_size(name) if name in self.unterminated else self.log_end(name)

    def read_log(self, name, offset=0):
        try:
            with open(os.path.join(self.tmp, name + ".log"), "rb") as f:
                f.seek(offset)
                return f.read().decode("utf-8", "replace")
        except FileNotFoundError:
            return ""

    def wait_log(self, name, text, timeout=5.0, offset=0, whole_lines=True):
        """Wait until log <name> (authentication, authorization, accounting) contains text.

        Only the part from byte offset on is searched; DaemonTestCase.wait_log()
        passes log_offset() of the start of the test. The worker writes
        log lines after it sent the reply, so a log is never checked right
        after the answer arrived. Only complete lines are searched and returned;
        whole_lines=False is for a log whose format writes no line feed.
        """
        deadline = time.monotonic() + timeout
        while True:
            raw = self.read_log(name, offset)
            content = complete_lines(raw) if whole_lines else raw
            if text in content:
                return content
            if time.monotonic() > deadline:
                raise AssertionError("%r not in %s.log within %.0f s:\n%s" % (text, name, timeout, raw[-2000:]))
            select.select([], [], [], 0.02)

    def connect(self, listener=None, **kw):
        """A TACACS+ connection to the first listener, or to ports[listener]."""
        kw.setdefault("timeout", 5.0)
        addr = self.addr if listener is None else (self.address, self.ports[listener])
        return Connection(addr, kw.pop("key", self.key), **kw)

    def radius(self, secret, tcp=False, listener=None, **kw):
        """A RADIUS client: UDP to udp_port, or RADIUS/TCP to the TACACS+ port (the daemon tells them apart).

        listener: to ports[listener] instead (TCP if tcp, else UDP).
        """
        kw.setdefault("timeout", 5.0)
        if listener is not None:
            addr = (self.address, self.ports[listener])
        else:
            addr = self.addr if tcp else self.udp_addr
        return radius.Client(addr, secret, tcp=tcp, **kw)

    def reload(self, body=None, probe=None, timeout=20.0):
        """Rewrite the config, SIGHUP the master, wait until a new connection sees it.

        spawnd keeps SIGHUP blocked and looks at pending signals only every
        eighth second (mavis/spawnd_main.c periodics), so a reload may take
        8 s before the re-exec even starts.

        The default probe logs in as tactest-generation-<N>, a user that only
        exists in the new configuration, so "port open again" is not enough.
        """
        if body is not None:
            self.body = body
        self.generation += 1
        self.write_config()
        os.kill(self.pid, signal.SIGHUP)
        user = "tactest-generation-%d" % self.generation

        def default_probe():
            with self.connect(timeout=1.0) as c:
                return c.pap(user, "tactest").ok
        probe = probe or default_probe
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                raise DaemonError("%s exited with code %s after SIGHUP\n%s"
                                  % (self.program, self.proc.returncode, self.stderr_tail()))
            try:
                if probe():
                    self.snapshot()
                    return
            except (OSError, Closed, ProtocolError, TimeoutError):
                pass
            select.select([], [], [], 0.05)
        raise DaemonError("configuration generation %d not visible within %.0f s\n%s"
                          % (self.generation, timeout, self.stderr_tail()))

    # processes

    def descendants(self, zombies=False):
        """{pid: starttime} of all live descendants of the master, with zombies: also those that exited (Linux only)."""
        if not LINUX or self.proc is None:
            return {}
        # without children files, one look at every process serves the whole tree
        procs = None if PROC_CHILDREN else all_processes()
        out, seen, todo = {}, set(), [self.pid]
        while todo:
            for pid, (state, _, start, _) in children(todo.pop(), procs).items():
                if pid not in seen:
                    seen.add(pid)
                    if state != "X" and (zombies or state != "Z"):
                        out[pid] = start
                    todo.append(pid)
        return {pid: start for pid, start in out.items() if proc_name(pid) != SYMBOLIZER}   # None (gone) stays

    def workers(self):
        """{pid: starttime} of the master's live children running the daemon program.

        Not every child is a worker: a sanitizer build forks llvm-symbolizer
        to match suppressions by function name.
        """
        if not LINUX or self.proc is None:
            return {}
        # the process name, not /proc/<pid>/exe: a process that is not dumpable gives no access to its exe link
        name = os.path.basename(binary(self.program))[:15]     # spawnd execs this path, a link too
        return {pid: st[2] for pid, st in children(self.pid).items() if st[0] not in ("Z", "X") and proc_name(pid) == name}

    def users(self, pid=None):
        """The users that spawnd, or the worker pid, counts: "N connections" of the process title (Linux).

        setproctitle() writes the title in place, so a read can see it half written: read it again.
        """
        for _ in range(100):
            m = re.search(rb": (-?\d+) connection", process_title(pid or self.pid))
            if m:
                return int(m.group(1))
            select.select([], [], [], 0.01)
        raise DaemonError("no user count in the process title of %d" % (pid or self.pid))

    def worker_peak_kb(self):
        """The largest peak resident memory (VmHWM, in kB) of the live workers (Linux)."""
        peak = 0
        for pid in self.workers():
            try:
                with open("/proc/%d/status" % pid) as f:
                    peak = max([peak] + [int(line.split()[1]) for line in f if line.startswith("VmHWM:")])
            except OSError:
                pass
        return peak

    def snapshot(self):
        found = self.descendants()
        self.seen.update(found)
        return found

    def stop(self, remove=True):
        """Terminate master, workers and MAVIS children; return leftover problems.

        Every PID ever seen below the master is killed by PID. So is every
        process in the session of a worker seen: a worker calls setsid(), so
        the MAVIS children of a worker that died are found by their session
        id after they were reparented away from the master. _freeze() stops
        them all before the kill, so no process forks a child that the kill misses.
        """
        problems = []
        if self.proc is not None and not self.stopped:
            if self.proc.poll() is None:
                self.snapshot()     # not after the reap: the PID of a reaped master can belong to another process
                self.proc.terminate()
                try:
                    self.proc.wait(STOP_TIMEOUT)
                except subprocess.TimeoutExpired:
                    # Single process mode has a SIGTERM handler, but a
                    # context held for an EAP session can keep it alive
                    # past STOP_TIMEOUT; SIGKILL is the documented
                    # fallback there, not a failure.
                    if not self.single_process:
                        problems.append("master %d ignored SIGTERM for %.0f s" % (self.pid, STOP_TIMEOUT))
                    self.proc.kill()
                    self.proc.wait()
            try:
                self._freeze()
            finally:
                for pid, start in self.seen.items():
                    if alive(pid, start):
                        _signal(os.kill, pid, signal.SIGKILL)
            deadline = time.monotonic() + STOP_TIMEOUT
            left = list(self.seen.items())
            while left and time.monotonic() < deadline:
                left = [(p, s) for p, s in left if alive(p, s)]
                if left:
                    select.select([], [], [], 0.02)
            if left:
                problems.append("processes survived SIGKILL: %s" % [p for p, _ in left])
            self.stopped = not left
        if remove:
            self.remove()
        return problems

    def _freeze(self):
        """SIGSTOP the processes seen and their process groups; add and stop the processes of their sessions and
        their children, until a look at /proc finds no new process.

        A stopped process cannot fork: after the last look, no process of the daemon starts. A process group gets the
        signal as a whole, so a child that a member forks in the meantime stops too.
        """
        if not LINUX:
            return
        own = (os.getpgrp(), os.getsid(0))
        deadline = time.monotonic() + STOP_TIMEOUT
        while True:
            # a leader we saw, unless a live process with another start time has its PID; the group of a gone leader can live on
            leaders = {pid: start for pid, start in self.seen.items()
                       if pid not in own and (proc_stat(pid) or (0, 0, start))[2] == start}
            live = {pid: start for pid, start in self.seen.items() if alive(pid, start)}
            for pid in leaders:
                _signal(os.killpg, pid, signal.SIGSTOP)
            for pid in live:
                _signal(os.kill, pid, signal.SIGSTOP)
            while time.monotonic() < deadline and not all(stopped_or_gone(p, s) for p, s in live.items()):
                select.select([], [], [], 0.01)
            new = {pid: start for pid, (state, ppid, start, sid) in all_processes().items()
                   if self.seen.get(pid) != start and state not in ("Z", "X")
                   and (sid in leaders and start >= leaders[sid] or ppid in live and start >= live[ppid])}
            self.seen.update(new)
            if not new or time.monotonic() >= deadline:
                return

    def remove(self):
        """Delete the scratch directory, unless TACTEST_KEEP is set."""
        if not os.environ.get("TACTEST_KEEP"):
            shutil.rmtree(self.tmp, ignore_errors=True)

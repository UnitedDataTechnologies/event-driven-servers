"""Core files and debugger access of spawnd, the workers and the MAVIS back-ends (Linux).

The memory of the processes holds passwords and keys. Without "coredump
directory" each process clears its dumpable flag (prctl(PR_SET_DUMPABLE)):
the kernel writes no core file, and other processes of the same user cannot
read its memory through /proc/<pid>/mem or attach a debugger.
"coredump directory" keeps the flag as the kernel set it.
A back-end gets the flag from the kernel again at execve(): see BackendCoreFiles.

The harness adds "coredump directory" to each daemon (Daemon(coredump=True)):
these tests turn that off.
"""

import contextlib
import functools
import glob
import json
import os
import resource
import subprocess
import sys
import time
import unittest
from unittest import mock

from tactest import LINUX, DaemonTestCase, Stub, detect, prefix, system_user
from tactest.daemon import proc_name
from test_mavistest import MT_BACKEND

POLICY_BODY = """
	user backend = mavis
	pap backend = mavis
	ruleset {
		rule { script { permit } }
	}
"""
POLICY = Stub.module() + POLICY_BODY


def ptrace_scope():
    """The Yama ptrace_scope, 0 without Yama."""
    try:
        with open("/proc/sys/kernel/yama/ptrace_scope") as f:
            return int(f.read())
    except FileNotFoundError:
        return 0


def readable(path):
    """True if this process can open path for reading, False on EACCES or EPERM."""
    try:
        with open(path, "rb"):
            return True
    except PermissionError:
        return False


PAMMAVIS_MT = os.path.join(prefix(), "sbin", "pammavis-mt")
PAMMAVIS = os.path.join(prefix(), "sbin", "pammavis")
HAS_MT = os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so"))
PYTHON_NAME = os.path.basename(sys.executable)
MODULE = "\tmavis module = {module} {{\n\t\texec = {exec}\n\t}}\n"
# the core file size limits of a daemon in known_limits(): above 0, inside the hard limit of the test run
_HARD = resource.getrlimit(resource.RLIMIT_CORE)[1]
KNOWN_LIMITS = (1 << 20 if _HARD == resource.RLIM_INFINITY else min(1 << 20, _HARD), _HARD)


@contextlib.contextmanager
def known_limits(kw):
    """Around a daemon start with the keyword arguments kw: without preexec_fn in kw the daemon starts with
    KNOWN_LIMITS (no change for a hard limit of 0), so limits of the test run do not hide a change; ASan keeps the
    limits (disable_coredump=0)."""
    if KNOWN_LIMITS[1] and "preexec_fn" not in kw:
        kw["preexec_fn"] = functools.partial(resource.setrlimit, resource.RLIMIT_CORE, KNOWN_LIMITS)
    asan = os.environ.get("ASAN_OPTIONS")
    with mock.patch.dict(os.environ, {"ASAN_OPTIONS": (asan + ":" if asan else "") + "disable_coredump=0"}):
        yield kw

# MT_BACKEND that first writes {"env": its environment entries "MAVIS_NODUMP=..." as they are (also two of them),
# "dumpable": PR_GET_DUMPABLE} to <argv[1]>/env.<pid>
ENV_BACKEND = r"""
import ctypes, json, os, sys

libc = ctypes.CDLL(None)
environ = ctypes.POINTER(ctypes.c_char_p).in_dll(libc, "environ")
entries, i = [], 0
while environ[i]:
    if environ[i].startswith(b"MAVIS_NODUMP="):
        entries.append(environ[i].decode())
    i += 1
path = os.path.join(sys.argv[1], "env.%d" % os.getpid())
with open(path + ".new", "w") as f:
    json.dump({"env": entries, "dumpable": libc.prctl(3, 0, 0, 0, 0)}, f)
os.rename(path + ".new", path)
""" + MT_BACKEND


def env_reports(directory):
    """The reports of the ENV_BACKEND processes in directory."""
    reports = []
    for f in glob.glob(os.path.join(glob.escape(directory), "env.*[0-9]")):
        with open(f) as fp:
            reports.append(json.load(fp))
    return reports


def core_limits(pid):
    """(soft, hard) of "Max core file size" in /proc/<pid>/limits, as the kernel writes them."""
    with open(f"/proc/{pid}/limits") as f:
        for line in f:
            if line.startswith("Max core file size"):
                return tuple(line[len("Max core file size"):].split()[:2])
    raise AssertionError(f"no core file size in /proc/{pid}/limits")


# clears its dumpable flag (PR_SET_DUMPABLE 4, PR_GET_DUMPABLE 3) and writes "ok", then waits for the end of stdin;
# exits at once if the flag stays
NOT_DUMPABLE_CHILD = """
import ctypes, sys
libc = ctypes.CDLL(None)
if libc.prctl(4, 0, 0, 0, 0) or libc.prctl(3, 0, 0, 0, 0):
    sys.exit("no")
print("ok", flush=True)
sys.stdin.read()
"""


@functools.cache
def reads_not_dumpable():
    """True if this process can read /proc/<pid>/environ of a process of its user that is not dumpable (CAP_SYS_PTRACE)."""
    with subprocess.Popen([sys.executable, "-I", "-c", NOT_DUMPABLE_CHILD], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as child:
        try:
            line = child.stdout.readline()
            if line != b"ok\n":
                raise AssertionError(f"the child did not clear its dumpable flag: {line!r}")
            return readable(f"/proc/{child.pid}/environ")
        finally:
            child.stdin.close()


def flag_state(pid):
    """(environ, mem) of pid readable; mem only where Yama lets this process attach to a descendant, else None."""
    # /proc/<pid>/environ: a ptrace "read" access, which Yama does not limit
    return readable(f"/proc/{pid}/environ"), readable(f"/proc/{pid}/mem") if ptrace_scope() < 2 else None


def check_backends(case, d, name, is_dumpable, limits=("0", "0")):
    """Each live descendant of d with the process name name has the core file size limits (None: not checked);
    is_dumpable: None skips the check of the flag, and so does a test that reads the memory of a process that is not
    dumpable."""
    pids = [pid for pid in d.descendants() if proc_name(pid) == name[:15]]
    case.assertTrue(pids, f"no process {name}")
    for pid in pids:
        if limits:
            with case.subTest(backend=name, pid=pid, check="limit"):
                case.assertEqual(core_limits(pid), limits)
        if is_dumpable is None or reads_not_dumpable():
            continue
        expected = (is_dumpable, is_dumpable if ptrace_scope() < 2 else None)
        # a back-end that did not answer yet can still be in its start, before it clears the flag
        deadline = time.monotonic() + 10.0
        while (state := flag_state(pid)) != expected and time.monotonic() < deadline:
            time.sleep(0.05)
        with case.subTest(backend=name, pid=pid, check="dumpable"):
            case.assertEqual(state, expected)


@unittest.skipUnless(LINUX, "prctl(PR_SET_DUMPABLE) and /proc are Linux only")
class CoreFiles(DaemonTestCase):
    CONFIG = None

    def setUp(self):
        if reads_not_dumpable():
            self.skipTest("this test reads the memory of a process that is not dumpable (CAP_SYS_PTRACE, e.g. root)")
        super().setUp()

    def start(self, top="", spawnd=""):
        # check=False: the socket detector reads /proc/<pid>/fd of the worker
        d = self.start_daemon(POLICY, check=False, coredump=False, top=top, spawnd=spawnd)
        self.addCleanup(lambda: self.assertFalse({p: n for p, n in detect.sanitizer_reports(d.tmp).items() if n}))
        Stub(d).set(users={"alice": {"password": "alicepw"}})
        # the login goes through the MAVIS back-end, which the worker starts after it cleared the flag
        with d.connect(timeout=5.0) as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        if d.single_process:
            return {"single process": d.pid}
        workers = list(d.workers())
        self.assertEqual(len(workers), 1, "not one worker")
        return {"spawnd": d.pid, "worker": workers[0]}

    def check(self, processes, dumpable):
        for role, pid in processes.items():
            with self.subTest(process=role):
                # /proc/<pid>/environ: a ptrace "read" access, which Yama does not limit
                self.assertEqual(readable("/proc/%d/environ" % pid), dumpable)
                # the processes descend from this test: Yama ptrace_scope 1 lets it attach
                if ptrace_scope() < 2:
                    self.assertEqual(readable("/proc/%d/mem" % pid), dumpable)

    def test_processes_are_not_dumpable_by_default(self):
        self.check(self.start(), False)

    def test_coredump_directory_keeps_the_processes_dumpable(self):
        cores = os.path.dirname(self.scratch_file("cores", ""))
        self.check(self.start('coredump directory = "%s"\n' % cores), True)

    def test_single_process_is_not_dumpable_by_default(self):
        self.check(self.start(spawnd="\tsingle process = yes\n"), False)


@unittest.skipUnless(LINUX, "prctl(PR_SET_DUMPABLE) and /proc are Linux only")
class BackendCoreFiles(DaemonTestCase):
    """The external and external-mt modules start each back-end with a core file size limit of 0, soft and hard, and
    with MAVIS_NODUMP=1. The C back-ends and the Python back-ends (mavis.py) then clear their dumpable flag.
    "coredump directory" keeps both as they were.
    """

    CONFIG = None

    def start(self, body, coredump=False, **kw):
        # without "coredump directory" the worker is not dumpable: its /proc/<pid>/fd is not readable
        with known_limits(kw):
            return self.start_daemon(body + POLICY_BODY, sockets=coredump, coredump=coredump, **kw)

    def stub(self, coredump=False, **kw):
        """A daemon with the stub on the installed mavis.py, after a login; the stub reads its own flag."""
        d = self.start(Stub.module(), coredump, **kw)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "alicepw"}}, dumpable=True)
        with d.connect(timeout=5.0) as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        self.assertEqual(stub.requests()[-1]["dumpable"], 1 if coredump else 0)
        return d

    def pammavis(self, path, module, coredump=False, **kw):
        """A daemon with the PAM back-end, after an authorization: the back-end answers its INFO without PAM."""
        if not os.path.exists(path):
            self.skipTest("the build has no " + os.path.basename(path))
        user = system_user()
        if not user:
            self.skipTest("the user of the test has no passwd entry")
        d = self.start(MODULE.format(module=module, exec=f'"{path}" "{os.path.basename(path)}"'), coredump, **kw)
        # the daemon replies after the INFO answer of the back-end; the status does not matter here
        with d.connect(timeout=10.0) as c:
            c.author(user, ["service=shell", "cmd="])
        return d

    def test_python_backend(self):
        """The stub runs on the installed mavis.py, in the external module."""
        check_backends(self, self.stub(), PYTHON_NAME, False)

    @unittest.skipUnless(HAS_MT, "configure builds external-mt only if it finds pthread")
    def test_external_mt_script_backend(self):
        """A script without mavis.py (as the Perl back-ends) gets only the limit, and stays dumpable."""
        backend = self.scratch_file("env_backend.py", ENV_BACKEND)
        out = os.path.dirname(backend)
        d = self.start(MODULE.format(module="external-mt",
                                     exec=f'"{sys.executable}" "{sys.executable}" "{backend}" "{out}"'))
        with d.connect(timeout=5.0) as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        check_backends(self, d, PYTHON_NAME, True)
        # the script reads its own flag: also where the test can read every process
        reports = env_reports(out)
        self.assertTrue(reports, "no back-end wrote its report")
        self.assertEqual([r["dumpable"] for r in reports], [1] * len(reports))

    def test_pammavis(self):
        check_backends(self, self.pammavis(PAMMAVIS, "external"), "pammavis", False)

    @unittest.skipUnless(HAS_MT, "configure builds external-mt only if it finds pthread")
    def test_pammavis_mt(self):
        check_backends(self, self.pammavis(PAMMAVIS_MT, "external-mt"), "pammavis-mt", False)

    @unittest.skipUnless(HAS_MT, "configure builds external-mt only if it finds pthread")
    def test_earlier_mavis_nodump_value(self):
        """A "setenv" line or the environment of the daemon with MAVIS_NODUMP=0: the back-end gets only the value of
        the module, from "coredump directory"."""
        backend = self.scratch_file("env_backend.py", ENV_BACKEND)
        out = os.path.dirname(backend)
        for coredump in (False, True):
            for source in ("setenv", "environment"):
                with self.subTest(coredump=coredump, source=source):
                    for f in glob.glob(os.path.join(glob.escape(out), "env.*")):
                        os.unlink(f)
                    module = MODULE.format(module="external-mt",
                                           exec=f'"{sys.executable}" "{sys.executable}" "{backend}" "{out}"')
                    if source == "setenv":
                        module = module.replace("\t}\n", '\t\tsetenv MAVIS_NODUMP = "0"\n\t}\n')
                    d = self.start(module, coredump, env={"MAVIS_NODUMP": "0"} if source == "environment" else None)
                    with d.connect(timeout=5.0) as c:
                        self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
                    entries = [r["env"] for r in env_reports(out)]
                    self.assertTrue(entries, "no back-end wrote its environment")
                    self.assertEqual(entries, [[] if coredump else ["MAVIS_NODUMP=1"]] * len(entries))
        # a C back-end that gets the environment of the daemon (no "setenv" line)
        if os.path.exists(PAMMAVIS_MT):
            for coredump in (False, True):
                with self.subTest(coredump=coredump, source="environment", backend="pammavis-mt"):
                    d = self.pammavis(PAMMAVIS_MT, "external-mt", coredump, env={"MAVIS_NODUMP": "0"})
                    check_backends(self, d, "pammavis-mt", coredump, None if coredump else ("0", "0"))

    def test_coredump_directory_keeps_the_backends_as_they_were(self):
        """Also with a hard limit of 0 from the start of the daemon: the back-end gets it, and keeps the flag."""
        cases = [("hard limit 0", (0, 0))]
        if KNOWN_LIMITS[1]:
            cases.insert(0, ("known limits", KNOWN_LIMITS))
        for name, limits in cases:
            expected = tuple("unlimited" if n == resource.RLIM_INFINITY else str(n) for n in limits)
            kw = {"coredump": True, "preexec_fn": functools.partial(resource.setrlimit, resource.RLIMIT_CORE, limits)}
            with self.subTest(name):
                d = self.stub(**kw)
                self.assertEqual(core_limits(next(iter(d.workers()))), expected)
                check_backends(self, d, PYTHON_NAME, True, expected)
                if HAS_MT and os.path.exists(PAMMAVIS_MT):
                    d = self.pammavis(PAMMAVIS_MT, "external-mt", **kw)
                    check_backends(self, d, "pammavis-mt", True, expected)

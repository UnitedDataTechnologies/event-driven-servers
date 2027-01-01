"""tactest/failing_alloc.c (LD_PRELOAD): one failed calloc(), malloc() or realloc() in a worker of the daemon."""

import os
import re
import select
import shutil
import subprocess
import tempfile
import time
import unittest
from unittest import mock

from .daemon import LINUX, binary, complete_lines, sanitizers

SOURCE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "failing_alloc.c")


def _cc():
    return shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")


def cannot_fail_alloc(program):
    """Why the wrapper cannot fail an allocation of program here, or None."""
    if not LINUX:
        return "LD_PRELOAD of a Linux build"
    if not _cc():
        return "no C compiler for the LD_PRELOAD wrapper"
    return allocator_before_preload(program)


def allocator_before_preload(program):
    """Why LD_PRELOAD cannot replace calloc() of program, or None.

    clang -fsanitize=address links the ASan runtime, and with it calloc(), into the program, which comes before
    LD_PRELOAD. gcc links libasan.so, which comes after it.
    """
    if "address" not in sanitizers(program):
        return None
    with open(binary(program), "rb") as f:
        data = f.read()
    # the DT_NEEDED names; the static runtime has "libasan.so" and "libclang_rt.asan" as texts too
    if re.search(rb"libasan\.so\.\d|libclang_rt\.asan-\w+\.so", data):
        return None
    return "%s has the allocator of ASan in the program, which comes before LD_PRELOAD" % program


class FailingAlloc:
    """After arm(), the nth func() call ("calloc", "malloc" or "realloc") of size bytes in a worker returns NULL.

    Start the daemon inside environ(). The constructor skips the test where the wrapper cannot work.
    """

    def __init__(self, func, size, program="tac_plus-ng", nth=1):
        why = cannot_fail_alloc(program)
        if why:
            raise unittest.SkipTest(why)
        cc = _cc()
        self.dir = tempfile.mkdtemp(prefix="tactest-failing-alloc-")
        try:
            self.lib = os.path.join(self.dir, "failing_alloc.so")
            subprocess.run([cc, "-shared", "-fPIC", "-o", self.lib, SOURCE, "-ldl"], check=True, timeout=120,
                           stdin=subprocess.DEVNULL, capture_output=True)
        except BaseException:
            self.remove()
            raise
        self.arm_path = os.path.join(self.dir, "arm")
        self.log = os.path.join(self.dir, "log")
        self.func, self.size, self.nth = func, size, nth

    def remove(self):
        shutil.rmtree(self.dir, True)

    def environ(self):
        """A context in which a new daemon gets the wrapper."""
        return mock.patch.dict(os.environ, {
            "LD_PRELOAD": self.lib, "FAIL_ALLOC_FUNC": self.func, "FAIL_ALLOC_SIZE": str(self.size), "FAIL_ALLOC_NTH": str(self.nth),
            "FAIL_ALLOC_ARM": self.arm_path, "FAIL_ALLOC_LOG": self.log, "FAIL_ALLOC_PARENT": str(os.getpid()),
            # a gcc build: the wrapper comes before libasan
            "ASAN_OPTIONS": ":".join(filter(None, (os.environ.get("ASAN_OPTIONS"), "verify_asan_link_order=0")))})

    def arm(self):
        open(self.arm_path, "w").close()

    def lines(self):
        try:
            with open(self.log) as f:
                return complete_lines(f.read()).splitlines()
        except FileNotFoundError:
            return []

    def failed(self, timeout=5.0):
        """The pid of the process that got the failure."""
        deadline = time.monotonic() + timeout
        while True:
            pids = [int(line.split()[1]) for line in self.lines() if line.startswith("fail ")]
            if pids:
                if len(pids) > 1:
                    raise AssertionError("more than one failure: %r" % self.lines())
                return pids[0]
            if time.monotonic() > deadline:
                raise AssertionError("no %s() of %d bytes failed within %.0f s" % (self.func, self.size, timeout))
            select.select([], [], [], 0.02)

    def exit_code(self, pid, timeout=5.0):
        """The exit() code of the process pid after the failure; returns when spawnd has reaped the process.

        Before that, spawnd can still give a new connection to the process that ends.
        """
        deadline = time.monotonic() + timeout
        code = None
        while True:
            for line in self.lines():
                m = re.fullmatch(r"exit (\d+) (-?\d+)", line)
                if m and int(m.group(1)) == pid:
                    code = int(m.group(2))
            if code is not None and not os.path.exists("/proc/%d" % pid):
                return code
            if time.monotonic() > deadline:
                raise AssertionError("process %d did not call exit() and end within %.0f s: %r" % (pid, timeout, self.lines()))
            select.select([], [], [], 0.02)

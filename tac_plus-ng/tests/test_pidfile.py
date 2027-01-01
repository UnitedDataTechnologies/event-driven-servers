"""The spawnd pid file: one instance holds it, a second instance leaves it alone."""

import fcntl
import os
import resource
import signal
import stat
import time
import unittest

from tactest import SYSLOG, DaemonTestCase, Syslog, needs_syslog, syslog_outside


def small_files(limit):
    """A preexec_fn: files of the daemon get at most limit bytes, and a write past it fails (no SIGXFSZ)."""
    def preexec():
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
        resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
    return preexec


class PidFile(DaemonTestCase):
    CONFIG = None

    def setUp(self):
        super().setUp()
        self.path = os.path.join(os.path.dirname(self.scratch_file("placeholder", "")), "spawnd.pid")

    def start(self, name, check=False, path=None, **kw):
        """check=False: the test stops the daemon itself, and stop() reports the problems."""
        d = self.start_daemon(name=name, check=check, spawnd=f'\tpidfile = "{self.path if path is None else path}"\n', **kw)
        # a reply of a worker: spawnd has its SIGTERM handler (before the first worker), also where start() does not wait
        with d.connect() as c:
            c.pap("nobody", "x")
        return d

    def content(self):
        with open(self.path) as f:
            return f.read()

    def pid_write_message(self, log, path):
        """The message of spawnd about pid_write(path)."""
        text = f"pid_write({path})".encode()
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            found = [m for m in log.messages if text in m]
            if found:
                return found[0].decode()
            time.sleep(0.05)
        self.fail(f"no {text} in {log.messages}")

    def test_longer_old_content(self):
        """A PID shorter than the old content of the file leaves no old digits behind."""
        with open(self.path, "w") as f:
            f.write("99999999")
        d = self.start("first", check=True)
        self.assertEqual(self.content(), str(d.pid))

    def test_second_instance(self):
        """The second instance does not change or remove the file of the first; the first removes it at its exit."""
        first = self.start("first")
        inode = os.stat(self.path).st_ino
        second = self.start("second")
        self.assertEqual((os.stat(self.path).st_ino, self.content()), (inode, str(first.pid)),
                         "the second instance changed the pid file")
        self.assertEqual(second.stop(), [])
        self.assertEqual((os.stat(self.path).st_ino, self.content()), (inode, str(first.pid)),
                         "the exit of the second instance changed the pid file")
        self.assertEqual(first.stop(), [])
        self.assertFalse(os.path.exists(self.path), "the first instance did not remove its pid file")

    @needs_syslog
    def test_second_instance_message(self):
        """The second instance logs that another process holds the lock."""
        if syslog_outside(self):
            return
        log = Syslog(self)
        self.start("first", check=True)
        self.start("second", check=True)
        self.assertTrue(self.pid_write_message(log, self.path).endswith(
            f"pid_write({self.path}): another process holds the lock, the file stays as it is"))

    @needs_syslog
    def test_open_error_message(self):
        """An open() error is not reported as a lock of another process."""
        if not os.environ.get(SYSLOG) and (os.geteuid() == 0 or os.access("/etc", os.W_OK)
                                           or os.statvfs("/etc").f_flag & os.ST_RDONLY):
            self.skipTest("open() in /etc does not fail with EACCES")
        if syslog_outside(self):
            return
        path = f"/etc/tactest-pidfile-{os.getpid()}.pid"
        log = Syslog(self)
        self.start("first", check=True, path=path)
        self.assertTrue(self.pid_write_message(log, path).endswith(": Permission denied"), log.messages)

    @needs_syslog
    def test_lease_message(self):
        """An open() that a lease of another process refuses is not reported as a lock of another process."""
        if not os.environ.get(SYSLOG):
            open(self.path, "w").close()
            probe = os.open(self.path, os.O_RDONLY)
            try:
                fcntl.fcntl(probe, fcntl.F_SETLEASE, fcntl.F_RDLCK)
            except OSError as e:
                self.skipTest(f"no lease on the scratch file system: {e}")
            finally:
                os.close(probe)
                os.unlink(self.path)
        if syslog_outside(self):
            return
        with open(self.path, "w") as f:
            f.write("99999999")
        lease = os.open(self.path, os.O_RDONLY)
        self.addCleanup(os.close, lease)
        signal.signal(signal.SIGIO, signal.SIG_IGN)     # the break of the lease
        fcntl.fcntl(lease, fcntl.F_SETLEASE, fcntl.F_RDLCK)
        log = Syslog(self)
        self.start("first", check=True)
        self.assertTrue(self.pid_write_message(log, self.path).endswith(": Resource temporarily unavailable"),
                        log.messages)

    @needs_syslog
    def test_empty_path_message(self):
        """An empty pid file name is an error of its own, not the errno of an earlier call."""
        if syslog_outside(self):
            return
        log = Syslog(self)
        self.start("first", check=True, path="")
        self.assertTrue(self.pid_write_message(log, "").endswith(": Invalid argument"), log.messages)

    def test_failed_write(self):
        """A PID that does not fit leaves no part of it behind: the instance removes the file."""
        with open(self.path, "w") as f:
            f.write("99999999")
        self.start("first", preexec_fn=small_files(0))
        self.assertFalse(os.path.exists(self.path))

    @needs_syslog
    def test_short_write_message(self):
        """A short write of the PID is an error with its own errno, not the errno of an earlier call."""
        if syslog_outside(self):
            return
        log = Syslog(self)
        for attempt in range(3):     # a PID of one digit fits in the limit
            d = self.start(f"first{attempt}", preexec_fn=small_files(1))
            if d.pid >= 10:
                break
            self.assertEqual(d.stop(), [])
        self.assertTrue(self.pid_write_message(log, self.path).endswith(": Input/output error"), log.messages)
        self.assertFalse(os.path.exists(self.path))

    def test_not_a_regular_file(self):
        """A pid file that is not a regular file (here a FIFO with a reader) stays as it is, also after the exit."""
        os.mkfifo(self.path)
        inode = os.lstat(self.path).st_ino
        reader = os.open(self.path, os.O_RDONLY | os.O_NONBLOCK)
        self.addCleanup(os.close, reader)
        d = self.start("first")
        self.assertEqual(d.stop(), [])
        self.assertEqual(os.read(reader, 100), b"", "the daemon wrote to the FIFO")     # no writer left: end of file
        st = os.lstat(self.path)
        self.assertEqual((stat.S_ISFIFO(st.st_mode), st.st_ino), (True, inode), "the FIFO was removed or replaced")

    def test_fifo_without_reader(self):
        """A FIFO without a reader does not stop the start."""
        os.mkfifo(self.path)
        d = self.start("first")
        self.assertEqual(d.stop(), [])
        self.assertTrue(stat.S_ISFIFO(os.lstat(self.path).st_mode))

    def test_after_exit(self):
        """An instance that starts after the first one stopped writes its PID."""
        first = self.start("first")
        self.assertEqual(first.stop(), [])
        second = self.start("second")
        self.assertEqual(self.content(), str(second.pid))
        self.assertEqual(second.stop(), [])
        self.assertFalse(os.path.exists(self.path))


if __name__ == "__main__":
    unittest.main()

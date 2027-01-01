"""mavis_tacplus_sms.pl: a one-time code from the SMS is good for one login only.

The script sends the code with the CHAL request (the challenge of an ASCII
login with "login backend = mavis chalresp") and checks it with the AUTH
request: the password is the code, then the password of the next module.
Here the stub back-end is the next module; the mail with the code goes
to a file (SENDMAIL), and the codes are in a directory of the test
(SMS_OTP_DIR).
"""

import collections
import contextlib
import fcntl
import hashlib
import itertools
import os
import re
import select
import shutil
import signal
import stat
import subprocess
import time
import unittest
from concurrent.futures import ThreadPoolExecutor

from tactest import LINUX, DaemonTestCase, Stub, detect, prefix
from tactest.daemon import proc_name
from tactest.tacacs import AUTHEN_TYPE_ASCII

SMS_PL = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_sms.pl")
PERL = shutil.which("perl") or "/usr/bin/perl"
PIN = "pin4711"
needs_proc_locks = unittest.skipUnless(os.path.exists("/proc/locks"), "no /proc/locks")
STRACE = shutil.which("strace")
FAKEROOT = shutil.which("fakeroot")
# a request to the script on stdin, without the daemon
STDIN_REQUEST = "0 TACPLUS\n4 alice\n14 192.0.2.1\n{}=\n".format
# a CHAL request whose mail is larger than a pipe can hold (Linux: at most fs.pipe-max-size, 1 MiB by default)
BIG_CHAL = STDIN_REQUEST("49 CHAL\n").replace("4 alice", "4 " + "a" * (2 << 20))
# strace makes each chmod call of the script wait 0.5 s
STRACE_DELAY = f'"{STRACE}" -f -qq -o /dev/null -e trace=chmod,fchmod,fchmodat -e inject=chmod,fchmod,fchmodat:delay_enter=500000 '


# strace names of the system calls that a fault test makes fail ("?": not on each architecture)
SYSCALL_FORMS = {"rename": ("rename", "renameat", "renameat2"), "unlink": ("unlink", "unlinkat")}
PRIVATE = r"/[0-9a-f]{64}\.[0-9a-f]{16}"  # the name of a private file in the code directory
RECORD = r"/[0-9a-f]{64}"


def strace_works():
    """True if STRACE_DELAY can run a program here (Yama or a sandbox can refuse ptrace)."""
    return bool(STRACE) and subprocess.run(f"{STRACE_DELAY} true", shell=True, capture_output=True, check=False).returncode == 0


@unittest.skipUnless(os.path.isfile(SMS_PL), "the installation has no Perl back-ends")
class SmsOneTimePassword(DaemonTestCase):
    CONFIG = None

    def setUp(self):
        super().setUp()
        self.logs = itertools.count()
        self.mail = self.scratch_file("mail", "")
        self.start_sms(os.path.join(os.path.dirname(self.mail), "otp"))

    def start_sms(self, otp_dir, setup="", command=""):
        """A daemon with the script as the first module for the code directory otp_dir.

        setup: shell lines before the script; command: a command that runs the script.
        """
        self.otp_dir = otp_dir
        self.sendmail = self.scratch_file("sendmail.sh", f'#!/bin/sh\ncat >> "{self.mail}"\n', mode=0o755)
        # the stderr of the script, which MAVIS gives to syslog only
        self.stderr = os.path.join(os.path.dirname(self.mail), "stderr")
        # made here: a child with the umask of setup would make it with mode 0000
        open(self.stderr, "a").close()
        wrapper = self.scratch_file("sms.sh", f'#!/bin/sh\n{setup}exec {command}"{PERL}" "{SMS_PL}" 2>>"{self.stderr}"\n', mode=0o755)
        sms = ("\tmavis module = external {\n"
               f'\t\tsetenv SMS_OTP_DIR = "{otp_dir}"\n'
               # the script gives SENDMAIL to the shell: quotes for a scratch directory with a space
               f'\t\tsetenv SENDMAIL = "\'{self.sendmail}\'"\n'
               "\t\tchilds min = 2\n\t\tchilds max = 2\n"
               f'\t\texec = "{wrapper}" "sms.sh"\n\t}}\n')
        self.d = self.start_daemon(sms + Stub.module(childs=(1, 1))
                                   + "\tuser backend = mavis\n\tlogin backend = mavis chalresp\n"
                                   + "\truleset { rule { script { permit } } }\n")
        Stub(self.d).set(users={"alice": {"password": PIN}})
        if STRACE and STRACE in command:
            # strace forks test children at its start that end at once: the process check starts when the scripts run
            deadline = time.monotonic() + 10
            while sum(proc_name(pid) == "perl" for pid in self.d.descendants()) < 2:
                self.assertLess(time.monotonic(), deadline, "the scripts under strace did not start")
                time.sleep(0.02)
            self.d.baseline = detect.Baseline(self.d, since=self.d.baseline)

    def login(self, password):
        with self.d.connect() as c:
            return c.ascii_login("alice", password)

    def codes(self):
        with open(self.mail) as f:
            return re.findall(r"^OTP: (\d{6})$", f.read(), re.M)

    def code_files(self):
        return [f for f in os.listdir(self.otp_dir) if len(f) == 64]

    def assert_used(self, r, code, n, msg):
        """r is a login with the used code: its challenge sent the n-th code, and the used code failed.

        The new code is equal to the used code with a chance of 1 in 1,000,000: then the login passes, as it must,
        and the test cannot go on.
        """
        codes = self.codes()
        self.assertEqual(len(codes), n, "no new code at the challenge after the code was used")
        if codes[-1] == code:
            self.skipTest("the new code is equal to the used code")
        self.assertEqual(r.status_name, "FAIL", msg)
        return codes

    @staticmethod
    def challenged(r):
        """The password prompt of the dialog has the challenge of the script."""
        return any("SMS serial is" in str(p) for p in r.prompts)

    def first_code(self):
        """A login without a code: the challenge sends the code, the login fails."""
        r = self.login("x")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertTrue(self.challenged(r), r.prompts)
        (code,) = self.codes()
        return code

    def test_code_is_good_for_one_login(self):
        code = self.first_code()
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)
        self.assertEqual(self.code_files(), [], "the code file is still there after the login")
        r = self.login(code + PIN)
        codes = self.assert_used(r, code, 2, "the same code passed a second login")
        # the new code of that challenge passes
        r = self.login(codes[1] + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_wrong_code_keeps_the_code(self):
        code = self.first_code()
        wrong = f"{(int(code) + 1) % 1000000:06d}"
        r = self.login(wrong + PIN)
        self.assertEqual(r.status_name, "FAIL", r)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_wrong_pin_uses_up_the_code(self):
        """The script checks the code; the next module checks the rest. The code is used, also if the rest is wrong."""
        code = self.first_code()
        r = self.login(code + "wrong")
        self.assertEqual(r.status_name, "FAIL", r)
        r = self.login(code + PIN)
        self.assert_used(r, code, 2, "the code passed after it was used")

    @needs_proc_locks
    def test_two_logins_with_one_code_at_the_same_time(self):
        """Both checks wait for the lock of the code directory at the same time; then only one passes."""
        code = self.first_code()
        with self.d.connect() as c1, self.d.connect() as c2, ThreadPoolExecutor(2) as pool:
            sessions = [c1.session(), c2.session()]
            for s in sessions:
                prompt = s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII)
                self.assertEqual(prompt.status_name, "GETPASS", prompt)
            with self.directory_locked(lambda: [pool.submit(s.cont, code + PIN) for s in sessions], 2) as replies:
                pass  # the end of the block frees the lock
            results = sorted(f.result().status_name for f in replies)
        self.assertEqual(results, ["FAIL", "PASS"])

    def wrong(self, code, n):
        return f"{(int(code) + n) % 1000000:06d}"

    def test_wrong_codes_below_the_limit(self):
        code = self.first_code()
        for n in (1, 2):
            r = self.login(self.wrong(code, n) + PIN)
            self.assertEqual(r.status_name, "FAIL", r)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_wrong_codes_at_the_limit(self):
        """After 3 wrong codes the code is gone; the next challenge sends a new code."""
        code = self.first_code()
        for n in (1, 2, 3):
            r = self.login(self.wrong(code, n) + PIN)
            self.assertEqual(r.status_name, "FAIL", r)
        self.assertEqual(self.codes(), [code], "a new code before the next challenge")
        self.assertEqual(self.code_files(), [], "the code file is still there")
        with self.d.connect() as c:
            s = c.session()
            prompt = s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII)
            self.assertEqual(prompt.status_name, "GETPASS", prompt)
            # the challenge sent the new code
            codes = self.codes()
            self.assertEqual(len(codes), 2, "no new code at the challenge after 3 wrong codes")
            r = s.cont(code + PIN)
        self.assert_used(r, code, 2, "the code passed after 3 wrong codes")
        r = self.login(codes[1] + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def lock_waiters(self, fd):
        """The number of processes that wait for the lock of the open file descriptor fd.

        /proc/locks has "->" before such a lock, then the type, the pid and "major:minor:inode". On a Btrfs
        subvolume the device is not the one of fstat(), so the waiter counts if it has the file open.
        """
        st = os.fstat(fd)
        n = 0
        with open("/proc/locks") as locks:
            for line in locks:
                w = line.split()
                if "->" not in w or not w[w.index("->") + 5].endswith(f":{st.st_ino}"):
                    continue
                fds = f"/proc/{w[w.index('->') + 4]}/fd"
                # the waiter can end meanwhile; the file descriptors of another user are closed to the test
                with contextlib.suppress(FileNotFoundError, PermissionError):
                    n += any(os.path.samestat(os.stat(os.path.join(fds, name)), st) for name in os.listdir(fds))
        return n

    @contextlib.contextmanager
    def directory_locked(self, start, waiters):
        """Hold the lock of the code directory, call start(), and give its result when waiters scripts wait for the lock.

        The lock is free after the with block.
        """
        fd = os.open(self.otp_dir, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            result = start()
            deadline = time.monotonic() + 10
            while self.lock_waiters(fd) < waiters:
                self.assertLess(time.monotonic(), deadline, f"not {waiters} scripts wait for the lock of the code directory")
                time.sleep(0.02)
            yield result
        finally:
            os.close(fd)

    def start_sms_with_faults(self, calls, when="", error="EIO", setup="", inner="", path=None, trace=""):
        """A new daemon on the same code directory: the calls of the script to the system calls calls fail.

        calls: names such as "rename,unlink" (with their *at forms); when: the numbers of the calls that fail (strace
        syntax), else each call; inner: a command between strace and the script; path: only calls on this path;
        trace: more system calls for the log. assert_injected() reads the log of strace.
        """
        names = ",".join("?" + n for c in calls.split(",") for n in SYSCALL_FORMS.get(c, (c,)))
        self.strace_log = self.scratch_file(f"strace{next(self.logs)}.log", "")
        only = f'-P "{path}" ' if path else ""
        self.start_sms(self.otp_dir, setup, f'"{STRACE}" -qq -y -A -o "{self.strace_log}" {only}-e trace={names}{trace and "," + trace} '
                       f'-e inject={names}:error={error}{when and ":when=" + when} {inner}')

    def assert_injected(self, call, name=PRIVATE):
        """The fault of start_sms_with_faults() went to the system call call (or its *at form) whose first path is name in the code directory."""
        first = re.compile(rf'{call}(?:at2?)?\((?:AT_FDCWD(?:<[^>]*>)?, )?(?:"([^"]*)"|\d+<([^>]*)>)')
        with open(self.strace_log) as f:
            hits = [line.strip() for line in f if line.rstrip().endswith("(INJECTED)") and first.match(line)]
        paths = [m[1] or m[2] for m in map(first.match, hits)]
        self.assertTrue(any(re.fullmatch(re.escape(self.otp_dir) + name, p) for p in paths), f"no failed {call} on {name}: {hits}")

    @unittest.skipUnless(strace_works(), "no strace, or no ptrace")
    def test_third_wrong_code_with_failed_truncate_and_unlink(self):
        """At the third wrong code no file of the script can be truncated or removed: the code is dead all the same."""
        code = self.first_code()
        for n in (1, 2):
            r = self.login(self.wrong(code, n) + PIN)
            self.assertEqual(r.status_name, "FAIL", r)
        self.start_sms_with_faults("ftruncate,unlink")
        r = self.login(self.wrong(code, 3) + PIN)
        self.assertEqual(r.status_name, "FAIL", r)
        self.assert_injected("unlink", RECORD + r"(\.[0-9a-f]{16})?")
        # the error clears
        self.start_sms(self.otp_dir)
        r = self.login(code + PIN)
        codes = self.codes()
        if codes[-1] == code and len(codes) > 1:
            self.skipTest("the new code is equal to the used code")
        self.assertEqual(r.status_name, "FAIL", "the code passed after 3 wrong codes with failed truncate and unlink")
        self.assertEqual(len(codes), 2, "no new code at the challenge after 3 wrong codes")

    @unittest.skipUnless(strace_works(), "no strace, or no ptrace")
    def test_code_is_used_also_if_unlink_fails(self):
        code = self.first_code()
        self.start_sms_with_faults("unlink")
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)
        self.assert_injected("unlink")
        self.start_sms(self.otp_dir)
        r = self.login(code + PIN)
        self.assert_used(r, code, 2, "the same code passed a second login after its unlink failed")

    @unittest.skipUnless(strace_works(), "no strace, or no ptrace")
    def test_failed_take(self):
        """The script cannot move the record away before the comparison: it removes the record, and the check fails."""
        code = self.first_code()
        for n in (1, 2):
            r = self.login(self.wrong(code, n) + PIN)
            self.assertEqual(r.status_name, "FAIL", r)
        self.start_sms_with_faults("rename")
        r = self.login(self.wrong(code, 3) + PIN)
        self.assertEqual(r.status_name, "FAIL", r)
        self.assert_injected("rename", RECORD)
        self.start_sms(self.otp_dir)
        r = self.login(code + PIN)
        self.assert_used(r, code, 2, "the code passed after the third wrong code failed to move it")

    @unittest.skipUnless(strace_works(), "no strace, or no ptrace")
    def test_failed_take_and_failed_unlink(self):
        """No call of the third wrong code can change the code directory: the code is good for one more try.

        A request whose changes all fail leaves the directory as it was, so a later request cannot know of it: no
        design can do more. The request is not compared and not counted; its answer does not depend on the code.
        """
        code = self.first_code()
        for n in (1, 2):
            r = self.login(self.wrong(code, n) + PIN)
            self.assertEqual(r.status_name, "FAIL", r)
        self.start_sms_with_faults("rename,unlink")
        for password in (self.wrong(code, 3), code):
            r = self.login(password + PIN)
            self.assertEqual(r.status_name, "FAIL", r)
        self.assert_injected("rename", RECORD)
        self.assert_injected("unlink", RECORD)
        self.start_sms(self.otp_dir)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", "the code failed after the error cleared, below the limit of compared codes")
        r = self.login(code + PIN)
        self.assert_used(r, code, 2, "the same code passed a second login")

    @unittest.skipUnless(strace_works(), "no strace, or no ptrace")
    def test_failed_sync_of_the_directory(self):
        """The move of the record before the comparison is not on the disk: the right code fails, and it is used."""
        code = self.first_code()
        self.start_sms_with_faults("fsync", "1")
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "FAIL", "the code passed while the sync of the code directory failed")
        self.assert_injected("fsync", "")
        self.start_sms(self.otp_dir)
        r = self.login(code + PIN)
        self.assert_used(r, code, 2, "the code passed after the sync of the code directory failed")

    @unittest.skipUnless(strace_works(), "no strace, or no ptrace")
    def test_failed_put_back(self):
        """A wrong code: the record with the new count cannot get its mode, get on the disk or get its name. The code is dead.

        The numbers are the calls of a script process from its first request (a challenge that shows a valid record
        makes none of these calls): rename 1 moves the record away, fsync 1 syncs the directory.
        """
        for call, when in (("fchmod", "1"), ("fsync", "2"), ("rename", "2")):
            with self.subTest(call=call):
                self.start_sms(self.otp_dir)
                self.login("x")
                code = self.codes()[-1]
                self.start_sms_with_faults(call, when)
                r = self.login(self.wrong(code, 1) + PIN)
                self.assertEqual(r.status_name, "FAIL", r)
                self.assert_injected(call)
                self.assertEqual(self.code_files(), [], "a record after a failed put-back")
                self.assertEqual(self.private_files(), [], "a private file after a failed put-back")
                self.start_sms(self.otp_dir)
                n = len(self.codes())
                r = self.login(code + PIN)
                self.assert_used(r, code, n + 1, "the code passed after its put-back failed")

    @unittest.skipUnless(strace_works(), "no strace, or no ptrace")
    def test_failed_rename_of_the_challenge(self):
        """The code went out, but its record cannot get its name: the challenge fails, and the code never passes."""
        # with the directory, the first rename of a script is the one of the record
        os.makedirs(self.otp_dir, 0o700, exist_ok=True)
        self.start_sms_with_faults("rename", "1")
        r = self.login("x")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertFalse(self.challenged(r), "a challenge for a code without a record")
        self.assert_injected("rename")
        (code,) = self.codes()
        self.assertEqual(self.code_files(), [], "a record after a failed rename")
        self.start_sms(self.otp_dir)
        r = self.login(code + PIN)
        codes = self.assert_used(r, code, 2, "the code passed without a record")
        r = self.login(codes[1] + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_locked_directory_with_another_mode(self):
        """Another process holds the lock of a code directory with mode 0755: the script refuses the directory at once."""
        os.makedirs(self.otp_dir, exist_ok=True)
        os.chmod(self.otp_dir, 0o755)
        fd = os.open(self.otp_dir, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            r = self.login("x")
        finally:
            os.close(fd)
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertFalse(self.challenged(r), "a challenge for a directory with mode 0755")
        self.assert_refused()
        self.assertEqual(self.codes(), [], "a code was sent for a directory with mode 0755")

    @needs_proc_locks
    def test_directory_replaced_while_a_challenge_waits(self):
        """A challenge waits for the lock while the code directory is replaced by one with mode 0755: it refuses that one."""
        os.makedirs(self.otp_dir, 0o700, exist_ok=True)
        with self.d.connect() as c, ThreadPoolExecutor(1) as pool:
            s = c.session()
            with self.directory_locked(lambda: pool.submit(s.start, user="alice", authen_type=AUTHEN_TYPE_ASCII), 1) as reply:
                os.rename(self.otp_dir, self.otp_dir + "-old")
                os.mkdir(self.otp_dir)
                os.chmod(self.otp_dir, 0o755)
            r = reply.result()
        self.assertNotIn("SMS serial is", str(r), "a challenge for a directory with mode 0755")
        self.assert_refused()
        self.assertEqual(self.codes(), [], "a code was sent for a directory with mode 0755")
        self.assertEqual(os.listdir(self.otp_dir), [], "a file in the directory with mode 0755")
        self.assertEqual(os.listdir(self.otp_dir + "-old"), [], "a file in the old directory")

    @needs_proc_locks
    def test_directory_mode_changed_while_a_challenge_waits(self):
        """A challenge waits for the lock while the code directory gets mode 0755: it refuses the directory."""
        os.makedirs(self.otp_dir, 0o700, exist_ok=True)
        with self.d.connect() as c, ThreadPoolExecutor(1) as pool:
            s = c.session()
            with self.directory_locked(lambda: pool.submit(s.start, user="alice", authen_type=AUTHEN_TYPE_ASCII), 1) as reply:
                os.chmod(self.otp_dir, 0o755)
            r = reply.result()
        self.assertNotIn("SMS serial is", str(r), "a challenge for a directory with mode 0755")
        self.assert_refused()
        self.assertEqual(self.codes(), [], "a code was sent for a directory with mode 0755")
        self.assertEqual(os.listdir(self.otp_dir), [], "a file in the directory with mode 0755")

    @needs_proc_locks
    @unittest.skipUnless(strace_works(), "no strace, or no ptrace")
    def test_second_maker_of_the_directory_waits(self):
        """A script does not find the code directory and makes its own: the file .keep stops its rename() over the
        directory of the other scripts, so it opens that directory and waits for its lock. One code goes out.
        """
        self.first_code()
        for name in self.code_files():
            os.unlink(os.path.join(self.otp_dir, name))
        self.assertEqual(os.listdir(self.otp_dir), [".keep"])
        # the first open of the code directory in each script finds nothing
        self.start_sms_with_faults("openat", "1", "ENOENT", path=self.otp_dir)
        with ThreadPoolExecutor(1) as pool:
            with self.directory_locked(lambda: pool.submit(self.login, "x"), 1) as reply:
                pass
            r = reply.result()
        self.assertTrue(self.challenged(r), r.prompts)
        self.assert_injected("openat", "")
        self.assertEqual(len(self.codes()), 2, "no new code, or more than one")
        self.assert_no_private_directory()

    @needs_proc_locks
    def test_directory_replaced_while_a_check_waits(self):
        """A check waits for the lock while the code directory is replaced: it uses the new directory, not the old one."""
        code = self.first_code()
        with self.d.connect() as c, ThreadPoolExecutor(1) as pool:
            s = c.session()
            prompt = s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII)
            self.assertEqual(prompt.status_name, "GETPASS", prompt)
            with self.directory_locked(lambda: pool.submit(s.cont, code + PIN), 1) as reply:
                os.rename(self.otp_dir, self.otp_dir + "-old")
                os.mkdir(self.otp_dir, 0o700)
            r = reply.result()
        self.assertEqual(r.status_name, "FAIL", "the check used the record of the old directory")
        os.rmdir(self.otp_dir)
        os.rename(self.otp_dir + "-old", self.otp_dir)
        # the check did not take the code from the old directory
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_mail_program_with_output(self):
        """The output of the mail program goes to stderr, not into the answer of the script to MAVIS."""
        self.scratch_file("sendmail.sh", f'#!/bin/sh\ncat >> "{self.mail}"\necho queued\n', mode=0o755)
        code = self.first_code()
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_mail_program_gets_the_umask_of_the_parent(self):
        """The script sets no umask: the mail program gets the umask of the parent."""
        self.start_sms(self.otp_dir, "umask 022\n")
        umask = os.path.join(os.path.dirname(self.mail), "umask")
        self.scratch_file("sendmail.sh", f'#!/bin/sh\numask > "{umask}"\ncat >> "{self.mail}"\n', mode=0o755)
        self.first_code()
        with open(umask) as f:
            self.assertEqual(f.read().strip(), "0022")

    @unittest.skipUnless(LINUX, "SigIgn in /proc/<pid>/status is Linux only")
    def test_mail_program_gets_the_sigxfsz_action_of_the_parent(self):
        """The script ignores SIGXFSZ, but the mail program gets the default action from MAVIS."""
        status = os.path.join(os.path.dirname(self.mail), "status")
        self.scratch_file("sendmail.sh", f'#!/bin/sh\ncat /proc/$$/status > "{status}"\ncat >> "{self.mail}"\n', mode=0o755)
        self.first_code()
        with open(status) as f:
            ignored = int(re.search(r"^SigIgn:\s*([0-9a-f]+)$", f.read(), re.M)[1], 16)
        self.assertFalse(ignored >> (signal.SIGXFSZ - 1) & 1, "the mail program ignores SIGXFSZ")

    def test_failed_mail(self):
        """A mail program that fails: the challenge fails and keeps no code."""
        self.scratch_file("sendmail.sh", f'#!/bin/sh\ncat >> "{self.mail}"\nexit 1\n', mode=0o755)
        r = self.login("x")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertFalse(self.challenged(r), "a challenge after the mail program failed")
        self.assertEqual(len(self.codes()), 1, "the mail program did not get the code")
        self.assertEqual(os.listdir(self.otp_dir), [".keep"], "a file of the code after the mail program failed")

    def test_utf8_default_layers(self):
        """PERL_UNICODE gives each handle the :utf8 layer: the script still stores and checks codes."""
        self.start_sms(self.otp_dir, "PERL_UNICODE=SDA\nexport PERL_UNICODE\n")
        code = self.first_code()
        r = self.login(self.wrong(code, 1) + PIN)
        self.assertEqual(r.status_name, "FAIL", r)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_script_lives_after_the_time_limit_of_a_sent_code(self):
        """The time limit of a mail program that ended stops: 11 s after a challenge, the same process answers."""
        env = dict(os.environ, SMS_OTP_DIR=self.otp_dir, SENDMAIL=f"'{self.sendmail}'")
        with subprocess.Popen([PERL, SMS_PL], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env) as p:
            try:
                for i in range(2):
                    if i:
                        time.sleep(11)
                        self.assertIsNone(p.poll(), "the script ended after the challenge")
                    line = f"8 {self.wrong(self.codes()[0], 1)}{PIN}\n49 AUTH\n" if i else "49 CHAL\n"
                    p.stdin.write(STDIN_REQUEST(line).encode())
                    p.stdin.flush()
                    answer, deadline = b"", time.monotonic() + 30
                    while not re.search(rb"\n=\d+\n\Z", answer):
                        if not select.select([p.stdout], [], [], max(0, deadline - time.monotonic()))[0]:
                            self.fail(f"no answer within 30 s: {answer!r}")
                        chunk = os.read(p.stdout.fileno(), 4096)
                        if not chunk:
                            self.fail(f"the script ended: {p.wait(10)}, answer {answer!r}")
                        answer += chunk
                    self.assertIn(b"\n6 ACK\n" if i == 0 else b"\n6 NAK\n", answer)
            finally:
                p.kill()
        self.assertEqual(len(self.codes()), 1, "the challenge sent no code")

    def test_mail_program_that_does_not_end(self):
        """The script ends a mail program after 10 s: the challenge fails and keeps no code, and the lock is free again."""
        go, pid = (os.path.join(os.path.dirname(self.mail), name) for name in ("go", "pid"))
        self.scratch_file("sendmail.sh", f'#!/bin/sh\necho $$ > "{pid}"\ncat >> "{self.mail}"\n'
                          f'while [ ! -e "{go}" ]; do sleep 0.1; done\n', mode=0o755)
        try:
            start = time.monotonic()
            with self.d.connect(timeout=30) as c:
                r = c.ascii_login("alice", "x")
            elapsed = time.monotonic() - start
            with open(pid) as f:
                with self.assertRaises(ProcessLookupError, msg="the mail program still runs"):
                    os.kill(int(f.read()), 0)
        finally:
            open(go, "w").close()
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertFalse(self.challenged(r), "a challenge after the mail program was ended")
        self.assertGreaterEqual(elapsed, 10, "the mail program was ended before 10 s")
        (code,) = self.codes()
        self.assertEqual(self.code_files() + self.private_files(), [], "a file of the code after the mail program was ended")
        self.scratch_file("sendmail.sh", f'#!/bin/sh\ncat >> "{self.mail}"\n', mode=0o755)
        r = self.login(code + PIN)
        self.assert_used(r, code, 2, "the code of the ended mail program passed")

    def script_answer(self, p, request):
        """The result (ACK, NAK, ...) of the answer of the script p (run without the daemon) to the request, within 30 s."""
        return re.search(rb"^6 (\w+)$", self.script_reply(p, request), re.M)[1].decode()

    def script_reply(self, p, request):
        """The answer of the script p (run without the daemon) to the request, within 30 s."""
        p.stdin.write(request.encode())
        p.stdin.flush()
        answer, deadline = b"", time.monotonic() + 30
        while not re.search(rb"\n=\d+\n\Z", answer):
            if not select.select([p.stdout], [], [], max(0, deadline - time.monotonic()))[0]:
                self.fail(f"no answer within 30 s: {answer[-40:]!r}")
            chunk = os.read(p.stdout.fileno(), 65536)
            if not chunk:
                self.fail(f"the script ended: {p.wait(10)}")
            answer += chunk
        return answer

    def test_utf8_user_name(self):
        """PERL_UNICODE gives the standard handles the :utf8 layer: a user name and a PIN that are not Latin-1 keep the
        bytes of the request in the code, the mail and the answers."""
        env = dict(os.environ, SMS_OTP_DIR=self.otp_dir, SENDMAIL=f"'{self.sendmail}'", PERL_UNICODE="SDA")
        request = STDIN_REQUEST("{}").replace("4 alice", "4 \u0142ukasz").format
        with open(self.stderr, "a") as err, subprocess.Popen([PERL, SMS_PL], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                                              stderr=err, env=env) as p:
            try:
                challenge = self.script_reply(p, request("49 CHAL\n"))
                with open(self.mail, "rb") as f:
                    mail = f.read()
                login = self.script_reply(p, request(f"8 {self.codes()[0]}p\u0119n\n49 AUTH\n")) if b"\n6 ACK\n" in challenge else b""
            finally:
                p.kill()
        self.assertIn("\n4 \u0142ukasz\n6 ACK\n".encode(), challenge)
        self.assertIn("Subject: OTP for user \u0142ukasz\n".encode(), mail)
        # the rest of the password goes to the next module
        self.assertIn("\n4 \u0142ukasz\n6 ACK\n8 p\u0119n\n".encode(), login, "the code of the user failed")

    def test_utf8_directory_name_in_the_message(self):
        """PERL_UNICODE gives STDERR the :utf8 layer: the message for a refused directory has the bytes of its name."""
        otp_dir = os.path.join(os.path.dirname(self.mail), "\u0142otp")
        os.mkdir(otp_dir)
        os.chmod(otp_dir, 0o755)
        env = dict(os.environ, SMS_OTP_DIR=otp_dir, SENDMAIL=f"'{self.sendmail}'", PERL_UNICODE="SDA")
        with subprocess.Popen([PERL, SMS_PL], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env) as p:
            try:
                result = self.script_answer(p, STDIN_REQUEST("49 CHAL\n"))
            finally:
                p.kill()
            message = p.stderr.read()
        self.assertEqual(result, "NAK")
        self.assertIn(f"{otp_dir} is not a directory of uid {os.geteuid()} with mode 0700".encode(), message)

    def test_mail_larger_than_the_pipe_to_a_child_that_does_not_read(self):
        """A child of the mail program keeps the pipe and does not read: the time limit also ends the write of the mail."""
        go, pid = (os.path.join(os.path.dirname(self.mail), name) for name in ("go", "pid"))
        # the background child of a shell without job control reads /dev/null: fd 3 gives it the pipe
        self.scratch_file("sendmail.sh", f'#!/bin/sh\nexec 3<&0\n(while [ ! -e "{go}" ]; do sleep 0.1; done) <&3 &\n'
                          f'echo $! > "{pid}"\nwait\n', mode=0o755)
        env = dict(os.environ, SMS_OTP_DIR=self.otp_dir, SENDMAIL=f"'{self.sendmail}'")
        try:
            with open(self.stderr, "a") as err, subprocess.Popen([PERL, SMS_PL], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                                                  stderr=err, env=env) as p:
                try:
                    start = time.monotonic()
                    result = self.script_answer(p, BIG_CHAL)
                    elapsed = time.monotonic() - start
                    with open(pid) as f:
                        os.kill(int(f.read()), 0)  # the child still has the pipe
                finally:
                    p.kill()
        finally:
            open(go, "w").close()
            # also if the scratch directory is removed before the child sees "go"
            with contextlib.suppress(OSError, ValueError), open(pid) as f:
                os.kill(int(f.read()), signal.SIGKILL)
        self.assertEqual(result, "NAK")
        self.assertLess(elapsed, 15, "the write of the mail did not end at the time limit")
        self.assertEqual(self.code_files() + self.private_files(), [], "a file of the code after the mail program was ended")

    def test_mail_program_that_closes_its_input(self):
        """A mail program that closes stdin before it reads a mail larger than a pipe: the script lives, and the challenge
        fails at once, not at the time limit."""
        self.scratch_file("sendmail.sh", "#!/bin/sh\nexec 0<&-\nexec sleep 30\n", mode=0o755)
        env = dict(os.environ, SMS_OTP_DIR=self.otp_dir, SENDMAIL=f"'{self.sendmail}'")
        with open(self.stderr, "a") as err, subprocess.Popen([PERL, SMS_PL], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                                              stderr=err, env=env) as p:
            try:
                start = time.monotonic()
                result = self.script_answer(p, BIG_CHAL)
                elapsed = time.monotonic() - start
            finally:
                p.kill()
        self.assertEqual(result, "NAK")
        self.assertLess(elapsed, 5, "the script did not stop the mail program after the failed write")
        self.assertEqual(self.code_files() + self.private_files(), [], "a file of the code after the mail program failed")

    def test_mail_program_that_ends_before_it_reads(self):
        """A mail program that ends with status 0 before it reads a mail larger than a pipe: the challenge fails and keeps
        no code."""
        self.scratch_file("sendmail.sh", "#!/bin/sh\nexit 0\n", mode=0o755)
        env = dict(os.environ, SMS_OTP_DIR=self.otp_dir, SENDMAIL=f"'{self.sendmail}'")
        with open(self.stderr, "a") as err, subprocess.Popen([PERL, SMS_PL], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                                              stderr=err, env=env) as p:
            try:
                result = self.script_answer(p, BIG_CHAL)
            finally:
                p.kill()
        self.assertEqual(result, "NAK")
        self.assertEqual(self.code_files() + self.private_files(), [], "a code for a mail that the mail program did not read")

    def test_mail_program_that_takes_the_mail_after_9_5_s(self):
        """The time limit of the write is 10 s from its start, not from the start of a whole second of the system time."""
        self.scratch_file("sendmail.sh", f'#!/bin/sh\nsleep 9.5\ncat >> "{self.mail}"\n', mode=0o755)
        env = dict(os.environ, SMS_OTP_DIR=self.otp_dir, SENDMAIL=f"'{self.sendmail}'")
        with open(self.stderr, "a") as err, subprocess.Popen([PERL, SMS_PL], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                                              stderr=err, env=env) as p:
            try:
                time.sleep(0.5)  # perl compiles the script
                # the request at 0.55 s into a second of the system time: a limit in whole seconds would end after 9.45 s or
                # less, also if the script reads the clock up to 0.45 s later
                time.sleep((0.55 - time.time() % 1) % 1)
                result = self.script_answer(p, BIG_CHAL)
            finally:
                p.kill()
        self.assertEqual(result, "ACK")
        self.assertEqual(len(self.codes()), 1, "the mail program did not get the code")

    def test_failed_write_of_the_code_file(self):
        """The script cannot write the record of a new code: the challenge fails before the mail."""
        # a file size limit of 0 for the script (writes fail with EFBIG), not for the mail program
        self.start_sms(self.otp_dir, "ulimit -S -f 0\n")
        self.scratch_file("sendmail.sh", f'#!/bin/sh\nulimit -S -f "$(ulimit -H -f)"\ncat >> "{self.mail}"\n', mode=0o755)
        r = self.login("x")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertFalse(self.challenged(r), "a challenge for a code that the script did not write")
        self.assertEqual(self.codes(), [], "a mail for a code that the script did not write")
        self.assertEqual(self.code_files() + self.private_files(), [], "a file of a code that the script did not write")

    @needs_proc_locks
    def test_challenge_waits_for_a_check_that_removes_the_code(self):
        """A check takes the code while a challenge waits for the lock: the challenge sends a new code."""
        code = self.first_code()
        (name,) = self.code_files()
        with self.d.connect() as c, ThreadPoolExecutor(1) as pool:
            s = c.session()
            with self.directory_locked(lambda: pool.submit(s.start, user="alice", authen_type=AUTHEN_TYPE_ASCII), 1) as prompt:
                # as a check of the right code does, with the lock held
                os.unlink(os.path.join(self.otp_dir, name))
            self.assertEqual(prompt.result().status_name, "GETPASS")
            codes = self.codes()
            self.assertEqual(len(codes), 2, "no new code at the challenge")
            r = s.cont(codes[1] + PIN)
        self.assertEqual(r.status_name, "PASS", f"the new code of the challenge failed (the first code was {code})")

    def expired_code_files(self, mode, *names):
        """The code directory with mode, and an expired code file for each name; the paths of the files."""
        os.makedirs(self.otp_dir, exist_ok=True)
        os.chmod(self.otp_dir, mode)
        paths = [os.path.join(self.otp_dir, name * 64) for name in names]
        for path in paths:
            with open(path, "w") as f:
                f.write("serial=1\n")
            os.utime(path, (time.time() - 3600,) * 2)
        return paths

    def run_to_end(self):
        """The script with no request: it cleans up at its end."""
        with open(self.stderr, "a") as err:
            subprocess.run([PERL, SMS_PL], input=b"", stderr=err, timeout=30, check=True, env=dict(os.environ, SMS_OTP_DIR=self.otp_dir))

    def test_cleanup_skips_a_locked_directory(self):
        """At its end the script removes the expired code files, but not while another process holds the directory lock."""
        expired, = self.expired_code_files(0o700, "a")
        fd = os.open(self.otp_dir, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            self.run_to_end()
        finally:
            os.close(fd)
        self.assertTrue(os.path.exists(expired), "the script cleaned up a locked directory")
        self.run_to_end()
        self.assertFalse(os.path.exists(expired), "the script did not remove an expired code file")

    def test_cleanup_keeps_other_files(self):
        """The script removes only its expired files: 64 lowercase hexadecimal digits, maybe with a dot and 16 more.

        A record expires with its time in the file, other files with their age. The script keeps a record that has
        not expired (also when it is old), 64 other letters, 64 hexadecimal digits with a newline after them, a
        private file that is new, the file .keep, and a directory and a symbolic link with the name of a record.
        """
        code, newline, fresh, *others = self.expired_code_files(0o700, "a", "b", "c", "g", "D")
        os.rename(newline, newline + "\n")
        os.utime(fresh)
        md5 = hashlib.md5(b"123456").hexdigest()
        expired, valid = (os.path.join(self.otp_dir, t * 64) for t in "12")
        for path, expires in ((expired, -60), (valid, 100)):
            with open(path, "w") as f:
                f.write(f"serial=1\nhash={md5}\nexpires={int(time.time()) + expires}\nwrong=0\n")
        os.utime(valid, (time.time() - 3600,) * 2)
        private_old, private_new = (os.path.join(self.otp_dir, "e" * 64 + "." + t * 16) for t in "01")
        for path in (private_old, private_new):
            open(path, "w").close()
        os.utime(private_old, (time.time() - 3600,) * 2)
        keep = os.path.join(self.otp_dir, ".keep")
        open(keep, "w").close()
        os.utime(keep, (time.time() - 3600,) * 2)
        directory, link = (os.path.join(self.otp_dir, t * 64) for t in "34")
        os.mkdir(directory)
        os.symlink(code, link)
        for path in (directory, link):
            os.utime(path, (time.time() - 3600,) * 2, follow_symlinks=False)
        self.run_to_end()
        for path in (code, expired, private_old):
            self.assertFalse(os.path.exists(path), f"the script did not remove {os.path.basename(path)!r}")
        for path in [newline + "\n", fresh, valid, private_new, keep, directory, link] + others:
            self.assertTrue(os.path.lexists(path), f"the script removed {os.path.basename(path)!r}")

    def test_cleanup_in_a_refused_directory(self):
        """The script does not clean up a code directory that it refuses (here mode 0755)."""
        (expired,) = self.expired_code_files(0o755, "a")
        self.run_to_end()
        self.assertTrue(os.path.exists(expired), "the script removed a file from a directory with mode 0755")
        self.assert_refused()

    def test_umask_777(self):
        """With umask 0777 the script still makes its directory with mode 0700 and its code file with mode 0600."""
        self.start_sms(self.otp_dir, "umask 0777\n")
        code = self.first_code()
        self.assertEqual(stat.S_IMODE(os.lstat(self.otp_dir).st_mode), 0o700)
        (name,) = self.code_files()
        self.assertEqual(stat.S_IMODE(os.lstat(os.path.join(self.otp_dir, name)).st_mode), 0o600)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    @unittest.skipUnless(strace_works(), "no strace, or no ptrace")
    def test_two_first_challenges_with_umask_777(self):
        """Two challenges at the same time make the code directory and the code file, with umask 0777: both pass.

        strace makes each chmod call wait 0.5 s: a script that sets the mode after it made the directory or the file
        shows them with mode 0000 to the other challenge meanwhile.
        """
        self.start_sms(self.otp_dir, "umask 0777\n", STRACE_DELAY)
        with ThreadPoolExecutor(2) as pool:
            results = list(pool.map(lambda _: self.login("x"), range(2)))
        self.assertEqual([self.challenged(r) for r in results], [True, True], [r.prompts for r in results])
        self.assertEqual(len(self.codes()), 1, "two codes for two challenges at the same time")
        self.assert_no_private_directory()

    @needs_proc_locks
    def test_two_first_challenges_send_one_code(self):
        """Two challenges at the same time: the second waits for the lock while the first sends the code. One code, which passes.

        The mail program of the first challenge waits until the second script waits for the lock of the code directory.
        """
        go = os.path.join(os.path.dirname(self.mail), "go")
        self.scratch_file("sendmail.sh", f'#!/bin/sh\ncat >> "{self.mail}"\nwhile [ ! -e "{go}" ]; do sleep 0.05; done\n', mode=0o755)
        with ThreadPoolExecutor(2) as pool:
            replies = [pool.submit(self.login, "x") for _ in range(2)]
            try:
                # below the time limit of the mail program (10 s)
                deadline = time.monotonic() + 8
                # the mail of the first challenge is written: its mail program runs, and the code directory is there
                while not self.codes():
                    self.assertLess(time.monotonic(), deadline, "no challenge sent a code")
                    time.sleep(0.02)
                fd = os.open(self.otp_dir, os.O_RDONLY | os.O_DIRECTORY)
                try:
                    while self.lock_waiters(fd) < 1:
                        self.assertLess(time.monotonic(), deadline, "the second challenge does not wait for the lock of the code directory")
                        time.sleep(0.02)
                finally:
                    os.close(fd)
            finally:
                open(go, "w").close()
            results = [reply.result() for reply in replies]
        self.assertEqual([self.challenged(r) for r in results], [True, True], [r.prompts for r in results])
        (code,) = self.codes()
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def start_sms_with_a_size_limit(self, limit, faults="", when=""):
        """A new daemon on the same code directory: the writes of the script fail after limit bytes.

        faults: system calls that fail with EIO too (when: their numbers); the log of strace has the writes. The mail
        program has no file size limit.
        """
        prlimit = f'"{shutil.which("prlimit")}" --fsize={limit}: '
        if faults:
            self.start_sms_with_faults(faults, when, inner=prlimit, trace="write")
        else:
            self.start_sms(self.otp_dir, "", prlimit)
        self.scratch_file("sendmail.sh", f'#!/bin/sh\nulimit -S -f "$(ulimit -H -f)"\ncat >> "{self.mail}"\n', mode=0o755)

    def private_files(self):
        return [f for f in os.listdir(self.otp_dir) if len(f) == 81]

    def assert_no_private_directory(self):
        """No directory "<code directory>.<tag>" of make_dir() stays in the parent."""
        parent, name = os.path.split(self.otp_dir)
        left = [f for f in os.listdir(parent) if re.fullmatch(re.escape(name) + r"\.[0-9a-f]{16}", f)]
        self.assertEqual(left, [], "a private directory of a script stayed")

    @unittest.skipUnless(shutil.which("prlimit"), "no prlimit")
    def test_failed_write_of_the_wrong_code_count(self):
        """The record with the count of wrong codes has 87 bytes, and its write fails after 50: the code is dead."""
        code = self.first_code()
        self.start_sms_with_a_size_limit(50)
        r = self.login(self.wrong(code, 1) + PIN)
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertEqual(self.code_files(), [], "a record after a failed write")
        self.start_sms(self.otp_dir)
        r = self.login(code + PIN)
        self.assert_used(r, code, 2, "the code passed after the script could not write its count of wrong codes")

    @unittest.skipUnless(shutil.which("prlimit") and strace_works(), "no prlimit or strace")
    def test_failed_write_of_the_wrong_code_count_and_failed_unlink(self):
        """The write of the count fails after 50 bytes, and its unlink fails too: the part stays under a private name only.

        unlink 1 removes the record that the check took; the limit is for the check only.
        """
        code = self.first_code()
        self.start_sms_with_a_size_limit(50, "unlink", "2")
        r = self.login(self.wrong(code, 1) + PIN)
        self.assertEqual(r.status_name, "FAIL", r)
        with open(self.strace_log) as f:
            log = f.read()
        self.assertRegex(log, r"(?m)^write\(\d+<" + re.escape(self.otp_dir) + PRIVATE + r">, .*\) += 50$")
        self.assert_injected("unlink")
        self.assertEqual(self.code_files(), [], "a record after a failed write")
        self.assertTrue(self.private_files(), "unlink did not fail: no private file stayed")
        self.start_sms(self.otp_dir)
        r = self.login(code + PIN)
        self.assert_used(r, code, 2, "the code passed after a failed write of its count and a failed unlink")

    @unittest.skipUnless(shutil.which("prlimit") and strace_works(), "no prlimit or strace")
    def test_failed_write_of_the_challenge_and_failed_unlink(self):
        """The write of the record of a new code fails after 70 bytes, and unlink fails too: no mail.

        The part (with hash and expires) stays under a private name; the next challenge does not show it.
        """
        self.start_sms_with_a_size_limit(70, "unlink")
        r = self.login("x")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertFalse(self.challenged(r), "a challenge for a code that the script did not store")
        self.assert_injected("unlink")
        self.assertEqual(self.codes(), [], "a mail for a code that the script did not store")
        self.assertEqual(self.code_files(), [], "a record of a failed write")
        self.assertTrue(self.private_files(), "unlink did not fail: no private file stayed")
        self.start_sms(self.otp_dir)
        self.login("x")
        (code,) = self.codes()
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    @unittest.skipUnless(shutil.which("setfacl"), "no setfacl")
    def test_default_acl_without_write(self):
        """A default ACL of the code directory without the write bit: the code file still gets mode 0600."""
        os.makedirs(self.otp_dir, 0o700, exist_ok=True)
        acl = subprocess.run(["setfacl", "-d", "-m", "u::r-x,g::---,o::---", self.otp_dir], capture_output=True, check=False)
        if acl.returncode:
            self.skipTest(f"no default ACL here: {acl.stderr.decode().strip()}")
        code = self.first_code()
        (name,) = self.code_files()
        self.assertEqual(stat.S_IMODE(os.lstat(os.path.join(self.otp_dir, name)).st_mode), 0o600)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    @unittest.skipUnless(shutil.which("setfacl"), "no setfacl")
    def test_new_directory_under_a_default_acl_without_write(self):
        """A default ACL of the parent without the write bit: the script still makes the code directory with mode 0700."""
        parent = os.path.join(os.path.dirname(self.mail), "acl")
        os.mkdir(parent, 0o700)
        acl = subprocess.run(["setfacl", "-d", "-m", "u::r-x,g::---,o::---", parent], capture_output=True, check=False)
        if acl.returncode:
            self.skipTest(f"no default ACL here: {acl.stderr.decode().strip()}")
        self.start_sms(os.path.join(parent, "otp"))
        code = self.first_code()
        self.assertEqual(stat.S_IMODE(os.lstat(self.otp_dir).st_mode), 0o700)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def code_file_path(self):
        """The path of the code file of alice and the address of the test."""
        with self.d.connect() as c:
            address = c.sock.getsockname()[0]
        os.makedirs(self.otp_dir, 0o700, exist_ok=True)
        return os.path.join(self.otp_dir, "".join(hashlib.md5(t.encode()).hexdigest() for t in ("alice", address)))

    def write_record(self, text):
        with open(self.code_file_path(), "w") as f:
            f.write(text)

    def test_complete_record(self):
        """A record that the test writes in the format of the script: the challenge shows it, and its code passes.

        The tests of records that the script must not use write the same format with one change.
        """
        self.write_record(f"serial=1\nhash={hashlib.md5(b'123456').hexdigest()}\nexpires={int(time.time()) + 100}\nwrong=2\n")
        r = self.login("123456" + PIN)
        self.assertEqual(r.status_name, "PASS", r)
        self.assertTrue(any("SMS serial is 1" in str(p) for p in r.prompts), r.prompts)
        self.assertEqual(self.codes(), [], "a new code for a valid record")

    def test_record_without_hash(self):
        """A record that has not expired, with a serial but no hash: the challenge sends a new code."""
        self.write_record(f"serial=1\nexpires={int(time.time()) + 100}\nwrong=0\n")
        code = self.first_code()
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_expired_record(self):
        """A complete record that has expired: the challenge sends a new code, and the old code fails."""
        # 60 s: time(NULL) of glibc in Perl can lag some milliseconds behind time.time()
        self.write_record(f"serial=1\nhash={hashlib.md5(b'123456').hexdigest()}\nexpires={int(time.time()) - 60}\nwrong=0\n")
        code = self.first_code()
        if code != "123456":
            r = self.login("123456" + PIN)
            self.assertEqual(r.status_name, "FAIL", r)
        r = self.login(self.codes()[-1] + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_record_with_3_wrong_codes(self):
        """A record that has not expired, with a count of 3 wrong codes: the challenge sends a new code, and the old code fails."""
        self.write_record(f"serial=1\nhash={hashlib.md5(b'123456').hexdigest()}\nexpires={int(time.time()) + 100}\nwrong=3\n")
        code = self.first_code()
        if code != "123456":
            r = self.login("123456" + PIN)
            self.assertEqual(r.status_name, "FAIL", r)
        r = self.login(self.codes()[-1] + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_record_with_3_wrong_codes_at_the_check(self):
        """The record gets a count of 3 wrong codes after the challenge showed it: the right code fails."""
        md5 = hashlib.md5(b"123456").hexdigest()
        self.write_record(f"serial=1\nhash={md5}\nexpires={int(time.time()) + 100}\nwrong=0\n")
        with self.d.connect() as c:
            s = c.session()
            prompt = s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII)
            self.assertIn("SMS serial is 1", str(prompt))
            self.write_record(f"serial=1\nhash={md5}\nexpires={int(time.time()) + 100}\nwrong=3\n")
            r = s.cont("123456" + PIN)
        self.assertEqual(r.status_name, "FAIL", "the code passed with a count of 3 wrong codes")

    def test_record_with_an_empty_serial(self):
        """A record that has not expired, with a hash but an empty serial: the challenge sends a new code."""
        self.write_record(f"serial=\nhash={hashlib.md5(b'123456').hexdigest()}\nexpires={int(time.time()) + 100}\nwrong=0\n")
        code = self.first_code()
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_record_name_that_is_a_directory(self):
        """A directory has the name of the record: the script cannot store the code after the mail, so the challenge fails."""
        os.mkdir(self.code_file_path())
        r = self.login("x")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertFalse(self.challenged(r), "a challenge for a code that the script cannot store")
        self.assertEqual(len(self.codes()), 1, "the mail program did not get the code")

    def assert_refused(self):
        with open(self.stderr) as f:
            self.assertIn(f"{self.otp_dir} is not a directory of uid {os.geteuid()} with mode 0700", f.read())

    def test_directory_with_another_mode(self):
        code = self.first_code()
        # the script makes the directory with mode 0700
        self.assertEqual(stat.S_IMODE(os.lstat(self.otp_dir).st_mode), 0o700)
        os.chmod(self.otp_dir, 0o755)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "FAIL", "a code passed from a directory with mode 0755")
        self.assertFalse(self.challenged(r), "a challenge for a directory with mode 0755")
        self.assert_refused()
        self.assertEqual(self.codes(), [code], "a code was sent for a directory with mode 0755")
        # the code is still there: with mode 0700 it passes
        os.chmod(self.otp_dir, 0o700)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", r)

    def test_directory_with_the_setgid_bit(self):
        """A new directory can get the setgid bit from its parent: mode 2700 is good too."""
        code = self.first_code()
        os.chmod(self.otp_dir, 0o2700)
        if stat.S_IMODE(os.lstat(self.otp_dir).st_mode) != 0o2700:
            self.skipTest("the kernel does not keep the setgid bit for the group of the directory")
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "PASS", "a code failed from a directory with mode 2700")

    def test_directory_that_is_a_symbolic_link_with_a_slash(self):
        """SMS_OTP_DIR with a slash at the end, as the default /tmp/sms-otp/: a symbolic link is refused too."""
        os.mkdir(self.otp_dir + "-real", 0o700)
        os.symlink(self.otp_dir + "-real", self.otp_dir)
        self.start_sms(self.otp_dir + "/")
        self.otp_dir = self.otp_dir.rstrip("/")
        r = self.login("x")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertFalse(self.challenged(r), "a challenge for a directory behind a symbolic link")
        self.assert_refused()
        self.assertEqual(self.codes(), [], "a code was sent for a directory behind a symbolic link")

    def test_directory_that_is_a_symbolic_link(self):
        code = self.first_code()
        os.rename(self.otp_dir, self.otp_dir + "-real")
        os.symlink(self.otp_dir + "-real", self.otp_dir)
        r = self.login(code + PIN)
        self.assertEqual(r.status_name, "FAIL", "a code passed from a directory behind a symbolic link")
        self.assertFalse(self.challenged(r), "a challenge for a directory behind a symbolic link")
        self.assert_refused()
        self.assertEqual(self.codes(), [code], "a code was sent for a directory behind a symbolic link")

    def test_directory_of_another_user(self):
        """A directory with mode 0700 that another user owns (here /root): the script cannot open it and refuses it."""
        st = os.lstat("/root") if os.path.lexists("/root") else None
        if not st or not stat.S_ISDIR(st.st_mode) or stat.S_IMODE(st.st_mode) != 0o700 or st.st_uid == os.geteuid():
            self.skipTest("/root is not a directory of another user with mode 0700")
        self.start_sms("/root")
        r = self.login("x")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertFalse(self.challenged(r), "a challenge for a directory of another user")
        self.assert_refused()
        self.assertEqual(self.codes(), [], "a code was sent for a directory of another user")

    @unittest.skipUnless(FAKEROOT, "no fakeroot")
    def test_open_directory_of_another_user(self):
        """The script runs as root and can open a directory with mode 0700 of uid 65534: it refuses the directory.

        The test run has no other uid, so fakeroot gives the script this view; the real owner does not change. The
        script runs on stdin: the daemon ends fakeroot with SIGTERM, which leaves its faked process.
        """
        os.makedirs(self.otp_dir, 0o700, exist_ok=True)
        env = dict(os.environ, SMS_OTP_DIR=self.otp_dir, SENDMAIL=f"'{self.sendmail}'", FAKEROOTDONTTRYCHOWN="1")
        p = subprocess.run([FAKEROOT, "sh", "-c", 'chown 65534 "$SMS_OTP_DIR" && exec "$@"', "sh", PERL, SMS_PL],
                           input=STDIN_REQUEST("49 CHAL\n").encode(), capture_output=True, env=env, timeout=30, check=False)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertNotIn(b"SMS serial is", p.stdout, "a challenge for a directory of another user")
        self.assertIn(f"{self.otp_dir} is not a directory of uid 0 with mode 0700".encode(), p.stderr)
        self.assertEqual(self.codes(), [], "a code was sent for a directory of another user")
        self.assertEqual(os.listdir(self.otp_dir), [], "a file in the directory of another user")


# The fault matrix: the script runs on stdin, one process for each request (see SmsFaultMatrix)
MATRIX_TRACE = ",".join("?" + c for c in (
    "openat", "read", "write", "close", "fstat", "newfstatat", "statx", "flock", "fsync", "fchmod", "chmod",
    "fchmodat", "rename", "renameat", "renameat2", "unlink", "unlinkat", "mkdir", "mkdirat", "rmdir", "getdents64"))
MATRIX_ADDRESS = "10.0.0.1"
# name: steps (C challenge, W wrong code, R right code), and the steps that get faults (from, to); the steps after
# them run after the end of the error
MATRIX_SCENARIOS = {
    "check": ("CWWWRRR", 0, 5), "right": ("CRRR", 1, 3), "below": ("CWRR", 1, 2), "below2": ("CWWRR", 2, 3),
    "reuse": ("CCRR", 1, 2), "expired": ("CRR", 0, 1),
}
MATRIX_KEY = "".join(hashlib.md5(t.encode()).hexdigest() for t in ("alice", MATRIX_ADDRESS))
MATRIX_LSTAT = ("newfstatat", "statx")


def matrix_effects(step, label, call, fault):
    """What a fault at a storage call of request step may do: one effect, two only for M and C (see SmsFaultMatrix)."""
    if label == "C":
        return {"normal", "normal-dead"}
    eio = fault == "error=EIO"
    if fault == "signal=KILL":
        if step == "C":
            return {"lost-mail" if label == "P7" else "lost-none"}
        return {"lost-keep" if label in ("L", "T1", "R") else "lost-dead"}
    if step == "C":
        if label == "M":
            return {"normal", "fail-none"}
        if label == "L":
            # an open of the directory that finds nothing makes one; after a failed lstat the next round locks again
            again = call == "openat" and fault == "error=ENOENT" or call in MATRIX_LSTAT and eio
            return {"normal" if again else "fail-none"}
        if label == "R":
            return {"normal" if call == "close" else "newcode"}
        if label == "P0":
            return {"normal"}
        return {"fail-mail" if label == "P7" else "fail-none"}
    if label == "L":
        return {"normal" if call in MATRIX_LSTAT and eio else "fail-keep"}
    if label == "R":
        return {"fail-keep"}
    if label == "P0" or label == "T3" and call == "close":
        return {"normal"}
    if label == "T4":
        # from then on the private file stays, so the put-back of a wrong code cannot make its file
        return {"fail-dead" if step == "W" and not eio else "normal"}
    return {"fail-dead"}


def matrix_simulate(steps, fault, effect):
    """The answers ("CHAL", "PASS", "FAIL" or None), the record after each step (None or (code, count of wrong
    codes); code: the number of its mail) and the number of mails, for effect at step fault."""
    record = None
    mails, answers, records = 0, [], []
    for i, step in enumerate(steps):
        e = effect if i == fault else "normal"
        if step == "C":
            if e in ("normal", "normal-dead") and record:
                answers.append("CHAL")
            elif e in ("normal", "normal-dead", "newcode"):
                mails += 1
                record = (mails, 0)
                answers.append("CHAL")
            else:
                mails += e.endswith("-mail")
                answers.append("FAIL" if e.startswith("fail") else None)
        elif e in ("normal", "normal-dead"):
            if record is None:
                answers.append("FAIL")
            elif step == "R" and record[0] == mails:
                answers.append("PASS")
                record = None
            else:
                record = (record[0], record[1] + 1) if record[1] < 2 else None
                answers.append("FAIL")
        else:
            answers.append("FAIL" if e.startswith("fail") else None)
            record = record if e.endswith("-keep") else None
        if e == "normal-dead":
            record = None
        records.append(record)
    return answers, records, mails


def matrix_paths(d):
    """A pattern for the paths of the code directory d in a strace line (-y prints the path of a descriptor)."""
    return re.compile(r'["<](' + re.escape(d) + r'(?:[/.][^"<>]*)?)[">]')


def matrix_mask(path):
    """The path without the tag of the process."""
    return re.sub(r"\.[0-9a-f]{16}(?=/|$)", ".TAG", path)


def matrix_private_label(call, line, state):
    """The label of a call on the private file of the process; state holds what the request did before."""
    if call.startswith("rename"):
        return "P7"
    if call == "openat":
        state["creating"] = "O_CREAT" in line
    if call in ("openat", "fstat", "close"):
        return {"openat": "P2", "fstat": "P2", "close": "P6"}[call] if state["creating"] else "T3"
    if call == "read":
        state["read"] = True
        return "T3"
    if call in ("fchmod", "write", "fsync"):
        return {"fchmod": "P3", "write": "P4", "fsync": "P5"}[call]
    if state["read"] and not state["taken"]:
        # stat and unlink of the private file after the read of a take; a later stat looks for a leftover
        state["taken"] = call.startswith("unlink")
        return "T4"
    return "P0"


def matrix_calls(lines, d):
    """The storage calls in the strace log of one request: (system call, its ordinal, label, path in d, the later
    calls of that system call are storage calls too)."""
    paths = matrix_paths(d)
    record = "/" + MATRIX_KEY
    count = collections.Counter()
    calls = []
    answered = False
    state = {"creating": False, "read": False, "taken": False}
    for line in lines:
        m = re.match(r"(\w+)\(", line)
        if not m:
            continue
        call = m[1]
        count[call] += 1
        answered = answered or line.startswith("write(1<")
        found = paths.findall(line)
        p = found[0][len(d):] if found else None
        if p is None:
            label = None
        elif answered:
            label = "C"
        elif p == "":
            label = "T2" if call == "fsync" else "L"
        elif p == record:
            label = "T1" if call.startswith("rename") else "R"
        elif re.fullmatch(re.escape(record) + r"\.[0-9a-f]{16}", p):
            label = matrix_private_label(call, line, state)
        elif p.startswith(".") or p == "/.keep":
            label = "M"
        else:
            raise AssertionError(f"a call that the matrix does not know: {line}")
        calls.append((call, count[call], label, p))
    return [(call, n, label, p, all(q is not None for c, k, _, q in calls if c == call and k > n))
            for call, n, label, p in calls if label is not None]


def matrix_faults(call, label, path, later_storage):
    """The strace inject values for one storage call (path in the code directory)."""
    if call == "close" and path == "":
        # strace does not run a close() that it fails: the lock would stay (a real close() frees it)
        return []
    if label == "C":
        return ["error=EIO"]
    faults = ["error=EIO", "signal=KILL"]
    if later_storage and call not in ("openat", "read", "write", "close", "fstat"):
        # Perl uses these for other files too, also after a fault that changes the path of the request
        faults.append("error=EIO+")
    if call == "openat":
        faults.append("error=ENOENT")
    return faults


@unittest.skipUnless(os.path.isfile(SMS_PL), "the installation has no Perl back-ends")
@unittest.skipUnless(strace_works(), "no strace, or no ptrace")
class SmsFaultMatrix(DaemonTestCase):
    """Each storage call of the script fails one time, fails from then on, or ends the process: requirement 4.

    The cases come from a trace of each scenario, so a storage call that a change adds becomes a case, also with the
    system call names of another architecture. The script runs on stdin, one process for each request: the daemon
    adds no storage call, and the code directory keeps the state from one process to the next. Partial writes are
    in the tests with a file size limit.

    matrix_effects() gives what the fault may do, matrix_simulate() the answers, the record after each request and
    the mails that follow from it. A check: "normal" as without the fault, "fail-keep" FAIL and the record unchanged,
    "fail-dead" FAIL and no record, "lost-keep" and "lost-dead" no answer (the process ended), "normal-dead" the
    answer as without the fault and then no record. A challenge: "newcode" a new code replaces a valid record,
    "fail-none" and "fail-mail" FAIL without and with a mail, "lost-none" and "lost-mail" no answer without and with
    a mail; the record is unchanged in these four. Labels of the storage calls (matrix_calls()): L lock, M make the
    directory, R read of the record by a challenge (in a check: the unlink of the record after a failed take),
    T1 to T4 take (rename, fsync of the directory, read, unlink), P0 stat of a leftover private name, P2 to P6 the
    private file (open, fchmod, write, fsync, close), P7 its rename to the record name, C cleanup after the answer.
    The fstat that Perl makes after an open has the label of the open.
    """

    CONFIG = None

    def step(self, case, steps, i, inject=None, log=None):
        """Run request i of steps in a new process of the script: its answer, "CHAL", "PASS", "FAIL" or None."""
        if steps[i] == "C":
            request = "49 CHAL\n"
        else:
            codes = self.matrix_codes(case)
            code = codes[-1] if codes else "000000"
            if steps[i] == "W":
                code = f"{(int(code) + 1 + steps[:i].count('W')) % 1000000:06d}"
            request = f"8 {code}{PIN}\n49 AUTH\n"
        command = [PERL, SMS_PL]
        if log:
            command = [STRACE, "-qq", "-y", "-o", log, f"-etrace={MATRIX_TRACE}"] + (inject or []) + command
        env = dict(os.environ, SMS_OTP_DIR=os.path.join(case, "otp"), SENDMAIL=f"'{self.sendmail}'",
                   MATRIX_MAIL=os.path.join(case, "mail"))
        out = subprocess.run(command, input=f"0 TACPLUS\n4 alice\n14 {MATRIX_ADDRESS}\n{request}=\n".encode(),
                             capture_output=True, timeout=60, env=env, check=False).stdout.decode()
        if not out:
            return None
        if "\n6 ACK\n" in out:
            return "CHAL" if steps[i] == "C" else "PASS"
        return "FAIL"

    @staticmethod
    def matrix_codes(case):
        try:
            with open(os.path.join(case, "mail")) as f:
                return re.findall(r"^OTP: (\d{6})$", f.read(), re.M)
        except FileNotFoundError:
            return []

    def matrix_record(self, case):
        """The record of case: None (none, or expired), else (the number of the mail of its code, count of wrong codes)."""
        try:
            with open(os.path.join(case, "otp", MATRIX_KEY)) as f:
                text = f.read()
        except FileNotFoundError:
            return None
        m = re.fullmatch(r"serial=\d+\nhash=([0-9a-f]{32})\nexpires=(\d+)\nwrong=(\d)\n", text)
        if not m:
            return ("no record format", text)
        if int(m[2]) < time.time():
            return None
        hashes = [hashlib.md5(code.encode()).hexdigest() for code in self.matrix_codes(case)]
        return (hashes.index(m[1]) + 1 if m[1] in hashes else "no mail", int(m[3]))

    def new_case(self, name):
        case = os.path.join(self.top, name)
        os.mkdir(case)
        if name.startswith("expired"):
            os.mkdir(os.path.join(case, "otp"), 0o700)
            with open(os.path.join(case, "otp", MATRIX_KEY), "w") as f:
                f.write(f"serial=1\nhash={hashlib.md5(b'123456').hexdigest()}\nexpires={int(time.time()) - 60}\nwrong=0\n")
        return case

    def trace(self, scenario):
        """The storage calls of each step of scenario that gets faults, from a run without a fault."""
        steps, first, end = MATRIX_SCENARIOS[scenario]
        case = self.new_case(f"{scenario}-trace")
        calls, answers, records = {}, [], []
        for i in range(len(steps)):
            log = os.path.join(case, f"log{i}")
            answers.append(self.step(case, steps, i, log=log))
            records.append(self.matrix_record(case))
            if first <= i < end:
                with open(log) as f:
                    calls[i] = matrix_calls(f.read().splitlines(), os.path.join(case, "otp"))
        self.assertEqual((answers, records, len(self.matrix_codes(case))), matrix_simulate(steps, None, "normal"),
                         f"{scenario} without a fault")
        return calls

    def fault_went_to(self, log, d, call, path, fault):
        """The line of the call that got the fault, if it is call on path; else the line, or None."""
        with open(log) as f:
            lines = f.read().splitlines()
        if fault == "signal=KILL":
            hit = [lines[k - 1] for k in range(1, len(lines)) if lines[k].startswith("+++ killed by SIGKILL")]
        else:
            hit = [line for line in lines if line.endswith("(INJECTED)")]
        found = matrix_paths(d).findall(hit[0]) if hit else []
        if found and hit[0].startswith(call + "(") and matrix_mask(found[0][len(d):]) == matrix_mask(path):
            return None
        return hit[0] if hit else "no line"

    def run_case(self, scenario, index, fault_step, call, n, label, path, fault):
        """The problems of one case: [] if the answers, the records and the mails are as an allowed effect gives them."""
        steps = MATRIX_SCENARIOS[scenario][0]
        case = self.new_case(f"{scenario}-{index}")
        what = f"{scenario}, step {fault_step} {steps[fault_step]}: {call} {n} ({label} {matrix_mask(path)}) {fault}"
        answers, records = [], []
        for i in range(len(steps)):
            log = os.path.join(case, f"log{i}") if i == fault_step else None
            when = f"{n}+" if fault.endswith("+") else str(n)
            inject = [f"-einject={call}:{fault.rstrip('+')}:when={when}"] if i == fault_step else None
            answers.append(self.step(case, steps, i, inject, log))
            records.append(self.matrix_record(case))
            if log:
                wrong = self.fault_went_to(log, os.path.join(case, "otp"), call, path, fault)
                if wrong:
                    return [f"{what}: the fault went to {wrong}"]
        found = (answers, records, len(self.matrix_codes(case)))
        allowed = sorted(matrix_effects(steps[fault_step], label, call, fault))
        if any(matrix_simulate(steps, fault_step, e) == found for e in allowed):
            return []
        return [f"{what}: {found}; allowed: " + "; ".join(f"{e} {matrix_simulate(steps, fault_step, e)}" for e in allowed)]

    def matrix_cases(self):
        """The arguments of run_case() for each fault of each storage call in the traces of the scenarios."""
        cases = []
        for scenario in MATRIX_SCENARIOS:
            for i, step_calls in self.trace(scenario).items():
                for call, n, label, path, later in step_calls:
                    for f in matrix_faults(call, label, path, later):
                        cases.append((scenario, len(cases), i, call, n, label, path, f))
        return cases

    def test_storage_faults(self):
        self.sendmail = self.scratch_file("sendmail.sh", '#!/bin/sh\ncat >> "$MATRIX_MAIL"\n', mode=0o755)
        self.top = os.path.dirname(self.sendmail)
        cases = self.matrix_cases()
        with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
            problems = [p for found in pool.map(lambda c: self.run_case(*c), cases) for p in found]
        self.assertEqual(problems[:20], [], f"{len(problems)} of {len(cases)} cases")

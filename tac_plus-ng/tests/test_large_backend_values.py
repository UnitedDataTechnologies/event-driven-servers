"""A back-end value of several MB does not go into a stack buffer of the same size.

Under the stack limit of 8 MB set here, such a buffer stopped the worker. The external module reads an answer of any
size, so the back-end decides the size of these values.
"""

import itertools
import json
import os
import resource
import sys
import unittest
from unittest import mock

from tactest import LINUX, DaemonTestCase, config, cpu_bound_connection, cpu_seconds, daemon, prefix

SIZE = 16 * 1024 * 1024
STACK = 8 * 1024 * 1024
DEBUG_ACL = 1 << 9
DEBUG_MAVIS = 1 << 19
# off Linux, no CPU times: the wait for a reply of upstream 717 (a value of SIZE, ASan, load)
OFF_LINUX_WAIT = 60
# one MAVIS child for all requests
ONE_CHILD = "\t\tchilds min = 1\n\t\tchilds max = 1\n"
# a state file for each daemon: a child reads it when it starts
STATE = itertools.count()

# Answers each request of the external module with ACK and the attributes of the request. The JSON file argv[1] gives
# more attributes: {"*": {...}, "<TACTYPE>": {...}}. With argv[2], only the first answer of all children gets the
# attributes of "once", and argv[2] is the file that records it. {"sleep": s} waits s before each answer.
BACKEND = r"""
import json, os, sys, time

with open(sys.argv[1]) as f:
    state = json.load(f)
lines = []
for line in sys.stdin.buffer:
    if line != b"=\n":
        lines.append(line.rstrip(b"\n"))
        continue
    av = dict(a.split(b" ", 1) for a in lines if b" " in a)
    lines = []
    av[b"6"] = b"ACK"
    attrs = {**state.get("*", {}), **state.get(av.get(b"49", b"").decode(), {})}
    if len(sys.argv) > 2:
        try:
            os.close(os.open(sys.argv[2], os.O_CREAT | os.O_EXCL | os.O_WRONLY))
            attrs.update(state["once"])
        except FileExistsError:
            pass
    for k, v in attrs.items():
        if v is None:
            av.pop(k.encode(), None)
        else:
            av[k.encode()] = v.encode()
    time.sleep(state.get("sleep", 0))
    sys.stdout.buffer.write(b"".join(b"%s %s\n" % kv for kv in av.items()) + b"=0\n")
    sys.stdout.buffer.flush()
"""


def profile_line(size):
    return "TACPROFILE (len: %d): {%s}" % (size + 2, " " * size)


def limit_stack():
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    soft = STACK if hard == resource.RLIM_INFINITY else min(STACK, hard)
    resource.setrlimit(resource.RLIMIT_STACK, (soft, hard))


MAVIS = """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
"""
PERMIT = MAVIS + """
	ruleset {
		rule { script { permit } }
	}
"""


class Backend:
    CONFIG = None

    def backend_daemon(self, attrs, policy=PERMIT, script="", before="", once=False, debug=None, check=True):
        backend = self.scratch_file("backend.py", BACKEND)
        state = self.scratch_file("state%d.json" % next(STATE), json.dumps(attrs))
        argv = '"%s" "%s" "-u" "%s" "%s"' % (sys.executable, sys.executable, backend, state)
        if once:
            argv += ' "%s"' % os.path.join(os.path.dirname(state), "answered")
        module = "\tmavis module = external {\n%s\t\texec = %s\n\t}\n" % (script, argv)
        return self.start_daemon(before + module + policy, debug=debug, preexec_fn=limit_stack, check=check)

    def connection(self, d):
        """cpu_bound_connection(d); off Linux, the wait for the reply is OFF_LINUX_WAIT, not its budget."""
        return cpu_bound_connection(d) if LINUX else d.connect(timeout=OFF_LINUX_WAIT)

    def debug_profile_daemon(self, size, script=""):
        """The back-end sends a profile of size bytes in the answer to AUTH (PAP), not to INFO (authorization)."""
        return self.backend_daemon({"AUTH": {"48": "{" + " " * size + "}"}}, script=script, debug=DEBUG_MAVIS)

    def login(self, d):
        with self.connection(d) as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")

    def stderr(self, d, offset=0):
        with open(d.stderr_path, errors="replace") as f:
            f.seek(offset)
            return f.read()


class LargeBackendValues(Backend, DaemonTestCase):
    def test_reply_wait_off_linux(self):
        """Off Linux, with no CPU times, a login waits OFF_LINUX_WAIT for the reply, not the 5 s CPU budget."""
        d = self.backend_daemon({"sleep": 6})
        with mock.patch.object(daemon, "LINUX", False), mock.patch.object(sys.modules[__name__], "LINUX", False):
            self.login(d)

    # debug output and log messages

    def test_debug_output_of_a_large_profile(self):
        """report_string() escaped the profile into a stack buffer of 4 times its size, report() formatted it there."""
        d = self.debug_profile_daemon(SIZE)
        self.login(d)
        self.assertTrue(profile_line(SIZE) in self.stderr(d), "no debug line with the whole profile")

    @unittest.skipUnless(LINUX, "CPU time of the worker")
    def test_cpu_time_of_the_debug_output_grows_linearly(self):
        """8 times the profile takes less than 20 times the CPU time of the worker (linear work: about 8 times).

        A search through the whole answer at each read from the back-end took 25 to 37 times.
        """
        def cpu(d, size):
            (worker,) = d.workers()
            offset, before = daemon.line_end(d.stderr_path), cpu_seconds(worker)
            self.login(d)
            used = cpu_seconds(worker) - before
            self.assertTrue(profile_line(size) in self.stderr(d, offset), "no debug line with the profile")
            return used

        small, large = [self.debug_profile_daemon(size, ONE_CHILD) for size in (SIZE // 8, SIZE)]
        # first a small answer: the login that counts reads the first large answer, into a new buffer
        for d in small, large:
            with self.connection(d) as c:
                c.author("alice", ["service=shell", "cmd="])
        # the least disturbed of 3 logins
        t_small = min(cpu(small, SIZE // 8) for _ in range(3))
        t_large = cpu(large, SIZE)
        self.assertLess(t_large, 20 * t_small, "%.3f s for SIZE / 8, %.3f s for SIZE" % (t_small, t_large))

    def test_log_of_an_answer_with_a_large_serial(self):
        """logmsg() formatted the serial of an answer that is out of sync on the stack."""
        # check=False: the module stops the child that answered out of sync
        d = self.backend_daemon({"once": {"21": "s" * SIZE}}, once=True, check=False)
        with self.connection(d) as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")

    # values of the back-end in other stack buffers

    def test_large_challenge(self):
        """The challenge prompt was built in a stack buffer of the size of the challenge."""
        challenge = "c" * SIZE
        policy = PERMIT.replace("login backend = mavis", "login backend = mavis chalresp")
        d = self.backend_daemon({"CHAL": {"51": challenge}}, policy)
        with self.connection(d) as c:
            r = c.ascii_login("alice", "pw")
        self.assertEqual(r.status_name, "PASS")
        # the TACACS+ server message has at most 65535 bytes
        self.assertTrue(r.replies[0].server_msg.startswith("\n" + "c" * 1000), r.replies[0].status_name)

    def test_script_capture_of_a_large_value(self):
        """A "set" with a regex capture in a MAVIS script built the value in a stack buffer of its size."""
        script = '\t\tscript out { if ($$DN =~ /^(x*)$$/) set $$CUSTOM_0 = "$$1" }\n'
        d = self.backend_daemon({"*": {"5": "x" * SIZE}}, script=script)
        with self.connection(d) as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")

    def test_script_capture_debug_output(self):
        """The ACL debug output of that "set" escaped the value into a stack buffer of 4 times its size."""
        script = '\t\tscript out { if ($$DN =~ /^(x*)$$/) set $$CUSTOM_0 = "$$1" }\n'
        d = self.backend_daemon({"*": {"5": "x" * (SIZE // 4)}}, script=script, debug=DEBUG_ACL)
        with self.connection(d) as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")

    def test_auth_module_with_a_large_certificate_subject(self):
        """The auth module copied the certificate subjects of the back-end into a stack buffer of their size."""
        auth = "\tmavis module = auth {\n\t\tauthmode = cert\n\t\tscript in { set $$CERTSUBJ = \"CN=alice\" }\n\t}\n"
        # no RESULT: the auth module checks the subject, then the password
        d = self.backend_daemon({"*": {"6": None, "36": "pw", "45": "CN=" + "o" * SIZE}}, before=auth)
        with self.connection(d) as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")


    def test_limit_module_with_a_large_address(self):
        """The limit module copied the IPADDR of a failed answer into a stack buffer of its size."""
        limit = "\tmavis module = limit { }\n"
        d = self.backend_daemon({"AUTH": {"6": "NAK", "14": "10.0.0.1/" + "1" * SIZE}}, before=limit)
        with self.connection(d) as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")


class LongMaskedAddress(DaemonTestCase):
    """A masked address of 128 characters or more still parses (a copy of its size went on the stack before)."""

    CONFIG = """
	user alice { password login = clear pw }
	profile shell { script { if (service == shell) permit } }
	ruleset { rule { script { if (client == 10.1.0.0/%s16) { profile = shell permit } } } }
""" % ("0" * 200)

    def test_condition_on_the_long_mask(self):
        self.assertTrue(self.connect().author("alice", ["service=shell", "cmd="], rem_addr="10.1.2.3").ok)
        self.assertFalse(self.connect().author("alice", ["service=shell", "cmd="], rem_addr="10.2.0.1").ok)


TAC_PLUS = os.access(os.path.join(prefix(), "sbin", "tac_plus"), os.X_OK)


@unittest.skipUnless(TAC_PLUS, "no tac_plus in the installation under test")
class LargeBackendValuesTacPlus(Backend, DaemonTestCase):
    PROGRAM = "tac_plus"
    TEMPLATE = config.TAC_PLUS

    def test_large_challenge(self):
        """The challenge prompt and the banner of its text were built in stack buffers of the size of the challenge."""
        policy = MAVIS.replace("login backend = mavis", "login backend = mavis chalresp")
        d = self.backend_daemon({"CHAL": {"51": "c" * SIZE}}, policy)
        with self.connection(d) as c:
            r = c.ascii_login("alice", "pw")
        self.assertEqual(r.status_name, "PASS")
        self.assertTrue(r.replies[0].server_msg.startswith("\n\n" + "c" * 1000), r.replies[0].status_name)


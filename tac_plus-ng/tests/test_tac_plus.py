"""The older tac_plus daemon (directory tac_plus/), which users still run.

run-tests builds it next to tac_plus-ng. The daemon runs under spawnd
with config.TAC_PLUS around the policy, in tac_plus syntax.
"""

import grp
import os
import re
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

from tactest import (GROUP_DB, LINUX, DaemonTestCase, Stub, Syslog, config, crypto, features, needs_loopback_net, needs_syslog,
                     prefix, run_with_group_db, sample, syslog_outside)
from tactest.daemon import cpu_seconds, parse_only, proc_stat, sanitizers
from tactest.failing_alloc import FailingAlloc
from tactest.tacacs import (ACCT_FLAG_STOP, AUTHEN_SVC_ENABLE, AUTHEN_SVC_PPP, AUTHEN_TYPE_ASCII, AUTHEN_TYPE_MSCHAP, AUTHEN_TYPE_MSCHAPV2,
                            VERSION_ONE, AuthenReply, Closed, Packet)
from test_author import ReplyArgumentLimitTests, long_arg, many_sets
import test_mavis
from test_mavis import (COND_DEPTH_MAX, DEEP_CONDITIONS, NEST_DEPTH_MAX, REGEXES_AT_THE_LIMITS, REGEXES_OVER_THE_BUDGET,
                         worker_leaks)
from test_process import DoneMessagesWaitForSpawnd, RetiringWorkerTests
from test_mavis_wire import MALFORMED_BACKEND

TAC_PLUS = os.access(os.path.join(prefix(), "sbin", "tac_plus"), os.X_OK)

# the names of its environment to the file argv[1], then stdin to its end: one process, no child that ends in the test
BACKEND_ENV = ("import os, sys; p = sys.argv[1]; f = open(p + '.new', 'w'); f.write(''.join(n + chr(10) for n in os.environ)); "
               "f.close(); os.rename(p + '.new', p); sys.stdin.buffer.read()")


@unittest.skipUnless(TAC_PLUS, "no tac_plus in the installation under test")
class TacPlusTestCase(DaemonTestCase):
    PROGRAM = "tac_plus"
    TEMPLATE = config.TAC_PLUS


class BackendEnvironment(TacPlusTestCase):
    """The secret of spawnd for DTLS cookies is in no environment: a MAVIS backend does not get it."""

    CONFIG = f"""
	mavis module = external {{
		exec = "{sys.executable}" "{sys.executable}" "-I" "-c" "{BACKEND_ENV}" "$tmp/backend.env"
		childs min = 1
		childs max = 1
	}}
"""

    @classmethod
    def setUpClass(cls):
        with mock.patch.dict(os.environ):   # spawnd gets no SPAWND_SECRET of the test runner
            os.environ.pop("SPAWND_SECRET", None)
            super().setUpClass()

    def test_backend_gets_no_secret(self):
        path = os.path.join(self.daemon.tmp, "backend.env")
        deadline = time.monotonic() + 5.0
        while not os.path.exists(path) and time.monotonic() < deadline:
            time.sleep(0.05)
        with open(path, "rb") as f:
            names = f.read().splitlines()
        self.assertIn(b"ASAN_OPTIONS", names, "the environment of the backend")
        self.assertNotIn(b"SPAWND_SECRET", names)


class Smoke(TacPlusTestCase):
    """One request of each type gets a well-formed reply."""

    CONFIG = """
	user = alice {
		pap = clear alicepw
		service = shell { default command = permit }
	}
	user = bob {
		service = shell {
			default command = permit
			set priv-lvl = 15
		}
	}
"""

    def test_pap(self):
        self.assertTrue(self.connect().pap("alice", "alicepw").ok)

    def test_author(self):
        r = self.connect().author("alice", ["service=shell", "cmd="])
        self.assertEqual(r.status_name, "PASS_ADD", r)

    def test_author_with_an_attribute(self):
        """The attribute trees of authorize_svc() call their compare function with the type of the tree."""
        r = self.connect().author("bob", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]))

    def test_acct(self):
        self.assertTrue(self.connect().acct("alice", ["task_id=1", "service=shell"]).ok)


class ServiceCmd(TacPlusTestCase):
    """service=cmd is no command authorization: it fails as a request without a known service."""

    CONFIG = """
	user = alice {
		default service = permit
		service = shell {
			default command = permit
			cmd = show { message permit = "%c" }
		}
	}
"""

    def test_service_cmd_fails(self):
        for args in (["service=cmd", "x=1"], ["service=cmd"], ["service=cmd", "cmd=show"]):
            with self.subTest(args=args):
                r = self.connect().author("alice", args)
                self.assertEqual((r.status_name, r.data), ("FAIL", b"No known service/protocol in authorization request"))

    def test_command_authorization_still_passes(self):
        """The message shows that authorize_cmd() got the command name."""
        r = self.connect().author("alice", ["service=shell", "cmd=show"])
        self.assertEqual((r.status_name, r.server_msg), ("PASS_ADD", "show"))


class AuthorArgumentWithoutMemory(TacPlusTestCase):
    """The worker gets no memory for an argument of an authorization request: it exits with EX_OSERR.

    spawnd starts a new worker, which serves the next request.
    """

    def test_worker_exits_and_a_new_one_serves(self):
        arg = "cmd-arg=" + "z" * 230
        alloc = FailingAlloc("calloc", len(arg) + 1, program="tac_plus")   # mem_strndup() adds the NUL
        self.addCleanup(alloc.remove)
        with alloc.environ():
            d = self.start_daemon(Smoke.CONFIG)
        c = self.connect(daemon=d)
        self.assertTrue(c.pap("alice", "alicepw").ok)      # the worker has read its configuration
        alloc.arm()
        with self.assertRaises((Closed, ConnectionError)):
            c.author("alice", ["service=shell", "cmd=show", arg])
        pid = alloc.failed()
        d.baseline.forget(pid)
        self.assertEqual(alloc.exit_code(pid), os.EX_OSERR)
        self.assertEqual(self.connect(daemon=d).author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        self.assertNotIn(pid, d.workers())


class ReplyArgumentLimits(ReplyArgumentLimitTests, TacPlusTestCase):
    CONFIG = "".join("""
	user = %s {
		service = shell {
			default command = permit
%s		}
	}
""" % (user, sets) for user, sets in (
        ("long255", '\t\t\tset x = "%s"\n' % long_arg(255)[2:]),
        ("long256", '\t\t\tset x = "%s"\n' % long_arg(256)[2:]),
        ("many255", many_sets(255, "\t\t\t")),
        ("many256", many_sets(256, "\t\t\t")),
        ("many257", many_sets(257, "\t\t\t"))))


@unittest.skipUnless(LINUX, "processes are found through /proc")
class DoneMessages(DoneMessagesWaitForSpawnd, TacPlusTestCase):
    CONFIG = "\tuser = alice { pap = clear alicepw }\n"


@unittest.skipUnless(LINUX, "processes are found through /proc")
class RetiringWorker(RetiringWorkerTests, TacPlusTestCase):
    CONFIG = "\tuser = alice { pap = clear alicepw }\n"


def users(conditions):
    """One user per condition; its shell authorization passes only if the condition holds."""
    return "".join(f"\tuser = {name} {{ service = shell {{ script = {{ if ({cond}) permit deny }} }} }}\n"
                   for name, cond in conditions)


CONDITIONS = [
    ("acl-eq", "acl == trusted"),
    ("acl-ne", "acl != trusted"),
    ("acl-not-eq", "!(acl == trusted)"),
    ("time-always-eq", "time == always"),
    ("time-always-ne", "time != always"),
    ("time-never-eq", "time == never"),
    ("time-never-ne", "time != never"),
    # the ACLs below use the ACL syntax, not a script
    ("std-acl-eq", "acl == std-acl-eq"),
    ("std-acl-ne", "acl == std-acl-ne"),
    ("std-acl-not", "acl == std-acl-not"),
    ("std-time-eq", "acl == std-time-eq"),
    ("std-time-ne", "acl == std-time-ne"),
    ("std-time-not", "acl == std-time-not"),
]


class AclAndTimeNegation(TacPlusTestCase):
    """"acl != NAME" and "time != NAME" are the negation of "==", in scripts and in ACLs.

    The tac_plus-ng counterpart is AclAndTimeNegation in test_policy.py.
    """

    CONFIG = """
	acl = trusted { nac = 127.0.7.1 }
	timespec = always { "* * * * *" }
	timespec = never { "* * 30 2 *" }
	acl = std-acl-eq { acl == trusted }
	acl = std-acl-ne { acl != trusted }
	acl = std-acl-not { acl = not trusted }
	acl = std-time-eq { time == never }
	acl = std-time-ne { time != never }
	acl = std-time-not { time = not never }
""" + users(CONDITIONS)

    def holds(self, kind, rem_addr):
        """Names of the conditions of this kind that hold for a request with this rem_addr."""
        c = self.connect()
        return [name for name, _ in CONDITIONS if name.startswith(kind + "-")
                and c.author(name, ["service=shell", "cmd="], rem_addr=rem_addr).ok]

    def test_acl_ne_is_the_negation_of_acl_eq(self):
        self.assertEqual(self.holds("acl", "127.0.7.1"), ["acl-eq"])
        self.assertEqual(self.holds("acl", "127.0.7.2"), ["acl-ne", "acl-not-eq"])

    def test_time_ne_is_the_negation_of_time_eq(self):
        self.assertEqual(self.holds("time", "127.0.0.1"), ["time-always-eq", "time-never-ne"])

    def test_acl_ne_in_an_acl(self):
        self.assertEqual(self.holds("std-acl", "127.0.7.1"), ["std-acl-eq"])
        self.assertEqual(self.holds("std-acl", "127.0.7.2"), ["std-acl-ne", "std-acl-not"])

    def test_time_ne_in_an_acl(self):
        self.assertEqual(self.holds("std-time", "127.0.0.1"), ["std-time-ne", "std-time-not"])


ACL_REGEX_CONDITIONS = [
    ("port-re", "acl == port-re"),
    ("port-not-re", "acl == port-not-re"),
    ("realm-re", "acl == realm-re"),
    ("realm-not-re", "acl == realm-not-re"),
]


class AclRegexOperators(TacPlusTestCase):
    """"port =~|!~ regEx" and "realm =~|!~ regEx" of the ACLExpr diagram; the "~" was taken as the pattern."""

    CONFIG = """
	acl = port-re { port =~ "tty" }
	acl = port-not-re { port !~ "tty" }
	acl = realm-re { realm =~ "." }
	acl = realm-not-re { realm !~ "." }
""" + users(ACL_REGEX_CONDITIONS)

    def test_regex_operators(self):
        c = self.connect()
        held = [name for name, _ in ACL_REGEX_CONDITIONS
                if c.author(name, ["service=shell", "cmd="], port="tty0").ok]
        self.assertEqual(held, ["port-re", "realm-re"])


SCRIPT_EQUAL_CONDITIONS = [
    ("user-eq", "user == user-eq"),
    ("user-ne", "user != user-ne"),
    ("port-eq", "port == tty0"),
    ("port-ne", "port != tty0"),
]


class ScriptEqualOperators(TacPlusTestCase):
    """"user ==" and "port ==" in a script compare the value that "=~" matches; they held never, "!=" always."""

    CONFIG = users(SCRIPT_EQUAL_CONDITIONS)

    def test_equal_operators(self):
        c = self.connect()
        held = [name for name, _ in SCRIPT_EQUAL_CONDITIONS
                if c.author(name, ["service=shell", "cmd="], port="tty0").ok]
        self.assertEqual(held, ["user-eq", "port-eq"])


DEBUG_ACL = 1 << 9


class AclRealmRegexLog(TacPlusTestCase):
    """The ACL debug line of a realm regex shows that regex; it showed the token after it."""

    CONFIG = None

    def test_logged_pattern(self):
        for entry in ('realm =~ "def"', 'realm regex = "def"'):
            with self.subTest(entry=entry):
                d = self.start_daemon("\tacl = realm-re { %s }\n" % entry + users([("u", "acl == realm-re")]),
                                      debug=DEBUG_ACL)
                self.assertTrue(self.connect(d).author("u", ["service=shell", "cmd="]).ok)
                deadline = time.monotonic() + 5
                while 'Realm "default" <=> "def"' not in d.stderr_tail(200) and time.monotonic() < deadline:
                    time.sleep(0.1)
                self.assertIn('Realm "default" <=> "def"', d.stderr_tail(200))


class AclEntryParseError(TacPlusTestCase):
    """The parse error for an unknown ACL entry names every entry type that the parser accepts."""

    CONFIG = None

    def test_error_names_all_entry_types(self):
        path = self.scratch_file("tac_plus.cfg", config.render(config.TAC_PLUS, body="\tacl = a { bogus = 1 }\n"))
        code, out = parse_only(path, program="tac_plus")
        self.assertEqual(code, 78, out)
        for name in ("nac", "nas", "nac-name", "nas-name", "port", "realm", "time", "acl"):
            self.assertIn("'%s'" % name, out)


class PerTestDaemon(TacPlusTestCase):
    """start_daemon() starts the PROGRAM of the class with its TEMPLATE."""

    CONFIG = None

    def test_start_daemon_runs_tac_plus(self):
        d = self.start_daemon("\tuser = alice { pap = clear alicepw }\n")
        self.assertTrue(self.connect(d).pap("alice", "alicepw").ok)


class BareExclmark(TacPlusTestCase):
    """A script "acl ! NAME" or "time ! NAME" is a syntax error, as in an ACL; "!=" negates.

    tac_plus -P, because a parse error in a user script does not stop a daemon under spawnd.
    """

    CONFIG = None

    def test_bare_exclmark_is_rejected(self):
        for cond, name in (("acl ! trusted", "trusted"), ("time ! always", "always")):
            with self.subTest(cond=cond):
                body = ('\tacl = trusted { nac = 127.0.7.1 }\n\ttimespec = always { "* * * * *" }\n'
                        + users([("u", cond)]))
                path = self.scratch_file("tac_plus.cfg", config.render(config.TAC_PLUS, body=body))
                code, out = parse_only(path, program="tac_plus")
                self.assertEqual(code, 78, out)
                self.assertIn("Expected '=', but got '%s'" % name, out)


class DeepCondition(TacPlusTestCase):
    """A too deep script condition is a parse error; before, the parser stopped (stack overflow).

    The tac_plus-ng counterpart is ScriptConditionParser in test_mavis.py.
    """

    CONFIG = None

    def parse(self, condition):
        condition = condition.replace("user == bob", "time == always").replace("user == alice", "time == always")
        body = '\ttimespec = always { "* * * * *" }\n\tuser = u { service = shell { script = { if %s permit deny } } }\n' % condition
        return parse_only(self.scratch_file("tac_plus.cfg", config.render(config.TAC_PLUS, body=body)), program="tac_plus")

    def test_deep_condition(self):
        for condition in ["!" * 100000 + "user == bob"] + list(DEEP_CONDITIONS):
            with self.subTest(condition=condition[:24], length=len(condition)):
                code, out = self.parse(condition)
                self.assertEqual(code, 78, out[-2000:])
                self.assertIn("Condition nested too deeply.", out)
        code, out = self.parse("!" * COND_DEPTH_MAX + "user == bob")
        self.assertEqual(code, 0, out[-2000:])

    def test_backend_profile(self):
        """A too deep condition has the status of any profile that does not parse; the worker stays."""
        d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tuser backend = mavis\n\tpap backend = mavis\n")
        stub = Stub(d)
        workers = d.workers()

        def pap(user, script):
            # a new user for each step: tac_plus answers a known user from its cache
            stub.set(users={user: {"password": "pw", "profile": "{ service = shell { script = { %s deny } } }" % script}})
            return self.connect(d).pap(user, "pw").status_name

        parse_error = pap("bogus", "bogus")
        self.assertNotEqual(parse_error, "PASS")
        self.assertEqual(pap("limit", "if %s permit" % ("!" * COND_DEPTH_MAX + "user == limit")), "PASS")
        for i, condition in enumerate(DEEP_CONDITIONS):
            with self.subTest(condition=condition[:24], length=len(condition)):
                self.assertEqual(pap("deep%d" % i, "if %s permit" % condition), parse_error)
                self.assertEqual(d.workers(), workers)


# tac_plus scripts with n levels of blocks or if/else statements; "if (...) { }" is two levels
NESTED_SCRIPTS = {
    "blocks": lambda n: "{ " * n + "permit" + " }" * n,
    "if": lambda n: "if (time == always) " * n + "permit",
    "if with block": lambda n: "if (time == always) { " * (n // 2) + "{ " * (n % 2) + "permit" + " }" * (n % 2) + " }" * (n // 2),
    "else": lambda n: "if (time != always) deny else " * n + "permit",
}


class ScriptNesting(TacPlusTestCase):
    """The script parser reads a list of statements in a loop and stops at NEST_DEPTH_MAX levels.

    Before, it called itself for each statement and each level: a long or deep back-end profile stopped the worker.
    The tac_plus-ng counterpart is ScriptNesting in test_mavis.py.
    """

    CONFIG = Stub.module(childs=(1, 1)) + '\tuser backend = mavis\n\tpap backend = mavis\n\ttimespec = always { "* * * * *" }\n'
    users = 0

    def author(self, script, timeout=5.0):
        """The status of a command authorization with the script, for a new user: tac_plus answers a known user from its cache.

        Only a "permit" of the script permits the command: the profile has no "cmd" entries.
        """
        ScriptNesting.users += 1
        user, other = "bob%d" % self.users, "alice%d" % self.users
        Stub(self.daemon).set(users={user: {"password": "pw", "profile": "{ service = shell { script = { %s } } }" % script},
                                     other: {"password": "pw"}})
        with self.connect(timeout=timeout) as c:
            r = self.connect(timeout=timeout).author(user, ["service=shell", "cmd=show", "cmd-arg=version"])
            self.assertEqual(c.pap(other, "pw").status_name, "PASS")
        return r.status_name

    def test_script_decides(self):
        for script, expected in (("permit", "PASS_ADD"), ("deny", "FAIL"), ("context = x", "FAIL"), ("nonsense", "ERROR")):
            with self.subTest(script=script):
                self.assertEqual(self.author(script), expected)

    @unittest.skipUnless(LINUX, "processes are found through /proc")
    def test_nested_backend_script(self):
        """At the limit, the script works; one level more and 100000 levels make the profile invalid."""
        workers = self.daemon.workers()
        for name, script in NESTED_SCRIPTS.items():
            for n, expected in ((NEST_DEPTH_MAX, "PASS_ADD"), (NEST_DEPTH_MAX + 1, "ERROR"), (100000, "ERROR")):
                with self.subTest(name=name, levels=n):
                    self.assertEqual(self.author(script(n)), expected)
                    self.assertEqual(self.daemon.workers(), workers)

    def test_deepest_condition_in_the_deepest_block(self):
        """The limits of blocks and of conditions together fit on the stack."""
        condition = "!" * COND_DEPTH_MAX + "time == always"
        script = "if (time == always) { " * (NEST_DEPTH_MAX // 2 - 1) + "if %s { permit }" % condition
        self.assertEqual(self.author(script + " }" * (NEST_DEPTH_MAX // 2 - 1)), "PASS_ADD")

    @unittest.skipUnless(LINUX, "processes are found through /proc")
    def test_long_backend_script(self):
        """A list of statements is no nesting: 200000 statements work. Before, the worker stopped.

        In the deepest of NEST_DEPTH_MAX - 1 blocks, they parse in linear time: the parser appends each statement at the
        end of the list. With a walk to the end of the list in each block, the worker used more than 4 s of CPU time (gcc -O2).
        """
        workers = self.daemon.workers()
        deep = NEST_DEPTH_MAX - 1
        cpu = []
        for script in [(statement + " ") * 200000 + "permit" for statement in ("context = x", "{ context = x }")] + [
                "{ " * deep + "context = x " * 200000 + "permit" + " }" * deep]:
            with self.subTest(script=script[:24]):
                before = sum(cpu_seconds(pid) for pid in workers)
                # CPU time, not the reply time: a sanitizer build on a busy host takes more than 5 s for the reply
                self.assertEqual(self.author(script, timeout=60.0), "PASS_ADD")
                self.assertEqual(self.daemon.workers(), workers)
                cpu.append(sum(cpu_seconds(pid) for pid in workers) - before)
        if len(cpu) == 3:
            # 0.5 s for clock ticks: a gcc build uses about 0.05 s for each script
            self.assertLess(cpu[2], 3 * cpu[0] + 0.5, "CPU seconds of the worker: %s" % cpu)

    @unittest.skipUnless(LINUX, "processes are found through /proc")
    def test_block_is_a_list(self):
        """The statements after a block follow its last statement. Before, the second statement of
        the block was lost, and the statement after an empty block stopped the worker."""
        workers = self.daemon.workers()
        for script, expected in (("{ context = x deny } permit", "FAIL"), ("{ context = x { } deny } permit", "FAIL"),
                                 ("{ } permit", "PASS_ADD"), ("{ { } { } } permit", "PASS_ADD")):
            with self.subTest(script=script):
                self.assertEqual(self.author(script), expected)
                self.assertEqual(self.daemon.workers(), workers)

    def test_nested_configuration(self):
        """In the configuration file, too deep nesting is a parse error; a long list of statements is not."""
        cases = [("user %s" % name, '\tuser = u { service = shell { script = { %s } } }\n' % script(n), n)
                 for name, script in NESTED_SCRIPTS.items() for n in (NEST_DEPTH_MAX, NEST_DEPTH_MAX + 1, 100000)]
        cases += [("acl", "\tacl script = deep { %s }\n" % NESTED_SCRIPTS["blocks"](n), n)
                  for n in (NEST_DEPTH_MAX, NEST_DEPTH_MAX + 1, 100000)]
        cases += [("long user", '\tuser = u { service = shell { script = { %spermit } } }\n' % ("context = x " * 200000), 1),
                  ("long acl", "\tacl script = long { %spermit }\n" % ("{ context = x } " * 200000), 1)]
        for name, body, n in cases:
            with self.subTest(name=name, levels=n):
                body = '\ttimespec = always { "* * * * *" }\n' + body
                code, out = parse_only(self.scratch_file("deep.cfg", config.render(config.TAC_PLUS, body=body)), program="tac_plus")
                if n <= NEST_DEPTH_MAX:
                    self.assertEqual(code, 0, out[-2000:])
                else:
                    self.assertEqual(code, 78, out[-2000:])
                    self.assertIn("Script blocks nested too deeply.", out)


class AclScript(TacPlusTestCase):
    """An ACL script runs once: "return" and its end go on with the ACL entries.

    Before, after a script statement without a decision, the ACL ran the script again from its next statement: a
    statement after "return" decided, and a long script took time that grows with the square of its length.
    """

    CONFIG = """
	acl script = after-return { return deny }
	acl = after-return permit { }
	acl script = long { %s}
	acl = long permit { }
	acl script = decides { context = x deny }
	acl = decides permit { }
	user = alice { service = shell { script = { if (acl == after-return) permit deny } } }
	user = bob { service = shell { script = { if (acl == long) permit deny } } }
	user = carol { service = shell { script = { if (acl == decides) permit deny } } }
	acl script = inner { if (cmd == "show version") permit deny }
	acl script = outer { if (acl == inner) deny permit }
	user = dave { service acl outer = shell { script = { if (acl == inner) permit deny } } }
""" % ("context = x " * 200000)

    def test_acl_script(self):
        """dave: the result of inner for the service ACL (no command) is not the result for the command."""
        for user, expected in (("alice", "PASS_ADD"), ("bob", "PASS_ADD"), ("carol", "FAIL"), ("dave", "PASS_ADD")):
            with self.subTest(user=user):
                r = self.connect().author(user, ["service=shell", "cmd=show", "cmd-arg=version"])
                self.assertEqual(r.status_name, expected, r)


class ProfileRegexCase(TacPlusTestCase):
    """"regex-match-case" in a backend profile applies to that profile only, also when the profile has a parse error.

    The tac_plus-ng counterpart is ProfileRegexCase in test_mavis.py.
    """

    TOP = "regex-match-case = yes"
    CONFIG = Stub.module(childs=(1, 1)) + "\tuser backend = mavis\n"
    RULE = '{ service = shell { script = { if (user =~ "^%s$") permit deny } } }'

    def test_profile_after_a_profile_that_sets_it(self):
        stub = Stub(self.daemon)
        workers = self.daemon.workers()
        for i, (profile, status) in enumerate((("{ regex-match-case = no nonsense }", "ERROR"),
                                               ("{ regex-match-case = no service = shell { nonsense } }", "ERROR"),
                                               ("{ } regex-match-case = no", "FAIL"))):
            with self.subTest(profile=profile):
                # new users for each step: tac_plus answers a known user from its cache
                bob, eve = "bob%d" % i, "eve%d" % i
                stub.set(users={bob: {"password": "pw", "profile": self.RULE % bob.upper()},
                                bob.upper(): {"password": "pw", "profile": self.RULE % bob.upper()},
                                eve: {"password": "pw", "profile": profile}})
                self.assertEqual(self.connect().author(eve, ["service=shell", "cmd="]).status_name, status)
                self.assertEqual(self.connect().author(bob, ["service=shell", "cmd="]).status_name, "FAIL")
                self.assertEqual(self.connect().author(bob.upper(), ["service=shell", "cmd="]).status_name, "PASS_ADD")
                self.assertEqual(self.daemon.workers(), workers)


class SessionIdsFarApart(TacPlusTestCase):
    """Sessions on one connection whose ids differ by more than 2^31: the session tree keeps them apart.

    tac_plus keeps the session id in network byte order: on a little-endian host, these ids are 0x7fffffff and
    0x80000001.
    """

    CONFIG = """
	host = single {
		address = 127.0.0.1/32
		single-connection = yes
	}
	user = alice {
		login = clear alicepw
	}
"""

    def test_two_logins_in_parallel(self):
        with self.connect() as c:
            sessions = [c.session(session_id) for session_id in (0xFFFFFF7F, 0x01000080)]
            for s in sessions:
                self.assertEqual(s.start(authen_type=AUTHEN_TYPE_ASCII).status_name, "GETUSER")
            for s in sessions:
                self.assertEqual(s.cont(user_msg="alice").status_name, "GETPASS")
            for s in sessions:
                self.assertEqual(s.cont(user_msg="alicepw").status_name, "PASS")


class SingleConnectionMayClose(TacPlusTestCase):
    """With single-connection may-close, the end of a session closes the connection; the context is freed once."""

    CONFIG = """
	session timeout = 30
	host = may-close {
		address = 127.0.0.1/32
		single-connection = yes
		single-connection may-close = yes
		password backoff = 1
	}
	user = alice {
		login = clear alicepw
		pap = clear alicepw
		service = shell { default command = permit }
	}
"""

    def login_in_progress(self, daemon=None):
        """A connection with an ASCII login that waits for the user name."""
        c = self.connect(daemon)
        s = c.session()
        self.assertEqual(s.start(authen_type=AUTHEN_TYPE_ASCII).status_name, "GETUSER")
        return c, s

    def test_a_reply_closes_the_connection(self):
        with self.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
            self.assertTrue(c.closed(), "the connection stays open after the reply")

    def test_an_authorization_reply_closes_the_connection(self):
        with self.connect() as c:
            self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
            self.assertTrue(c.closed(), "the connection stays open after the reply")

    def test_an_accounting_reply_closes_the_connection(self):
        with self.connect() as c:
            self.assertTrue(c.acct("alice", ["task_id=1", "service=shell"]).ok)
            self.assertTrue(c.closed(), "the connection stays open after the reply")

    def test_a_reply_from_mavis_comes_before_the_close(self):
        """The connection has no output while the daemon waits for the MAVIS answer."""
        backend = "\tuser backend = mavis\n\tpap backend = mavis\n"
        d = self.start_daemon(Stub.module(childs=(1, 1)) + backend + self.CONFIG)
        stub = Stub(d)
        stub.set(users={"bob": {"password": "bobpw"}})
        with d.connect() as c:
            self.assertEqual(c.pap("bob", "bobpw").status_name, "PASS")
            self.assertTrue(c.closed(), "the connection stays open after the reply")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"])

    def test_a_delayed_reply_comes_before_the_close(self):
        """password backoff delays the FAIL reply."""
        with self.connect() as c:
            start = time.monotonic()
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
            self.assertGreaterEqual(time.monotonic() - start, 0.9, "the reply has no delay")
            self.assertTrue(c.closed(), "the connection stays open after the reply")

    def test_a_wrong_sequence_number_closes_the_connection(self):
        c, s = self.login_in_progress()
        c.send(Packet.authen_continue(user_msg="alice", seq_no=5, session_id=s.session_id))
        self.assertTrue(c.closed(), "the connection stays open")

    def test_an_abort_closes_the_connection(self):
        c, s = self.login_in_progress()
        s.cont(abort=True)
        self.assertTrue(c.closed(), "the connection stays open")

    def test_an_unknown_packet_type_closes_the_connection(self):
        with self.connect() as c:
            c.send(Packet(9, b"\0" * 8))
            self.assertTrue(c.closed(), "the connection stays open")

    def test_a_disconnect_in_an_ascii_login(self):
        c, _ = self.login_in_progress()
        c.close()
        with self.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")

    def test_the_periodic_task_closes_only_may_close_connections(self):
        """The periodic task of a connection runs 60 s after the connection opens.

        It ends the sessions that have timed out. With single-connection = no, a connection
        can have two sessions: the second has not timed out then. A single connection
        that the client asked for stays open after a reply, until the periodic task.
        A connection of a host with may-close = no stays open.
        """
        no_single = self.start_daemon(self.CONFIG.replace("single-connection = yes", "single-connection = no"))
        keep_open = self.start_daemon(self.CONFIG.replace("may-close = yes", "may-close = no"))
        keep = self.connect(keep_open)
        self.assertEqual(keep.pap("alice", "alicepw").status_name, "PASS")
        idle = self.connect(single_connect=True)
        self.assertEqual(idle.pap("alice", "alicepw").status_name, "PASS")
        self.assertFalse(idle.closed(timeout=1), "the single connection closes after the reply")
        c1, _ = self.login_in_progress()
        c2, _ = self.login_in_progress(no_single)
        time.sleep(35)
        self.assertEqual(c2.session().start(authen_type=AUTHEN_TYPE_ASCII).status_name, "GETUSER")
        self.assertTrue(c1.closed(timeout=35), "the connection stays open")
        self.assertTrue(c2.closed(timeout=35), "the connection with two sessions stays open")
        self.assertTrue(idle.closed(timeout=5), "the idle single connection stays open")
        self.assertFalse(keep.closed(timeout=1), "the connection of the may-close = no host closes")
        self.assertEqual(keep.pap("alice", "alicepw").status_name, "PASS")


class ExecContext(TacPlusTestCase):
    """The CLI context of a user and port on a single connection; an accounting STOP for service=exec clears it."""

    CONFIG = """
	host = single {
		address = 127.0.0.1/32
		single-connection = yes
	}
	user = alice {
		service = shell {
			default cmd = permit
			script = {
				if (cmd =~ /^setctx/) {
					context = FE
					permit
				}
				if (cmd =~ /^clearctx/) {
					context = ""
					permit
				}
				if (cmd =~ /^check/) {
					if (context == FE) permit
					if (context == "") permit
					deny
				}
			}
		}
	}
"""

    def has_context(self, c, port):
        return c.author("alice", ["service=shell", "cmd=check"], port=port).ok

    def stop(self, c, port, args=("task_id=1", "service=exec")):
        r = c.acct("alice", list(args), flags=ACCT_FLAG_STOP, port=port)
        self.assertEqual(r.status_name, "SUCCESS", r)

    def test_a_stop_for_a_port_without_a_context(self):
        """The context cache exists, but has no entry for this port: the STOP adds no entry."""
        with self.connect(single_connect=True) as c:
            self.assertTrue(c.author("alice", ["service=shell", "cmd=setctx"], port="tty1").ok)
            self.stop(c, "tty2")
            self.assertFalse(self.has_context(c, "tty2"))
            self.assertTrue(self.has_context(c, "tty1"))
            self.stop(c, "tty1")
            self.assertFalse(self.has_context(c, "tty1"))

    def test_an_empty_context_for_a_port_without_a_context(self):
        """context = "" adds no entry, as when the connection has no context cache yet."""
        with self.connect(single_connect=True) as c:
            self.assertTrue(c.author("alice", ["service=shell", "cmd=clearctx"], port="tty1").ok)
            self.assertFalse(self.has_context(c, "tty1"))
            self.assertTrue(c.author("alice", ["service=shell", "cmd=setctx"], port="tty1").ok)
            self.assertTrue(c.author("alice", ["service=shell", "cmd=clearctx"], port="tty2").ok)
            self.assertFalse(self.has_context(c, "tty2"))
            self.assertTrue(self.has_context(c, "tty1"))
            self.assertTrue(c.author("alice", ["service=shell", "cmd=clearctx"], port="tty1").ok)
            self.assertFalse(self.has_context(c, "tty1"))

    def test_service_exec_before_other_arguments(self):
        """The arguments of a packet have no NUL between them: service=exec is found by its length."""
        with self.connect(single_connect=True) as c:
            self.assertTrue(c.author("alice", ["service=shell", "cmd=setctx"], port="tty1").ok)
            self.stop(c, "tty1", ("service=exectra", "task_id=1"))
            self.assertTrue(self.has_context(c, "tty1"))
            self.stop(c, "tty1", ("service=exec", "task_id=1"))
            self.assertFalse(self.has_context(c, "tty1"))


class ModuleScriptOnMalformedList(TacPlusTestCase):
    """A module script with a deny rule and a malformed TACMEMBER: libmavis fails the answer, also for tac_plus."""

    CONFIG = Stub.module(childs=(1, 1), script=r"""
		script out {
			if ($$TACMEMBER =~ /blocked/) {
				set $$RESULT = NAK
				return
			}
		}""") + """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	group = guest {
		service = shell { default command = permit }
	}
	group = blocked {
		service = shell { default command = permit }
	}
"""

    def author(self, user, member):
        Stub(self.daemon).set(users={user: {"password": "pw", "member": member}})
        return self.connect().author(user, ["service=shell", "cmd="]).status_name

    def test_deny_rule(self):
        self.assertEqual(self.author("carol", '"guest"'), "PASS_ADD")
        self.assertEqual(self.author("dave", '"guest","blocked"'), "FAIL")
        # a line break: the tac_plus parser takes it as a blank, the list decoder as malformed
        self.assertEqual(self.author("erin", '"guest",\n"blocked"'), "FAIL")


class RefusedAnswerOnTrustingHost(TacPlusTestCase):
    """An answer that libmavis refuses (a malformed list) is no unknown user: "permit if-authenticated" does not permit it."""

    CONFIG = None
    TRUSTING = """
	host = trusting {
		address = 127.0.0.1/32
		key = tactest
		permit if-authenticated = yes
	}
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	group = guest {
		service = shell { default command = permit }
	}
"""

    def author(self, d, user):
        # authen_method LOCAL (5): the device authenticated the user itself
        with d.connect() as c:
            return c.author(user, ["service=shell", "cmd="], authen_method=5).status_name

    def test_groups_filter(self):
        """av_list_refuse(): the FAIL answer keeps the malformed TACMEMBER."""
        d = self.start_daemon("""
	mavis module = groups {
		groups filter = /^guest$$/
	}
""" + Stub.module(childs=(1, 1)) + self.TRUSTING)
        Stub(d).set(users={"carol": {"password": "pw", "member": '"guest","blocked"'},
                           "dave": {"password": "pw", "member": '"guest",\n"blocked"'}})
        self.assertEqual(self.author(d, "carol"), "PASS_ADD")
        # a user that the backend does not know
        self.assertEqual(self.author(d, "nobody"), "PASS_ADD")
        self.assertEqual(self.author(d, "dave"), "FAIL")

    def test_malformed_wire_answer(self):
        """av_list_set_malformed(): a NUL in the MEMBEROF of the answer of an external backend."""
        backend = self.scratch_file("backend.py", MALFORMED_BACKEND)
        d = self.start_daemon(f"""
	mavis module = external {{
		exec = "{sys.executable}" "{sys.executable}" "-u" "{backend}" "plain" "nul"
	}}
""" + self.TRUSTING)
        self.assertEqual(self.author(d, "alice"), "FAIL")


class GroupsFilterOnMalformedList(TacPlusTestCase):
    """The groups module and a malformed TACMEMBER: libmavis refuses the answer, also for tac_plus."""

    CONFIG = """
	mavis module = groups {
		groups filter = /^guest$$/
	}
""" + Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	group = guest {
		service = shell { default command = permit }
	}
"""

    def test_filter(self):
        stub = Stub(self.daemon)
        stub.set(users={"carol": {"password": "pw", "member": '"guest","blocked"'}})
        self.assertEqual(self.connect().author("carol", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        stub.set(users={"dave": {"password": "pw", "member": '"guest",\n"blocked"'}})
        self.assertEqual(self.connect().author("dave", ["service=shell", "cmd="]).status_name, "FAIL")

    def test_backend_error(self):
        """libmavis keeps an ERR answer with a malformed TACMEMBER as ERR."""
        Stub(self.daemon).set(users={"erin": {"password": "pw", "non_ack": {"member": '"guest",\n"blocked"'}}},
                              result={"erin": "ERROR"})
        r = self.connect().pap("erin", "pw")
        # an ACK answer with a malformed list is an ERROR too, with this message
        self.assertEqual((r.status_name, r.server_msg.find("parsing your user profile")), ("ERROR", -1), r)


# (a+)+$ backtracks without end on a long run of "a" with another character after it: pcre2_match()
# stops at the match limit
BACKTRACK = "a" * 40 + "!"


@needs_loopback_net
class RewriteUserError(TacPlusTestCase):
    """A user rewrite that stops with an error cannot map the name: the request fails, with no other user."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	regex-match-case = no
	user backend = mavis
	pap backend = mavis
	rewrite = tenant { rewrite /^.*$$/ cust1-$$0 }
	host = customer {
		address = 127.0.0.62/32
		key = tactest
		rewrite user = tenant
	}
"""
    PROFILE = "{ service = shell { script = { permit } } }"

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users={"cust1-alice": {"password": "pw", "profile": self.PROFILE},
                             "bob\udcff": {"password": "pw", "profile": self.PROFILE}})
        self.journal_start = len(self.stub.requests())  # the journal of the class daemon has the requests of the earlier tests

    def tearDown(self):
        sent = [e for e in self.stub.requests()[self.journal_start:] if e["user"] == "bob\udcff"]
        self.assertEqual(sent, [], "the backend got the name that the profile did not map")
        super().tearDown()

    def test_login_fails(self):
        self.assertEqual(self.connect(source="127.0.0.62").pap("alice", "pw").status_name, "PASS")
        self.assertEqual(self.connect(source="127.0.0.62").pap(b"bob\xff", "pw").status_name, "FAIL")

    def test_authorization_fails(self):
        c = self.connect(source="127.0.0.62")
        self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        c = self.connect(source="127.0.0.62")
        self.assertEqual(c.author(b"bob\xff", ["service=shell", "cmd="]).status_name, "FAIL")

    def test_backend_error_is_no_reply(self):
        """The backend does not get the request, so its ERROR cannot become the reply."""
        self.stub.set(users={"cust1-alice": {"password": "pw", "profile": self.PROFILE},
                             "bob\udcff": {"password": "pw", "profile": self.PROFILE}}, result={"bob\udcff": "ERROR"})
        self.assertEqual(self.connect(source="127.0.0.62").pap(b"bob\xff", "pw").status_name, "FAIL")
        c = self.connect(source="127.0.0.62")
        self.assertEqual(c.author(b"bob\xff", ["service=shell", "cmd="]).status_name, "FAIL")


@needs_loopback_net
class RewriteUserErrorNegatedFilter(TacPlusTestCase):
    """A negated user filter turns the deny after a rewrite error into a permit: still no request for the name."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	regex-match-case = no
	user backend = mavis
	pap backend = mavis
	acl = other { nac = 192.0.2.1 }
	mavis user filter = not other
	rewrite = tenant { rewrite /^.*$$/ cust1-$$0 }
	host = customer {
		address = 127.0.0.62/32
		key = tactest
		rewrite user = tenant
	}
"""
    PROFILE = "{ service = shell { script = { permit } } }"

    def test_no_request(self):
        stub = Stub(self.daemon)
        stub.set(users={"cust1-alice": {"password": "pw", "profile": self.PROFILE},
                        "bob\udcff": {"password": "pw", "profile": self.PROFILE}}, result={"bob\udcff": "ERROR"})
        self.assertEqual(self.connect(source="127.0.0.62").pap("alice", "pw").status_name, "PASS")
        self.assertEqual(self.connect(source="127.0.0.62").pap(b"bob\xff", "pw").status_name, "FAIL")
        c = self.connect(source="127.0.0.62")
        self.assertEqual(c.author(b"bob\xff", ["service=shell", "cmd="]).status_name, "FAIL")
        self.assertEqual(stub.requests(user="bob\udcff"), [], "the backend got the name that the profile did not map")


@needs_loopback_net
class RewriteUserErrorIsNoError(TacPlusTestCase):
    """After a user rewrite error, an ERROR reply becomes FAIL: the client cannot try another server with the name."""

    CONFIG = """
	rewrite = backtrack { rewrite /(a+)+$$/ x }
	host = customer {
		address = 127.0.0.62/32
		key = tactest
		rewrite user = backtrack
	}
	user = "%s" {
		login = clear pw
		service = shell { set priv-lvl = 15 }
	}
""" % BACKTRACK

    def bogus_continue(self, source):
        s = self.connect(source=source).session()
        self.assertEqual(s.start(user=BACKTRACK).status_name, "GETPASS")
        p = Packet.authen_continue(b"pw")
        p.body = struct.pack("!HHB", 200, 0, 0) + b"pw"  # the message length is larger than the packet
        s.send(p)
        return AuthenReply(s.recv()).status_name

    def test_authentication(self):
        self.assertEqual(self.bogus_continue("127.0.0.1"), "ERROR")
        self.assertEqual(self.bogus_continue("127.0.0.62"), "FAIL")

    def test_correct_password(self):
        """The local user exists, but its name did not go through the rewrite: no PASS."""
        self.assertEqual(self.connect().ascii_login(BACKTRACK, "pw").status_name, "PASS")
        self.assertEqual(self.connect(source="127.0.0.62").ascii_login(BACKTRACK, "pw").status_name, "FAIL")
        self.assertEqual(self.connect().author(BACKTRACK, ["service=shell", "cmd="]).status_name, "PASS_ADD")
        self.assertEqual(self.connect(source="127.0.0.62").author(BACKTRACK, ["service=shell", "cmd="]).status_name, "FAIL")

    def test_authorization(self):
        args = ["service=shell", "cmd=", "bogus"]  # an argument without "=" or "*" gives ERROR
        self.assertEqual(self.connect().author(BACKTRACK, args).status_name, "ERROR")
        self.assertEqual(self.connect(source="127.0.0.62").author(BACKTRACK, args).status_name, "FAIL")


@needs_loopback_net
class RewriteUserErrorStopsTheProfile(TacPlusTestCase):
    """After a rewrite error, no later expression of the profile rewrites the name: accounting logs the name of the client."""

    BODY = """
	rewrite = tenant {
		rewrite /(a+)+$$/ x
		rewrite /^.*$$/ cust1-$$0
	}
	host = customer {
		address = 127.0.0.62/32
		key = tactest
		rewrite user = tenant
	}
"""

    def test_accounting(self):
        d = self.start_daemon(self.BODY, debug=DEBUG_AUTHEN)
        self.assertTrue(self.connect(d, source="127.0.0.62").acct("bob", ["task_id=1", "service=shell"]).ok)
        self.wait_log("accounting", "\tcust1-bob\t", daemon=d)
        self.assertTrue(self.connect(d, source="127.0.0.62").acct(BACKTRACK, ["task_id=2", "service=shell"]).ok)
        self.wait_log("accounting", "\t%s\t" % BACKTRACK, daemon=d)
        with open(os.path.join(d.tmp, "accounting.log")) as f:
            self.assertNotIn("cust1-" + BACKTRACK, f.read())
        deadline = time.monotonic() + 5
        while "the user name is not rewritten" not in d.stderr_tail(200) and time.monotonic() < deadline:
            time.sleep(0.1)
        self.assertIn("rewrite '(a+)+$': match limit exceeded, the user name is not rewritten", d.stderr_tail(200))
        self.assertNotIn("the request fails", d.stderr_tail(200), "an accounting request keeps its reply")


@needs_loopback_net
class RewriteEmptyUserName(TacPlusTestCase):
    """A rewrite profile can map the empty user name of an authorization or accounting request."""

    CONFIG = """
	rewrite = guest { rewrite /^$$/ guest }
	host = customer {
		address = 127.0.0.62/32
		key = tactest
		rewrite user = guest
	}
	user = guest { service = shell { set priv-lvl = 1 } }
"""

    def test_authorization(self):
        self.assertEqual(self.connect(source="127.0.0.62").author("", ["service=shell", "cmd="]).status_name, "PASS_ADD")

    def test_accounting(self):
        self.assertTrue(self.connect(source="127.0.0.62").acct("", ["task_id=1", "service=shell"]).ok)
        self.wait_log("accounting", "\tguest\t")


@needs_loopback_net
class RewriteUserJitStackLimit(TacPlusTestCase):
    """A user rewrite that stops at the JIT stack limit runs again without the JIT (a user name from GETUSER can be long)."""

    CONFIG = """
	rewrite = jit { rewrite /^(a|b)+$$/ alice }
	host = customer {
		address = 127.0.0.62/32
		key = tactest
		rewrite user = jit
	}
	user = alice { login = clear pw }
"""

    def test_long_name(self):
        r = self.connect(source="127.0.0.62").session().ascii_login("a" * 4000, "pw", user_in_start=False)
        self.assertEqual(r.status_name, "PASS")


@needs_loopback_net
class RewriteUserLongName(TacPlusTestCase):
    """A rewrite profile and a user name of more than 1023 bytes from GETUSER: a result of that size fits."""

    CONFIG = """
	rewrite = tenant {
		rewrite /^bob$$/ alice
		rewrite /^a+$$/ alice
		rewrite /^b+$$/ x$$0
	}
	host = customer {
		address = 127.0.0.62/32
		key = tactest
		rewrite user = tenant
	}
	user = alice { login = clear pw }
	user = x%s { login = clear pw }
""" % ("b" * 1100)

    def test_no_match(self):
        """An expression that does not match the name gives it to the next expression of the profile."""
        r = self.connect(source="127.0.0.62").session().ascii_login("a" * 1100, "pw", user_in_start=False)
        self.assertEqual(r.status_name, "PASS")

    def test_long_result(self):
        r = self.connect(source="127.0.0.62").session().ascii_login("b" * 1100, "pw", user_in_start=False)
        self.assertEqual(r.status_name, "PASS")

    def test_result_longer_than_a_user_name(self):
        """A result of more than 65535 bytes (the longest user name of a packet) is a rewrite error."""
        d = self.start_daemon("""
	rewrite = tenant { rewrite /^c+$$/ %s }
	host = customer {
		address = 127.0.0.62/32
		key = tactest
		rewrite user = tenant
	}
""" % ("$$0" * 60), debug=DEBUG_AUTHEN)
        r = self.connect(d, source="127.0.0.62").session().ascii_login("c" * 1100, "pw", user_in_start=False)
        self.assertEqual(r.status_name, "FAIL")
        deadline = time.monotonic() + 5
        while "the user name is not rewritten" not in d.stderr_tail(200) and time.monotonic() < deadline:
            time.sleep(0.1)
        self.assertIn("rewrite '^c+$': no more memory, the user name is not rewritten", d.stderr_tail(200))


@needs_loopback_net
@unittest.skipUnless(LINUX, "VmRSS of /proc/<pid>/status")
class RewriteUserLongNameKeepsNoCopies(TacPlusTestCase):
    """The copies of a long user name for the expressions that do not match it do not stay in the session."""

    CONFIG = None

    def test_memory(self):
        if "address" in sanitizers("tac_plus"):
            self.skipTest("the ASan quarantine keeps the memory that the worker frees")
        exprs = "".join("\t\trewrite /^x%d$$/ y\n" % n for n in range(200))
        d = self.start_daemon("\trewrite = tenant {\n" + exprs + "\t}\n"
                              "\thost = customer { address = 127.0.0.62/32 key = tactest rewrite user = tenant }\n")
        (worker,) = d.workers()

        def rss():
            with open("/proc/%d/status" % worker) as f:
                return int(re.search(r"^VmRSS:\s+(\d+) kB", f.read(), re.M).group(1))

        with d.connect(source="127.0.0.62") as c:
            s = c.session()
            self.assertEqual(s.start(user="", authen_type=AUTHEN_TYPE_ASCII).status_name, "GETUSER")
            before = rss()
            self.assertEqual(s.cont("a" * 60000).status_name, "GETPASS")
            grown = rss() - before
        # 200 copies of 60000 bytes are 12 MB
        self.assertLess(grown, 4096, "the worker grew by %d kB" % grown)


class RegexMatchError(TacPlusTestCase):
    """A PCRE2 match that stops with an error decides nothing: the request fails.

    "regex-match-case = no" compiles with PCRE2_UTF, so a byte that is not UTF-8 stops the match
    with an error, as the match limit does. The error was "no match", so a deny rule did not apply.
    """

    CONFIG = """
	regex-match-case = no
	acl = long-port { port =~ /^(a+)+$$/ }
	user = alice {
		pap = clear alicepw
		service = shell {
			cmd = reload { deny /^in/ permit ".*" }
			cmd = copy { deny /^running .* tftp:/ permit ".*" }
			cmd = debug {
				deny /^(a+)+$$/
				permit ".*"
				message permit = "Allowed"
				message deny = "Denied"
			}
			cmd = trace {
				deny /^(a+)+$$/
				message deny = "Denied"
			}
		}
	}
	user = bob {
		service = shell {
			script = {
				if (cmd =~ /^copy .* tftp:/) deny
				if (cmd =~ /^clear/) {
					if (!(cmd =~ /^clear (a+)+$$/)) permit
					deny
				}
				if (cmd =~ /^debug (a+)+$$/) deny
				if (acl == long-port) deny
				permit
			}
		}
	}
	user = carol {
		pap = clear carolpw
		login = clear carolpw
		acl = not long-port
	}
	user = dave {
		service = shell {
			script = {
				if (cmd =~ /^clear/) {
					if (cmd =~ /^clear (a+)+$$/) deny
					context = cleared
					permit
				}
				if (context == cleared) permit
				deny
			}
		}
	}
	group = staff {
		service = shell {
			script = {
				context = observed
				deny
			}
		}
	}
	user = gina {
		service = shell {
			message deny = "Denied"
			script = {
				message = "Noted"
				if (cmd =~ /^debug (a+)+$$/) deny
				permit
			}
		}
	}
	user = frank {
		member = staff
		service = shell {
			script = { if (context == observed) permit }
			cmd = debug { deny /^(a+)+$$/ }
		}
	}
	host = single {
		address = 127.0.0.1/32
		single-connection = yes
		motd banner = "Welcome"
	}
"""

    def author(self, user, *args, port="tty0"):
        return self.connect().author(user, ["service=shell"] + list(args), port=port).status_name

    def test_command_deny_and_a_byte_that_is_not_utf8(self):
        self.assertEqual(self.author("alice", "cmd=reload", b"cmd-arg=in\xff"), "FAIL")
        self.assertEqual(self.author("alice", "cmd=reload", "cmd-arg=in"), "FAIL")
        self.assertEqual(self.author("alice", "cmd=reload", "cmd-arg=now"), "PASS_ADD")

    def test_deny_across_a_byte_that_is_not_utf8(self):
        """The "." of the deny pattern must not stop at the byte: the request fails."""
        for user in ("alice", "bob"):
            with self.subTest(user=user):
                self.assertEqual(self.author(user, "cmd=copy", "cmd-arg=running", b"cmd-arg=\xff", "cmd-arg=tftp:"), "FAIL")
                self.assertEqual(self.author(user, "cmd=copy", "cmd-arg=running", "cmd-arg=config", "cmd-arg=tftp:"), "FAIL")
                self.assertEqual(self.author(user, "cmd=copy", "cmd-arg=running", "cmd-arg=flash:"), "PASS_ADD")

    def test_command_deny_at_the_match_limit(self):
        r = self.connect().author("alice", ["service=shell", "cmd=debug", "cmd-arg=" + BACKTRACK])
        self.assertEqual((r.status_name, r.server_msg), ("FAIL", "Denied"), r)
        self.wait_log("authorization", "deny")
        r = self.connect().author("alice", ["service=shell", "cmd=debug", "cmd-arg=all"])
        self.assertEqual((r.status_name, r.server_msg), ("PASS_ADD", "Allowed"), r)

    def test_command_deny_text_without_a_later_rule(self):
        """No rule after the pattern with the match error matches: the FAIL has the message deny text."""
        for arg in (BACKTRACK, "aaa"):
            with self.subTest(arg=arg):
                r = self.connect().author("alice", ["service=shell", "cmd=trace", "cmd-arg=" + arg])
                self.assertEqual((r.status_name, r.server_msg), ("FAIL", "Denied"), r)

    def test_script_deny_at_the_match_limit(self):
        self.assertEqual(self.author("bob", "cmd=debug", "cmd-arg=" + BACKTRACK), "FAIL")
        self.assertEqual(self.author("bob", "cmd=debug", "cmd-arg=all"), "PASS_ADD")

    def test_script_negation_at_the_match_limit(self):
        """The negation of a condition that cannot decide does not hold either."""
        self.assertEqual(self.author("bob", "cmd=clear", "cmd-arg=" + BACKTRACK), "FAIL")
        self.assertEqual(self.author("bob", "cmd=clear", "cmd-arg=counters"), "PASS_ADD")

    def test_acl_at_the_match_limit(self):
        self.assertEqual(self.author("bob", "cmd=show", port=BACKTRACK), "FAIL")
        self.assertEqual(self.author("bob", "cmd=show", port="tty0"), "PASS_ADD")

    def test_login_acl_at_the_match_limit(self):
        self.assertEqual(self.connect().pap("carol", "carolpw", port=BACKTRACK).status_name, "FAIL")
        self.wait_log("authentication", "failed (denied)")
        self.assertEqual(self.connect().pap("carol", "carolpw", port="tty0").status_name, "PASS")

    def test_ascii_login_fail_has_no_banner(self):
        """The FAIL has no banner of a successful login."""
        r = self.connect().ascii_login("carol", "carolpw", port=BACKTRACK)
        self.assertEqual(r.status_name, "FAIL", r.statuses)
        self.assertNotIn("Welcome", r.server_msg)
        r = self.connect().ascii_login("carol", "carolpw", port="tty0")
        self.assertEqual(r.status_name, "PASS", r.statuses)
        self.assertIn("Welcome", r.server_msg)

    def test_script_message_before_the_match_error(self):
        """The FAIL has the deny message of the service, not the message of the script before the error."""
        r = self.connect().author("gina", ["service=shell", "cmd=debug", "cmd-arg=" + BACKTRACK])
        self.assertEqual((r.status_name, r.server_msg), ("FAIL", "Denied"), r)
        r = self.connect().author("gina", ["service=shell", "cmd=debug", "cmd-arg=all"])
        self.assertEqual((r.status_name, r.server_msg), ("PASS_ADD", "Noted"), r)

    def test_later_script_sets_no_context(self):
        """After a match error, the script of a group that runs later sets no context either."""
        with self.connect() as c:
            self.assertEqual(c.author("frank", ["service=shell", "cmd=debug", "cmd-arg=" + BACKTRACK]).status_name, "FAIL")
            self.assertEqual(c.author("frank", ["service=shell", "cmd=show"]).status_name, "FAIL")
            self.assertEqual(c.author("frank", ["service=shell", "cmd=show"]).status_name, "PASS_ADD")

    def test_script_stops_at_the_match_error(self):
        """The script sets no context after a condition that cannot decide; the context stays for the connection."""
        with self.connect() as c:
            self.assertEqual(c.author("dave", ["service=shell", "cmd=show"]).status_name, "FAIL")
            self.assertEqual(c.author("dave", ["service=shell", "cmd=clear", "cmd-arg=" + BACKTRACK]).status_name, "FAIL")
            self.assertEqual(c.author("dave", ["service=shell", "cmd=show"]).status_name, "FAIL")
            self.assertEqual(c.author("dave", ["service=shell", "cmd=clear", "cmd-arg=counters"]).status_name, "PASS_ADD")
            self.assertEqual(c.author("dave", ["service=shell", "cmd=show"]).status_name, "PASS_ADD")

    def test_password_change_after_a_backend_error_fails(self):
        """The skipped CHPW request gives FAIL, not the ERROR of the CHAL request before it."""
        d = self.start_daemon("""
	acl = long-port { port =~ /^(a+)+$$/ }
	acl = from-localhost { nas = 127.0.0.1 }
	password acl = not long-port
""" + Stub.module(childs=(1, 1)) + "\tmavis user filter = from-localhost\n"
            + MAVIS_BACKEND.replace("mavis chpass", "mavis chalresp chpass"))
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}}, result={"alice:CHAL": "ERROR"})
        r = self.connect(d).ascii_login("alice", "", data=["pw", "new", "new"], port=BACKTRACK)
        self.assertEqual(r.status_name, "FAIL", r.statuses)
        self.assertEqual([e["type"] for e in stub.requests()], ["CHAL"])

    def test_password_change_of_a_static_user_after_a_backend_error_fails(self):
        """A static user and the default MAVIS user filter: the withheld CHPW request gives FAIL, not the ERROR of the CHAL request."""
        d = self.start_daemon("""
	acl = long-port { port =~ /^(a+)+$$/ }
	password acl = not long-port
	user = alice { login = mavis }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND.replace("mavis chpass", "mavis chalresp chpass"))
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}}, result={"alice:CHAL": "ERROR"})
        r = self.connect(d).ascii_login("alice", "", data=["pw", "new", "new"], port=BACKTRACK)
        self.assertEqual(r.status_name, "FAIL", r.statuses)
        self.assertEqual([e["type"] for e in stub.requests()], ["CHAL"])

    def test_error_is_logged(self):
        """The log names the pattern, also in an ACL script."""
        d = self.start_daemon("""
	regex-match-case = no
	acl script = long-cmd { if (cmd =~ /^show (a+)+$$/) deny permit }
	user = erin { service = shell { script = { if (acl == long-cmd) permit deny } } }
""", debug=DEBUG_AUTHEN)
        r = self.connect(d).author("erin", ["service=shell", "cmd=show", "cmd-arg=" + BACKTRACK])
        self.assertEqual(r.status_name, "FAIL")
        self.assertEqual(self.connect(d).author("erin", ["service=shell", "cmd=show", "cmd-arg=version"]).status_name, "PASS_ADD")
        deadline = time.monotonic() + 5
        while "regex '^show (a+)+$': " not in d.stderr_tail(200) and time.monotonic() < deadline:
            time.sleep(0.1)
        self.assertIn("regex '^show (a+)+$': ", d.stderr_tail(200))

    def test_no_password_change_after_a_match_error(self):
        """The CHPW request does not go to the backend: the reply fails."""
        d = self.start_daemon("""
	acl = long-port { port =~ /^(a+)+$$/ }
	acl = from-localhost { nas = 127.0.0.1 }
	password acl = not long-port
""" + Stub.module(childs=(1, 1)) + "\tmavis user filter = from-localhost\n" + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={user: {"password": "pw", "new_password": "new"} for user in ("alice", "bob")})
        for user, port, status in (("alice", BACKTRACK, "FAIL"), ("bob", "tty0", "PASS")):
            with self.subTest(port=port), d.connect() as c:
                s = c.session()
                r = s.dialog(s.start(user=user, action=2, authen_type=AUTHEN_TYPE_ASCII, port=port),
                             {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
                self.assertEqual(r.statuses[-1], status, r)
        self.assertEqual([e["user"] for e in stub.requests(type="CHPW")], ["bob"])

    def test_no_password_change_after_a_match_error_in_the_user_acl(self):
        """The ACL of a static MAVIS user stops with an error: the CHPW request does not go to the backend."""
        d = self.start_daemon("""
	acl = long-port { port =~ /^(a+)+$$/ }
	user = alice { login = mavis acl = not long-port }
	user = bob { login = mavis acl = not long-port }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={user: {"password": "pw", "new_password": "new"} for user in ("alice", "bob")})
        for user, port, status in (("alice", BACKTRACK, "FAIL"), ("bob", "tty0", "PASS")):
            with self.subTest(port=port), d.connect() as c:
                s = c.session()
                r = s.dialog(s.start(user=user, action=2, authen_type=AUTHEN_TYPE_ASCII, port=port),
                             {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
                self.assertEqual(r.statuses[-1], status, r)
        self.assertEqual([e["user"] for e in stub.requests(type="CHPW")], ["bob"])

    def test_fail_has_no_backend_message(self):
        """The FAIL after a match error has no user response of the backend."""
        d = self.start_daemon("""
	acl = long-port { port =~ /^(a+)+$$/ }
	user = carol { login = mavis acl = not long-port }
	user = dave { login = mavis acl = not long-port }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        profile = "{ service = shell { script = { if (acl == long-port) deny permit } } }"
        Stub(d).set(users={user: {"password": "pw", "profile": profile} for user in ("carol", "dave", "erin", "frank")},
                    message="Backend note")
        for login, author, port, status in (("carol", "erin", BACKTRACK, "FAIL"), ("dave", "frank", "tty0", "PASS")):
            with self.subTest(port=port):
                r = self.connect(d).ascii_login(login, "pw", port=port)
                self.assertEqual(r.status_name, status, r.statuses)
                self.assertEqual("Backend note" in r.server_msg, status == "PASS", r.server_msg)
                r = self.connect(d).author(author, ["service=shell", "cmd=show"], port=port)
                self.assertEqual(r.status_name, status if status == "FAIL" else "PASS_ADD", r)
                self.assertEqual("Backend note" in r.server_msg, status == "PASS", r.server_msg)

    def test_acl_with_a_match_error_at_the_end_of_its_script(self):
        """A script ACL that stops with a match error in its last statement does not match, also with expressions."""
        d = self.start_daemon("""
	acl script = mixed { if (cmd =~ /^show (a+)+$$/) deny }
	acl = mixed { nas = 127.0.0.1 }
	user = erin { service = shell { script = { if (acl == mixed) permit deny } } }
""", debug=DEBUG_ACL)
        self.assertEqual(self.connect(d).author("erin", ["service=shell", "cmd=show", "cmd-arg=" + BACKTRACK]).status_name, "FAIL")
        self.assertEqual(self.connect(d).author("erin", ["service=shell", "cmd=show", "cmd-arg=version"]).status_name, "PASS_ADD")
        deadline = time.monotonic() + 5
        while "ACL mixed: match" not in d.stderr_tail(400) and time.monotonic() < deadline:
            time.sleep(0.1)
        log = d.stderr_tail(400)
        self.assertEqual(log.count("ACL mixed: match"), 1, log)

    def test_acl_with_a_match_error_before_an_empty_block(self):
        """A negated condition with a match error before an empty block does not make the script ACL match."""
        d = self.start_daemon("""
	acl script = mixed { if (!(cmd =~ /^show (a+)+$$/)) {} }
	acl = mixed { nas = 127.0.0.1 }
	user = erin { service = shell { script = { if (acl == mixed) permit deny } } }
""", debug=DEBUG_ACL)
        self.assertEqual(self.connect(d).author("erin", ["service=shell", "cmd=show", "cmd-arg=" + BACKTRACK]).status_name, "FAIL")
        self.assertEqual(self.connect(d).author("erin", ["service=shell", "cmd=show", "cmd-arg=version"]).status_name, "PASS_ADD")
        deadline = time.monotonic() + 5
        while "ACL mixed: match" not in d.stderr_tail(400) and time.monotonic() < deadline:
            time.sleep(0.1)
        log = d.stderr_tail(400)
        self.assertEqual(log.count("ACL mixed: match"), 1, log)

    def test_password_change_fail_has_no_banner(self):
        """The FAIL of a withheld password change after a match error has no banner of a successful login."""
        d = self.start_daemon("""
	acl = long-port { port =~ /^(a+)+$$/ }
	acl = from-localhost { nas = 127.0.0.1 }
	password acl = not long-port
	host = local { address = 127.0.0.1/32 motd banner = "Welcome" }
""" + Stub.module(childs=(1, 1)) + "\tmavis user filter = from-localhost\n" + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}})
        for port, status in ((BACKTRACK, "FAIL"), ("tty0", "PASS")):
            with self.subTest(port=port), d.connect() as c:
                s = c.session()
                r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port=port),
                             {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
                self.assertEqual((r.statuses[-1], "Welcome" in r.server_msg), (status, status == "PASS"), r)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "ACK")])

    # the access checks stop at the user; only the hushlogin and message lookups of the banner reach the tag ACL of the group
    BANNER_TAG_ERROR = """
	acl = long-port { port =~ /^(a+)+$$/ }
	acl = all-nas { nas = 0.0.0.0/0 }
	group = hush-tag { tag acl long-port = x }
	host = local { address = 127.0.0.1/32 motd banner = "Welcome" }
"""
    STOPS_AT_THE_USER = "debug = NONE client = permit 0.0.0.0/0 server = permit 0.0.0.0/0 acl = all-nas member = hush-tag"

    def test_login_log_after_a_match_error_in_the_banner_selection(self):
        """The first match error comes in the banner selection after the access checks: the log has the FAIL."""
        d = self.start_daemon(self.BANNER_TAG_ERROR + "\tuser = hank { login = clear hankpw %s }\n" % self.STOPS_AT_THE_USER)
        r = self.connect(d).ascii_login("hank", "hankpw", port="tty0", rem_addr="192.0.2.1")
        self.assertEqual((r.status_name, "Welcome" in r.server_msg), ("PASS", True), r.statuses)
        self.wait_log("authentication", "\thank\ttty0\t192.0.2.1\tshell login succeeded", daemon=d)
        r = self.connect(d).ascii_login("hank", "hankpw", port=BACKTRACK, rem_addr="192.0.2.1")
        self.assertEqual((r.status_name, "Welcome" in r.server_msg), ("FAIL", False), r.statuses)
        self.wait_log("authentication", "\thank\t%s\t192.0.2.1\tshell login failed (denied)" % BACKTRACK, daemon=d)

    def test_password_change_log_after_a_match_error_in_the_banner_selection(self):
        """The same for the log of a password change."""
        d = self.start_daemon(self.BANNER_TAG_ERROR + "\tuser = alice { login = mavis %s }\n" % self.STOPS_AT_THE_USER
                              + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        Stub(d).set(users={"alice": {"password": "pw", "new_password": "new"}})
        for port, status, result in (("tty0", "PASS", "succeeded"), (BACKTRACK, "FAIL", "failed (denied)")):
            with self.subTest(port=port), d.connect() as c:
                s = c.session()
                r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port=port, rem_addr="192.0.2.1"),
                             {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
                self.assertEqual((r.statuses[-1], "Welcome" in r.server_msg), (status, status == "PASS"), r)
                self.wait_log("authentication", "\talice\t%s\t192.0.2.1\tpassword change %s" % (port, result), daemon=d)


def follow_probe(code, out):
    """True for the parse of "follow" in a host, False for the configuration error of a build without SUPPORT_FOLLOW.

    AssertionError for other answers, for example a parser that a signal stopped after the error message.
    """
    if code == 0:
        return True
    if code == os.EX_CONFIG and "Unrecognized keyword 'follow'" in out:
        return False
    raise AssertionError("the follow probe: exit code %d\n%s" % (code, out[-2000:]))


def follow_build():
    """follow_probe() for the tac_plus under test: True for a build with SUPPORT_FOLLOW (configure --with-cc="cc -DSUPPORT_FOLLOW")."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "follow.cfg")
        with open(path, "w") as f:
            f.write(config.render(config.TAC_PLUS, body="\thost = probe { address = 192.0.2.1/32 follow = 192.0.2.2 }\n"))
        return follow_probe(*parse_only(path, program="tac_plus"))


class FollowProbe(unittest.TestCase):
    """Only the configuration error of a build without SUPPORT_FOLLOW skips the FOLLOW tests."""

    def test_answers(self):
        error = "tac_plus.cfg:25: Unrecognized keyword 'follow'\nDetected fatal configuration error. Exiting.\n"
        self.assertTrue(follow_probe(0, ""))
        self.assertFalse(follow_probe(78, error))
        for code, out in ((-11, error), (1, error), (78, "tac_plus.cfg:25: Unrecognized keyword 'other'\n")):
            with self.subTest(code=code, out=out), self.assertRaises(AssertionError):
                follow_probe(code, out)


class RegexMatchErrorFollow(TacPlusTestCase):
    """In a build with SUPPORT_FOLLOW, a match error makes the FOLLOW reply of a "follow" password a FAIL."""

    CONFIG = """
	acl = long-port { port =~ /^(a+)+$$/ }
	user = alice {
		login = follow 192.0.2.2
		enable = follow 192.0.2.2
		tag acl long-port = slow
	}
"""

    @classmethod
    def setUpClass(cls):
        if TAC_PLUS and not follow_build():
            raise unittest.SkipTest("tac_plus without SUPPORT_FOLLOW")
        super().setUpClass()

    def test_login(self):
        self.assertEqual(self.connect().ascii_login("alice", "pw", port=BACKTRACK).status_name, "FAIL")
        self.assertEqual(self.connect().ascii_login("alice", "pw", port="tty0").status_name, "FOLLOW")

    def test_enable(self):
        """The log of the FAIL does not say "delegated"."""
        self.assertEqual(self.connect().enable("", user="alice", port=BACKTRACK).status_name, "FAIL")
        self.assertNotIn("delegated", self.wait_log("authentication", "enable 15"))
        self.assertEqual(self.connect().enable("", user="alice", port="tty0").status_name, "FOLLOW")


class LongBackendProfile(TacPlusTestCase):
    """A back-end profile longer than 2 * MAX_INPUT_LINE_LEN parses as a short one."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	user backend = mavis
	pap backend = mavis
"""
    PROFILE = "{ service = shell { default command = permit set priv-lvl = 15 } }"

    def author(self, user, profile):
        Stub(self.daemon).set(users={user: {"password": "pw", "profile": profile}})
        r = self.connect().author(user, ["service=shell", "cmd="])
        return r.status_name, r.args

    def test_long_profile(self):
        self.assertEqual(self.author("alice", self.PROFILE), ("PASS_ADD", ["priv-lvl=15"]))
        # blanks after the opening brace: more than the 2 * 0xffff bytes of the first buffer
        long_profile = "{" + " " * (2 * 0xffff) + self.PROFILE[1:]
        self.assertEqual(self.author("bob", long_profile), ("PASS_ADD", ["priv-lvl=15"]))


class BackendTextLiteral(TacPlusTestCase):
    """A back-end profile keeps a ${VAR}: the daemon does not put its environment there; the configuration file does.

    The tac_plus-ng counterpart is MavisTextLiteral in test_mavis.py.
    """

    CONFIG = Stub.module(childs=(1, 1)) + """
	user backend = mavis
	pap backend = mavis
	user = carol { service = shell { default command = permit set x = "$${TACTEST_ENV_VALUE}" } }
"""

    @classmethod
    def setUpClass(cls):
        # the daemon gets the environment of the tests
        for name, value in (("TACTEST_ENV_VALUE", "from-the-environment"), ("TACTEST_ENV_USER", "bob")):
            os.environ[name] = value
            cls.addClassCleanup(os.environ.pop, name)
        super().setUpClass()

    def author(self, user, profile):
        Stub(self.daemon).set(users={user: {"password": "pw", "profile": profile}})
        r = self.connect().author(user, ["service=shell", "cmd="])
        return r.status_name, r.args

    def test_no_environment_variables(self):
        self.assertEqual(self.author("alice", '{ service = shell { default command = permit set x = "${TACTEST_ENV_VALUE}" } }'),
                         ("PASS_ADD", ["x=${TACTEST_ENV_VALUE}"]))
        # a script condition goes through a second parser
        self.assertEqual(self.author("bob", '{ service = shell { script = { if (user == "${TACTEST_ENV_USER}") deny permit } } }'),
                         ("PASS_ADD", []))

    def test_configuration_file(self):
        r = self.connect().author("carol", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["x=from-the-environment"]))


BACKSLASH_GID = 4243


@unittest.skipUnless(TAC_PLUS and LINUX and shutil.which("unshare"), "tac_plus, a user and mount namespace")
@unittest.skipIf(os.environ.get(GROUP_DB), "runs only outside the namespace")
class ResolvedGroupNameWithBackslash(unittest.TestCase):
    """"resolve gids attribute = TACMEMBER" and a group name with a backslash: tac_plus finds the group of that name.

    The test runs ResolvedGroupNameInNamespace in a user and mount namespace with a group database that has such a
    name.
    """

    PROGRAM = "tac_plus"    # for run-tests --program: the class runs tac_plus only

    def test_member(self):
        run_with_group_db(self, "ops\\team:x:%d:\n" % BACKSLASH_GID, "test_tac_plus.ResolvedGroupNameInNamespace")


@unittest.skipUnless(os.environ.get(GROUP_DB), "runs in the namespace of ResolvedGroupNameWithBackslash")
class ResolvedGroupNameInNamespace(TacPlusTestCase):
    CONFIG = None

    def test_author(self):
        self.assertEqual(grp.getgrgid(BACKSLASH_GID).gr_name, "ops\\team")
        for option in ("gid", "gids"):
            with self.subTest(option=option):
                d = self.start_daemon("""
	mavis module = groups {
		resolve %(option)s = yes
		resolve %(option)s attribute = TACMEMBER
	}
""" % {"option": option} + Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	group = ops\\team {
		service = shell { default command = permit }
	}
""", name="resolve-" + option)
                Stub(d).set(users={"bob": {"password": "pw", option: str(BACKSLASH_GID)}})
                self.assertEqual(self.connect(d).author("bob", ["service=shell", "cmd="]).status_name, "PASS_ADD")


class DocScriptExample(TacPlusTestCase):
    """The "acl script" example of tac_plus/doc/manual.xml."""

    CONFIG = "\thost = SomeHostName { address = 127.0.7.0/24 }\n" + sample.manual_screen("tac_plus", "acl script = myacl123") \
        + users([("joe", "acl == myacl123")])

    def test_client_in_the_host_is_denied(self):
        self.assertEqual(self.connect().author("joe", ["service=shell", "cmd="], rem_addr="127.0.7.1").status_name, "FAIL")

    def test_other_client_is_permitted(self):
        self.assertTrue(self.connect().author("joe", ["service=shell", "cmd="], rem_addr="127.0.8.1").ok)


def acl_cache_user(name, svc_acl, acl):
    """A shell user: the service ACL (if any) is evaluated without the command, the script ACL with it."""
    svc = f"acl {svc_acl}" if svc_acl else ""
    return f'\tuser = {name} {{ service {svc} = shell {{ script = {{ if (acl == {acl}) permit deny }} }} }}\n'


class AclCacheKeepsTheCommand(TacPlusTestCase):
    """One command authorization evaluates an ACL as service ACL without the command, then in the script with it.

    The ACL result cache gave the script the result without the command.
    """

    CONFIG = """
	acl script = no_reload { if (cmd =~ "^reload") deny permit }
	acl script = no_empty { if (cmd == "") deny permit }
	acl = site { nac = 127.0.0.0/8 acl = no_reload }
	acl = any_nac { nac = 127.0.0.0/8 }
	acl script = loop { if (acl == loop) deny permit }
""" + acl_cache_user("control", None, "no_reload") + acl_cache_user("svcacl", "no_reload", "no_reload") \
        + acl_cache_user("nested", "site", "no_reload") + acl_cache_user("unrelated", "any_nac", "no_reload") \
        + acl_cache_user("emptycmd", "no_empty", "no_empty") + acl_cache_user("loop", "loop", "loop")

    def test_script_acl_sees_the_command(self):
        c = self.connect()
        for user in ("control", "svcacl", "nested", "unrelated"):
            with self.subTest(user=user):
                self.assertEqual(c.author(user, ["service=shell", "cmd=show", "cmd-arg=version"]).status_name, "PASS_ADD")
                self.assertEqual(c.author(user, ["service=shell", "cmd=reload"]).status_name, "FAIL")
                self.assertEqual(c.author(user, ["service=shell", "cmd=reload", "cmd-arg=in", "cmd-arg=5"]).status_name, "FAIL")

    def test_no_command_and_an_empty_command_are_different(self):
        c = self.connect()
        self.assertEqual(c.author("emptycmd", ["service=shell", "cmd=show"]).status_name, "PASS_ADD")
        self.assertEqual(c.author("emptycmd", ["service=shell", "cmd="]).status_name, "FAIL")

    def test_recursion_is_detected_with_and_without_the_command(self):
        d = self.start_daemon(self.CONFIG, debug=DEBUG_ACL)
        # the inner "acl == loop" is a recursion and does not match, so the ACL permits
        self.assertEqual(self.connect(d).author("loop", ["service=shell", "cmd=show"]).status_name, "PASS_ADD")
        line = "ACL loop: no match (recursion detected)"
        deadline = time.monotonic() + 5
        while d.stderr_tail(400).count(line) < 2 and time.monotonic() < deadline:
            time.sleep(0.1)
        self.assertEqual(d.stderr_tail(400).count(line), 2)


class RealmSingleConnectionMayClose(TacPlusTestCase):
    """single-connection may-close set on the realm, not on a host, must reach the context.

    new_context() copies the realm settings to the context. The host hierarchy then
    overrides a setting that a matched host sets. Here no host sets may-close, so the
    realm value is the only source. A reply must close the connection.
    """

    CONFIG = """
	single-connection = yes
	single-connection may-close = yes
	user = alice {
		login = clear alicepw
		pap = clear alicepw
		service = shell { default command = permit }
	}
"""

    def test_a_realm_reply_closes_the_connection(self):
        with self.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
            self.assertTrue(c.closed(), "the connection stays open after the reply")


class SequenceNumber(TacPlusTestCase):
    """RFC 8907 4.1: the daemon ends the session at packet 255, it does not answer with sequence number 0."""

    CONFIG = """
	single-connection = yes
	password max-attempts = 200
	user = alice {
		login = clear alicepw
		pap = clear alicepw
	}
"""

    def test_the_sequence_number_does_not_wrap(self):
        with self.connect() as c:
            s = c.session()
            r = s.start(authen_type=AUTHEN_TYPE_ASCII)
            while s.seq_no < 254:
                self.assertEqual(r.status_name, "GETUSER", r)
                r = s.cont()
            s.send(Packet.authen_continue())
            self.assertTrue(c.silent(), "the daemon answered packet 255")

    def test_the_right_password_in_packet_255_does_not_pass(self):
        with self.connect() as c:
            s = c.session()
            r = s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII)
            while s.seq_no < 254:
                self.assertEqual(r.status_name, "GETPASS", r)
                r = s.cont(user_msg="wrong%d" % s.seq_no)
            s.send(Packet.authen_continue(user_msg="alicepw"))
            self.assertTrue(c.silent(), "the daemon answered packet 255")

    def test_the_limit_with_single_connection_may_close(self):
        """The end of the last session closes the connection; the context is freed once."""
        d = self.start_daemon(self.CONFIG + "\thost = may-close { address = 127.0.0.1/32 single-connection may-close = yes }\n")
        with d.connect() as c:
            s = c.session()
            r = s.start(authen_type=AUTHEN_TYPE_ASCII)
            while s.seq_no < 254:
                self.assertEqual(r.status_name, "GETUSER", r)
                r = s.cont()
            s.send(Packet.authen_continue())
            self.assertTrue(c.closed(), "the daemon answered packet 255")

    def test_other_sessions_on_a_single_connection_go_on(self):
        with self.connect(single_connect=True) as c:
            s = c.session()
            r = s.start(authen_type=AUTHEN_TYPE_ASCII)
            while s.seq_no < 254:
                self.assertEqual(r.status_name, "GETUSER", r)
                r = s.cont()
            s.send(Packet.authen_continue())
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")

    def test_an_even_number_while_a_reply_is_due_ends_the_session(self):
        """A packet that the client sends before the reply to its previous packet."""
        d = self.start_daemon(Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}}, hold=1)
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII).status_name, "GETPASS")
            s.send(Packet.authen_continue(user_msg="pw"))
            deadline = time.monotonic() + 5
            while not stub.requests() and time.monotonic() < deadline:
                time.sleep(0.02)
            s.send(Packet.authen_continue(user_msg="pw"))
            time.sleep(0.5)
            stub.release(1)
            self.assertTrue(c.silent(), "the daemon answered")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"])


MAVIS_BACKEND = """
	user backend = mavis
	login backend = mavis chpass
	pap backend = mavis
"""

SHADOW = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_shadow.pl")


class MustChangeWithoutDialog(TacPlusTestCase):
    """The backend answers OK with PASSWORD_MUSTCHANGE to a login that has no dialog for a new password.

    Only ASCII login and CHPASS can change a password. tac_plus permitted
    the other logins. The tac_plus-ng counterpart is MustChangeWithoutDialog
    in test_mavis.py.
    """

    CONFIG = None
    MESSAGE = "Please change your password."

    def daemon_and_stub(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "mustchange": True}}, message=self.MESSAGE)
        return d, stub

    def test_pap_fails(self):
        d, stub = self.daemon_and_stub()
        for _ in range(2):
            with d.connect() as c:
                r = c.pap("alice", "pw")
            self.assertEqual((r.status_name, r.server_msg.strip()), ("FAIL", self.MESSAGE), r)
        self.assertEqual([(e["type"], e["result"], e["caller_cap"]) for e in stub.requests()],
                         [("AUTH", "ACK", None)] * 2)

    def test_ascii_login_with_the_password_in_start_fails(self):
        """The PAP-like ASCII login of IOS-XR (user and password in START) has no dialog either."""
        d, stub = self.daemon_and_stub()
        with d.connect() as c:
            r = c.session().start(user="alice", data="pw", authen_type=AUTHEN_TYPE_ASCII)
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertEqual([(e["type"], e["result"], e["caller_cap"]) for e in stub.requests()],
                         [("AUTH", "ACK", None)])

    def test_ascii_login_still_changes_the_password(self):
        d, stub = self.daemon_and_stub()
        with d.connect() as c:
            r = c.ascii_login("alice", "pw", data=["pw", "new", "new"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
        self.assertEqual([(e["type"], e["caller_cap"]) for e in stub.requests()],
                         [("AUTH", ":chpw:"), ("CHPW", ":chpw:")])

    def test_refused_answer_updates_the_cached_profile(self):
        """The profile of the refused answer replaces the cached profile and its cached PAP password."""
        d, stub = self.daemon_and_stub()
        stub.set(users={"alice": {"password": "pw", "profile": "{ service = shell { default command = permit } }"}})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        stub.set(users={"alice": {"password": "pw", "mustchange": True,
                                  "profile": "{ service = shell { script = { deny } } }"}}, message=self.MESSAGE)
        with d.connect() as c:
            r = c.session().start(user="alice", data="pw", authen_type=AUTHEN_TYPE_ASCII)
        self.assertEqual((r.status_name, r.server_msg.strip()), ("FAIL", self.MESSAGE), r)
        with d.connect() as c:
            r = c.author("alice", ["service=shell", "cmd="])
        self.assertEqual(r.status_name, "FAIL", r)
        with d.connect() as c:
            r = c.pap("alice", "pw")
        self.assertEqual((r.status_name, r.server_msg.strip()), ("FAIL", self.MESSAGE), r)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK")] * 3)

    def test_refused_answer_does_not_extend_the_cache(self):
        """A refused answer does not keep a cached PAP password valid after the cache timeout."""
        d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tcache timeout = 11\n" + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        stub.set(users={"alice": {"password": "pw", "mustchange": True}}, message=self.MESSAGE)
        time.sleep(7)
        with d.connect() as c:
            r = c.session().start(user="alice", data="pw", authen_type=AUTHEN_TYPE_ASCII)
        self.assertEqual((r.status_name, r.server_msg.strip()), ("FAIL", self.MESSAGE), r)
        time.sleep(5.5)
        with d.connect() as c:
            r = c.pap("alice", "pw")
        self.assertEqual((r.status_name, r.server_msg.strip()), ("FAIL", self.MESSAGE), r)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK")] * 3)

    def test_enable_refuses_a_mavis_password_that_must_change(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        profile = {"password": "pw", "profile": "{ enable = login }"}
        stub.set(users={"alice": profile, "bob": {**profile, "mustchange": True}})
        for user, status in (("alice", "PASS"), ("bob", "FAIL")):
            with self.subTest(user=user), d.connect() as c:
                r = c.enable("pw", user=user)
                self.assertEqual(r.statuses, ["GETPASS", status], r)
                self.assertEqual([(e["type"], e["result"], e["caller_cap"]) for e in stub.requests(user=user)],
                                 [("INFO", "ACK", None), ("AUTH", "ACK", None)])

    def test_enable_gets_the_challenge_of_a_must_change_answer(self):
        """The refusal is for AUTH answers: a CHAL answer with PASSWORD_MUSTCHANGE still gives its challenge."""
        d = self.start_daemon(Stub.module(childs=(1, 1)) + MAVIS_BACKEND.replace("mavis chpass", "mavis chalresp chpass"))
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "mustchange": True, "challenge": "otp-md5 99 tactest",
                                  "profile": "{ enable = login }"}}, message=self.MESSAGE)
        with d.connect() as c:
            s = c.session()
            r = s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII, service=AUTHEN_SVC_ENABLE, priv_lvl=15)
            self.assertEqual(r.status_name, "GETPASS", r)
            self.assertIn("otp-md5 99 tactest", r.server_msg, r)
            r = s.cont(user_msg="pw")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("INFO", "ACK"), ("CHAL", "ACK"), ("AUTH", "ACK")])

    def test_authorization_uses_the_profile_of_an_info_answer(self):
        """An INFO answer with PASSWORD_MUSTCHANGE still gives the profile for authorization."""
        d, stub = self.daemon_and_stub()
        stub.set(users={"alice": {"password": "pw", "mustchange": True,
                                  "profile": "{ service = shell { default command = permit } }"}})
        with d.connect() as c:
            r = c.author("alice", ["service=shell", "cmd="])
        self.assertEqual(r.status_name, "PASS_ADD", r)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("INFO", "ACK")])

    def expired_shadow_daemon(self):
        """lastchange 0 in the shadow file: the password has expired."""
        if not shutil.which("perl"):
            self.skipTest("the backend is a Perl script")
        shadow = self.scratch_file("shadow", f"alice:{crypt_md5(self, 'pw')}:0:0:99999:7:::\n")
        return self.start_daemon(f"""
	mavis module = external {{
		setenv SHADOWFILE = "{shadow}"
		exec = "{SHADOW}"
	}}
""" + MAVIS_BACKEND)

    def test_expired_shadow_password(self):
        d = self.expired_shadow_daemon()
        with d.connect() as c:
            r = c.pap("alice", "pw")
        self.assertEqual((r.status_name, r.server_msg.strip()), ("FAIL", self.MESSAGE), r)
        with d.connect() as c:
            r = c.ascii_login("alice", "pw", data=["pw", "new", "new"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "new").status_name, "PASS")

    def test_chpass_changes_an_expired_shadow_password(self):
        """CHPASS START: the CHPW answer of the backend keeps PASSWORD_MUSTCHANGE."""
        d = self.expired_shadow_daemon()
        with d.connect() as c:
            s = c.session()
            r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII),
                         {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
        self.assertEqual(r.statuses, ["GETDATA", "GETPASS", "GETPASS", "PASS"], r)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "new").status_name, "PASS")


class RefusedAuthAfterACachedPassword(TacPlusTestCase):
    """After a password is in the cache, a login of another type sends AUTH: only an ACK answer permits it.

    The cached password of a PAP login also answered an ASCII login (and the reverse) that the back-end answered
    NOTFOUND. The same for a password change (CHPW) to the cached password. The tac_plus-ng counterpart is
    RefusedAuthAfterACachedHash in test_mavis_authcache.py.
    """

    CONFIG = None

    def daemon_and_stub(self, profile=None):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", **({"profile": profile} if profile else {})}})
        return d, stub

    def assert_refused_after(self, first, second, result="NOTFOUND", profile=None, request="AUTH"):
        d, stub = self.daemon_and_stub(profile)
        with d.connect() as c:
            self.assertEqual(first(c).status_name, "PASS")
        stub.set(users={}, result={request: result})
        with d.connect() as c:
            self.assertEqual(second(c).status_name, "FAIL")
        return [(e["type"], e["result"]) for e in stub.requests()]

    def test_ascii_login_after_pap(self):
        requests = self.assert_refused_after(lambda c: c.pap("alice", "apw"), lambda c: c.ascii_login("alice", "apw"))
        self.assertEqual(requests, [("AUTH", "ACK"), ("AUTH", "NOTFOUND")])

    def test_pap_after_ascii_login(self):
        requests = self.assert_refused_after(lambda c: c.ascii_login("alice", "apw"), lambda c: c.pap("alice", "apw"))
        self.assertEqual(requests, [("AUTH", "ACK"), ("AUTH", "NOTFOUND")])

    def test_ascii_login_with_the_password_in_start_after_pap(self):
        """The PAP-like ASCII login of IOS-XR (user and password in START)."""
        requests = self.assert_refused_after(
            lambda c: c.pap("alice", "apw"), lambda c: c.session().start(user="alice", data="apw", authen_type=AUTHEN_TYPE_ASCII))
        self.assertEqual(requests, [("AUTH", "ACK"), ("AUTH", "NOTFOUND")])

    def test_enable_after_pap(self):
        """"enable = login" checks the login password, so it sends AUTH after a PAP login."""
        requests = self.assert_refused_after(lambda c: c.pap("alice", "apw"), lambda c: c.enable("apw", user="alice"),
                                             profile="{ enable = login }")
        self.assertEqual(requests, [("AUTH", "ACK"), ("AUTH", "NOTFOUND")])

    def test_an_answer_with_no_result(self):
        """The back-end gives the request on with no result: the end of the module chain has no answer either."""
        requests = self.assert_refused_after(lambda c: c.pap("alice", "apw"), lambda c: c.ascii_login("alice", "apw"),
                                             result="DOWN")
        self.assertEqual(requests, [("AUTH", "ACK"), ("AUTH", "DOWN")])

    def test_ascii_login_after_pap_with_a_nak(self):
        """The control: a NAK answer already failed the login."""
        d, stub = self.daemon_and_stub()
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "new"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("AUTH", "NAK")])

    def test_a_second_pap_login_uses_the_cache(self):
        """The control: a login of the same type uses the cached password and sends no request."""
        d, stub = self.daemon_and_stub()
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK")])

    def test_a_refused_repeated_password_is_not_kept_for_the_next_attempt(self):
        """The retry safeguard refuses a repeated password without check_access(): its FAIL does not decide the next attempt.

        Another session puts the login password in the cache, so the next attempt sends no AUTH request.
        """
        d = self.start_daemon(Stub.module(childs=(1, 1)) + MAVIS_BACKEND + "\tpassword max-attempts = 5\n")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII).status_name, "GETPASS")
            self.assertEqual(s.cont(user_msg="wrong").status_name, "GETPASS")
            stub.set(users={}, result={"AUTH": "NOTFOUND"})
            self.assertEqual(s.cont(user_msg="wrong").status_name, "GETPASS")
            stub.set(users={"alice": {"password": "apw"}})
            with d.connect() as other:
                self.assertEqual(other.ascii_login("alice", "apw").status_name, "PASS")
            self.assertEqual(s.cont(user_msg="apw").status_name, "PASS")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("AUTH", "ACK"), ("AUTH", "NAK"), ("AUTH", "NOTFOUND"), ("AUTH", "ACK")])

    def change_to_the_cached_password(self, c):
        return c.ascii_login("alice", "", data=["apw", "apw", "apw"])

    def test_password_change_after_pap(self):
        """The new password is the cached password: a NOTFOUND answer to CHPW does not change it."""
        for result in ("NOTFOUND", "DOWN"):
            with self.subTest(result=result):
                requests = self.assert_refused_after(lambda c: c.pap("alice", "apw"), self.change_to_the_cached_password,
                                                     result=result, request="CHPW")
                self.assertEqual(requests, [("AUTH", "ACK"), ("CHPW", result)])

    def test_password_change_after_pap_without_an_answer(self):
        """The remote module gives up on the CHPW request (MAVIS_TIMEOUT): tac_plus-ng answers FAIL too."""
        module, requests = test_mavis.TimedOutPasswordChange.remote_peer(self, {"password": b"apw"})
        d = self.start_daemon(module + MAVIS_BACKEND)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(self.change_to_the_cached_password(c).status_name, "FAIL")
        self.assertEqual(requests, ["AUTH", "CHPW"])

    def test_password_change_after_pap_with_an_ack(self):
        """The control: an ACK answer to CHPW changes the password."""
        d, stub = self.daemon_and_stub()
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "PASS")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("CHPW", "ACK")])


def remote_peer_that_stops(test, answers):
    """A "remote" MAVIS peer that answers the first `answers` requests with ACK and no request after them."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.bind(("127.0.0.1", 0))
    sock.settimeout(0.1)
    stop = threading.Event()
    requests = []

    def serve():
        while not stop.is_set():
            try:
                data, addr = sock.recvfrom(65536)
            except TimeoutError:
                continue
            av = dict(line.split(b" ", 1) for line in data.split(b"\n") if b" " in line)
            requests.append(av[b"49"].decode())
            if len(requests) <= answers:
                av.pop(b"8", None)
                av[b"6"] = b"ACK"
                sock.sendto(b"".join(b"%s %s\n" % item for item in av.items()), addr)

    thread = threading.Thread(target=serve, daemon=True)
    thread.start()
    test.addCleanup(sock.close)
    test.addCleanup(thread.join)
    test.addCleanup(stop.set)
    return """
	mavis module = remote {
		server { address = 127.0.0.1 port = %d }
		timeout = 1
		tries = 1
	}
""" % sock.getsockname()[1], requests


class PapPasswordAfterAMavisAnswer(TacPlusTestCase):
    """After a MAVIS answer, do_pap() runs again: it keeps the password of the packet."""

    CONFIG = None

    def test_pap_with_prefetch(self):
        """The AUTH request after the INFO answer of "pap backend = mavis prefetch" has the password."""
        d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tuser backend = mavis\n\tpap backend = mavis prefetch\n")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("INFO", "ACK"), ("AUTH", "ACK")])

    def test_pap_after_ascii_login_without_an_answer(self):
        """The remote module gives up on the AUTH request of a cached user: a wrong password gets FAIL."""
        module, requests = remote_peer_that_stops(self, 1)
        d = self.start_daemon(module + MAVIS_BACKEND)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        self.assertEqual(requests, ["AUTH", "AUTH"])


class AugmentedEnableLine(TacPlusTestCase):
    """The daemon reads the "<user> <password>" line of an augmented enable one time, also after a MAVIS answer.

    It asked for the line again after the answer, did not check the password of the second line, and the
    result of the first line decided. The tac_plus-ng counterpart is in test_mavis.py (upstream 704).
    """

    CONFIG = None
    LOCAL = """
	augmented-enable = permit
	user = bob {
		login = clear bpw
		enable = login
	}
"""

    def enable(self, lines, backend=MAVIS_BACKEND, extra=""):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + backend + self.LOCAL + extra)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ enable = login }"}})
        with d.connect() as c:
            r = c.enable(lines, user="$enable$")
        return r.statuses, [(e["type"], e["user"], e["result"]) for e in stub.requests()]

    def test_a_mavis_user_and_no_second_line(self):
        self.assertEqual(self.enable(["alice apw", "bob wrong"]), (["GETPASS", "PASS"], [("AUTH", "alice", "ACK")]))

    def test_a_wrong_mavis_password(self):
        self.assertEqual(self.enable(["alice wrong", "bob bpw"]), (["GETPASS", "FAIL"], [("AUTH", "alice", "NAK")]))

    def test_an_unknown_user(self):
        self.assertEqual(self.enable(["carol x", "bob bpw"]), (["GETPASS", "FAIL"], [("AUTH", "carol", "NOTFOUND")]))

    def test_login_prefetch(self):
        """The INFO request of "login backend = mavis prefetch" is for the user of the line."""
        backend = MAVIS_BACKEND.replace("login backend = mavis chpass", "login backend = mavis prefetch chpass")
        self.assertNotEqual(backend, MAVIS_BACKEND)
        self.assertEqual(self.enable(["alice apw"], backend),
                         (["GETPASS", "PASS"], [("INFO", "alice", "ACK"), ("AUTH", "alice", "ACK")]))

    def test_a_local_user(self):
        """The control: a local user needs no MAVIS request."""
        for line, status in (("bob bpw", "PASS"), ("bob wrong", "FAIL")):
            with self.subTest(line=line):
                self.assertEqual(self.enable([line]), (["GETPASS", status], []))

    def test_a_line_without_a_user_name(self):
        for line in ("bpw", " bpw"):
            with self.subTest(line=line):
                self.assertEqual(self.enable([line, "bob bpw"]), (["GETPASS", "FAIL"], []))

    def test_a_rewrite_gives_no_user_name_to_a_line_without_one(self):
        """The rewrite of the user name applies to the user of the line, not to an empty user name."""
        extra = """
	rewrite = rw {
		rewrite /^$$/ bob
		rewrite /^BOB$$/ bob
	}
	host = rw { address = 127.0.0.1/32 rewrite user = rw }
"""
        for line, status in ((" bpw", "FAIL"), ("BOB bpw", "PASS")):
            with self.subTest(line=line):
                self.assertEqual(self.enable([line], extra=extra), (["GETPASS", status], []))


def crypt_md5(test, password):
    """An MD5-crypt hash from the crypt() of Perl (the crypt module of Python is gone in 3.13)."""
    salt = "$1$tactest$"
    hashed = subprocess.run(["perl", "-e", "print crypt($ARGV[0], $ARGV[1])", password, salt],
                            check=True, capture_output=True, text=True).stdout
    if not hashed.startswith(salt):
        test.skipTest("the crypt() of the system has no MD5-crypt")
    return hashed


class AugmentedEnableBackendLogin(TacPlusTestCase):
    """"augmented-enable" reads one "<user> <password>" line, also when the MAVIS backend checks the password.

    "alice", "carol" and "dave" are backend users, "bob" is a local user.
    Each test uses its own backend user: the cache of an earlier test would
    check the password without a backend request, and a log line of an
    earlier test could arrive late. The tac_plus-ng counterpart is
    AugmentedEnableMavisUser in test_mavis.py.
    """

    CONFIG = Stub.module(childs=(1, 1)) + "\taugmented-enable = permit\n" + MAVIS_BACKEND + """
	user = bob {
		login = clear bobpw
		enable = login
	}
"""

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        profile = "{ enable = login }"
        self.stub.set(users={name: {"password": name + "pw", "profile": profile} for name in ("alice", "carol", "dave")})

    def enable(self, lines):
        with self.daemon.connect() as c:
            return c.enable(lines, user="$enable$")

    def auth_requests(self, before):
        return [(e["user"], e["result"]) for e in self.stub.requests(type="AUTH")[before:]]

    def test_one_line(self):
        for line, status in (("carol carolpw", "PASS"), ("carol wrong", "FAIL"), ("bob bobpw", "PASS"), ("bob wrong", "FAIL")):
            with self.subTest(line=line):
                self.assertEqual(self.enable(line).statuses, ["GETPASS", status])

    def test_no_second_line_after_the_backend_answer(self):
        """Only one line is read: the backend answer for the first line decides the enable request."""
        before = self.stub.count(type="AUTH")
        r = self.enable(["alice alicepw", "bob wrong"])
        self.assertEqual(r.statuses, ["GETPASS", "PASS"], r)
        self.assertEqual(self.auth_requests(before), [("alice", "ACK")])
        self.wait_log("authentication", "\talice\ttty0\t127.0.0.1\tenable login succeeded")


class AugmentedEnableBackendLoginNoCache(AugmentedEnableBackendLogin):
    """The same with "cache timeout = 0": the profile of the backend answer belongs to the session only."""

    CONFIG = "\tcache timeout = 0\n" + AugmentedEnableBackendLogin.CONFIG

    def test_backend_request_for_each_line(self):
        before = self.stub.count(type="AUTH")
        for line, status in (("dave davepw", "PASS"), ("dave wrong", "FAIL"), ("dave davepw", "PASS")):
            with self.subTest(line=line):
                self.assertEqual(self.enable(line).statuses, ["GETPASS", status])
        self.assertEqual(self.auth_requests(before), [("dave", "ACK"), ("dave", "NAK"), ("dave", "ACK")])


class PasswordChangeAccess(TacPlusTestCase):
    """The access checks of a known user come before the backend changes the password."""

    CONFIG = None
    BANNER = "Rejected by policy."

    def daemon_and_stub(self, users, backend=MAVIS_BACKEND):
        d = self.start_daemon(f"""
	host = reject {{ address = 127.0.0.1/32 reject banner = "{self.BANNER}" }}
	acl = port9 {{ port = tty9 }}
""" + users + Stub.module(childs=(1, 1)) + backend)
        stub = Stub(d)
        return d, stub

    def chpass(self, d, user, port="tty0", old="pw"):
        with d.connect() as c:
            s = c.session()
            return s.dialog(s.start(user=user, action=2, authen_type=AUTHEN_TYPE_ASCII, port=port),
                            {"GETDATA": [old], "GETPASS": ["new", "new"]})

    def test_acl_denies_before_the_password_change(self):
        d, stub = self.daemon_and_stub("\tuser = alice { login = mavis acl = not port9 }\n")
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}})
        denied = self.chpass(d, "alice", port="tty9")
        self.assertEqual(denied.statuses, ["GETDATA", "GETPASS", "GETPASS", "FAIL"], denied)
        self.assertEqual(stub.requests(type="CHPW"), [])
        with d.connect() as c:
            r = c.ascii_login("alice", "", data=["pw", "new", "new"], port="tty9")
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "FAIL"], r)
        self.assertEqual(stub.requests(type="CHPW"), [])
        # the same reply as for a wrong old password: no reject banner before the backend checks the password
        wrong = self.chpass(d, "alice", old="bad")
        self.assertEqual((wrong.statuses[-1], wrong.replies[-1].server_msg), ("FAIL", denied.replies[-1].server_msg))
        self.assertNotIn(self.BANNER, denied.replies[-1].server_msg)
        self.assertEqual(self.chpass(d, "alice").statuses[-1], "PASS")
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests(type="CHPW")], [("alice", "NAK"), ("alice", "ACK")])
        # a login with the right password gets the reject banner
        stub.set(users={"alice": {"password": "new"}})
        with d.connect() as c:
            r = c.ascii_login("alice", "new", port="tty9")
        self.assertEqual(r.statuses[-1], "FAIL", r)
        self.assertIn(self.BANNER, r.replies[-1].server_msg)

    def test_expired_user(self):
        d, stub = self.daemon_and_stub("\tuser = bob { login = mavis valid until = 2000-01-01 }\n")
        stub.set(users={"bob": {"password": "pw", "new_password": "new"}})
        self.assertEqual(self.chpass(d, "bob").statuses[-1], "FAIL")
        self.assertEqual(stub.requests(type="CHPW"), [])

    def test_expired_user_after_a_match_error(self):
        """An expired user whose tag ACL stops with a match error: the log of the early FAIL keeps the reason "expired"."""
        d = self.start_daemon("\tacl = long-port { port =~ /^(a+)+$$/ }\n\tuser = bob { login = mavis valid until = 2000-01-01 tag acl long-port = x }\n"
                              + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"bob": {"password": "pw", "new_password": "new"}})
        with d.connect() as c:
            s = c.session()
            r = s.dialog(s.start(user="bob", action=2, authen_type=AUTHEN_TYPE_ASCII, port=BACKTRACK, rem_addr="192.0.2.1"),
                         {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
        self.assertEqual(r.statuses[-1], "FAIL", r)
        self.wait_log("authentication", "\tbob\t%s\t192.0.2.1\tpassword change failed (expired)" % BACKTRACK, daemon=d)
        self.assertEqual(stub.requests(), [])

    def test_prefetched_user(self):
        """The profile of the INFO answer has the ACL."""
        d, stub = self.daemon_and_stub("", MAVIS_BACKEND.replace("mavis chpass", "mavis prefetch chpass"))
        stub.set(users={"carol": {"password": "pw", "new_password": "new", "profile": "{ acl = not port9 }"}})
        self.assertEqual(self.chpass(d, "carol", port="tty9").statuses[-1], "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO"])
        self.assertEqual(self.chpass(d, "carol").statuses[-1], "PASS")
        self.assertEqual([e["type"] for e in stub.requests(type="CHPW")], ["CHPW"])

    def test_early_fail_has_the_delay_of_a_wrong_old_password(self):
        """With "password backoff", the FAIL of the early check comes after the delay of a wrong old password."""
        d = self.start_daemon("""
	acl = port9 { port = tty9 }
	user = alice { login = mavis acl = not port9 }
	host = local { address = 127.0.0.1/32 password backoff = 2 }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}})
        for port, old in (("tty0", "bad"), ("tty9", "pw")):
            with self.subTest(port=port), d.connect() as c:
                s = c.session()
                self.assertEqual(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port=port).status_name, "GETDATA")
                self.assertEqual(s.cont(old).status_name, "GETPASS")
                self.assertEqual(s.cont("new").status_name, "GETPASS")
                start = time.monotonic()
                self.assertEqual(s.cont("new").status_name, "FAIL")
                self.assertGreaterEqual(time.monotonic() - start, 1.5)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "NAK")])

    def test_match_error_in_the_banner_lookups_comes_before_the_password_change(self):
        """Only the banner lookups reach a tag ACL that stops with a match error: FAIL, and no CHPW request."""
        stops = RegexMatchError.STOPS_AT_THE_USER
        # the MAVIS realm lookup stops at the static user; a user from MAVIS does not do this lookup
        for name, user, backend, before in (("static", "\tuser = alice { login = mavis mavis realm = default %s }\n" % stops, MAVIS_BACKEND, []),
                                            ("prefetched", "", MAVIS_BACKEND.replace("mavis chpass", "mavis prefetch chpass"), ["INFO"])):
            with self.subTest(user=name):
                d = self.start_daemon(RegexMatchError.BANNER_TAG_ERROR + user + Stub.module(childs=(1, 1)) + backend)
                stub = Stub(d)
                stub.set(users={"alice": {"password": "pw", "new_password": "new", "profile": "{ %s }" % stops}})
                for port, status, result in ((BACKTRACK, "FAIL", "failed (denied)"), ("tty0", "PASS", "succeeded")):
                    with d.connect() as c:
                        s = c.session()
                        r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port=port, rem_addr="192.0.2.1"),
                                     {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
                        self.assertEqual((r.statuses[-1], "Welcome" in r.server_msg), (status, status == "PASS"), r)
                        self.wait_log("authentication", "\talice\t%s\t192.0.2.1\tpassword change %s" % (port, result), daemon=d)
                        self.assertEqual([e["type"] for e in stub.requests() if e["type"] == "CHPW"], ["CHPW"] if status == "PASS" else [])
                self.assertEqual([e["type"] for e in stub.requests()], before + ["CHPW"])

    def test_match_error_in_the_debug_lookup_comes_before_the_password_change(self):
        """The debug lookup after the CHPW answer has the tag of the user and reaches a tag ACL with a match error: FAIL, and no CHPW request."""
        # the first debug lookup has no tag and goes to the group plain; with the tag "t", the member chain goes to the group t
        groups = """
	acl = long-port { port =~ /^(a+)+$$/ }
	acl = all-nas { nas = 0.0.0.0/0 }
	group = plain { }
	group = t { tag acl long-port = x }
	group = mid { member = plain/t }
	host = local { address = 127.0.0.1/32 motd banner = "Welcome" }
"""
        d = self.start_daemon(groups + "\tuser = alice { login = mavis mavis realm = default client = permit 0.0.0.0/0 server = permit 0.0.0.0/0"
                              " acl = all-nas hushlogin = no message = hi tag = t member = mid }\n" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}})
        for port, status, result in ((BACKTRACK, "FAIL", "failed (denied)"), ("tty0", "PASS", "succeeded")):
            with self.subTest(port=port), d.connect() as c:
                s = c.session()
                r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port=port, rem_addr="192.0.2.1"),
                             {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
                self.assertEqual((r.statuses[-1], "Welcome" in r.server_msg), (status, status == "PASS"), r)
                self.wait_log("authentication", "\talice\t%s\t192.0.2.1\tpassword change %s" % (port, result), daemon=d)
                # after an ACK, the static user keeps the new password in its password data, and a later change sends no CHPW request
                self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "ACK")] if status == "PASS" else [])

    def time_window_daemon(self):
        """A daemon whose ACL permits alice only before a minute boundary, and that boundary.

        None if the daemon came up too late: the dialog starts 5 s before the boundary.
        """
        # the first minute that starts 10 s or more from now: 4 s to start the daemon, 5 s before the boundary for the dialog
        start = (int(time.time() + 10) // 60 + 1) * 60
        minute = time.gmtime(start).tm_min
        d, stub = self.daemon_and_stub(
            '\ttime zone = UTC\n\ttimespec = before-start { "%d,%d * * * *" }\n' % ((minute - 2) % 60, (minute - 1) % 60)
            + "\tacl = in-time { time = before-start }\n\tuser = alice { login = mavis acl = in-time }\n")
        if time.time() > start - 5:
            return None
        time.sleep(start - 5 - time.time())
        return d, stub, start

    @staticmethod
    def wait_after(start):
        # eval_timespec() keeps its result until the second 1 of the next minute
        while time.time() < start + 1:
            time.sleep(max(0.0, min(1.0, start + 1 - time.time())))

    def test_time_acl_ends_during_the_password_change(self):
        """The checks after the backend answer use the ACL result of the early check: the change and the reply agree."""
        for _ in range(3):
            started = self.time_window_daemon()
            if not started:
                continue
            d, stub, start = started
            # the stub holds an answer for 60 s at most (RELEASE_TIMEOUT): the dialog starts shortly before the boundary
            stub.set(users={"alice": {"password": "pw", "new_password": "new"}}, hold=1)
            with d.connect() as c:
                s = c.session()
                self.assertEqual(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII).status_name, "GETDATA")
                self.assertEqual(s.cont("pw").status_name, "GETPASS")
                self.assertEqual(s.cont("new").status_name, "GETPASS")
                s.send(Packet.authen_continue(user_msg="new"))
                deadline = time.monotonic() + 5
                while not stub.requests() and time.monotonic() < deadline:
                    time.sleep(0.02)
                # a CHPW request shows that the early check passed, before the start of the minute
                if stub.requests():
                    self.wait_after(start)
                    self.assertTrue(c.silent(0.1), "the stub answered before the release")
                    stub.release(1)
                    final = AuthenReply(s.recv())
                    break
                self.assertEqual(AuthenReply(s.recv()).status_name, "FAIL")
        else:
            self.fail("no early check before the minute of its configuration")
        self.assertEqual(final.status_name, "PASS", final)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "ACK")])

    def test_time_acl_ends_after_the_login(self):
        """The early check uses the ACL result of the login check: the ACL script of the login does not run again."""
        for _ in range(3):
            started = self.time_window_daemon()
            if not started:
                continue
            d, stub, start = started
            stub.set(users={"alice": {"password": "pw", "new_password": "new", "mustchange": True}})
            with d.connect() as c:
                s = c.session()
                self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII).status_name, "GETPASS")
                first = s.cont("pw")
                # GETDATA for the old password shows that the login check passed, before the start of the minute
                if first.status_name == "GETDATA":
                    self.wait_after(start)
                    r = s.dialog(first, {"GETDATA": ["pw", "new", "new"]})
                    break
                self.assertEqual(first.status_name, "FAIL", first)
        else:
            self.fail("no login check before the minute of its configuration")
        self.assertEqual(r.statuses[-1], "PASS", r)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("CHPW", "ACK")])


class PasswordChangeContext(TacPlusTestCase):
    """The access checks before CHPW run once per session: the context that they set takes effect on the CHPW ACK."""

    CONFIG = None
    # the access ACL sets "changed"; a command "other" sets "other"; a command is permitted only in the context "changed"
    MARK = """
	acl script = mark { context = changed permit }
	user = alice {
		login = mavis
		acl = mark
		service = shell { script = {
			if (cmd =~ /^other/) { context = other permit }
			if (context == changed) permit
			deny
		} }
	}
	host = single { address = 127.0.0.1/32 single-connection = yes }
"""
    # a context "trap" makes the access ACL stop with a match error on a long port
    TRAP = """
	acl = long-port { port =~ /^(a+)+$$/ }
	acl script = trap { if (context == trap) { if (acl == long-port) deny } permit }
	host = single { address = 127.0.0.1/32 single-connection = yes }
"""
    TRAP_SHELL = "service = shell { script = { if (cmd =~ /^trap/) { context = trap permit } permit } }"

    def mark_daemon(self, user=None, **scenario):
        d = self.start_daemon(self.MARK + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new", **(user or {})}}, **scenario)
        return d, stub

    @staticmethod
    def shell(c, cmd="show", port="tty0"):
        return c.author("alice", ["service=shell", "cmd=" + cmd], port=port).status_name

    def pending_chpass(self, c, stub, port="tty0"):
        """Send the last packet of a password change and wait for the CHPW request that the stub holds."""
        s = c.session()
        self.assertEqual(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port=port).status_name, "GETDATA")
        self.assertEqual(s.cont("pw").status_name, "GETPASS")
        self.assertEqual(s.cont("new").status_name, "GETPASS")
        s.send(Packet.authen_continue(user_msg="new"))
        deadline = time.monotonic() + 5
        while not stub.requests(type="CHPW") and time.monotonic() < deadline:
            time.sleep(0.02)
        chpw = stub.requests(type="CHPW")
        self.assertEqual(len(chpw), 1)
        return s, chpw[0]["n"]

    def test_context_only_after_a_password_change(self):
        """The access checks before CHPW keep their context in the session: only a successful change sets it."""
        d = self.start_daemon("""
	acl script = mark { context = changed permit }
	user = alice {
		login = mavis
		acl = mark
		service = shell { script = { if (context == changed) permit deny } }
	}
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        Stub(d).set(users={"alice": {"password": "pw", "new_password": "new"}})
        with d.connect() as c:
            for old, status, author in (("bad", "FAIL", "FAIL"), ("pw", "PASS", "PASS_ADD")):
                with self.subTest(old=old):
                    s = c.session()
                    r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port="tty0"),
                                 {"GETDATA": [old], "GETPASS": ["new", "new"]})
                    self.assertEqual(r.statuses[-1], status, r)
                    self.assertEqual(self.shell(c), author)

    @unittest.skipUnless(os.environ.get("TACTEST_SLOW"), "slow test: set TACTEST_SLOW=1; waits past a 60 s periodics_ctx() tick")
    def test_checks_before_chpw_keep_the_context_expiry(self):
        """A password change with a wrong old password does not renew the lifetime of the script context."""
        d = self.start_daemon("""
	context timeout = 40
	acl script = seen { if (context == set) permit permit }
	user = alice {
		login = mavis
		acl = seen
		service = shell { script = { if (cmd =~ /^clear/) { context = set permit } if (context == set) permit deny } }
	}
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        Stub(d).set(users={"alice": {"password": "pw", "new_password": "new"}})
        with d.connect() as c:
            start = time.monotonic()    # the first periodics_ctx() tick of the connection comes 60 s later
            self.assertEqual(self.shell(c, "clear"), "PASS_ADD")
            time.sleep(max(0.0, start + 25 - time.monotonic()))
            s = c.session()
            r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port="tty0"),
                         {"GETDATA": ["bad"], "GETPASS": ["new", "new"]})
            self.assertEqual(r.statuses[-1], "FAIL", r)
            time.sleep(max(0.0, start + 63 - time.monotonic()))
            self.assertEqual(self.shell(c), "FAIL")

    def test_checks_before_chpw_read_the_context_that_they_set(self):
        """The access checks before CHPW read the context that their script set, as the checks after the change do."""
        d = self.start_daemon("""
	acl = long-port { port =~ /^(a+)+$$/ }
	acl script = fresh { context = fresh if (context == fresh) { if (acl == long-port) deny } permit }
	user = alice { login = mavis acl = fresh }
	user = bob { login = mavis acl = fresh }
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={user: {"password": "pw", "new_password": "new"} for user in ("alice", "bob")})
        for user, port, status in (("alice", BACKTRACK, "FAIL"), ("bob", "tty0", "PASS")):
            with self.subTest(port=port), d.connect() as c:
                s = c.session()
                r = s.dialog(s.start(user=user, action=2, authen_type=AUTHEN_TYPE_ASCII, port=port),
                             {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
                self.assertEqual(r.statuses[-1], status, r)
        self.assertEqual([e["user"] for e in stub.requests(type="CHPW")], ["bob"])

    def test_tag_script_runs_once(self):
        """A tag ACL script runs once in a password change: a refused change leaves the context of its first run."""
        d = self.start_daemon("""
	acl script = stage {
		if (password =~ /./) {
			if (context == pending) { context = approved permit }
			context = pending
		}
		permit
	}
	user = alice {
		login = mavis
		tag acl stage = t
		service = shell { script = { if (context == approved) permit deny } }
	}
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}})
        with d.connect() as c:
            s = c.session()
            r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port="tty0"),
                         {"GETDATA": ["bad"], "GETPASS": ["new", "new"]})
            self.assertEqual(r.statuses[-1], "FAIL", r)
            self.assertEqual(self.shell(c), "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "NAK")])

    def test_banner_lookup_script_sets_its_context_on_the_ack(self):
        """A tag ACL script that only the banner lookups reach runs once: a refused change sets no context, an accepted change sets it."""
        d = self.start_daemon("""
	acl script = stage { if (context == pending) { context = approved permit } context = pending permit }
	acl = all-nas { nas = 0.0.0.0/0 }
	group = banner-tag { tag acl stage = t }
	user = alice {
		login = mavis
		mavis realm = default debug = NONE client = permit 0.0.0.0/0 server = permit 0.0.0.0/0 acl = all-nas member = banner-tag
		service = shell { script = { if (context == pending) permit deny } }
	}
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}})
        with d.connect() as c:
            for old, status, author in (("bad", "FAIL", "FAIL"), ("pw", "PASS", "PASS_ADD")):
                with self.subTest(old=old):
                    s = c.session()
                    r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port="tty0"),
                                 {"GETDATA": [old], "GETPASS": ["new", "new"]})
                    self.assertEqual(r.statuses[-1], status, r)
                    self.assertEqual(self.shell(c), author)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "NAK"), ("CHPW", "ACK")])

    def test_pending_change_keeps_its_decision(self):
        """Another session sets the context while the CHPW request is pending: the reply after the ACK is PASS."""
        d = self.start_daemon(self.TRAP + "\tuser = alice { login = mavis acl = trap " + self.TRAP_SHELL + " }\n"
                              + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}}, hold=1)
        with d.connect() as c:
            s, n = self.pending_chpass(c, stub, port=BACKTRACK)
            self.assertEqual(self.shell(c, "trap", port=BACKTRACK), "PASS_ADD")
            stub.release(n)
            final = AuthenReply(s.recv())
        self.assertEqual(final.status_name, "PASS", final)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "ACK")])

    def test_pending_change_with_a_rebuilt_profile(self):
        """The CHPW answer of a prefetched user builds a new user object: the decision of the early check stays."""
        profile = "{ acl = trap " + self.TRAP_SHELL + " }"
        for cache in ("\tcache timeout = 0\n", ""):
            with self.subTest(cache=cache.strip() or "default"):
                d = self.start_daemon(cache + self.TRAP + Stub.module(childs=(2, 2))
                                      + MAVIS_BACKEND.replace("mavis chpass", "mavis prefetch chpass"))
                stub = Stub(d)
                stub.set(users={"alice": {"password": "pw", "new_password": "new", "profile": profile}}, hold_type="CHPW")
                with d.connect() as c:
                    s, n = self.pending_chpass(c, stub, port=BACKTRACK)
                    self.assertEqual(self.shell(c, "trap", port=BACKTRACK), "PASS_ADD")
                    stub.release(n)
                    final = AuthenReply(s.recv())
                self.assertEqual(final.status_name, "PASS", final)
                self.assertEqual([(e["type"], e["result"]) for e in stub.requests(type="CHPW")], [("CHPW", "ACK")])

    def test_login_script_does_not_run_again_in_the_dialog(self):
        """The access ACL script of a login that must change the password runs once: the dialog uses its result."""
        d = self.start_daemon("""
	acl script = step { if (context == one) { context = two permit } context = one permit }
	user = alice {
		login = mavis
		acl = step
		service = shell { script = { if (context == one) permit deny } }
	}
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new", "mustchange": True}})
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII, port="tty0").status_name, "GETPASS")
            first = s.cont("pw")
            self.assertEqual(first.status_name, "GETDATA", first)
            r = s.dialog(first, {"GETDATA": ["pw", "new", "new"]})
            self.assertEqual(r.statuses[-1], "PASS", r)
            self.assertEqual(self.shell(c), "PASS_ADD")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("CHPW", "ACK")])

    def test_pending_context_is_private_and_replaces_at_the_ack(self):
        """While the CHPW request is pending, the context of the early check is not visible; the ACK sets it."""
        d, stub = self.mark_daemon(hold=1)
        with d.connect() as c:
            s, n = self.pending_chpass(c, stub)
            self.assertEqual(self.shell(c), "FAIL")
            self.assertEqual(self.shell(c, "other"), "PASS_ADD")
            self.assertEqual(self.shell(c), "FAIL")
            stub.release(n)
            self.assertEqual(AuthenReply(s.recv()).status_name, "PASS")
            self.assertEqual(self.shell(c), "PASS_ADD")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "ACK")])

    def test_nothing_is_applied_after_a_backend_error(self):
        """A CHPW request that the backend answers with an error sets no context."""
        d, stub = self.mark_daemon(result={"CHPW": "ERROR"})
        with d.connect() as c:
            s = c.session()
            r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port="tty0"),
                         {"GETDATA": ["pw"], "GETPASS": ["new", "new"]})
            self.assertEqual(r.statuses[-1], "ERROR", r)
            self.assertEqual(self.shell(c), "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "ERROR")])

    def test_nothing_is_applied_when_the_session_ends_while_pending(self):
        """A session that ends while its CHPW request is pending sets no context, also after a late ACK."""
        d, stub = self.mark_daemon(hold=1)
        with d.connect() as c:
            s, n = self.pending_chpass(c, stub)
            s.send(Packet.authen_continue(user_msg="new"))
            time.sleep(0.5)
            stub.release(n)
            time.sleep(0.5)
            self.assertEqual(self.shell(c), "FAIL")

    def must_change_login(self, c, port="tty0"):
        """An ASCII login that MAVIS accepts with PASSWORD_MUSTCHANGE: the session and the prompt for the old password."""
        s = c.session()
        self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII, port=port).status_name, "GETPASS")
        first = s.cont("pw")
        self.assertEqual(first.status_name, "GETDATA", first)
        return s, first

    def test_refused_change_in_a_must_change_dialog(self):
        """The backend refuses the change of a login that must change the password: the login sets no context."""
        d, stub = self.mark_daemon(user={"mustchange": True})
        with d.connect() as c:
            s, first = self.must_change_login(c)
            r = s.dialog(first, {"GETDATA": ["bad", "new", "new"]})
            self.assertEqual(r.statuses[-1], "FAIL", r)
            self.assertEqual(self.shell(c), "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("CHPW", "NAK")])

    def test_successful_change_in_a_must_change_dialog(self):
        """The context of a login that must change the password takes effect on the CHPW ACK of its dialog."""
        d, stub = self.mark_daemon(user={"mustchange": True})
        with d.connect() as c:
            s, first = self.must_change_login(c)
            r = s.dialog(first, {"GETDATA": ["pw", "new", "new"]})
            self.assertEqual(r.statuses[-1], "PASS", r)
            self.assertEqual(self.shell(c), "PASS_ADD")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("CHPW", "ACK")])

    def test_aborted_must_change_dialog_sets_no_context(self):
        """A login that must change the password and stops the dialog sets no context."""
        d, stub = self.mark_daemon(user={"mustchange": True})
        with d.connect() as c:
            s, first = self.must_change_login(c)
            self.assertEqual(s.cont("").status_name, "FAIL")
            self.assertEqual(self.shell(c), "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK")])

    def test_denied_must_change_login_sets_no_context(self):
        """A login that must change the password and that the access checks deny sets no context."""
        d = self.start_daemon(self.MARK.replace("acl script = mark { context = changed permit }",
                                                "acl = port9 { port = tty9 }\n\tacl script = mark { context = changed if (acl == port9) deny permit }")
                              + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new", "mustchange": True}})
        with d.connect() as c:
            r = c.ascii_login("alice", "pw", port="tty9")
            self.assertEqual(r.status_name, "FAIL", r)
            self.assertEqual(self.shell(c, port="tty9"), "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK")])

    def test_dialog_without_chpw_after_a_denied_must_change_login_sets_no_context(self):
        """The context of a denied must-change login does not take effect in a later dialog that sends no CHPW request."""
        d = self.start_daemon("\tpassword max-attempts = 3\n" + self.MARK.replace(
            "acl script = mark { context = changed permit }",
            "acl = port9 { port = tty9 }\n\tacl script = mark { context = changed if (acl == port9) deny permit }")
            + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw1", "mustchange": True}})
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII, port="tty9").status_name, "GETPASS")
            self.assertEqual(s.cont("pw1").status_name, "GETPASS")    # must change, and the access ACL denies
            stub.set(users={"alice": {"password": "other"}})
            self.assertEqual(s.cont("pw2").status_name, "GETPASS")
            stub.set(users={"alice": {"password": "pw2", "new_password": "new"}})
            self.assertEqual(s.cont("pw2").status_name, "GETPASS")    # AUTH ACK, but the retry of a bad password fails
            r = s.cont("")
            self.assertEqual(r.status_name, "GETDATA", r)
            r = s.dialog(r, {"GETDATA": ["wrong-old", "new", "new"]})
            self.assertEqual(r.statuses[-1], "FAIL", r)
            self.assertEqual(self.shell(c, port="tty9"), "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("AUTH", "NAK"), ("AUTH", "ACK")])

    def test_denied_must_change_login_then_accepted_change_sets_no_context_of_the_denied_try(self):
        """A must-change login that the access checks deny, then a retry that passes and changes the password: the denied try sets no context."""
        d = self.start_daemon("""
	password max-attempts = 3
	acl script = mark { context = changed deny }
	acl = open { nas = 0.0.0.0/0 }
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        shell = "service = shell { script = { if (context == changed) permit deny } }"
        stub.set(users={"alice": {"password": "pw", "new_password": "new", "mustchange": True, "profile": "{ acl = mark %s }" % shell}})
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII, port="tty0").status_name, "GETPASS")
            self.assertEqual(s.cont("pw").status_name, "GETPASS")    # must change, and the access ACL sets the context and denies
            # the next AUTH answer has a profile whose access ACL permits and sets no context
            stub.set(users={"alice": {"password": "pw", "new_password": "new", "mustchange": True, "profile": "{ acl = open %s }" % shell}})
            first = s.cont("pw")
            self.assertEqual(first.status_name, "GETDATA", first)
            r = s.dialog(first, {"GETDATA": ["pw", "new", "new"]})
            self.assertEqual(r.statuses[-1], "PASS", r)
            self.assertEqual(self.shell(c), "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("AUTH", "ACK"), ("CHPW", "ACK")])

    def test_dialog_after_a_denied_must_change_try_sets_no_context_of_that_try(self):
        """A must-change try that the access checks deny, then an empty password that starts the dialog: the CHPW ACK does not apply the context of the denied try."""
        d = self.start_daemon("""
	password max-attempts = 3
	acl = port9 { port = tty9 }
	acl script = mark { context = changed if (acl == port9) deny permit }
	acl = open { nas = 0.0.0.0/0 }
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + "\tcache timeout = 11\n" + MAVIS_BACKEND)
        stub = Stub(d)
        shell = "service = shell { script = { if (context == changed) permit deny } }"
        stub.set(users={"alice": {"password": "pw", "mustchange": True, "profile": "{ acl = mark %s }" % shell}})
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII, port="tty9").status_name, "GETPASS")
            self.assertEqual(s.cont("pw").status_name, "GETPASS")    # must change, and the access ACL sets the context and denies
            stub.set(users={"alice": {"password": "pw", "new_password": "new", "profile": "{ acl = open %s }" % shell}})
            time.sleep(12.5)    # the user leaves the cache (11 s is the shortest), so an empty password starts the dialog
            r = s.cont("")
            self.assertEqual(r.status_name, "GETDATA", r)
            r = s.dialog(r, {"GETDATA": ["pw", "new", "new"]})
            self.assertEqual((r.statuses[-1], self.shell(c, port="tty9")), ("PASS", "FAIL"), r)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("CHPW", "ACK")])

    def test_chpw_without_an_answer_after_a_retry_sets_no_context(self):
        """A CHPW request without an answer: an AUTH PASS of an earlier step of the login does not apply the context."""
        silent = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        silent.bind(("127.0.0.1", 0))
        self.addCleanup(silent.close)
        remote = "\tmavis module = remote { server { address = 127.0.0.1 port = %d } timeout = 1 tries = 1 }\n" % silent.getsockname()[1]
        d = self.start_daemon("""
	password max-attempts = 5
	acl = port9 { port = tty9 }
	acl script = mark { context = changed if (acl == port9) deny permit }
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + remote + "\tcache timeout = 11\n" + MAVIS_BACKEND)
        stub = Stub(d)
        profile = "{ acl = mark service = shell { script = { if (context == changed) permit deny } } }"
        stub.set(users={"alice": {"password": "pw1", "mustchange": True, "profile": profile}})
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII, port="tty9").status_name, "GETPASS")
            self.assertEqual(s.cont("pw1").status_name, "GETPASS")    # must change, and the access ACL denies
            stub.set(users={"alice": {"password": "other", "profile": profile}})
            self.assertEqual(s.cont("pw2").status_name, "GETPASS")
            stub.set(users={"alice": {"password": "pw2", "profile": profile}}, result={"CHPW": "DOWN"})
            self.assertEqual(s.cont("pw2").status_name, "GETPASS")    # AUTH ACK, but the retry of a bad password fails
            time.sleep(12.5)    # the user leaves the cache (11 s is the shortest), so the dialog sends CHPW; the remote module does not answer
            r = s.cont("")
            self.assertEqual(r.status_name, "GETDATA", r)
            r = s.dialog(r, {"GETDATA": ["wrong-old", "new", "new"]})
            self.assertEqual((r.statuses[-1], self.shell(c, port="tty9")), ("FAIL", "FAIL"), r)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("AUTH", "ACK"), ("AUTH", "NAK"), ("AUTH", "ACK"), ("CHPW", "DOWN"), ("INFO", "ACK")])

    def test_match_error_after_the_answer_sets_no_context(self):
        """A regex match error in the profile of the CHPW answer: the reply is FAIL, and the context of the early check does not take effect."""
        shell = "service = shell { script = { if (cmd =~ /^set/) { context = changed permit } if (context == changed) permit deny } }"
        for tag, status, author in (("tag acl bad = t ", "FAIL", "FAIL"), ("", "PASS", "PASS_ADD")):
            with self.subTest(error=bool(tag)):
                d = self.start_daemon("""
	acl script = mark { context = changed permit }
	acl script = bad { if (password =~ /^(a+)+$$/) permit deny }
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND.replace("mavis chpass", "mavis prefetch chpass"))
                stub = Stub(d)
                user = {"password": "pw", "new_password": BACKTRACK}
                with d.connect() as c:
                    stub.set(users={"alice": {**user, "profile": "{ acl = mark " + shell + " }"}})
                    self.assertEqual(self.shell(c), "FAIL")    # the INFO profile goes to the user cache
                    stub.set(users={"alice": {**user, "profile": "{ acl = mark " + tag + shell + " }"}})
                    s = c.session()
                    r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port="tty0"),
                                 {"GETDATA": ["pw"], "GETPASS": [BACKTRACK, BACKTRACK]})
                    self.assertEqual(r.statuses[-1], status, r)
                    self.assertEqual(self.shell(c), author)
                    self.assertEqual((self.shell(c, "set"), self.shell(c)), ("PASS_ADD", "PASS_ADD"))
                self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("INFO", "ACK"), ("CHPW", "ACK")])

    def test_checks_before_chpw_delete_the_context(self):
        """A script of the early check that deletes the context: a refused change keeps the context, an accepted change deletes it."""
        d = self.start_daemon("""
	acl script = wipe { context = "" permit }
	user = alice {
		login = mavis
		acl = wipe
		service = shell { script = { if (cmd =~ /^set/) { context = set permit } if (context == set) permit deny } }
	}
	host = single { address = 127.0.0.1/32 single-connection = yes }
""" + Stub.module(childs=(1, 1)) + MAVIS_BACKEND)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "new_password": "new"}})
        with d.connect() as c:
            self.assertEqual(self.shell(c, "set"), "PASS_ADD")
            for old, status, author in (("bad", "FAIL", "PASS_ADD"), ("pw", "PASS", "FAIL")):
                with self.subTest(old=old):
                    s = c.session()
                    r = s.dialog(s.start(user="alice", action=2, authen_type=AUTHEN_TYPE_ASCII, port="tty0"),
                                 {"GETDATA": [old], "GETPASS": ["new", "new"]})
                    self.assertEqual(r.statuses[-1], status, r)
                    self.assertEqual(self.shell(c), author)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("CHPW", "NAK"), ("CHPW", "ACK")])


class MavisListValues(TacPlusTestCase):
    """TACMEMBER and TACCLIENT of a backend: the list values of that one attribute, taken literally."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	group = admin {
		service = shell {
			default command = permit
			set priv-lvl = 15
		}
	}
	group = guest {
		service = shell {
			default command = permit
			set priv-lvl = 1
		}
	}
	group = "$${TACTEST_ENV_LITERAL}" {
		service = shell {
			default command = permit
			set priv-lvl = 7
		}
	}
	group = ops\\team {
		service = shell {
			default command = permit
			set priv-lvl = 3
		}
	}
"""

    @classmethod
    def setUpClass(cls):
        # the daemon gets the environment of the tests; the configuration replaces ${VAR}, so the group
        # "$${TACTEST_ENV_LITERAL}" (template text) has the literal name ${TACTEST_ENV_GROUP}
        for name, value in (("TACTEST_ENV_GROUP", "admin"), ("TACTEST_ENV_LITERAL", "${TACTEST_ENV_GROUP}")):
            os.environ[name] = value
            cls.addClassCleanup(os.environ.pop, name)
        super().setUpClass()

    count = 0

    def author(self, **attributes):
        """A user of its own for each request: the daemon keeps the users of the backend for a while."""
        MavisListValues.count += 1
        user = "user%d" % MavisListValues.count
        Stub(self.daemon).set(users={user: dict(password="pw", **attributes)})
        r = self.connect().author(user, ["service=shell", "cmd="])
        return r.status_name, r.args

    def test_list(self):
        self.assertEqual(self.author(member='"admin"'), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual(self.author(member="guest"), ("PASS_ADD", ["priv-lvl=1"]))

    def test_value_is_literal(self):
        """No ${VAR} in a value: the value names the group with the literal name."""
        self.assertEqual(self.author(member='"${TACTEST_ENV_GROUP}"'), ("PASS_ADD", ["priv-lvl=7"]))

    def test_backslash_in_quotes(self):
        """A backslash in double quotes is part of the value, as av_add_quoted() and quote_list() write it."""
        self.assertEqual(self.author(member='"ops\\team"'), ("PASS_ADD", ["priv-lvl=3"]))

    def pap(self, client, rem_addr):
        MavisListValues.count += 1
        user = "user%d" % MavisListValues.count
        Stub(self.daemon).set(users={user: {"password": "pw", "client": client}})
        return self.connect().pap(user, "pw", rem_addr=rem_addr).status_name

    def test_client_keyword(self):
        """TACCLIENT: a blank or a tab after "deny", as the configuration tokenizer reads them."""
        for client in ("deny 10.0.0.0/8,0.0.0.0/0", "deny\t10.0.0.0/8,0.0.0.0/0", '"deny\t10.0.0.0/8","0.0.0.0/0"'):
            with self.subTest(client=client):
                self.assertEqual(self.pap(client, "10.1.2.3"), "FAIL")
                self.assertEqual(self.pap(client, "192.0.2.1"), "PASS")

    def test_prefix_length_is_a_number(self):
        """An empty prefix length, or text after it, is a profile error: before, "/" alone matched every IPv4 address."""
        for member in ('"admin@10.0.0.0/"', '"admin@10.0.0.0/ bogus"', 'admin@10.0.0.0/8 bogus', '"admin@::/ bogus"'):
            with self.subTest(member=member):
                self.assertEqual(self.author(member=member)[0], "ERROR")
        self.assertEqual(self.author(member='"admin@127.0.0.0/8"'), ("PASS_ADD", ["priv-lvl=15"]))

    def test_value_has_only_entries_of_its_attribute(self):
        """Text after the list is a parse error: no authorization."""
        for member in ('"guest" member = admin', '"guest" }', '"guest",'):
            with self.subTest(member=member):
                self.assertNotIn(self.author(member=member)[0], ("PASS_ADD", "PASS_REPL"))


def mschap_v1(conn, user, challenge, response, lm=False):
    """MS-CHAPv1 START (RFC 8907 5.4.2.4) with the NT response, or with lm=True the LM response."""
    zeros = bytes(24)
    data = b"\x01" + challenge + (response + zeros + b"\x00" if lm else zeros + response + b"\x01")
    return conn.session().start(user=user, data=data, authen_type=AUTHEN_TYPE_MSCHAP, service=AUTHEN_SVC_PPP,
                                version=VERSION_ONE).status_name


def mschap_v2(conn, user, challenge, peer, nt):
    """MS-CHAPv2 START (RFC 8907 5.4.2.5)."""
    data = b"\x01" + challenge + peer + bytes(8) + nt + b"\x00"
    return conn.session().start(user=user, data=data, authen_type=AUTHEN_TYPE_MSCHAPV2, service=AUTHEN_SVC_PPP,
                                version=VERSION_ONE).status_name


MSCHAP_USERS = """
	user = alice {
		ms-chap = clear alicepw
		pap = clear alicepw
	}
	user = bob {
		ms-chap = clear bob-has-a-long-pw
	}
"""

DES_FAILED = "DES failed: no MS-CHAP response"
DEBUG_AUTHEN = 1 << 2       # report() writes the LOG_ERR line to stderr only with debug output


@unittest.skipUnless(TAC_PLUS and "crypto" in features("tac_plus"), "MS-CHAP needs a build with WITH_CRYPTO")
class MsChap(TacPlusTestCase):
    """MS-CHAPv1 (RFC 2433) and MS-CHAPv2 (RFC 2759) compute the response with DES.

    OpenSSL 3 has DES only in the legacy provider. tac_plus did not load it,
    and it did not examine the results of the DES calls.
    """

    CONFIG = MSCHAP_USERS

    def test_v1_with_the_correct_password(self):
        self.assertEqual(self.connect().mschap("alice", "alicepw", version=1).status_name, "PASS")

    def test_v2_with_the_correct_password(self):
        self.assertEqual(self.connect().mschap("alice", "alicepw", version=2).status_name, "PASS")

    def test_v1_lm_response_with_the_correct_password(self):
        challenge = os.urandom(8)
        lm = crypto.challenge_response(challenge, crypto.lm_hash("alicepw"))
        self.assertEqual(mschap_v1(self.connect(), "alice", challenge, lm, lm=True), "PASS")

    def test_v1_lm_response_of_a_password_longer_than_14_characters(self):
        """The LM hash uses the first 14 characters; mschap_lmhash() wrote all of them to a buffer of 15 bytes."""
        challenge = os.urandom(8)
        lm = crypto.challenge_response(challenge, crypto.lm_hash("bob-has-a-long-pw"))
        self.assertEqual(mschap_v1(self.connect(), "bob", challenge, lm, lm=True), "PASS")

    def test_a_response_that_does_not_come_from_the_password_fails(self):
        challenge = os.urandom(8)
        self.assertEqual(mschap_v1(self.connect(), "alice", challenge, challenge * 3), "FAIL")
        challenge, peer = os.urandom(16), os.urandom(16)
        hashed = crypto.mschapv2_challenge_hash(peer, challenge, b"alice")
        self.assertEqual(mschap_v2(self.connect(), "alice", challenge, peer, hashed * 3), "FAIL")
        self.assertNotIn("no such user", self.wait_log("authentication", "mschapv2 login failed"))


@unittest.skipUnless(TAC_PLUS and {"openssl3", "crypto"} <= features("tac_plus"),
                     "MS-CHAP needs WITH_CRYPTO, and only OpenSSL 3 keeps DES in a separate provider")
class MsChapWithoutDes(TacPlusTestCase):
    """With an empty OPENSSL_MODULES directory the legacy provider does not load, and DES is not available."""

    def start_without_des(self):
        modules = os.path.dirname(self.scratch_file("no-legacy-module", ""))
        with mock.patch.dict(os.environ, {"OPENSSL_MODULES": modules}):
            return self.start_daemon(MSCHAP_USERS, debug=DEBUG_AUTHEN)

    def check(self, d, logins):
        with open(d.stderr_path) as f:
            self.assertEqual(f.read().count(DES_FAILED), logins)
        self.assertNotIn("no such user", self.wait_log("authentication", "login failed", daemon=d))
        # only MS-CHAP fails: PAP needs no DES
        self.assertEqual(self.connect(daemon=d).pap("alice", "alicepw").status_name, "PASS")

    def test_v1_fails(self):
        d = self.start_without_des()
        self.assertEqual(self.connect(daemon=d).mschap("alice", "alicepw", version=1).status_name, "FAIL")
        challenge = os.urandom(8)
        self.assertEqual(mschap_v1(self.connect(daemon=d), "alice", challenge, challenge * 3), "FAIL")
        self.check(d, 2)

    def test_v2_fails(self):
        d = self.start_without_des()
        self.assertEqual(self.connect(daemon=d).mschap("alice", "alicepw", version=2).status_name, "FAIL")
        challenge, peer = os.urandom(16), os.urandom(16)
        hashed = crypto.mschapv2_challenge_hash(peer, challenge, b"alice")
        self.assertEqual(mschap_v2(self.connect(daemon=d), "alice", challenge, peer, hashed * 3), "FAIL")
        self.check(d, 2)


@unittest.skipUnless(LINUX, "the memory of the worker is read from /proc")
class PosixRegexSize(TacPlusTestCase):
    """tac_plus: parse_regcomp() limits the size of a POSIX regex, and of all those of one MAVIS answer.

    The tac_plus-ng counterparts are PosixRegexSize in test_parse.py and test_mavis.py.
    """

    CONFIG = None
    TOO_LARGE = "a" + "+" * 17

    def test_configuration(self):
        for name, body in (("script", '\tuser = u { service = shell { script = { if (user =~ "%s") permit deny } } }\n'),
                           ("acl", '\tacl = a { port =~ "%s" }\n'),
                           ("command", '\tuser = u { service = shell { cmd = show { permit "%s" } } }\n')):
            with self.subTest(name):
                text = config.render(config.TAC_PLUS, body=body % self.TOO_LARGE)
                path = self.scratch_file("tac_plus.cfg", text)
                code, out = parse_only(path, program="tac_plus")
                line = text.split("\n").index(body.rstrip("\n") % self.TOO_LARGE) + 1
                self.assertEqual(code, 78, out)
                self.assertIn("tac_plus.cfg:%d: In regular expression" % line, out)
                self.assertIn("too large", out)

    def test_backend_profile(self):
        def pap(d, stub, user, script):
            # a new user for each step: tac_plus answers a known user from its cache
            stub.set(users={user: {"password": "pw", "profile": "{ service = shell { script = { %s deny } } }" % script}})
            return self.connect(d).pap(user, "pw").status_name

        def conditions(regexes):
            return " ".join('if (user =~ "%s") permit' % r for r in regexes)

        # the growth: nothing to compile for TOO_LARGE; for MANY, the budget lets 4 of 8 MB each compile
        for name, regexes, growth_kb in (("too large", [self.TOO_LARGE], 16 * 1024), ("many", REGEXES_OVER_THE_BUDGET, 96 * 1024)):
            with self.subTest(name):
                d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tuser backend = mavis\n\tpap backend = mavis\n")
                stub = Stub(d)
                parse_error = pap(d, stub, "bob", "bogus")
                self.assertEqual(pap(d, stub, "alice", conditions(["^ali"])), "PASS")
                before = d.worker_peak_kb()
                status = pap(d, stub, "alan", conditions(regexes))
                grown = d.worker_peak_kb() - before
                self.assertLess(grown, growth_kb, "the worker grew by %d kB" % grown)
                self.assertEqual(status, parse_error)
                self.assertEqual(pap(d, stub, "alex", conditions(REGEXES_AT_THE_LIMITS)), "PASS")


@unittest.skipUnless(TAC_PLUS and LINUX and "address" in sanitizers("tac_plus"), "LeakSanitizer needs an AddressSanitizer build on Linux")
class ProfileScriptFreed(TacPlusTestCase):
    """free_user() did not free the script actions of a back-end profile: each login lost them."""

    CONFIG = None

    def test_logins(self):
        # the slow unwinder finds mavis_action_new() in the stack
        with mock.patch.dict(os.environ, {"ASAN_OPTIONS": "detect_leaks=1:fast_unwind_on_malloc=0"}):
            # no cache: each login parses the profile into a new user, which the session frees
            d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tcache timeout = 0\n" + MAVIS_BACKEND, check=False)
        stub = Stub(d)
        script = '{ service = shell { script = { if (user == alice) { message = "hello" permit } else deny } } }'
        stub.set(users={"alice": {"password": "pw", "profile": script}})
        for _ in range(3):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"] * 3 + ["INFO"])
        (worker,) = d.workers().items()
        self.assertEqual([b for b in worker_leaks(self, d, worker) if re.search(r" in mavis_action_new ", b)], [])


@unittest.skipUnless(LINUX, "CPU time of the worker")
class ProfileTags(TacPlusTestCase):
    """parse_tag() went through the whole tag list for each "tag" statement: N statements took N * N / 2 steps."""

    CONFIG = None
    LOGINS = 15

    def test_parse_time_grows_linearly(self):
        # no cache: each login parses the profile again
        d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tcache timeout = 0\n" + MAVIS_BACKEND)
        stub = Stub(d)
        (worker,) = d.workers()
        stub.set(users={f"u{n}": {"password": "pw", "profile": "{ " + "tag=t " * n + "}"} for n in (5000, 20000)})

        def login(user):
            """The CPU time of the worker for a login of user, until the worker waits again with no user."""
            before = cpu_seconds(worker)
            with d.connect() as c:
                self.assertEqual(c.pap(user, "pw").status_name, "PASS")
            deadline = time.monotonic() + 10
            # the count falls before mem_destroy() of the context
            while d.users(worker) or proc_stat(worker)[0] != "S":
                self.assertLess(time.monotonic(), deadline, "the worker still counts the user or runs")
                time.sleep(0.001)
            return cpu_seconds(worker) - before

        # the two sizes take turns, and the least time of each counts: other load on the host only adds time
        times = {5000: [], 20000: []}
        for _ in range(self.LOGINS):
            for n, spent in times.items():
                spent.append(login(f"u{n}"))
        small, large = min(times[5000]) * 1e3, min(times[20000]) * 1e3
        # 20000 statements fit in 2 * MAX_INPUT_LINE_LEN bytes; 4 * N takes 16 times as long with N * N steps, else 4 to 6
        self.assertLess(large, 8 * small,
                        f"least time of {self.LOGINS} logins: {small:.2f} ms for 5000 tags, {large:.2f} ms for 20000")


class TemplateTags(TacPlusTestCase):
    """The tags of a "template" group come before the later tags of the group: the first tag selects the group."""

    CONFIG = """
	group = ro { }
	group = rw { service = shell { default command = permit } }
	group = base { tag = rw }
	group = g {
		template = base
		tag = ro
		member = ro/rw
	}
	user = alice { member = g }
"""

    def test_author(self):
        self.assertEqual(self.connect().author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")


LINE_FEED_CONDITIONS = [
    ("script-pcre2", "port =~ /^console$$/"),
    ("script-posix", 'port =~ "^console$$"'),
    ("acl-pcre2", "acl == acl-pcre2"),
    ("acl-posix", "acl == acl-posix"),
]


class CommandWithLineFeed(TacPlusTestCase):
    """tac_plus: a regex applies to the full value; an authorization argument with a LF or CR fails.

    Before, a LF let an anchored rule match the next line. The tac_plus-ng
    counterparts are in test_regex_line_feed.py.
    """

    CONFIG = """
	acl = acl-pcre2 { port =~ /^console$$/ }
	acl = acl-posix { port =~ "^console$$" }
	user = alice {
		service = shell {
			cmd = show {
				permit /^version$$/
				permit "^clock$$"
			}
			cmd = ping { permit /^x/ }
			cmd = dir { permit /(*ANY)^flash:$$/ }
		}
	}
""" + users(LINE_FEED_CONDITIONS)
    ALL_FAIL = {name: "FAIL" for name, _ in LINE_FEED_CONDITIONS}

    def author(self, *args):
        return self.connect().author("alice", ["service=shell", *args]).status_name

    def statuses(self, port):
        c = self.connect()
        return {name: c.author(name, ["service=shell", "cmd="], port=port).status_name for name, _ in LINE_FEED_CONDITIONS}

    def test_pcre2_rule_does_not_match_the_second_line(self):
        self.assertEqual(self.author("cmd=show", "cmd-arg=running-config\nversion"), "FAIL")

    def test_posix_rule_does_not_match_the_second_line(self):
        self.assertEqual(self.author("cmd=show", "cmd-arg=running-config\nclock"), "FAIL")

    def test_pcre2_rule_with_any_newline_does_not_match_the_second_line(self):
        """(*ANY) makes VT a newline: this reaches the command regex, as the check refuses only LF and CR."""
        self.assertEqual(self.author("cmd=dir", "cmd-arg=nvram:\x0bflash:"), "FAIL")

    def test_pcre2_rule_with_any_newline_does_not_match_before_a_last_newline(self):
        self.assertEqual(self.author("cmd=dir", "cmd-arg=flash:\x0b"), "FAIL")

    def test_vertical_tab_reaches_the_command_rules(self):
        """The check refuses only LF and CR: /^x/ permits a value with a VT."""
        self.assertEqual(self.author("cmd=ping", "cmd-arg=x\x0btest"), "PASS_ADD")

    def test_line_feed_after_a_permitted_prefix(self):
        """/^x/ matches the first line; only the refusal of the LF stops the second one."""
        self.assertEqual(self.author("cmd=ping", "cmd-arg=x\nreload"), "FAIL")

    def test_carriage_return_after_a_permitted_prefix(self):
        self.assertEqual(self.author("cmd=ping", "cmd-arg=x\rreload"), "FAIL")

    def test_line_feed_in_another_argument(self):
        self.assertEqual(self.author("cmd=ping", "cmd-arg=x", "x=1\ny=2"), "FAIL")

    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    def test_refusal_is_logged(self):
        if syslog_outside(self):
            return
        log = Syslog(self)
        d = self.start_daemon(self.CONFIG)
        with d.connect() as c:
            self.assertEqual(c.author("alice", ["service=shell", "cmd=show", "cmd-arg=running-config\nversion"]).status_name, "FAIL")
        text = b"Illegal arg from NAS: argument 3 has a line feed or carriage return"
        # the daemon logs before it sends the reply
        deadline = time.monotonic() + 5
        while not any(text in m for m in log.messages) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertTrue(any(text in m for m in log.messages), log.messages)

    def test_refused_command_is_in_the_authorization_log(self):
        """The log record has the escaped arguments, also for a user that is not in the configuration."""
        for user in ("alice", "nobody"):
            with self.subTest(user=user):
                offset = self.daemon.log_end("authorization")
                r = self.connect().author(user, ["service=shell", "cmd=show", "cmd-arg=running-config\nversion"])
                self.assertEqual(r.status_name, "FAIL", r)
                log = self.daemon.wait_log("authorization", "running-config\\012version", offset=offset)
                self.assertRegex(log, r"\t%s\t.*\tdeny\tshow\trunning-config\\012version\n" % user)

    def test_service_cmd_with_a_line_feed(self):
        """service=cmd has no command name, so the refusal writes no log record."""
        offset = self.daemon.log_end("authorization")
        c = self.connect()
        r = c.author("alice", ["service=cmd", "x=1\ny=2"])
        self.assertEqual(r.status_name, "FAIL")
        self.assertEqual(r.data, b"", "not the answer for an unknown service")
        self.assertEqual(c.author("alice", ["service=shell", "cmd=show", "cmd-arg=version"]).status_name, "PASS_ADD")
        # one connection, so a record of the refusal comes before the permit record
        log = self.daemon.wait_log("authorization", "\tpermit\tshow\tversion\n", offset=offset)
        self.assertEqual(len(log.splitlines()), 1, log)

    def test_line_feed_after_a_nul_is_not_part_of_the_value(self):
        """The command arguments are C strings, so the rules do not see this LF."""
        self.assertEqual(self.author("cmd=show", "cmd-arg=version\x00\nreload"), "PASS_ADD")

    def test_commands_without_line_feed_match_as_before(self):
        self.assertEqual(self.author("cmd=show", "cmd-arg=version"), "PASS_ADD")
        self.assertEqual(self.author("cmd=show", "cmd-arg=clock"), "PASS_ADD")
        self.assertEqual(self.author("cmd=ping", "cmd-arg=xyz"), "PASS_ADD")
        self.assertEqual(self.author("cmd=dir", "cmd-arg=flash:"), "PASS_ADD")
        self.assertEqual(self.author("cmd=show", "cmd-arg=running-config"), "FAIL")

    def test_port_rules_do_not_match_the_second_line(self):
        self.assertEqual(self.statuses("tty1\nconsole"), self.ALL_FAIL)

    def test_port_rules_do_not_match_before_a_last_line_feed(self):
        self.assertEqual(self.statuses("console\n"), self.ALL_FAIL)

    def test_ports_without_line_feed_match_as_before(self):
        self.assertEqual(self.statuses("console"), {name: "PASS_ADD" for name, _ in LINE_FEED_CONDITIONS})
        self.assertEqual(self.statuses("tty1"), self.ALL_FAIL)


class ClientRegexWithLineFeed(TacPlusTestCase):
    """tac_plus: a client regex applies to the full NAC address; with a line feed, the result is that of an address that does not match."""

    CONFIG = """
	user = posix {
		pap = clear pw
		client regex = deny "^console$$"
		client regex = permit "."
	}
	user = pcre2 {
		pap = clear pw
		client regex = deny /^console$$/
		client regex = permit /./
	}
"""

    def statuses(self, rem_addr):
        return {user: self.connect().pap(user, "pw", rem_addr=rem_addr).status_name for user in ("posix", "pcre2")}

    def test_second_line(self):
        self.assertEqual(self.statuses("tty1\nconsole"), self.statuses("tty1"))

    def test_last_line_feed(self):
        self.assertEqual(self.statuses("console\n"), self.statuses("tty1"))

    def test_the_regex_decides(self):
        console, tty1 = self.statuses("console"), self.statuses("tty1")
        for user in console:
            self.assertNotEqual(console[user], tty1[user], user)


class RewriteWithLineFeed(TacPlusTestCase):
    """tac_plus: a rewrite regex with ^ and $ does not match one line of a user name with a line feed."""

    CONFIG = """
	rewrite = names {
		rewrite /^admin$$/ alice
	}
	host = rewriting {
		address = 127.0.0.1/32
		rewrite user = names
	}
"""

    def logged_user(self, user):
        from tactest.tacacs import ACCT_FLAG_START
        offset = self.daemon.log_end("accounting")
        r = self.connect().acct(user, ["task_id=1", "service=shell", "cmd=marker"], flags=ACCT_FLAG_START)
        self.assertEqual(r.status_name, "SUCCESS", r)
        return self.daemon.wait_log("accounting", "marker", offset=offset)

    def test_user_with_a_line_feed(self):
        log = self.logged_user("guest\nadmin")
        self.assertIn("admin", log)
        self.assertNotIn("alice", log)

    def test_user_with_a_last_line_feed(self):
        log = self.logged_user("admin\n")
        self.assertIn("admin", log)
        self.assertNotIn("alice", log)

    def test_user_without_line_feed_is_rewritten_as_before(self):
        self.assertIn("alice", self.logged_user("admin"))


class CommandWithLineFeedBackendError(TacPlusTestCase):
    """tac_plus: an argument with a LF fails also when the back-end answers ERROR for the user."""

    CONFIG = Stub.module(childs=(1, 1)) + "\tuser backend = mavis\n"

    def test_argument_with_line_feed(self):
        stub = Stub(self.daemon)
        stub.set(result={"*": "ERROR"})
        c = self.connect()
        before = stub.count()
        self.assertEqual(c.author("bob", ["service=shell", "cmd=show", "cmd-arg=x\nversion"]).status_name, "FAIL")
        self.assertEqual(stub.count(), before, "the request went to the back-end")
        self.assertEqual(c.author("bob", ["service=shell", "cmd=show", "cmd-arg=version"]).status_name, "ERROR")
        self.assertEqual(stub.count(), before + 1)


if __name__ == "__main__":
    unittest.main()

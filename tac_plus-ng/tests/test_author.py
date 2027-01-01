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


"""Authorization and accounting."""

import os
import time
import unittest

from tactest import DaemonTestCase, Syslog, config, needs_loopback_net, needs_syslog, syslog_outside
from tactest.daemon import parse_only

POLICY = """
	device edgecore {
		address = 127.0.0.4
		key = tactest
		bug compatibility = 256
	}
	profile shell {
		script {
			if (service == shell) {
				if (cmd == "") {
					set priv-lvl = 15
					permit
				}
				if (cmd =~ /^show /) permit
				deny
			}
		}
	}
	user alice {
		password login = clear alicepw
	}
	ruleset {
		rule { script { profile = shell permit } }
	}
"""


class Authorization(DaemonTestCase):
    CONFIG = POLICY

    def test_shell_start(self):
        r = self.connect().author("alice", ["service=shell", "cmd="])
        self.assertEqual(r.status_name, "PASS_ADD", r)
        self.assertEqual(r.args, ["priv-lvl=15"])
        self.wait_log("authorization", "\talice\ttty0\t127.0.0.1\tshell\tpermit\tshell\t\n")

    def test_command_permitted(self):
        r = self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=version", "cmd-arg=<cr>"])
        self.assertEqual(r.status_name, "PASS_ADD", r)

    def test_command_denied(self):
        r = self.connect().author("alice", ["service=shell", "cmd=configure", "cmd-arg=terminal", "cmd-arg=<cr>"])
        self.assertEqual(r.status_name, "FAIL", r)
        self.wait_log("authorization", "\talice\ttty0\t127.0.0.1\tshell\tdeny\tshell\tconfigure terminal <cr>\n")

    def test_unknown_user_denied(self):
        r = self.connect().author("nobody", ["service=shell", "cmd="])
        self.assertEqual(r.status_name, "FAIL", r)

    def test_issue21_empty_argument(self):
        """#21: a zero-length AV pair (Cumulus) made every command fail with "Illegal arg from NAS"."""
        r = self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=version", ""])
        self.assertEqual(r.status_name, "PASS_ADD", r)

    def test_argument_without_separator_is_refused(self):
        """Without bug compatibility 256, an AV pair without "=" or "*" fails the request (see #225)."""
        r = self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=version", "<cr>"])
        self.assertEqual(r.status_name, "FAIL", r)

    @needs_loopback_net
    def test_issue225_malformed_argument_ignored_with_bug_compatibility_256(self):
        """#225: Edgecore sends a bare "<cr>"; bit 256 drops it and (eb88f27) keeps the other pairs.

        The shell start matters: its profile sets priv-lvl, so the daemon
        merges the NAS pairs with its own, which crashed while the filter
        kept the dropped pairs instead of the others.
        """
        r = self.connect(source="127.0.0.4").author("alice", ["service=shell", "cmd=", "<cr>"])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]), r)
        r = self.connect(source="127.0.0.4").author("alice", ["service=shell", "cmd=show", "cmd-arg=version", "<cr>"])
        self.assertEqual(r.status_name, "PASS_ADD", r)
        r = self.connect(source="127.0.0.4").author("alice", ["service=shell", "cmd=configure", "<cr>"])
        self.assertEqual(r.status_name, "FAIL", r)


def long_arg(n):
    """An authorization argument of n bytes."""
    return "x=" + "A" * (n - 2)


def many_sets(n, indent):
    return "".join("%sset a%d = v\n" % (indent, i) for i in range(n))


class ReplyArgumentLimitTests:
    """The REPLY has one byte for the argument count and one for each argument length.

    The daemon wrote the low byte of a larger value: a NAS read the rest of
    a long argument as the next argument, or got none of 256 arguments.
    """

    def author(self, user, *args, daemon=None):
        return self.connect(daemon).author(user, ["service=shell", "cmd="] + list(args))

    def test_argument_of_255_bytes(self):
        r = self.author("long255")
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", [long_arg(255)]))

    def test_argument_of_256_bytes_fails(self):
        r = self.author("long256")
        self.assertEqual((r.status_name, r.args), ("FAIL", []))

    def test_replaced_argument_of_255_bytes(self):
        r = self.author("long255", "x*a")
        self.assertEqual((r.status_name, r.args), ("PASS_REPL", ["service=shell", "cmd=", long_arg(255)]))

    def test_replaced_argument_of_256_bytes_fails(self):
        r = self.author("long256", "x*a")
        self.assertEqual((r.status_name, r.args), ("FAIL", []))

    def test_255_arguments(self):
        r = self.author("many255")
        # tac_plus sorts the arguments
        self.assertEqual((r.status_name, sorted(r.args)), ("PASS_ADD", sorted("a%d=v" % i for i in range(255))))

    def test_256_arguments_fail(self):
        r = self.author("many256")
        self.assertEqual((r.status_name, r.args), ("FAIL", []))

    def test_257_set_lines_with_one_from_the_nas_fail(self):
        """attr_add_single() kept 256 entries: the 257th "set" was dropped, and 255 added arguments fit the reply."""
        r = self.author("many257", "a0=v")
        self.assertEqual((r.status_name, r.args), ("FAIL", []))

    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    def test_error_is_logged_once(self):
        if syslog_outside(self):
            return
        log = Syslog(self)
        d = self.start_daemon(self.CONFIG)
        for user, text in (("long256", b"user long256: authorization argument 'x' has 256 bytes, the maximum is 255"),
                           ("many256", b"user many256: 256 authorization arguments, the maximum is 255")):
            self.assertEqual(self.author(user, daemon=d).status_name, "FAIL")
            # the daemon logs before it sends the reply
            deadline = time.monotonic() + 5
            while not any(text in m for m in log.messages) and time.monotonic() < deadline:
                time.sleep(0.05)
            time.sleep(0.2)
            self.assertEqual(sum(text in m for m in log.messages), 1, log.messages)


class ReplyArgumentLimits(ReplyArgumentLimitTests, DaemonTestCase):
    CONFIG = """
	log rargs {
		destination = "$tmp/rargs.log"
		authorization format = "$${user} $${result} [$${rargs}]"
	}
	authorization log = rargs
	profile limits {
		script {
			if (service == shell) {
				if (user == long255) { set x = "%s" permit }
				if (user == long256) { set x = "%s" permit }
				if (user == many255) {
%s					permit
				}
				if (user == many256) {
%s					permit
				}
				if (user == many257) {
%s					permit
				}
			}
		}
	}
	user long255 { password login = clear pw }
	user long256 { password login = clear pw }
	user many255 { password login = clear pw }
	user many256 { password login = clear pw }
	user many257 { password login = clear pw }
	ruleset { rule { script { profile = limits permit } } }
""" % (long_arg(255)[2:], long_arg(256)[2:], many_sets(255, "\t" * 5), many_sets(256, "\t" * 5),
       many_sets(257, "\t" * 5))

    def test_authorization_log_shows_the_fail(self):
        for user, logged in (("long255", "permit [x=A"), ("long256", "deny []"), ("many256", "deny []")):
            offset = self.daemon.log_end("rargs")
            self.author(user)
            self.assertIn(user + " " + logged, self.daemon.wait_log("rargs", user, offset=offset))


class CommandWithNul(DaemonTestCase):
    """A cmd or cmd-arg value ends at its first NUL, as the user name; the next arguments stay in cmd."""

    CONFIG = POLICY.replace("if (cmd =~ /^show /) permit", """if (cmd =~ /^show x reload$$/) permit
				if (cmd == "show x running-config") permit
				if (cmd =~ "^show x startup-config$$") permit""")

    def test_regex(self):
        self.assertNotIn("/^show /", self.CONFIG)
        r = self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=x\x00y", "cmd-arg=reload"])
        self.assertEqual(r.status_name, "PASS_ADD", r)

    def test_equal(self):
        r = self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=x\x00y", "cmd-arg=running-config"])
        self.assertEqual(r.status_name, "PASS_ADD", r)

    def test_posix_regex(self):
        r = self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=x\x00y", "cmd-arg=startup-config"])
        self.assertEqual(r.status_name, "PASS_ADD", r)

    def test_nul_in_cmd_value(self):
        r = self.connect().author("alice", ["service=shell", "cmd=show\x00y", "cmd-arg=x", "cmd-arg=reload"])
        self.assertEqual(r.status_name, "PASS_ADD", r)

    def test_other_command_is_denied(self):
        r = self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=x\x00y", "cmd-arg=other"])
        self.assertEqual(r.status_name, "FAIL", r)


class Accounting(DaemonTestCase):
    CONFIG = POLICY

    def test_start_and_stop(self):
        from tactest.tacacs import ACCT_FLAG_START, ACCT_FLAG_STOP
        c = self.connect()
        r = c.acct("alice", ["task_id=42", "service=shell", "cmd=show version <cr>"], flags=ACCT_FLAG_START)
        self.assertEqual(r.status_name, "SUCCESS", r)
        r = self.connect().acct("alice", ["task_id=42", "service=shell", "elapsed_time=3"], flags=ACCT_FLAG_STOP)
        self.assertEqual(r.status_name, "SUCCESS", r)
        log = self.wait_log("accounting", "\tstop\t")
        self.assertIn("\tstart\tshell\tshow version <cr>", log)

    def test_issue21_empty_argument(self):
        """#21: a zero-length AV pair must not make the daemon reject the accounting request."""
        from tactest.tacacs import ACCT_FLAG_START
        r = self.connect().acct("alice", ["task_id=42", "service=shell", "cmd=show version <cr>", ""], flags=ACCT_FLAG_START)
        self.assertEqual(r.status_name, "SUCCESS", r)



ATTRIBUTE_DEFAULT = """
	profile pdeny { script { if (service == shell) { set priv-lvl = 15 attribute default = deny permit } } }
	profile ppermit { script { if (service == shell) { set priv-lvl = 15 attribute default = permit permit } } }
	user denier { password login = clear pw }
	user permitter { password login = clear pw }
	ruleset {
		rule { script { if (user == denier) { profile = pdeny permit } profile = ppermit permit } }
	}
"""


class AttributeDefault(DaemonTestCase):
    """"attribute default" decides about a NAS pair that the profile does not set."""

    CONFIG = ATTRIBUTE_DEFAULT

    def test_deny_refuses_a_mandatory_pair(self):
        r = self.connect().author("denier", ["service=shell", "cmd=", "acl=5"])
        self.assertEqual(r.status_name, "FAIL", r)

    def test_deny_removes_an_optional_pair(self):
        r = self.connect().author("denier", ["service=shell", "cmd=", "idletime*5"])
        self.assertEqual((r.status_name, r.args), ("PASS_REPL", ["service=shell", "cmd=", "priv-lvl=15"]), r)

    def test_permit_keeps_the_pairs(self):
        r = self.connect().author("permitter", ["service=shell", "cmd=", "acl=5", "idletime*5"])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]), r)

    def test_other_value_is_a_parse_error(self):
        body = ATTRIBUTE_DEFAULT.replace("default = permit", "default = foo")
        code, out = parse_only(self.scratch_file("foo.cfg", config.render(body=body)))
        self.assertGreater(code, 0, out)
        self.assertIn("Expected 'deny', 'false', 'no', 'permit', 'true' or 'yes', but got 'foo'", out)


class QuotedAttributeDefault(DaemonTestCase):
    """A quoted "permit" or "deny" has the same effect as the keyword."""

    CONFIG = ATTRIBUTE_DEFAULT.replace("default = deny", 'default = "deny"').replace(
        "default = permit", 'default = "permit"'
    )

    def test_quoted_deny_refuses_a_mandatory_pair(self):
        r = self.connect().author("denier", ["service=shell", "cmd=", "acl=5"])
        self.assertEqual(r.status_name, "FAIL", r)

    def test_quoted_permit_keeps_the_pairs(self):
        r = self.connect().author("permitter", ["service=shell", "cmd=", "acl=5", "idletime*5"])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]), r)


@needs_loopback_net
class QuotedBoolean(DaemonTestCase):
    """parse_bool() takes a quoted keyword, as "yes" in place of yes."""

    CONFIG = """
	device trusting {
		address = 127.0.0.4
		key = tactest
		permit if-authenticated = "yes"
	}
"""

    def test_quoted_yes(self):
        # LOCAL (5) / ASCII: "permit if-authenticated" permits a user that the daemon does not know
        r = self.connect(source="127.0.0.4").author("nobody", ["service=shell", "cmd="], authen_method=5)
        self.assertEqual(r.status_name, "PASS_ADD", r)


if __name__ == "__main__":
    unittest.main()

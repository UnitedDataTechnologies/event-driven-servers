"""A regex matches the whole value, also a value with a line feed; an authorization argument with a LF or CR fails.

The rule regexes were compiled with PCRE2_MULTILINE and REG_NEWLINE. Then ^
and $ match at each line, and a value with a line feed matches an anchored
rule through another line of the value.
"""

import os
import time
import unittest

from tactest import DaemonTestCase, Stub, Syslog, needs_loopback_net, needs_syslog, syslog_outside
from tactest.tacacs import ACCT_FLAG_START

SHELL = """
	profile shell {
		script {
			if (service == shell) {
				if (cmd == "") {
					if (port =~ /^console$$/) { set priv-lvl = 15 permit }
					if (port =~ "^aux$$") { set priv-lvl = 14 permit }
					set priv-lvl = 1
					permit
				}
				if (cmd =~ /^show version$$/) permit
				if (cmd =~ "^show clock$$") permit
				if (cmd =~ /^ping /) permit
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


class CommandWithLineFeed(DaemonTestCase):
    """A cmd or cmd-arg value with a LF or CR fails; before, a LF let an anchored rule match the next line."""

    CONFIG = SHELL

    def author(self, *args):
        return self.connect().author("alice", ["service=shell", *args]).status_name

    def test_pcre2_rule_does_not_match_the_second_line(self):
        self.assertEqual(self.author("cmd=configure", "cmd-arg=terminal\nshow version"), "FAIL")

    def test_posix_rule_does_not_match_the_second_line(self):
        self.assertEqual(self.author("cmd=configure", "cmd-arg=terminal\nshow clock"), "FAIL")

    def test_line_feed_after_a_permitted_prefix(self):
        """/^ping / matches the first line; only the refusal of the LF stops the second one."""
        self.assertEqual(self.author("cmd=ping", "cmd-arg=x\nreload"), "FAIL")

    def test_carriage_return_after_a_permitted_prefix(self):
        self.assertEqual(self.author("cmd=ping", "cmd-arg=x\rreload"), "FAIL")

    def test_line_feed_in_the_cmd_value(self):
        self.assertEqual(self.author("cmd=ping x\nreload"), "FAIL")

    def test_line_feed_in_another_argument(self):
        """MAVIS gets the arguments as lines of ARGS: a LF in any argument is refused."""
        self.assertEqual(self.author("cmd=ping", "cmd-arg=x", "x=1\ncmd=reload"), "FAIL")

    def test_line_feed_after_a_nul_is_not_part_of_the_value(self):
        """A value ends at its first NUL (test_author.py CommandWithNul), so the rules and MAVIS do not see this LF."""
        self.assertEqual(self.author("cmd=show", "cmd-arg=version\x00\nreload"), "PASS_ADD")

    def test_commands_without_line_feed_match_as_before(self):
        self.assertEqual(self.author("cmd=show", "cmd-arg=version"), "PASS_ADD")
        self.assertEqual(self.author("cmd=show", "cmd-arg=clock"), "PASS_ADD")
        self.assertEqual(self.author("cmd=ping", "cmd-arg=x"), "PASS_ADD")
        self.assertEqual(self.author("cmd=show", "cmd-arg=version", "cmd-arg=x"), "FAIL")
        self.assertEqual(self.author("cmd=configure", "cmd-arg=terminal"), "FAIL")

    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    def test_refusal_is_logged(self):
        """Also after a malformed argument: the check of the LF comes first."""
        if syslog_outside(self):
            return
        log = Syslog(self)
        d = self.start_daemon(self.CONFIG)
        for args, n in ((["service=shell", "cmd=ping", "cmd-arg=x\nreload"], 3),
                        (["service=shell", "malformed", "cmd=ping", "cmd-arg=x\nreload"], 4)):
            with self.subTest(args=args), d.connect() as c:
                self.assertEqual(c.author("alice", args).status_name, "FAIL")
                text = b" Error: Illegal arg from NAS: argument %d has a line feed or carriage return" % n
                # the daemon logs before it sends the reply
                deadline = time.monotonic() + 5
                while not any(text in m for m in log.messages) and time.monotonic() < deadline:
                    time.sleep(0.05)
                self.assertTrue(any(text in m for m in log.messages), log.messages)


@needs_loopback_net
class CommandWithLineFeedBugCompatibility(DaemonTestCase):
    """bug compatibility 256 drops a malformed argument, but an argument with a LF still fails the request."""

    CONFIG = """
	device edgecore {
		address = 127.0.8.4
		key = tactest
		bug compatibility = 256
	}
""" + SHELL

    def test_line_feed_is_not_dropped(self):
        c = self.connect(source="127.0.8.4")
        self.assertEqual(c.author("alice", ["service=shell", "cmd=ping", "cmd-arg=x\nreload"]).status_name, "FAIL")
        self.assertEqual(c.author("alice", ["service=shell", "cmd=ping", "cmd-arg=x", "x\ny"]).status_name, "FAIL")
        self.assertEqual(c.author("alice", ["service=shell", "cmd=ping", "cmd-arg=x", "<cr>"]).status_name, "PASS_ADD")


@needs_loopback_net
class RewriteWithLineFeed(DaemonTestCase):
    """A rewrite regex with ^ and $ does not match one line of a user name with a line feed."""

    CONFIG = """
	rewrite names { rewrite /^admin$$/ alice }
	device rewriting {
		address = 127.0.8.1
		key = tactest
		script { rewrite user = names }
	}
""" + SHELL

    def logged_user(self, user):
        offset = self.daemon.log_end("accounting")
        r = self.connect(source="127.0.8.1").acct(user, ["task_id=1", "service=shell", "cmd=marker"], flags=ACCT_FLAG_START)
        self.assertEqual(r.status_name, "SUCCESS", r)
        log = self.daemon.wait_log("accounting", "marker", offset=offset)
        return log

    def test_user_with_a_line_feed(self):
        log = self.logged_user("guest\nadmin")
        self.assertIn("guest\\012admin", log)
        self.assertNotIn("alice", log)

    def test_user_with_a_last_line_feed(self):
        log = self.logged_user("admin\n")
        self.assertIn("admin\\012", log)
        self.assertNotIn("alice", log)

    def test_user_without_line_feed_is_rewritten_as_before(self):
        self.assertIn("alice", self.logged_user("admin"))


class PortWithLineFeed(DaemonTestCase):
    """^ and $ anchor the whole value: also the port, which can have a line feed."""

    CONFIG = SHELL

    def priv_lvl(self, port):
        r = self.connect().author("alice", ["service=shell", "cmd="], port=port)
        self.assertEqual(r.status_name, "PASS_ADD", r)
        return r.args

    def test_pcre2_rule_does_not_match_the_second_line(self):
        self.assertEqual(self.priv_lvl("tty1\nconsole"), ["priv-lvl=1"])

    def test_posix_rule_does_not_match_the_second_line(self):
        self.assertEqual(self.priv_lvl("tty1\naux"), ["priv-lvl=1"])

    def test_pcre2_dollar_does_not_match_before_a_last_line_feed(self):
        self.assertEqual(self.priv_lvl("console\n"), ["priv-lvl=1"])

    def test_posix_dollar_does_not_match_before_a_last_line_feed(self):
        self.assertEqual(self.priv_lvl("aux\n"), ["priv-lvl=1"])

    def test_ports_without_line_feed_match_as_before(self):
        self.assertEqual(self.priv_lvl("console"), ["priv-lvl=15"])
        self.assertEqual(self.priv_lvl("aux"), ["priv-lvl=14"])
        self.assertEqual(self.priv_lvl("tty1"), ["priv-lvl=1"])


class MavisConditionWithLineFeed(DaemonTestCase):
    """A MAVIS script condition with an anchored regex does not match a user name through its second line."""

    CONFIG = Stub.module(childs=(1, 1), script="""		script in {
			if ($$USER =~ /^admin$$/) set $$CUSTOM_0 = "pcre2"
			if ($$USER =~ "^admin$$") set $$CUSTOM_1 = "posix"
			if ($$USER =~ /(?m)^admin$$/) set $$CUSTOM_2 = "lines"
			if ($$USER =~ "(^|\\n)admin(\\n|$$)") set $$CUSTOM_3 = "posix lines"
		}""") + """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
"""

    def matched(self, user):
        stub = Stub(self.daemon)
        before = stub.count()
        self.connect().pap(user, "pw")
        entries = stub.requests()[before:]
        self.assertEqual(len(entries), 1, entries)
        return entries[0]["custom"]

    def test_user_with_a_line_feed(self):
        """(?m), or a LF in a POSIX regex, matches at each line again."""
        self.assertEqual(self.matched("guest\nadmin"), [None, None, "lines", "posix lines"])

    def test_user_with_a_last_line_feed(self):
        self.assertEqual(self.matched("admin\n"), [None, None, "lines", "posix lines"])

    def test_user_without_line_feed_matches_as_before(self):
        self.assertEqual(self.matched("admin"), ["pcre2", "posix", "lines", "posix lines"])
        self.assertEqual(self.matched("guest"), [None, None, None, None])


class MavisArgsLines(DaemonTestCase):
    """MAVIS gets the authorization arguments as the lines of ARGS; (?m) or a LF in a POSIX regex matches one line."""

    CONFIG = Stub.module(childs=(1, 1), script="""		script in {
			if ($$ARGS =~ /(?m)^cmd-arg=clock$$/) set $$CUSTOM_0 = "pcre2 lines"
			if ($$ARGS =~ "(^|\\n)cmd-arg=clock(\\n|$$)") set $$CUSTOM_1 = "posix lines"
			if ($$ARGS =~ /^cmd-arg=clock$$/) set $$CUSTOM_2 = "pcre2"
			if ($$ARGS =~ "^cmd-arg=clock$$") set $$CUSTOM_3 = "posix"
		}""") + """
	user backend = mavis
"""

    def test_args_lines(self):
        stub = Stub(self.daemon)
        stub.set(users={"alice": {"password": "pw"}})
        self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=clock"])
        entries = stub.requests(type="INFO")
        self.assertEqual(len(entries), 1, entries)
        self.assertEqual(entries[0]["custom"], ["pcre2 lines", "posix lines", None, None])


class MavisArgsWithLineFeed(DaemonTestCase):
    """A refused request does not go to MAVIS, and ARGS has no bytes after the NUL of an argument."""

    CONFIG = Stub.module(childs=(1, 1), script="""		script in {
			if ($$ARGS =~ "reload") set $$CUSTOM_0 = "reload"
		}""") + """
	user backend = mavis
"""

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users={"alice": {"password": "pw"}})

    def test_refused_request_does_not_go_to_mavis(self):
        before = self.stub.count(type="INFO")
        self.assertEqual(self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=x\nreload"]).status_name, "FAIL")
        # the stub writes its journal before it answers, and the reply comes after the answer
        self.assertEqual(self.stub.count(type="INFO"), before)
        self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=x"])
        self.assertEqual(self.stub.count(type="INFO"), before + 1)

    def test_bytes_after_a_nul_are_not_in_args(self):
        before = self.stub.count(type="INFO")
        self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=version\x00\nreload"])
        self.connect().author("alice", ["service=shell", "cmd=show", "cmd-arg=reload"])
        entries = self.stub.requests(type="INFO")[before:]
        self.assertEqual([e["custom"][0] for e in entries], [None, "reload"], entries)


class PosixDotWithLineFeed(DaemonTestCase):
    """In a POSIX REGEX, . and a bracket expression match a line feed; [^\\n] does not."""

    CONFIG = """
	user dot { password login = clear pw }
	user bracket { password login = clear pw }
	user notlf { password login = clear pw }
	profile lf {
		script {
			if (service == shell) {
				if (user == dot) { if (port =~ "^a.b$$") permit }
				if (user == bracket) { if (port =~ "^a[^,]b$$") permit }
				if (user == notlf) { if (port =~ "^a[^\\n]b$$") permit }
			}
			deny
		}
	}
	ruleset {
		rule { script { profile = lf permit } }
	}
"""

    def statuses(self, port):
        c = self.connect()
        return {user: c.author(user, ["service=shell", "cmd="], port=port).status_name for user in ("dot", "bracket", "notlf")}

    def test_port_with_a_line_feed(self):
        self.assertEqual(self.statuses("a\nb"), {"dot": "PASS_ADD", "bracket": "PASS_ADD", "notlf": "FAIL"})

    def test_port_without_line_feed(self):
        self.assertEqual(self.statuses("axb"), {"dot": "PASS_ADD", "bracket": "PASS_ADD", "notlf": "PASS_ADD"})


class LogRewriteLineFeedInFormat(DaemonTestCase):
    """A log rewrite sees the line without the postfix: a LF at the end of the format is in the line, and $ does not match before it."""

    CONFIG = """
	rewrite tail {
		rewrite /marker$$/ end
		rewrite /marker(?=\\n$$)/ lf
	}
	log lf {
		destination = "$tmp/lf.log"
		rewrite = tail
		authorization format = "$${user} $${cmd}\\n"
		postfix = ""
	}
	log post {
		destination = "$tmp/post.log"
		rewrite = tail
		authorization format = "$${user} $${cmd}"
	}
	authorization log = lf
	authorization log = post
""" + SHELL

    def test_line_feed_in_the_format(self):
        """(?=\\n$) matches before the LF and keeps it: the next record starts a new line."""
        c = self.connect()
        for _ in range(2):
            self.assertEqual(c.author("alice", ["service=shell", "cmd=ping", "cmd-arg=marker"]).status_name, "PASS_ADD")
        deadline = time.monotonic() + 5
        while self.daemon.read_log("lf").count("alice ping lf\n") < 2 and time.monotonic() < deadline:
            time.sleep(0.05)
        log = self.daemon.read_log("lf")
        self.assertEqual((log.count("alice ping lf\n"), len(log.splitlines())), (2, 2), log)
        self.assertIn("alice ping end\n", self.wait_log("post", "alice ping "))


class GroupsFilterLastNewline(DaemonTestCase):
    """A PCRE2 groups module filter with $ does not match before a last newline character.

    A list value cannot carry a LF; with (*ANY), a vertical tab is a newline for PCRE2.
    """

    CONFIG = """
	mavis module = groups {
		memberof filter = /(*ANY)^cn=staff,dc=example$$/
	}
""" + Stub.module(childs=(1, 1)) + """
	user backend = mavis
	profile p15 { script { if (service == shell) { set priv-lvl = 15 permit } } }
	profile p1 { script { if (service == shell) { set priv-lvl = 1 permit } } }
	ruleset {
		rule staff { script { if (memberof =~ /^cn=staff,/) { profile = p15 permit } } }
		rule everyone { script { profile = p1 permit } }
	}
"""

    def priv_lvl(self, memberof):
        Stub(self.daemon).set(users={"bob": {"password": "pw", "memberof": memberof}})
        r = self.connect().author("bob", ["service=shell", "cmd="])
        self.assertEqual(r.status_name, "PASS_ADD", r)
        return r.args

    def test_value_with_a_last_newline_is_filtered_out(self):
        self.assertEqual(self.priv_lvl('"cn=staff,dc=example\x0b"'), ["priv-lvl=1"])

    def test_value_without_newline_passes_as_before(self):
        self.assertEqual(self.priv_lvl('"cn=staff,dc=example"'), ["priv-lvl=15"])

"""A PCRE2 regex and a value that is not UTF-8, or a match that stops with an error.

A value with a byte that is not UTF-8 (a NAS sends bytes) made pcre2_match() stop with an error. The
condition took the error as "no match", so a deny rule did not stop the command. Now a match error (a
byte that is not UTF-8, or for example the match limit) makes the request fail, in tac_plus-ng scripts,
MAVIS scripts and the groups module filter.
"""

import os
import re
import shutil
import struct
import subprocess
import tempfile

import test_eap as eap
from tactest import DaemonTestCase, Stub, needs_loopback_net, radius
from tactest.daemon import prefix, sanitizer_env

DEBUG_MAVIS = 1 << 19


def mavistest_outputs(cfg, user, loop=1):
    """The dump of each answer of mavistest to loop FTP requests of user, in one process."""
    p = subprocess.run([os.path.join(prefix(), "bin", "mavistest"), "-l", str(loop), cfg, "test", "FTP", user, b"pw"],
                       stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=60, env=sanitizer_env(), check=False)
    stderr = p.stderr.decode(errors="replace")
    assert p.returncode == 0, stderr
    outputs = [out.split("\nInput ", 1)[0] for out in stderr.split("\nOutput ")[1:]]
    assert len(outputs) == loop, stderr
    return outputs


def mavistest_results(cfg, user, loop=1):
    """The RESULT of each answer of mavistest to loop FTP requests of user, in one process."""
    outputs = mavistest_outputs(cfg, user, loop)
    found = [re.search(r"^RESULT\s+(\S+)$", out, re.M) for out in outputs]
    assert all(found), outputs
    return [m[1] for m in found]


def mavistest(cfg, user):
    """The RESULT of the answer of mavistest to an FTP request of user."""
    return mavistest_results(cfg, user)[0]


# (a+)+$ backtracks without end on a long run of "a" with another character after it: pcre2_match()
# stops at the match limit
BACKTRACK = "a" * 40 + "!"

CALLED_STATION_ID = 30
NAS_IP_ADDRESS = 4

# "regex-match-case = no" compiles the regexes with PCRE2_UTF
POLICY = """
	regex-match-case = no
	profile shell {
		script {
			if (service == shell) {
				if (cmd =~ /^clear/) {
					if (!(cmd =~ /^clear (a+)+$$/)) permit
					deny
				}
				if (cmd =~ /^reload/) deny
				if (cmd =~ /^copy .* tftp:/) deny
				if (cmd =~ "^write") deny
				if (cmd =~ /^debug (a+)+$$/) deny
				permit
			}
		}
	}
	profile posix {
		script {
			if (service == shell) {
				if (cmd =~ "^write") deny
				permit
			}
		}
	}
	profile strict {
		script {
			if (service == shell) {
				if (cmd =~ /^show ver/) permit
				deny
			}
		}
	}
	user alice {
		password login = clear alicepw
	}
	user bob {
		password login = clear bobpw
	}
	user carol {
		password login = clear carolpw
	}
	ruleset {
		rule { script { if (user == bob) { profile = strict permit } if (user == carol) { profile = posix permit } profile = shell permit } }
	}
"""


class Command(DaemonTestCase):
    CONFIG = POLICY

    def author(self, *args, user="alice"):
        return self.connect().author(user, ["service=shell"] + list(args)).status_name

    def test_deny_regex_and_a_byte_that_is_not_utf8(self):
        self.assertEqual(self.author("cmd=reload", b"cmd-arg=\xff"), "FAIL")
        self.assertEqual(self.author("cmd=RELOAD", b"cmd-arg=caf\xe9"), "FAIL")

    def test_deny_regex_across_a_byte_that_is_not_utf8(self):
        """The "." of the deny regex must not stop at the byte: the request fails."""
        self.assertEqual(self.author("cmd=copy", b"cmd-arg=\xff", "cmd-arg=tftp:"), "FAIL")
        self.assertEqual(self.author("cmd=copy", "cmd-arg=running", "cmd-arg=tftp:"), "FAIL")
        self.assertEqual(self.author("cmd=copy", "cmd-arg=running", "cmd-arg=flash:"), "PASS_ADD")

    def test_permit_regex_and_a_byte_that_is_not_utf8(self):
        """The permit regex cannot decide either: the request fails."""
        self.assertEqual(self.author("cmd=show", b"cmd-arg=ver\xff", user="bob"), "FAIL")
        self.assertEqual(self.author("cmd=show", b"cmd-arg=\xff", user="bob"), "FAIL")

    def test_posix_deny_regex_and_a_byte_that_is_not_utf8(self):
        """A POSIX regex matches bytes: it denies, and it does not stop at the byte."""
        self.assertEqual(self.author("cmd=write", b"cmd-arg=\xff", user="carol"), "FAIL")
        self.assertEqual(self.author("cmd=show", b"cmd-arg=\xff", user="carol"), "PASS_ADD")

    def test_match_error_fails_the_request(self):
        """The deny regex cannot decide: the request fails."""
        self.assertEqual(self.author("cmd=debug", "cmd-arg=" + BACKTRACK), "FAIL")
        self.wait_log("authorization", "deny")

    def test_match_error_under_negation_fails_the_request(self):
        """The negation of a condition that cannot decide does not hold either."""
        self.assertEqual(self.author("cmd=clear", "cmd-arg=" + BACKTRACK), "FAIL")
        self.assertEqual(self.author("cmd=clear", "cmd-arg=counters"), "PASS_ADD")

    def test_other_commands(self):
        self.assertEqual(self.author("cmd=show", "cmd-arg=version"), "PASS_ADD")
        self.assertEqual(self.author("cmd=show", "cmd-arg=version", user="bob"), "PASS_ADD")
        self.assertEqual(self.author("cmd=reload", "cmd-arg=in"), "FAIL")
        self.assertEqual(self.author("cmd=debug", "cmd-arg=aaa"), "FAIL")
        self.assertEqual(self.author("cmd=debug", "cmd-arg=all"), "PASS_ADD")


class GroupsFilter(DaemonTestCase):
    """A group filter that cannot decide about a group: the answer fails."""

    CONFIG = None

    BODY = """
	mavis module = groups {
		groups filter = not /^(a+)+$$/
	}
""" + Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	group guest { }
	profile shell { script { if (service == shell) permit } }
	ruleset {
		rule { script { if (member == guest) { profile = shell permit } } }
	}
"""

    def test_filter(self):
        d = self.start_daemon(self.BODY)
        stub = Stub(d)
        stub.set(users={"carol": {"password": "pw", "member": '"guest"'},
                        "dave": {"password": "pw", "member": '"guest","%s"' % BACKTRACK}})
        with d.connect() as c:
            self.assertEqual(c.author("carol", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        with d.connect() as c:
            self.assertEqual(c.author("dave", ["service=shell", "cmd="]).status_name, "FAIL")

    @needs_loopback_net
    def test_permit_if_authenticated(self):
        """The refused answer is no "unknown user": "permit if-authenticated" does not apply."""
        d = self.start_daemon(self.BODY + """
	device trusting {
		address = 127.0.10.1
		key = tactest
		permit if-authenticated = yes
	}
""")
        Stub(d).set(users={"dave": {"password": "pw", "member": '"guest","%s"' % BACKTRACK}})
        with d.connect(source="127.0.10.1") as c:
            self.assertEqual(c.author("nobody", ["service=shell", "cmd="], authen_method=5).status_name, "PASS_ADD")
        with d.connect(source="127.0.10.1") as c:
            self.assertEqual(c.author("dave", ["service=shell", "cmd="], authen_method=5).status_name, "FAIL")

    def test_cache_does_not_keep_the_refused_answer(self):
        """The cache module between the auth module and the filter keeps no refused answer: the next request fails too."""
        cfg = self.scratch_file("cache.cfg", """id = test {
	regex-match-case = no
	mavis module = auth { }
	mavis module = cache { expire = 60 }
	mavis module = groups { groups filter = not /^(a+)+$/ }
	mavis module = null {
		script in {
			set $DBPASSWORD = pw
			set $TACMEMBER = guest
			if ($USER =~ /^dave$/) { set $TACMEMBER = "%s" }
			return
		}
	}
}
""" % BACKTRACK)
        self.assertEqual(mavistest_results(cfg, b"dave", loop=2), ["NAK", "NAK"])
        self.assertEqual(mavistest_results(cfg, b"carol", loop=2), ["ACK", "ACK"])

    def test_byte_that_is_not_utf8(self):
        """The "." of the filter must not stop at the byte: the answer fails.

        The script compiles without PCRE2_UTF ("regex-match-case = yes"), so it can copy the user name to TACMEMBER.
        """
        cfg = self.scratch_file("bytes.cfg", """id = test {
	regex-match-case = no
	mavis module = groups { groups filter = not /^adm.*x$/ }
	regex-match-case = yes
	mavis module = null {
		script in {
			if ($USER =~ /^(.*)$/) { set $TACMEMBER = "\\"$1\\"" }
			set $RESULT = ACK
			return
		}
	}
}
""")
        self.assertEqual(mavistest_results(cfg, b"adm\xffx"), ["NAK"])
        self.assertEqual(mavistest_results(cfg, b"guest"), ["ACK"])
        self.assertIsNone(re.search(r"^TACMEMBER\s.*admx", mavistest_outputs(cfg, b"admx")[0], re.M))


class MavisScript(DaemonTestCase):
    """A MAVIS script: mavistest gives one request to the modules, without a daemon."""

    CONFIG = None

    SCRIPT = """id = test {
	regex-match-case = no
	mavis module = null {
		script in {
			if ($USER =~ /^blocked/) {
				set $RESULT = NAK
				return
			}
			if ($USER =~ /^ops.*-ro$/) {
				set $RESULT = NAK
				return
			}
			if ($USER =~ /^debug(a+)+$/) {
				set $RESULT = NAK
				return
			}
			set $RESULT = ACK
			return
		}
	}
}
"""

    def result(self, user, script=None):
        return mavistest(self.scratch_file("mavistest.cfg", script or self.SCRIPT), user)

    def test_byte_that_is_not_utf8(self):
        self.assertEqual(self.result(b"blocked\xff"), "NAK")
        self.assertEqual(self.result(b"ops\xff-ro"), "NAK")
        self.assertEqual(self.result(b"ops-ro"), "NAK")
        self.assertEqual(self.result(b"alice\xff"), "NAK")

    def test_match_error_fails_the_request(self):
        self.assertEqual(self.result(("debug" + BACKTRACK).encode()), "NAK")

    def test_script_out_cannot_change_the_answer(self):
        """The answer of a script that cannot decide is refused: "script out" does not run on it."""
        script = self.SCRIPT.replace("\t\tscript in {", "\t\tscript out { set $RESULT = ACK }\n\t\tscript in {")
        self.assertEqual(self.result(("debug" + BACKTRACK).encode(), script), "NAK")
        self.assertEqual(self.result(b"debugaaa", script), "ACK")

    def test_auth_module_keeps_the_refused_answer(self):
        """The auth module above does not make the refused answer a "not found" for the modules after it."""
        script = self.SCRIPT.replace("\tmavis module = null {", "\tmavis module = auth { }\n\tmavis module = null {")
        self.assertEqual(self.result(("debug" + BACKTRACK).encode(), script), "NAK")

    def test_other_users(self):
        self.assertEqual(self.result(b"alice"), "ACK")
        self.assertEqual(self.result(b"debugaaa"), "NAK")
        self.assertEqual(self.result(b"debug"), "ACK")


class LimitModule(DaemonTestCase):
    """The limit module counts an answer that its own "script interim" refuses as a failed login."""

    CONFIG = None

    MAVISTEST = """id = test {
	regex-match-case = no
	mavis module = limit {
		blacklist count = 1
		script interim { if ($USER =~ /^debug(a+)+$/) { set $RESULT = NAK return } }
	}
	mavis module = null { script in { set $RESULT = ACK return } }
}
"""

    BODY = """
	regex-match-case = no
	mavis module = limit {
		blacklist count = 2
		script interim { if ($$USER =~ /^(a+)+$$/) { set $$RESULT = NAK return } }
	}
""" + Stub.module(childs=(1, 1)) + """
	acl all { permit }
	mavis user filter = all
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	ruleset {
		rule { script { permit } }
	}
"""

    def test_answer_of_the_module_below(self):
        """mavistest: the null module below answers at once."""
        cfg = self.scratch_file("limit.cfg", self.MAVISTEST)
        outputs = mavistest_outputs(cfg, ("debug" + BACKTRACK).encode(), loop=2)
        self.assertEqual([re.search(r"^RESULT\s+(\S+)$", out, re.M)[1] for out in outputs], ["NAK", "NAK"])
        self.assertNotIn("blacklisted", outputs[0])
        self.assertIn("client ip blacklisted", outputs[1])
        # an explicit "return" of the script stays without the count of the module
        outputs = mavistest_outputs(cfg, b"debugaaa", loop=2)
        self.assertEqual([re.search(r"^RESULT\s+(\S+)$", out, re.M)[1] for out in outputs], ["NAK", "NAK"])
        self.assertNotIn("blacklisted", outputs[1])
        self.assertEqual(mavistest_results(cfg, b"debug", loop=2), ["ACK", "ACK"])

    def test_answer_of_an_external_module(self):
        """tac_plus-ng: the external module below answers later."""
        d = self.start_daemon(self.BODY)
        Stub(d).set(users={"carol": {"password": "pw"}, BACKTRACK: {"password": "pw"}})
        with d.connect() as c:
            self.assertEqual(c.pap("carol", "pw").status_name, "PASS")
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap(BACKTRACK, "pw").status_name, "FAIL")
        # the two refused answers blacklist the address
        with d.connect() as c:
            self.assertEqual(c.pap("carol", "pw").status_name, "FAIL")

    def test_malformed_answer_of_an_external_module(self):
        """A malformed list refuses the answer before the script runs: the module counts it too."""
        d = self.start_daemon(self.BODY)
        Stub(d).set(users={"carol": {"password": "pw"}, "bob": {"password": "pw", "member": '"ops" "admins"'}})
        for user, status in (("carol", "PASS"), ("bob", "FAIL"), ("bob", "FAIL"), ("carol", "FAIL")):
            with d.connect() as c:
                self.assertEqual(c.pap(user, "pw").status_name, status, user)

    def test_tacauth_limit(self):
        """tacauth_limit counts the refused login: the next login of the user does not go to the backend."""
        directory = tempfile.mkdtemp(prefix="tacauth-", dir="/tmp")
        self.addCleanup(shutil.rmtree, directory)
        d = self.start_daemon(self.BODY.replace("mavis module = limit {\n\t\tblacklist count = 2",
                                                'mavis module = tacauth_limit {\n\t\tdirectory = "%s"\n'
                                                '\t\tblacklist count = 1' % directory))
        stub = Stub(d)
        stub.set(users={"carol": {"password": "pw"}, BACKTRACK: {"password": "pw"}})
        for user in (BACKTRACK, BACKTRACK, "carol"):
            with d.connect() as c:
                self.assertEqual(c.pap(user, "pw").status_name, "FAIL" if user == BACKTRACK else "PASS")
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests() if e["type"] == "AUTH"],
                         [(BACKTRACK, "ACK"), ("carol", "ACK")])


class LogFilter(DaemonTestCase):
    """A log filter decides about its log line only: a match error writes the line, and the request keeps its result."""

    CONFIG = """
	regex-match-case = no
	log filtered {
		destination = "$tmp/filtered.log"
		filter { if (port =~ /^tty(a+)+$$/) deny }
	}
	authentication log = filtered
	authorization log = filtered
	accounting log = filtered
	user alice { password pap = clear pw }
	profile shell { script { if (service == shell) permit } }
	ruleset {
		rule { script { profile = shell permit } }
	}
"""

    def requests(self, port):
        c = self.connect()
        self.assertEqual(c.pap("alice", "pw", port=port).status_name, "PASS")
        self.assertEqual(c.author("alice", ["service=shell", "cmd="], port=port).status_name, "PASS_ADD")
        self.assertEqual(c.acct("alice", ["service=shell", "cmd=x", "task_id=1"], port=port).status_name, "SUCCESS")

    def test_match_error_writes_the_line(self):
        self.requests("tty" + BACKTRACK)
        self.requests("tty0")
        text = self.wait_log("filtered", "\talice\ttty0\t127.0.0.1\tshell\tpermit")
        for line in ("tty%s\t127.0.0.1\tpap login succeeded" % BACKTRACK,
                     "tty%s\t127.0.0.1\tshell\tpermit" % BACKTRACK,
                     "tty%s\t127.0.0.1\tstart\tshell\tx" % BACKTRACK):
            self.assertIn(line, text)

    def test_filter_drops_the_line(self):
        self.requests("ttyaaa")
        self.requests("tty0")
        text = self.wait_log("filtered", "\talice\ttty0\t127.0.0.1\tshell\tpermit")
        self.assertNotIn("ttyaaa", text)


class LogFilterAfterMalformedAnswer(DaemonTestCase):
    """A filter writes the line of a request with a malformed MAVIS answer; before, its "if" denied and dropped the line."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	log filtered {
		destination = "$tmp/filtered.log"
		filter { if (port == tty9) deny }
	}
	authentication log = filtered
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	ruleset {
		rule { script { permit } }
	}
"""

    def test_line_is_written(self):
        stub = Stub(self.daemon)
        stub.set(users={"bob": {"password": "pw", "member": '"ops" "admins"'},
                        "carol": {"password": "pw"}})
        self.assertEqual(self.connect().pap("bob", "pw").status_name, "FAIL")
        self.assertEqual(self.connect().pap("carol", "pw", port="tty9").status_name, "PASS")
        self.assertEqual(self.connect().pap("carol", "pw").status_name, "PASS")
        text = self.wait_log("filtered", "\tcarol\ttty0\t")
        self.assertIn("\tbob\ttty0\t", text)
        self.assertNotIn("tty9", text)


class MfaAcl(DaemonTestCase):
    """A match error in the MFA ACL: the login fails, and the log says so."""

    CONFIG = """
	acl check { if (port =~ /^tty(a+)+$$/) permit }
	user alice {
		password pap = clear pw
		mfa acl = check
	}
	ruleset {
		rule { script { permit } }
	}
"""

    def test_login_fails(self):
        self.assertEqual(self.connect().pap("alice", "pw", port="tty" + BACKTRACK).status_name, "FAIL")
        self.assertEqual(self.connect().pap("alice", "pw").status_name, "PASS")
        text = self.wait_log("authentication", "\talice\ttty0\t")
        self.assertIn("tty%s\t127.0.0.1\tpap login failed (denied)" % BACKTRACK, text)
        self.assertNotIn("tty%s\t127.0.0.1\tpap login succeeded" % BACKTRACK, text)


class EapMfaAcl(eap.EapTlsTestCase):
    """EAP-TLS and a match error in the MFA ACL: Access-Reject, also for the retransmitted request."""

    POLICY = "\tradius.access log = authentication\n" + eap.eap_policy(users="""
\tacl check {
\t\tif (user =~ /^(a+)+$$/) permit
\t}
\tuser "%s" {
\t\tmfa acl = check
\t\tprofile = eap-profile
\t}
""" % BACKTRACK)

    def test_reject(self):
        """The Access-Reject has the EAP-Failure and the Proxy-State of the request."""
        cert = self.ca.issue("backtrack", "/CN=" + BACKTRACK)
        c = self.radius("radsecret")
        peer = eap.EapTlsPeer(c, self.ca, BACKTRACK, cert=cert, proxy_state=b"proxy-1")
        _, reply = peer.handshake_reply()
        identifier = radius.eap_from_reply(peer.last_request)[1]
        for r in (reply, self.exchange_checked(c, peer.last_request)):
            self.assertEqual(r.code_name, "Access-Reject", r)
            self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)), (radius.EAP_FAILURE, identifier, 4))
            self.assertEqual(r.get(radius.PROXY_STATE), [b"proxy-1"])
            self.assertEqual(eap.cisco_avpairs(r), [], "the profile attributes go with the Access-Reject")
        self.assertIn("radius eap-tls login failed (denied)", self.wait_log("authentication", BACKTRACK))


class EapMavisMfaAcl(eap.EapTlsTestCase):
    """EAP-TLS, a user that only MAVIS knows, and a match error in the MFA ACL of the realm: Access-Reject for the request and its retransmission."""

    POLICY = "\tradius.access log = authentication\n" + Stub.module(childs=(1, 1)) + eap.eap_policy(users="""
\tacl check {
\t\tif (user =~ /^(a+)+$$/) permit
\t}
\tmavis mfa acl = check
\tuser backend = mavis
""")

    def test_reject(self):
        """Both replies are an EAP-Failure without the profile attributes; the INFO request is the only MAVIS request."""
        stub = Stub(self.daemon)
        stub.set(users={BACKTRACK: {"password": "pw", "profile": "{ profile = eap-profile }"}})
        cert = self.ca.issue("backtrack", "/CN=" + BACKTRACK)
        c = self.radius("radsecret")
        peer = eap.EapTlsPeer(c, self.ca, BACKTRACK, cert=cert)
        _, reply = peer.handshake_reply()
        identifier = radius.eap_from_reply(peer.last_request)[1]
        for r in (reply, self.exchange_checked(c, peer.last_request)):
            self.assertEqual(r.code_name, "Access-Reject", r)
            self.assertEqual(struct.unpack("!BBH", radius.eap_from_reply(r)), (radius.EAP_FAILURE, identifier, 4))
            self.assertEqual(eap.cisco_avpairs(r), [], "the profile attributes go with the Access-Reject")
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("INFO", BACKTRACK)])
        self.assertIn("radius eap-tls login failed (denied)", self.wait_log("authentication", BACKTRACK))


@needs_loopback_net
class RadiusMfaAcl(DaemonTestCase):
    """RADIUS PAP and a match error in the MFA ACL: Access-Reject, and the log says so."""

    UDP = True
    CONFIG = """
	radius.access log = authentication
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = radsecret
	}
	acl check { if (user =~ /^(a+)+$$/) permit }
	user "%s" {
		password login = clear pw
		password pap = login
		mfa acl = check
	}
	user bob {
		password login = clear pw
		password pap = login
		mfa acl = check
	}
	profile rad { script { permit } }
	ruleset {
		rule { script { profile = rad permit } }
	}
""" % (eap.DICTIONARY, BACKTRACK)

    def test_reject(self):
        c = self.radius("radsecret", source="127.0.0.6")
        self.assertEqual(c.access_request("bob", "pw", message_authenticator=True).code_name, "Access-Accept")
        r = c.access_request(BACKTRACK, "pw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Reject", r)
        line = [l for l in self.wait_log("authentication", BACKTRACK).splitlines() if BACKTRACK in l]
        self.assertIn("\tradius pap login failed (denied)\t", line[0])


@needs_loopback_net
class RadiusDenyRegex(DaemonTestCase):
    """RADIUS PAP and a deny regex with ".*" on an attribute with a byte that is not UTF-8: Access-Reject."""

    UDP = True
    CONFIG = """
	regex-match-case = no
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = radsecret
	}
	user bob {
		password login = clear pw
		password pap = login
	}
	profile rad { script { permit } }
	ruleset {
		rule { script { if (radius[Called-Station-Id] =~ /^lab .* gw$$/) deny  profile = rad permit } }
	}
""" % eap.DICTIONARY

    def access(self, called):
        c = self.radius("radsecret", source="127.0.0.6")
        return c.access_request("bob", "pw", [(CALLED_STATION_ID, called)], message_authenticator=True).code_name

    def test_reject(self):
        self.assertEqual(self.access(b"lab \xff gw"), "Access-Reject")
        self.assertEqual(self.access(b"lab \xff"), "Access-Reject")
        self.assertEqual(self.access("lab core gw"), "Access-Reject")
        self.assertEqual(self.access("office"), "Access-Accept")


@needs_loopback_net
class RadiusRewriteWithoutUserName(DaemonTestCase):
    """A RADIUS request without User-Name has no name to rewrite: the device script and a log filter keep it."""

    UDP = True
    CONFIG = """
	include = "%s"
	rewrite tenant { rewrite /^.*$$/ cust1-$$0 }
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = radsecret
		script { rewrite user = tenant }
	}
	log filtered {
		destination = "$tmp/filtered.log"
		filter { rewrite user = tenant permit }
		radius.access format = "RAD $${user}"
	}
	radius.access log = filtered
""" % eap.DICTIONARY

    def test_accounting_on(self):
        c = self.radius("radsecret", source="127.0.0.6")
        r = c.accounting_request([(radius.ACCT_STATUS_TYPE, struct.pack("!I", 7))])
        self.assertEqual(r.code_name, "Accounting-Response")
        r = c.accounting_request([(radius.USER_NAME, b"bob"), (radius.ACCT_STATUS_TYPE, struct.pack("!I", 1))])
        self.assertEqual(r.code_name, "Accounting-Response")

    def test_access_request(self):
        c = self.radius("radsecret", source="127.0.0.6")
        r = c.exchange(radius.Packet(radius.ACCESS_REQUEST, attributes=[(NAS_IP_ADDRESS, bytes([192, 0, 2, 50]))]),
                       message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Reject")
        self.wait_log("filtered", "RAD ")


@needs_loopback_net
class RadiusLogRewriteError(DaemonTestCase):
    """A log rewrite error of a RADIUS request names the device address of the other log lines (NAS-IP-Address)."""

    UDP = True
    CONFIG = """
	regex-match-case = no
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = radsecret
	}
	user bob {
		password login = clear pw
		password pap = login
	}
	rewrite sanitize { rewrite /(a+)+$$/ x }
	log masked {
		destination = "$tmp/masked.log"
		rewrite = sanitize
		radius.access format = "RAD $${device.address} $${user}"
	}
	log plain {
		destination = "$tmp/plain.log"
		radius.access format = "RAD $${session.id} $${user}"
	}
	radius.access log = masked
	radius.access log = plain
	profile rad { script { permit } }
	ruleset { rule { script { profile = rad permit } } }
""" % eap.DICTIONARY

    def test_device_address(self):
        c = self.radius("radsecret", source="127.0.0.6")
        nas = [(NAS_IP_ADDRESS, bytes([192, 0, 2, 50]))]
        self.assertEqual(c.access_request("bob", "pw", nas, message_authenticator=True).code_name, "Access-Accept")
        self.wait_log("masked", "RAD 192.0.2.50 bob\n")
        c.access_request(BACKTRACK, "pw", nas, message_authenticator=True)
        session = re.search(r"RAD ([0-9a-f]{8}) a+!", self.wait_log("plain", BACKTRACK)).group(1)
        self.wait_log("masked", "(log rewrite error: device 192.0.2.50 session %s)\n" % session)


class LogRewrite(DaemonTestCase):
    """A log rewrite applies also to a value with bytes that are not UTF-8, and never writes the line without it."""

    UNTERMINATED = ("masked_eol",)
    CONFIG = Stub.module(childs=(1, 1)) + """
	debug redirect = "$tmp/report.log"
	debug = 1
	regex-match-case = no
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	rewrite sanitize {
		rewrite /debug (a+)+$$/ x
		rewrite /(dup .*) (secret) (\\w+)/ "$$1$$1$$1 $$2 ***"
		rewrite /(secret) (\\d) (\\w+)/ "$$1 $$2 ***"
		rewrite /token=\\S+ (.* end)/ "token=*** $$1"
		rewrite /\\[(a|b)+\\n?\\]/ "[jit ok]"
	}
	rewrite one { rewrite /(secret) (\\d) (\\w+)/ "$$1 $$2 ***" }
	rewrite big { rewrite /(?s)^.*\\[big (x+).*$$/ "%s" }
	rewrite eol {
		rewrite /debug (a+)+$$/ x
		rewrite /(dup .*) (secret) (\\w+)$$/ "$$1$$1$$1 $$2 ***\\n"
	}
	log masked {
		destination = "$tmp/masked.log"
		rewrite = sanitize
		authentication format = "AUTH $${user} [$${umessage}]"
	}
	log masked_one {
		destination = "$tmp/masked_one.log"
		rewrite = one
		authentication format = "AUTH $${user} [$${umessage}]"
	}
	log masked_big {
		destination = "$tmp/masked_big.log"
		rewrite = big
		authentication format = "AUTH $${user} [$${umessage}]"
	}
	log masked_lf {
		destination = "$tmp/masked_lf.log"
		rewrite = sanitize
		authorization format = "$${user} $${cmd}\\n"
		postfix = ""
	}
	log masked_eol {
		destination = "$tmp/masked_eol.log"
		rewrite = eol
		authorization format = "$${user} $${cmd}"
		postfix = ""
	}
	authorization log = masked
	authorization log = masked_lf
	authorization log = masked_eol
	authentication log = masked
	authentication log = masked_one
	authentication log = masked_big
	profile shell { script { permit } }
	ruleset { rule { script { profile = shell permit } } }
""" % ("$$1" * 128)

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users={"alice": {"password": "pw"}})

    def author(self, *args):
        r = self.connect().author("alice", ["service=shell", "cmd=username"] + list(args))
        self.assertEqual(r.status_name, "PASS_ADD")

    def line(self, name, text, whole_lines=True):
        """The first line of the log with text; the tests of the class share the logs, so each test checks its own line."""
        return [l for l in self.wait_log(name, text, whole_lines=whole_lines).splitlines(keepends=True) if text in l][0]

    def test_bytes_that_are_not_utf8(self):
        """An overlong form, a surrogate, a code point above U+10FFFF and a single byte: each one is escaped."""
        for raw, shown in ((b"\xc0\x80", r"\300\200"), (b"\xed\xa0\x80", r"\355\240\200"),
                           (b"\xf4\x90\x80\x80", r"\364\220\200\200"), (b"\xff", r"\377")):
            with self.subTest(raw=raw):
                self.author(b"cmd-arg=" + raw, "cmd-arg=secret", "cmd-arg=0", "cmd-arg=hunter2")
                self.line("masked", "\tusername %s secret 0 ***\n" % shown)
                self.line("authorization", "\tusername %s secret 0 hunter2\n" % shown)
        with open(os.path.join(self.daemon.tmp, "authorization.log"), "rb") as f:
            self.assertNotIn(b"\xc0", f.read())

    def test_valid_character_next_to_a_byte_that_is_not_utf8(self):
        """Only the bytes that are not UTF-8 are escaped: a valid character next to them stays."""
        self.stub.set(users={"alice": {"password": "pw"}}, message="secret 2 hunter2 \u20ac\udcff")
        self.assertEqual(self.connect().ascii_login("alice", "pw").status_name, "PASS")
        self.line("masked", "AUTH alice [secret 2 *** \u20ac\\377")

    def test_long_line(self):
        """The rewrite result is longer than the first buffer of rewrite_log()."""
        self.author("cmd-arg=secret", "cmd-arg=0", "cmd-arg=hunter2", *["cmd-arg=" + "x" * 200] * 16)
        self.line("masked", "\tusername secret 0 *** " + "x" * 200)

    def test_result_larger_than_a_log_line(self):
        """A rewrite result larger than a log line (8000 bytes) is cut, with the line feed, after the rewrite."""
        self.author("cmd-arg=dup", *["cmd-arg=" + "z" * 200] * 16, "cmd-arg=secret", "cmd-arg=hunter2")
        line = self.line("masked", "\tusername dup " + "z" * 200)
        self.assertTrue(line.endswith("\n"), line[-100:])
        body = re.sub(r"^\S+ \S+ \S+ ", "", line).rstrip("\n")  # the time stamp and the line feed come from the log, not the rewrite
        self.assertLessEqual(len(body), 8000)
        self.assertGreater(len(body), 7900)
        self.assertNotIn("hunter2", line)
        self.assertNotIn("log rewrite error", line)
        # with the line feed in the format (no postfix), the cut keeps it, and the next record starts a line
        self.assertNotIn("hunter2", self.line("masked_lf", "alice username dup " + "z" * 200))
        # the same for a line feed from the replacement (no line feed in the format, no postfix)
        self.assertNotIn("hunter2", self.line("masked_eol", "alice username dup " + "z" * 200))
        self.author("cmd-arg=next")
        self.assertNotIn("dup", self.line("masked_lf", "alice username next\n"))
        self.assertNotIn("dup", self.line("masked_eol", "alice username next", whole_lines=False))

    def test_result_cut_at_a_character_boundary(self):
        """A rewrite result larger than a log line is cut before a UTF-8 character, not in it."""
        for pad in (1, 2, 3):  # the argument before $1 moves the cut by 2, 3 and 4 bytes: each byte of a 3-byte character
            with self.subTest(pad=pad):
                self.author("cmd-arg=" + "p" * pad, "cmd-arg=dup", *["cmd-arg=" + "\u20ac" * 66] * 16, "cmd-arg=secret", "cmd-arg=hunter2")
                self.wait_log("masked", "\tusername %s dup \u20ac" % ("p" * pad))
                with open(os.path.join(self.daemon.tmp, "masked.log"), "rb") as f:
                    line = [l for l in f.read().splitlines() if b"\tusername %s dup " % (b"p" * pad) in l][0]
                line.decode("utf-8")  # strict: a cut in a character raises
                self.assertNotIn(b"hunter2", line)

    def test_match_error(self):
        """A rewrite that stops with an error writes a fixed text with the device and the session in place of the line."""
        s = self.connect().session()
        self.assertEqual(s.author("alice", ["service=shell", "cmd=debug", "cmd-arg=" + BACKTRACK]).status_name, "PASS_ADD")
        self.wait_log("masked", "(log rewrite error: device 127.0.0.1 session %.8x)\n" % s.session_id)
        self.assertNotIn(BACKTRACK, self.daemon.read_log("masked"))
        # the error report has the device and the session of the fixed text
        self.wait_log("report", "device 127.0.0.1 session %.8x: the line is not written" % s.session_id)

    def test_match_error_without_postfix(self):
        """Without a postfix and without a line feed in the format, the fixed text ends with a line feed."""
        s = self.connect().session()
        self.assertEqual(s.author("alice", ["service=shell", "cmd=debug", "cmd-arg=" + BACKTRACK]).status_name, "PASS_ADD")
        self.wait_log("masked_eol", "(log rewrite error: device 127.0.0.1 session %.8x)\n" % s.session_id)
        self.author("cmd-arg=after")
        self.line("masked_eol", "alice username after", whole_lines=False)
        self.assertRegex(self.daemon.read_log("masked_eol"), r"session %.8x\)\n\S+ \S+ \S+ alice username after" % s.session_id)

    def test_user_response_with_bytes_that_are_not_utf8(self):
        """The line has the raw backend message: the rewrite runs on the line with escapes."""
        self.stub.set(users={"alice": {"password": "pw"}}, message="secret 1 hunter2 \udcc0\udc80 \udcff")
        self.assertEqual(self.connect().ascii_login("alice", "pw").status_name, "PASS")
        self.line("masked", r"AUTH alice [secret 1 *** \300\200 \377")

    def test_escaped_line_larger_than_a_log_line(self):
        """The rewrite runs on the whole line with escapes, also when it is larger than a log line; the cut comes after it."""
        self.stub.set(users={"alice": {"password": "pw"}}, message="token=hunter2 " + "\udcff" * 2100 + " end")
        self.assertEqual(self.connect().ascii_login("alice", "pw").status_name, "PASS")
        self.line("masked", r"AUTH alice [token=*** \377\377")

    def test_escaped_line_with_one_expression(self):
        """After the escapes, the expression that stopped at the byte runs again, not the next one."""
        self.stub.set(users={"alice": {"password": "pw"}}, message="secret 3 hunter2 \udcff")
        self.assertEqual(self.connect().ascii_login("alice", "pw").status_name, "PASS")
        self.assertNotIn("hunter2", self.line("masked_one", r"AUTH alice [secret 3 *** \377"))

    def test_jit_stack_limit(self):
        """A match that stops at the JIT stack limit runs again without the JIT."""
        self.stub.set(users={"alice": {"password": "pw"}}, message="a" * 4000)
        self.assertEqual(self.connect().ascii_login("alice", "pw").status_name, "PASS")
        self.line("masked", "AUTH alice [jit ok]")

    def test_largest_result(self):
        """A rewrite result of 512000 bytes is cut to a log line; a larger one gives the fixed text."""
        self.stub.set(users={"alice": {"password": "pw"}}, message="big " + "x" * 4000)
        self.assertEqual(self.connect().ascii_login("alice", "pw").status_name, "PASS")
        self.assertNotIn("log rewrite error", self.line("masked_big", "x" * 7000))
        self.stub.set(users={"alice": {"password": "pw"}}, message="big " + "x" * 4001)
        s = self.connect().session()
        self.assertEqual(s.ascii_login("alice", "pw").status_name, "PASS")
        self.line("masked_big", "(log rewrite error: device 127.0.0.1 session %.8x)" % s.session_id)

    def test_escaped_line_without_a_match(self):
        """A line with escapes that no expression changes is cut to a log line too."""
        self.stub.set(users={"alice": {"password": "pw"}}, message="plain " + "\udcff" * 2100)
        self.assertEqual(self.connect().ascii_login("alice", "pw").status_name, "PASS")
        line = self.line("masked", r"AUTH alice [plain \377\377")
        self.assertTrue(line.endswith("\n"), line[-100:])
        self.assertLessEqual(len(re.sub(r"^\S+ \S+ \S+ ", "", line).rstrip("\n")), 8000)


@needs_loopback_net
class RewriteUserError(DaemonTestCase):
    """A user rewrite that stops with an error cannot map the name: the request fails, with no other user."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	regex-match-case = no
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	acl all { permit }
	mavis user filter = all
	rewrite tenant { rewrite /^.*$$/ cust1-$$0 }
	device customer {
		address = 127.0.0.62
		key = tactest
		script { rewrite user = tenant }
	}
	profile shell { script { permit } }
	ruleset { rule { script { profile = shell permit } } }
"""

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users={"cust1-alice": {"password": "pw"}, "bob\udcff": {"password": "pw"}})

    def tearDown(self):
        self.assertEqual(self.stub.requests(user="bob\udcff"), [], "the backend got the name that the profile did not map")
        super().tearDown()

    def test_login_fails(self):
        self.assertEqual(self.connect(source="127.0.0.62").pap("alice", "pw").status_name, "PASS")
        self.assertEqual(self.connect(source="127.0.0.62").pap(b"bob\xff", "pw").status_name, "FAIL")
        self.wait_log("authentication", "\tbob\\377\ttty0\t127.0.0.1\tpap login denied by ACL")

    def test_authorization_fails(self):
        c = self.connect(source="127.0.0.62")
        self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        c = self.connect(source="127.0.0.62")
        self.assertEqual(c.author(b"bob\xff", ["service=shell", "cmd="]).status_name, "FAIL")

    def test_backend_error_is_no_reply(self):
        """The backend does not get the request, so its ERROR cannot become the reply."""
        self.stub.set(users={"cust1-alice": {"password": "pw"}, "bob\udcff": {"password": "pw"}},
                      result={"bob\udcff": "ERROR"})
        self.assertEqual(self.connect(source="127.0.0.62").pap(b"bob\xff", "pw").status_name, "FAIL")
        c = self.connect(source="127.0.0.62")
        self.assertEqual(c.author(b"bob\xff", ["service=shell", "cmd="]).status_name, "FAIL")


@needs_loopback_net
class RewriteUserInMfaAcl(DaemonTestCase):
    """A user rewrite in the MFA ACL of the realm that stops with an error: no backend request for the name that it did not map."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	regex-match-case = no
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	acl all { permit }
	mavis user filter = all
	rewrite tenant { rewrite /^.*$$/ cust1-$$0 }
	acl mfa { rewrite user = tenant deny }
	mavis mfa acl = mfa
	device customer {
		address = 127.0.0.62
		key = tactest
	}
	profile shell { script { permit } }
	ruleset { rule { script { profile = shell permit } } }
"""

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users={"cust1-alice": {"password": "pw"}, "bob\udcff": {"password": "pw"}})

    def tearDown(self):
        self.assertEqual(self.stub.requests(user="bob\udcff"), [], "the backend got the name that the profile did not map")
        super().tearDown()

    def test_login_fails(self):
        self.assertEqual(self.connect(source="127.0.0.62").pap("alice", "pw").status_name, "PASS")
        self.assertEqual(self.connect(source="127.0.0.62").pap(b"bob\xff", "pw").status_name, "FAIL")

    def test_backend_error_is_no_reply(self):
        self.stub.set(users={"cust1-alice": {"password": "pw"}, "bob\udcff": {"password": "pw"}},
                      result={"bob\udcff": "ERROR"})
        self.assertEqual(self.connect(source="127.0.0.62").pap(b"bob\xff", "pw").status_name, "FAIL")

    def test_log_names_the_rewrite_error(self):
        """The log gives the rewrite error, not malformed backend data, as the reason for no MAVIS request."""
        d = self.start_daemon(self.CONFIG, debug=DEBUG_MAVIS)
        stub = Stub(d)
        stub.set(users={"bob\udcff": {"password": "pw"}})
        self.assertEqual(self.connect(d, source="127.0.0.62").pap(b"bob\xff", "pw").status_name, "FAIL")
        with open(d.stderr_path, errors="replace") as f:
            text = f.read()
        self.assertIn("not rewritten, no MAVIS request", text)
        self.assertNotIn("malformed backend data, no MAVIS query", text)
        self.assertEqual(stub.requests(user="bob\udcff"), [])


class RewriteUserInLogFilter(DaemonTestCase):
    """A user rewrite in a log filter decides about the log line only: its error does not stop the next attempt of the login."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	regex-match-case = no
	user backend = mavis
	login backend = mavis
	password max-attempts = 2
	rewrite tenant { rewrite /^.*$$/ cust1-$$0 }
	log filtered {
		destination = "$tmp/filtered.log"
		filter { rewrite user = tenant permit }
	}
	authentication log = filtered
	profile shell { script { permit } }
	ruleset { rule { script { profile = shell permit } } }
"""

    def test_second_attempt(self):
        Stub(self.daemon).set(users={"bob\udcff": {"password": "pw"}})
        s = self.connect().session()
        self.assertEqual(s.start(user=b"bob\xff").status_name, "GETPASS")
        self.assertEqual(s.cont("wrong").status_name, "GETPASS")
        self.assertEqual(s.cont("pw").status_name, "PASS")


class RewriteUserInLogFilterKeepsOriginal(DaemonTestCase):
    """A user rewrite in a log filter that stops with an error does not set user.original for the next attempt."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis
	password max-attempts = 2
	acl first { if (user.original == "%s") deny permit }
	mavis user filter = first
	rewrite backtrack { rewrite /(a+)+$$/ x }
	log filtered {
		destination = "$tmp/filtered.log"
		filter { rewrite user = backtrack permit }
	}
	authentication log = filtered
	profile shell { script { permit } }
	ruleset { rule { script { profile = shell permit } } }
""" % BACKTRACK

    def test_second_attempt(self):
        Stub(self.daemon).set(users={BACKTRACK: {"password": "pw"}})
        s = self.connect().session()
        self.assertEqual(s.start(user=BACKTRACK).status_name, "GETPASS")
        self.assertEqual(s.cont("wrong").status_name, "GETPASS")
        self.assertEqual(s.cont("pw").status_name, "PASS")


class RewriteUserInLogFilterNoMatch(DaemonTestCase):
    """A user rewrite in a log filter that does not change the name (no match, or the same name) does not set user.original."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis
	password max-attempts = 2
	acl first { if (user.original == "carol") deny permit }
	mavis user filter = first
	rewrite nomatch { rewrite /^zzz$$/ x }
	rewrite same { rewrite /^carol$$/ carol }
	log filtered {
		destination = "$tmp/filtered.log"
		filter { rewrite user = nomatch permit }
	}
	log same {
		destination = "$tmp/same.log"
		filter { rewrite user = same permit }
	}
	authentication log = filtered
	authentication log = same
	profile shell { script { permit } }
	ruleset { rule { script { profile = shell permit } } }
"""

    def test_second_attempt(self):
        Stub(self.daemon).set(users={"carol": {"password": "pw"}})
        s = self.connect().session()
        self.assertEqual(s.start(user="carol").status_name, "GETPASS")
        self.assertEqual(s.cont("wrong").status_name, "GETPASS")
        self.assertEqual(s.cont("pw").status_name, "PASS")


class RewriteUserErrorIsNoError(DaemonTestCase):
    """After a user rewrite error, an ERROR reply becomes FAIL: the request cannot go to another server or fallback."""

    CONFIG = """
	rewrite backtrack { rewrite /(a+)+$$/ x }
	acl mfa { rewrite user = backtrack deny }
	mavis mfa acl = mfa
	rewrite nomatch { rewrite /^zzz$$/ x }
	log filtered {
		destination = "$tmp/filtered.log"
		filter { rewrite user = nomatch permit }
	}
	authentication log = filtered
	user refused { password login = error password pap = login }
	user "%s" { password login = error password pap = login }
	profile shell { script { permit } }
	ruleset { rule { script { profile = shell permit } } }
""" % BACKTRACK

    def test_login(self):
        self.assertEqual(self.connect().pap("refused", "pw").status_name, "ERROR")
        self.assertEqual(self.connect().pap(BACKTRACK, "pw").status_name, "FAIL")
        # the log filter runs after the rewrite error: it writes the line, and the error stays for the reply
        self.wait_log("filtered", "\t%s\t" % BACKTRACK)


class MfaUserFilter(DaemonTestCase):
    """A match error in "mavis user filter" at the MFA lookup: the login fails, and the log says so."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	acl check { if (port =~ /^tty(a+)+$$/) deny  permit }
	mavis user filter = check
	user alice {
		password login = clear pw
		password pap = login
		mfa = yes
	}
	ruleset {
		rule { script { permit } }
	}
"""

    def test_login_fails(self):
        Stub(self.daemon).set(result={"MFA": "ACK"})
        self.assertEqual(self.connect().pap("alice", "pw").status_name, "PASS")
        self.assertEqual(self.connect().pap("alice", "pw", port="tty" + BACKTRACK).status_name, "FAIL")
        line = [l for l in self.wait_log("authentication", BACKTRACK).splitlines() if BACKTRACK in l]
        self.assertIn(" login failed (denied)", line[0])


class PromptPass(DaemonTestCase):
    """A match error in the prompt pass of the ruleset selects no prompt and does not decide about access."""

    CONFIG = """
	user alice {
		password login = clear pw
	}
	ruleset {
		rule {
			script {
				if (password == pw) permit
				if (port =~ /^tty(a+)+$$/) message PASSWORD = "OTP: "
				deny
			}
		}
	}
"""

    def test_login(self):
        r = self.connect().ascii_login("alice", "pw", port="tty" + BACKTRACK)
        self.assertEqual(r.status_name, "PASS", r)


class PromptBeforeTheError(DaemonTestCase):
    """A prompt that the script set before the condition with the match error is not selected."""

    CONFIG = """
	acl check { if (port =~ /^tty(a+)+$$/) permit }
	user alice {
		password login = clear pw
	}
	user bob {
		password login = clear pw
		mfa acl = check
	}
	ruleset {
		rule {
			script {
				message PASSWORD = "OTP: "
				if (port =~ /^tty(a+)+$$/) permit
				permit
			}
		}
	}
"""

    def test_prompt(self):
        banner = "User Access Verification\n\n"
        self.assertEqual(self.connect().ascii_login("alice", "pw", port="tty" + BACKTRACK).prompts, [banner + "Password: "])
        self.assertEqual(self.connect().ascii_login("alice", "pw").prompts, [banner + "OTP: "])

    def test_prompt_after_a_match_error_in_the_mfa_acl(self):
        """The match error in the MFA ACL comes first; the prompt pass has its own error and selects no prompt."""
        banner = "User Access Verification\n\n"
        self.assertEqual(self.connect().ascii_login("bob", "pw", port="tty" + BACKTRACK).prompts, [banner + "Password: "])
        self.assertEqual(self.connect().ascii_login("bob", "pw").prompts, [banner + "OTP: "])


class ChpwMfaAcl(DaemonTestCase):
    """A match error in the MFA ACL before a password change: the change does not go to the backend.

    The default "mavis user filter" has an "if", which denies after the error; this one permits.
    """

    CONFIG = Stub.module(childs=(1, 1)) + """
	acl check { if (port =~ /^tty(a+)+$$/) permit }
	acl all { permit }
	mavis mfa acl = check
	mavis user filter = all
	user backend = mavis
	login backend = mavis chpass
	ruleset {
		rule { script { permit } }
	}
"""

    def test_no_change(self):
        stub = Stub(self.daemon)
        stub.set(users={"alice": {"password": "old", "new_password": "new"}})
        r = self.connect().ascii_login("alice", "", data=["old", "new", "new"], port="tty" + BACKTRACK)
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertEqual(stub.requests(type="CHPW"), [])
        r = self.connect().ascii_login("alice", "", data=["old", "new", "new"])
        self.assertEqual(r.status_name, "PASS", r)
        self.assertEqual([e["result"] for e in stub.requests(type="CHPW")], ["ACK"])

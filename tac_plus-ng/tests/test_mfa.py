"""MFA: "mavis mfa", "mfa" in a user and in a script; the second factor is a MAVIS request of type MFA.

There is no prompt for the second factor. After the first factor passed,
the daemon sends the backend a request with TACTYPE MFA for the user and
waits for the answer: a push to a phone, as with radmavis-mt in front of
a RADIUS MFA proxy, or mavis_tacplus-ng-demo-mfa.pl. ACK lets the user
in, NAK or ERROR does not. The stub answers MFA requests only with a
forced result.
"""

import os
import socket
import sys
import threading
import unittest

from tactest import SOURCE, DaemonTestCase, Stub, features, needs_loopback_net, prefix, radius
from test_radius import MS_CHAP2_SUCCESS, MS_MPPE_RECV_KEY, MS_MPPE_SEND_KEY, cisco_avpairs, microsoft_values, mschapv2_request

DICTIONARY = os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")
SECRET = "radsecret"
NAS = "127.0.0.6"
MFA_DEVICE = "127.0.0.82"

POLICY = Stub.module(childs=(1, 1)) + f"""
	include = "{DICTIONARY}"
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
	}}
	device mfa-dev {{
		address = {MFA_DEVICE}
		key = tactest
	}}
	acl on-mfa-dev {{ if (device == mfa-dev) permit }}
	mavis mfa acl = on-mfa-dev
	user alice {{
		password login = clear alicepw
		password pap = clear alicepw
		mfa = yes
	}}
	user bob {{
		password login = clear bobpw
		password pap = clear bobpw
	}}
	user carol {{
		password login = clear carolpw
		mfa = no
	}}
	user dave {{
		password login = clear davepw
	}}
	user frank {{
		password login = clear frankpw
		mfa = yes
		message = "Hello frank.\\n"
	}}
	profile admin {{
		script {{
			if (aaa.protocol == radius) permit
			if (service == shell) {{
				if (user == dave) {{ mfa = yes }}
				set priv-lvl = 15
				permit
			}}
		}}
	}}
	ruleset {{
		rule {{ script {{ profile = admin permit }} }}
	}}
"""


class Mfa(DaemonTestCase):
    CONFIG = POLICY
    UDP = True

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set()

    def mfa(self, result):
        """The answer of the backend to every MFA request."""
        self.stub.set(result={"MFA": result})

    def mfa_users(self, before):
        return [e["user"] for e in self.stub.requests(type="MFA")[before:]]

    def test_ascii_login_with_the_second_factor(self):
        for result, status in (("ACK", "PASS"), ("NAK", "FAIL"), ("ERROR", "FAIL")):
            with self.subTest(result=result):
                self.mfa(result)
                before = self.stub.count(type="MFA")
                r = self.connect().ascii_login("alice", "alicepw")
                self.assertEqual(r.statuses, ["GETPASS", status], r)
                self.assertEqual(self.mfa_users(before), ["alice"])

    def test_pap_with_the_second_factor(self):
        for result, status in (("ACK", "PASS"), ("NAK", "FAIL")):
            with self.subTest(result=result):
                self.mfa(result)
                before = self.stub.count(type="MFA")
                self.assertEqual(self.connect().pap("alice", "alicepw").status_name, status)
                self.assertEqual(self.mfa_users(before), ["alice"])

    def test_login_message_after_the_second_factor_only(self):
        """The message of the user is for a PASS; a NAK of the second factor gives FAIL without it."""
        for result, status, msg in (("ACK", "PASS", "Hello frank.\n"), ("NAK", "FAIL", "")):
            with self.subTest(result=result):
                self.mfa(result)
                r = self.connect().ascii_login("frank", "frankpw")
                self.assertEqual((r.statuses, r.server_msg), (["GETPASS", status], msg), r)

    def test_no_second_factor_after_a_wrong_password(self):
        self.mfa("ACK")
        before = self.stub.count(type="MFA")
        self.assertEqual(self.connect().ascii_login("alice", "wrong").status_name, "FAIL")
        self.assertEqual(self.connect().pap("alice", "wrong").status_name, "FAIL")
        self.assertEqual(self.mfa_users(before), [])

    def test_user_without_mfa_is_not_asked(self):
        self.mfa("NAK")
        before = self.stub.count(type="MFA")
        self.assertEqual(self.connect().ascii_login("bob", "bobpw").status_name, "PASS")
        self.assertEqual(self.connect().pap("bob", "bobpw").status_name, "PASS")
        self.assertEqual(self.mfa_users(before), [])

    @needs_loopback_net
    def test_realm_acl_asks_users_on_the_device(self):
        """"mavis mfa acl" applies to users without an "mfa" line of their own."""
        self.mfa("NAK")
        before = self.stub.count(type="MFA")
        self.assertEqual(self.connect(source=MFA_DEVICE).ascii_login("bob", "bobpw").status_name, "FAIL")
        self.assertEqual(self.mfa_users(before), ["bob"])
        self.mfa("ACK")
        self.assertEqual(self.connect(source=MFA_DEVICE).ascii_login("bob", "bobpw").status_name, "PASS")
        self.assertEqual(self.mfa_users(before), ["bob", "bob"])

    @needs_loopback_net
    def test_user_mfa_no_wins_over_the_realm_acl(self):
        self.mfa("NAK")
        before = self.stub.count(type="MFA")
        self.assertEqual(self.connect(source=MFA_DEVICE).ascii_login("carol", "carolpw").status_name, "PASS")
        self.assertEqual(self.mfa_users(before), [])

    def test_authorization_with_mfa_in_the_script(self):
        """"mfa = yes" in a script asks for the second factor before the authorization reply."""
        for result, status in (("ACK", "PASS_ADD"), ("NAK", "FAIL")):
            with self.subTest(result=result):
                self.mfa(result)
                before = self.stub.count(type="MFA")
                r = self.connect().author("dave", ["service=shell", "cmd="])
                self.assertEqual(r.status_name, status, r)
                self.assertEqual(self.mfa_users(before), ["dave"])
                # the arguments are for a PASS only
                self.assertEqual(r.args, ["priv-lvl=15"] if result == "ACK" else [], r)

    def test_authorization_without_mfa_in_the_script(self):
        """The "mfa" line of a user is for authentication only."""
        self.mfa("NAK")
        before = self.stub.count(type="MFA")
        r = self.connect().author("alice", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]), r)
        self.assertEqual(self.mfa_users(before), [])

    @needs_loopback_net
    def test_radius_with_the_second_factor(self):
        for result, code in (("ACK", "Access-Accept"), ("NAK", "Access-Reject")):
            with self.subTest(result=result):
                self.mfa(result)
                before = self.stub.count(type="MFA")
                r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw", message_authenticator=True)
                self.assertEqual(r.code_name, code, r)
                self.assertEqual(self.mfa_users(before), ["alice"])
        self.mfa("NAK")
        before = self.stub.count(type="MFA")
        r = self.radius(SECRET, source=NAS).access_request("bob", "bobpw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(self.mfa_users(before), [])



class BackendUsers(DaemonTestCase):
    """"mavis mfa = yes" for users of the backend: the password goes to the backend first, then the MFA request."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	mavis mfa = yes
	ruleset { rule { script { permit } } }
"""

    def test_backend_user_with_the_second_factor(self):
        stub = Stub(self.daemon)
        for password, result, status, types in (("pw", "ACK", "PASS", ["AUTH", "MFA"]),
                                                ("pw", "NAK", "FAIL", ["AUTH", "MFA"]),
                                                ("wrong", "ACK", "FAIL", ["AUTH"])):
            with self.subTest(password=password, result=result):
                stub.set(users={"erin": {"password": "pw"}}, result={"MFA": result})
                before = stub.count(user="erin")
                self.assertEqual(self.connect().pap("erin", password).status_name, status)
                self.assertEqual([e["type"] for e in stub.requests(user="erin")[before:]], types)


class EnableWithTheSecondFactor(DaemonTestCase):
    """The authentication log names the enable request also after the second factor.

    do_enable() and do_enable_login() wrote "enable <level>" into a stack
    buffer, and authen_final() kept only the pointer for do_mfa(). The
    answer of the backend comes after these functions returned, so the
    log line got the bytes that were then in that stack memory.
    """

    CONFIG = Stub.module(childs=(1, 1)) + """
	user alice {
		password login = clear alicepw
		enable 15 = clear enablepw
		mfa = yes
	}
	user erin {
		password login = clear erinpw
		enable = login
		mfa = yes
	}
	user pete {
		password login = clear petepw
		enable = permit
		mfa = yes
	}
	ruleset { rule { script { permit } } }
"""

    def check(self, user, password, hint="succeeded", prompts=("GETPASS",)):
        """hint: the hint of the first factor, which an ACK of the second factor keeps."""
        stub = Stub(self.daemon)
        for result, status, what in (("ACK", "PASS", f"enable 15 {hint}\n"), ("NAK", "FAIL", "enable 15 failed\n")):
            with self.subTest(result=result):
                stub.set(result={"MFA": result})
                before = stub.count(type="MFA")
                offset = self.daemon.log_end("authentication")
                r = self.connect().enable(password, user=user)
                self.assertEqual(r.statuses, [*prompts, status], r)
                self.assertEqual([e["user"] for e in stub.requests(type="MFA")[before:]], [user])
                content = self.daemon.wait_log("authentication", "\t%s\ttty0\t127.0.0.1\t%s" % (user, what), offset=offset)
                # one line per request, after the time stamp and the device
                self.assertEqual([line.split("\t", 1)[1] + "\n" for line in content.splitlines()],
                                 ["%s\ttty0\t127.0.0.1\t%s" % (user, what)])

    def test_enable_password(self):
        self.check("alice", "enablepw")

    def test_enable_with_the_login_password(self):
        self.check("erin", "erinpw")

    def test_enable_permit(self):
        self.check("pete", "unused", hint="succeeded (permitted)", prompts=())


# as radmavis (not radmavis-mt): the second factor is the password of the first factor, sent again
PASSWORD_MFA_BACKEND = """
import sys
sys.path.insert(0, sys.argv[1])
import mavis as M

FIRST = {"alice": "alicepw", "bob": "bobpw"}
while True:
	d = M.Mavis()
	user, tactype = d.av_pairs.get(M.AV_A_USER), d.av_pairs.get(M.AV_A_TACTYPE)
	if user != "bob" and tactype != M.AV_V_TACTYPE_MFA:
		d.write(M.MAVIS_DOWN, M.AV_V_RESULT_NOTFOUND, None)
	elif tactype in (M.AV_V_TACTYPE_AUTH, M.AV_V_TACTYPE_MFA):
		ok = d.av_pairs.get(M.AV_A_PASSWORD) == FIRST.get(user)
		d.write(M.MAVIS_FINAL, M.AV_V_RESULT_OK if ok else M.AV_V_RESULT_FAIL, None)
	else:
		d.write(M.MAVIS_FINAL, M.AV_V_RESULT_OK, None)
"""


class MfaWithThePassword(DaemonTestCase):
    """MFA after RADIUS PAP and TACACS+ PAP or ASCII login: the MFA request has the password, as radmavis needs it.

    radmavis sends the password of the first factor to the RADIUS server
    again for the second factor; without the password it rejects. The
    erase of the password after the first factor ran before the MFA request,
    so the request had no password, or an empty one. bob is a user of the
    backend, alice has a local first factor.
    """

    CONFIG = None
    CASES = (("bob", "bobpw", True), ("alice", "alicepw", True), ("bob", "wrong", False))

    def start(self):
        script = self.scratch_file("backend.py", PASSWORD_MFA_BACKEND)
        return self.start_daemon(f"""
	mavis module = external {{
		exec = "{sys.executable}" "{sys.executable}" "-u" "{script}" "{os.path.join(prefix(), "lib", "mavis")}"
		childs min = 1
		childs max = 1
	}}
	include = "{DICTIONARY}"
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
	}}
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	mavis mfa = yes
	user alice {{
		password login = clear alicepw
		password pap = login
		mfa = yes
	}}
	ruleset {{ rule {{ script {{ permit }} }} }}
""", udp=True)

    @needs_loopback_net
    def test_radius_pap_with_the_second_factor(self):
        d = self.start()
        for user, password, ok in self.CASES:
            with self.subTest(user=user, password=password):
                r = self.radius(SECRET, daemon=d, source=NAS).access_request(user, password, message_authenticator=True)
                self.assertEqual(r.code_name, "Access-Accept" if ok else "Access-Reject", r)

    def test_tacacs_with_the_second_factor(self):
        d = self.start()
        for user, password, ok in self.CASES:
            for kind in ("pap", "ascii_login"):
                with self.subTest(user=user, password=password, kind=kind):
                    r = getattr(self.connect(daemon=d), kind)(user, password)
                    self.assertEqual(r.status_name, "PASS" if ok else "FAIL", r)


class RejectWithoutAcceptAttributes(DaemonTestCase):
    """A NAK of the second factor gives an Access-Reject without the attributes of the profile and MS-CHAPv2.

    These attributes go into the reply before the second factor. The NAK
    sent them in the Access-Reject: the profile attributes, MS-CHAP2-Success
    and the MS-MPPE keys.
    """

    CONFIG = Stub.module(childs=(1, 1)) + f"""
	include = "{DICTIONARY}"
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
	}}
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	mavis mfa = yes
	user alice {{
		password login = clear alicepw
		password ms-chap = clear alicepw
	}}
	profile attributes {{
		script {{
			set radius[Reply-Message] = "welcome"
			set radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
			permit
		}}
	}}
	ruleset {{
		rule {{ script {{ profile = attributes permit }} }}
	}}
"""
    UDP = True

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)

    def assertNoAcceptAttributes(self, r):
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(cisco_avpairs(r), [], r)
        self.assertNotIn(b"welcome", r.get(radius.REPLY_MESSAGE), r)
        for attribute in (MS_CHAP2_SUCCESS, MS_MPPE_SEND_KEY, MS_MPPE_RECV_KEY):
            self.assertEqual(microsoft_values(r, attribute), [], r)

    @needs_loopback_net
    def test_pap_mfa_nak(self):
        for result in ("ACK", "NAK"):
            with self.subTest(result=result):
                self.stub.set(result={"MFA": result})
                r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw", message_authenticator=True)
                if result == "ACK":
                    self.assertEqual(r.code_name, "Access-Accept", r)
                    self.assertEqual(cisco_avpairs(r), [b"shell:priv-lvl=15"], r)
                    self.assertEqual(r.get(radius.REPLY_MESSAGE), [b"welcome"], r)
                else:
                    self.assertNoAcceptAttributes(r)

    @needs_loopback_net
    def test_pap_mfa_nak_without_the_backend_message(self):
        """The message of the AUTH answer is for the Access-Accept."""
        for result in ("ACK", "NAK"):
            with self.subTest(result=result):
                self.stub.set(users={"bob": {"password": "bobpw"}}, message="hello", result={"MFA": result})
                r = self.radius(SECRET, source=NAS).access_request("bob", "bobpw", message_authenticator=True)
                if result == "ACK":
                    self.assertEqual(r.code_name, "Access-Accept", r)
                    self.assertEqual(r.get(radius.REPLY_MESSAGE), [b"welcome", b"hello\n"], r)
                else:
                    self.assertNoAcceptAttributes(r)
                    self.assertEqual(r.get(radius.REPLY_MESSAGE), [], r)

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    @needs_loopback_net
    def test_mschapv2_mfa_nak(self):
        for result in ("ACK", "NAK"):
            with self.subTest(result=result):
                self.stub.set(result={"MFA": result})
                r = self.radius(SECRET, source=NAS).exchange(mschapv2_request("alice", "alicepw"), message_authenticator=True)
                if result == "ACK":
                    self.assertEqual(r.code_name, "Access-Accept", r)
                    self.assertEqual(len(microsoft_values(r, MS_CHAP2_SUCCESS)), 1, r)
                    self.assertEqual(len(microsoft_values(r, MS_MPPE_SEND_KEY)), 1, r)
                else:
                    self.assertNoAcceptAttributes(r)


# the result and the hint of each login, for the TACACS+ and the RADIUS log
RESULT_LOG = """
	log result {
		destination = "$tmp/result.log"
		authentication format = "$${user} $${result} $${hint}"
		radius.access format = "$${user} $${result} $${hint}"
	}
	authentication log = result
	radius.access log = result
"""
# a TACACS+ device and a RADIUS client that the ACLs of the tests below single out
MARKED_NAS = "127.0.0.83"
MARKED_DEVICES = f"""
	include = "{DICTIONARY}"
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
	}}
	device marked-dev {{
		address = {MFA_DEVICE}
		key = tactest
	}}
	device marked-nas {{
		address = {MARKED_NAS}
		key = tactest
		radius.key = {SECRET}
	}}
	acl marked {{
		if (device == marked-dev) permit
		if (device == marked-nas) permit
		deny
	}}
"""


class LoginsWithTheSecondFactor:
    """Logins with each client type and their log lines; DaemonTestCase mixin."""

    KINDS = ("pap", "ascii_login", "radius")

    def assertLogin(self, d, kind, user, password, ok, log, marked=False):
        """marked: from marked-dev (TACACS+) or marked-nas (RADIUS)."""
        offset = d.log_end("result")
        if kind == "radius":
            r = self.radius(SECRET, daemon=d, source=MARKED_NAS if marked else NAS).access_request(
                user, password, message_authenticator=True)
            self.assertEqual(r.code_name, "Access-Accept" if ok else "Access-Reject", r)
        else:
            r = getattr(self.connect(daemon=d, source=MFA_DEVICE if marked else None), kind)(user, password)
            self.assertEqual(r.status_name, "PASS" if ok else "FAIL", r)
        content = d.wait_log("result", f"{user} {log}\n", offset=offset)
        # one line per login, after the time stamp
        self.assertEqual([line.split(" ", 3)[3] for line in content.splitlines()], [f"{user} {log}"])


@needs_loopback_net
class SecondFactorWithoutAnAck(LoginsWithTheSecondFactor, DaemonTestCase):
    """Only an ACK of the MFA request permits; the log gives the result of the MFA request.

    The remote module gives up on an MFA request that its server does not
    answer. A NAK, NOTFOUND, ERROR, no answer, and a request that "mavis
    user filter" keeps from the backend give FAIL. The log line said
    "succeeded" for them, with the result "unknown" when no answer came.
    alice has a local first factor, bob is a user of the backend; the filter
    keeps the MFA requests of carol from the marked devices from the backend.
    """

    CONFIG = None
    # the answer of the server to the MFA request (None: no answer), the login result and the log line;
    # the user response of each answer shows in the log that the daemon read that answer
    ANSWERS = ((b"ACK", True, "permit succeeded [mfa ACK]"),
               (b"NAK", False, "deny failed [mfa NAK]"),
               (b"NFD", False, "deny failed [mfa NFD]"),
               (b"ERR", False, "error failed (backend error) [mfa ERR]"),
               (None, False, "deny failed"))

    def peer(self, state):
        """A server of the remote module: AUTH is ACK for the password of bob, MFA gets state["mfa"]."""
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.bind(("127.0.0.1", 0))
        sock.settimeout(0.1)
        stop = threading.Event()

        def serve():
            while not stop.is_set():
                try:
                    data, addr = sock.recvfrom(65536)
                except TimeoutError:
                    continue
                av = dict(line.split(b" ", 1) for line in data.split(b"\n") if b" " in line)
                request, password = av[b"49"], av.pop(b"8", None)
                state["requests"].append((request.decode(), av[b"4"].decode()))
                if request == b"MFA":
                    if state["mfa"] is None:
                        continue
                    av[b"6"] = state["mfa"]
                    av[b"32"] = b"mfa " + state["mfa"]
                else:
                    av[b"6"] = b"ACK" if request == b"INFO" or password == b"bobpw" else b"NAK"
                sock.sendto(b"".join(b"%s %s\n" % item for item in av.items()), addr)

        thread = threading.Thread(target=serve, daemon=True)
        thread.start()
        self.addCleanup(sock.close)
        self.addCleanup(thread.join)
        self.addCleanup(stop.set)
        return sock.getsockname()[1]

    def test_only_an_ack_permits(self):
        state = {"requests": []}
        d = self.start_daemon(MARKED_DEVICES + f"""
	mavis module = remote {{
		server {{ address = 127.0.0.1 port = {self.peer(state)} }}
		timeout = 1
		tries = 1
	}}
	acl not-marked-carol {{
		if (user == carol && device == marked-dev) deny
		if (user == carol && device == marked-nas) deny
		permit
	}}
	mavis user filter = not-marked-carol
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	mavis mfa = yes
	user alice {{
		password login = clear alicepw
		password pap = login
	}}
	user carol {{
		password login = clear carolpw
		password pap = login
	}}
	ruleset {{ rule {{ script {{ permit }} }} }}
""" + RESULT_LOG, udp=True)
        for answer, ok, log in self.ANSWERS:
            state["mfa"] = answer
            for user, password in (("alice", "alicepw"), ("bob", "bobpw")):
                for kind in self.KINDS:
                    with self.subTest(answer=answer, user=user, kind=kind):
                        before = len(state["requests"])
                        self.assertLogin(d, kind, user, password, ok, log)
                        self.assertEqual([r for r in state["requests"][before:] if r[0] == "MFA"], [("MFA", user)])
        state["mfa"] = b"ACK"
        for marked, ok, log in ((False, True, "permit succeeded [mfa ACK]"), (True, False, "deny failed")):
            for kind in self.KINDS:
                with self.subTest(user="carol", marked=marked, kind=kind):
                    before = len(state["requests"])
                    self.assertLogin(d, kind, "carol", "carolpw", ok, log, marked=marked)
                    self.assertEqual(state["requests"][before:], [] if marked else [("MFA", "carol")])


@needs_loopback_net
class SecondFactorWithoutABackend(LoginsWithTheSecondFactor, DaemonTestCase):
    """MFA without a MAVIS module: the login fails and the log says so; without MFA the same login passes."""

    CONFIG = MARKED_DEVICES + """
	mavis mfa acl = marked
	user alice {
		password login = clear alicepw
		password pap = login
	}
	ruleset { rule { script { permit } } }
""" + RESULT_LOG
    UDP = True

    def test_no_module(self):
        for marked, ok, log in ((False, True, "permit succeeded"), (True, False, "deny failed")):
            for kind in self.KINDS:
                with self.subTest(marked=marked, kind=kind):
                    self.assertLogin(self.daemon, kind, "alice", "alicepw", ok, log, marked=marked)


if __name__ == "__main__":
    unittest.main()

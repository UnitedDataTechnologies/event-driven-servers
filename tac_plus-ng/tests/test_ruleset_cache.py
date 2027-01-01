"""The ruleset result cache of a connection: a request gets the cached result only if the rules give it the same result.

Each test sends two requests on one connection. The requests differ only in one field, and a rule on
that field gives them different results. The second request must not get the cached result of the first.
The action tests send one request twice: the second request must get the effects of the rule, too.
"""

import struct
import time
import unittest

from tactest import DaemonTestCase, Stub, features, needs_loopback_net
from tactest.tacacs import ACCT_FLAG_STOP, AUTHEN_SVC_LOGIN, AUTHEN_SVC_PPP, AUTHEN_TYPE_ASCII, AUTHEN_TYPE_PAP
from test_policy import HeldDnsServer
from test_radius import DICTIONARY, NAS, SECRET
from test_radius_callcheck import MAC, call_check

AUTHEN_CHPASS = 2
AUTHEN_METH_LOCAL = 5
AUTHEN_METH_TACACSPLUS = 6
NAS_IP_ADDRESS = 4
CALLED_STATION_ID = 30
NAS_PORT_TYPE = 61

TACACS = """
	device lab {
		address = 127.0.0.10
		key = tactest
		single-connection = yes
	}
	user alice { password login = clear pw }
	user bob { password pap = permit }
	user carol {
		password login = clear pw
		mfa = yes
	}
	profile ok { script { %(profile)s } }
	ruleset {
		rule { script { %(script)s } }
	}
"""

RADIUS = f"""
	include = "{DICTIONARY}"
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
	}}
	device other {{
		address = 192.0.2.50
		tag = far
	}}
	user alice {{
		password login = clear pw
		password pap = login
	}}
	profile ok {{ script {{ permit }} }}
	ruleset {{
		rule {{ script {{ %s }} }}
	}}
"""


def permit_if(condition):
    """A rule that permits with profile "ok" if the condition holds, else denies."""
    return "if (%s) { profile = ok permit } deny" % condition


@needs_loopback_net
class TacacsField(DaemonTestCase):
    """TACACS+ requests on one single-connection connection."""

    CONFIG = None

    def connection(self, script, profile="permit", top="", **kw):
        self.d = self.start_daemon(top + TACACS % dict(script=script, profile=profile), **kw)
        c = self.connect(source="127.0.0.10", daemon=self.d)
        c.single_connect = True
        return c

    def author(self, c, args=("service=shell", "cmd="), **kw):
        return c.author("alice", list(args), **kw).status_name

    def test_same_request_uses_the_cache(self):
        """The key holds the fields that a rule can test, and the second request with the same fields finds it."""
        c = self.connection(permit_if("service == shell && priv-lvl == 1"), debug=512)
        for _ in range(2):
            self.assertEqual(self.author(c), "PASS_ADD")
        with open(self.d.stderr_path, errors="replace") as f:
            self.assertEqual(f.read().count("cached: permit (profile: ok)"), 1)

    def test_rule_name(self):
        """A cache hit gives the profile acl the name of the rule, as the ruleset did."""
        policy = TACACS.replace("rule {", "rule staff {").replace(
            "profile ok {", 'profile ok { acl { if ("$${rule}" == staff) permit deny }')
        d = self.start_daemon(policy % dict(script="profile = ok permit", profile="permit"), debug=512)
        c = self.connect(source="127.0.0.10", daemon=d)
        c.single_connect = True
        for _ in range(2):
            self.assertEqual(self.author(c), "PASS_ADD")
        with open(d.stderr_path, errors="replace") as f:
            self.assertEqual(f.read().count("cached: permit (profile: ok)"), 1)

    def test_malformed_answer_of_an_earlier_attempt(self):
        """A malformed backend answer ends its session; a later session on the connection with a good answer passes.

        "password max-attempts = 2": the session ends at the malformed answer, without a second prompt.
        """
        d = self.start_daemon(Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis
	mavis cache timeout = 60
	password max-attempts = 2
	acl any-user { permit }
	mavis user filter = any-user
""" + TACACS.replace("user alice { password login = clear pw }", "")
            % dict(script=permit_if("user == alice"), profile="permit"))
        stub = Stub(d)
        c = self.connect(source="127.0.0.10", daemon=d)
        c.single_connect = True
        s = c.session()
        stub.set(users={"alice": {"password": "pw", "memberof": '"cn=staff,dc=example" "cn=x,dc=example"'}})
        self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII).status_name, "GETPASS")
        self.assertEqual(s.cont("pw").status_name, "FAIL")
        stub.set(users={"alice": {"password": "pw2"}})
        s = c.session()
        self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII).status_name, "GETPASS")
        self.assertEqual(s.cont("pw2").status_name, "PASS")

    def test_malformed_answer_after_a_cached_permit(self):
        """A session with a malformed backend answer after a cached permit ends with FAIL, without the MOTD of the permit."""
        d = self.start_daemon(Stub.module(childs=(1, 1)) + """
	login backend = mavis
	password max-attempts = 2
	acl any-user { permit }
	mavis user filter = any-user
""" + TACACS.replace("user alice { password login = clear pw }", "user alice { password login = mavis }")
            % dict(script='if (user == alice) { motd banner = "welcome" profile = ok permit } deny', profile="permit"))
        stub = Stub(d)
        c = self.connect(source="127.0.0.10", daemon=d)
        c.single_connect = True
        stub.set(users={"alice": {"password": "pw"}})
        r = c.ascii_login("alice", "pw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "welcome"))
        s = c.session()
        stub.set(users={"alice": {"password": "pw", "memberof": '"cn=staff,dc=example" "cn=x,dc=example"'}})
        self.assertEqual(s.start(user="alice", authen_type=AUTHEN_TYPE_ASCII).status_name, "GETPASS")
        r = s.cont("pw")
        self.assertEqual(r.status_name, "FAIL")
        self.assertNotIn("welcome", r.server_msg)

    def test_authen_action(self):
        """A password change with the same password: the rule denies it after the login."""
        c = self.connection(permit_if("authen-action == login"), top=Stub.module() + "\tlogin backend = mavis chpass\n")
        self.assertEqual(c.ascii_login("alice", "pw").status_name, "PASS")
        s = c.session()
        first = s.start(user="alice", action=AUTHEN_CHPASS, authen_type=AUTHEN_TYPE_ASCII)
        self.assertEqual(s.dialog(first, {"GETDATA": ["pw"], "GETPASS": ["pw", "pw"]}).status_name, "FAIL")

    def test_authen_type(self):
        c = self.connection(permit_if("authen-type == ascii"))
        self.assertEqual(self.author(c, authen_type=AUTHEN_TYPE_ASCII), "PASS_ADD")
        self.assertEqual(self.author(c, authen_type=AUTHEN_TYPE_PAP), "FAIL")

    def test_authen_service(self):
        c = self.connection(permit_if("authen-service == login"))
        self.assertEqual(self.author(c, service=AUTHEN_SVC_LOGIN), "PASS_ADD")
        self.assertEqual(self.author(c, service=AUTHEN_SVC_PPP), "FAIL")

    def test_authen_method(self):
        c = self.connection(permit_if('authen-method == "tacacs+"'))
        self.assertEqual(self.author(c, authen_method=AUTHEN_METH_TACACSPLUS), "PASS_ADD")
        self.assertEqual(self.author(c, authen_method=AUTHEN_METH_LOCAL), "FAIL")

    def test_priv_lvl(self):
        c = self.connection(permit_if("priv-lvl == 1"))
        self.assertEqual(self.author(c, priv_lvl=1), "PASS_ADD")
        self.assertEqual(self.author(c, priv_lvl=15), "FAIL")

    def test_service(self):
        c = self.connection(permit_if("service == shell"))
        self.assertEqual(self.author(c, ["service=shell"]), "PASS_ADD")
        self.assertEqual(self.author(c, ["service=ppp"]), "FAIL")

    def test_protocol(self):
        c = self.connection(permit_if("protocol == ip"))
        self.assertEqual(self.author(c, ["service=ppp", "protocol=ip"]), "PASS_ADD")
        self.assertEqual(self.author(c, ["service=ppp", "protocol=ipv6"]), "FAIL")

    def test_type(self):
        """An authentication and an authorization also differ in authen-action and authen-method."""
        c = self.connection(permit_if("type == authen"))
        self.assertEqual(c.ascii_login("alice", "pw").status_name, "PASS")
        self.assertEqual(self.author(c), "FAIL")

    def test_cmd(self):
        c = self.connection(permit_if('cmd == "show version"'))
        self.assertEqual(self.author(c, ["service=shell", "cmd=show", "cmd-arg=version"]), "PASS_ADD")
        self.assertEqual(self.author(c, ["service=shell", "cmd=show", "cmd-arg=clock"]), "FAIL")

    def test_arg(self):
        c = self.connection(permit_if("arg[addr] == 10.0.0.1"))
        self.assertEqual(self.author(c, ["service=ppp", "protocol=ip", "addr*10.0.0.1"]), "PASS_REPL")
        self.assertEqual(self.author(c, ["service=ppp", "protocol=ip", "addr*10.0.0.2"]), "FAIL")

    def test_log_format_string(self):
        c = self.connection(permit_if('"$${cmd}" == "show version"'))
        self.assertEqual(self.author(c, ["service=shell", "cmd=show", "cmd-arg=version"]), "PASS_ADD")
        self.assertEqual(self.author(c, ["service=shell", "cmd=show", "cmd-arg=clock"]), "FAIL")

    def test_password(self):
        c = self.connection(permit_if("password == pw1"))
        self.assertEqual(c.pap("bob", "pw1").status_name, "PASS")
        self.assertEqual(c.pap("bob", "pw2").status_name, "FAIL")

    def test_context(self):
        """The profile sets the context of the first request; the rule denies the second, the same request."""
        c = self.connection("if (context == admin) deny profile = ok permit", profile="context = admin permit")
        self.assertEqual(self.author(c), "PASS_ADD")
        self.assertEqual(self.author(c), "FAIL")

    def test_message_action(self):
        """The rule gives a message; a cache hit has no message."""
        c = self.connection('message = "use another device" deny')
        for _ in range(2):
            r = c.author("alice", ["service=shell", "cmd="])
            self.assertEqual((r.status_name, r.server_msg), ("FAIL", "use another device"))

    def test_rewrite_action(self):
        """The rule rewrites the user name for the profile script; a cache hit does not rewrite it."""
        c = self.connection("rewrite user = to-bob profile = ok permit", profile="if (user == bob) permit deny",
                            top="\trewrite to-bob { rewrite /^alice$$/ bob }\n")
        for _ in range(2):
            self.assertEqual(self.author(c), "PASS_ADD")

    def test_label_action(self):
        """The rule sets a label for the profile script; a cache hit does not set it."""
        c = self.connection("label = staff profile = ok permit", profile='if ("$${label}" == staff) permit deny')
        for _ in range(2):
            self.assertEqual(self.author(c), "PASS_ADD")

    def test_rewrite_without_a_match(self):
        """A rewrite without a match sets user.original for the profile script; a cache hit sets it, too."""
        c = self.connection("rewrite user = no-match profile = ok permit", profile="if (user.original == alice) permit deny",
                            top="\trewrite no-match { rewrite /^nomatch$$/ x }\n")
        for i in range(2):
            with self.subTest(request=i):
                self.assertEqual(self.author(c), "PASS_ADD")

    def test_custom_actions(self):
        """The rule sets a custom attribute for the MFA request; a cache hit sets it, too."""
        for i in range(4):
            with self.subTest(custom=i):
                d = self.start_daemon(Stub.module(childs=(1, 1)) + TACACS % dict(
                    script="custom_%d = blue profile = ok permit" % i, profile="permit") + """
	acl on-lab { if (device == lab) permit }
	mavis mfa acl = on-lab
""")
                stub = Stub(d)
                stub.set(result={"MFA": "ACK"})
                c = self.connect(source="127.0.0.10", daemon=d)
                c.single_connect = True
                for _ in range(2):
                    self.assertEqual(c.ascii_login("carol", "pw").status_name, "PASS")
                self.assertEqual([e["custom"][i] for e in stub.requests("MFA")], ["blue", "blue"])

    def test_context_action(self):
        """The rule sets the context; the end of the shell clears it, and a cache hit does not set it again."""
        c = self.connection("context = admin profile = ok permit", profile="if (context == admin) permit deny")
        self.assertEqual(self.author(c), "PASS_ADD")
        self.assertEqual(c.acct("alice", ["task_id=1", "service=shell"], flags=ACCT_FLAG_STOP).status_name, "SUCCESS")
        self.assertEqual(self.author(c), "PASS_ADD")

    def test_device_motd(self):
        """The device script selects the MOTD from the context; the cache keeps only a MOTD of the ruleset."""
        policy = TACACS.replace("single-connection = yes", """single-connection = yes
		script { if (context == late) { motd banner = "late" } else { motd banner = "early" } }""")
        d = self.start_daemon(policy % dict(script="if (type == author) { context = late } profile = ok permit",
                                            profile="permit"))
        c = self.connect(source="127.0.0.10", daemon=d)
        c.single_connect = True
        r = c.ascii_login("alice", "pw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "early"))
        self.assertEqual(self.author(c), "PASS_ADD")
        r = c.ascii_login("alice", "pw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "late"))

    def test_time(self):
        """Two time ranges, one on each side of a minute boundary: each matches only on its side of it."""
        after, before = ["service=shell", "cmd=after"], ["service=shell", "cmd=before"]
        condition = '(time == next-minute && cmd == "after") || (time == earlier && cmd == "before")'
        for _ in range(3):
            # the first minute that starts 6 s or more from now: 4 s to start the daemon, 2 s for the first requests
            start = (int(time.time() + 6) // 60 + 1) * 60
            minute = time.gmtime(start).tm_min
            # "earlier" has the two minutes before start: the first requests come in one of them
            top = '\ttime zone = UTC\n\ttime next-minute { "%d * * * *" }\n\ttime earlier { "%d,%d * * * *" }\n' % (
                minute, (minute - 2) % 60, (minute - 1) % 60)
            c = self.connection(permit_if(condition), top=top)
            # the daemon can take more than 20 s to start: then the try takes the next minute
            if time.time() < start - 2:
                first = (self.author(c, after), self.author(c, before))
                # a reply after the start of the minute does not show the answers before it: try the next minute
                if time.time() < start:
                    break
        else:
            self.fail("no first replies before the minute of its configuration")
        self.assertEqual(first, ("FAIL", "PASS_ADD"))
        # eval_timespec() keeps its result until the second 1 of the next minute
        while time.time() < start + 1:
            time.sleep(max(0.0, min(1.0, start + 1 - time.time())))
        self.assertEqual((self.author(c, after), self.author(c, before)), ("PASS_ADD", "FAIL"))

    def dns_connection(self, condition, name, lookup):
        """The DNS server answers the reverse lookups only after the test released them; the requests wait 1 s.

        lookup: "client" or "device", the one reverse lookup of the daemon.
        """
        server = HeldDnsServer(name)
        self.addCleanup(server.close)
        c = self.connection(permit_if(condition), top="""
	dns servers = "127.0.0.1:%d"
	dns reverse-lookup %s = yes
	dns timeout = 1
""" % (server.addr[1], lookup))
        return c, server

    @unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
    def test_nac_name(self):
        """The first request has no name for the client; the second one has it.

        A request whose lookup timed out keeps the client without a name for 10 s (cleanup_session()).
        """
        c, server = self.dns_connection("nac-name == client.example", "client.example", "client")
        self.assertEqual(self.author(c, rem_addr="192.0.2.7"), "FAIL")
        retry = time.monotonic() + 11.5
        server.release("7.2.0.192.in-addr.arpa")
        time.sleep(max(0.0, retry - time.monotonic()))
        self.assertEqual(self.author(c, rem_addr="192.0.2.7"), "PASS_ADD")

    def check_client(self, condition):
        """The same client text uses the cache; another client text gets the result of the rule."""
        c = self.connection(permit_if(condition), debug=512)
        self.assertEqual(self.author(c, rem_addr="tty7"), "PASS_ADD")
        self.assertEqual(self.author(c, rem_addr="tty7"), "PASS_ADD")
        self.assertEqual(self.author(c, rem_addr="tty8"), "FAIL")
        with open(self.d.stderr_path, errors="replace") as f:
            self.assertEqual(f.read().count("cached: permit (profile: ok)"), 1)

    def test_client_text(self):
        self.check_client('client == "tty7"')

    def test_client_regex(self):
        self.check_client("client =~ /^tty7$$/")

    @unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
    def test_device_dns_name(self):
        """The first request has no name for the device; the second one has it."""
        c, server = self.dns_connection("device.dnsname == nas.example", "nas.example", "device")
        self.assertEqual(self.author(c), "FAIL")
        server.release("10.0.0.127.in-addr.arpa")
        self.assertEqual(self.author(c), "PASS_ADD")


@needs_loopback_net
class RadiusField(DaemonTestCase):
    """RADIUS/TCP requests from the NAS address on one connection."""

    CONFIG = None

    def client(self, script):
        d = self.start_daemon(RADIUS % script)
        return self.radius(SECRET, daemon=d, source=NAS, tcp=True)

    def access(self, client, attributes=()):
        return client.access_request("alice", "pw", attributes=attributes, message_authenticator=True).code_name

    def test_device_name(self):
        """NAS-IP-Address selects the device of the request."""
        client = self.client("if (device.name == other) deny profile = ok permit")
        self.assertEqual(self.access(client), "Access-Accept")
        self.assertEqual(self.access(client, [(NAS_IP_ADDRESS, bytes([192, 0, 2, 50]))]), "Access-Reject")

    def test_device_tag(self):
        client = self.client("if (device.tag == far) deny profile = ok permit")
        self.assertEqual(self.access(client), "Access-Accept")
        self.assertEqual(self.access(client, [(NAS_IP_ADDRESS, bytes([192, 0, 2, 50]))]), "Access-Reject")

    def test_string_attribute(self):
        client = self.client(permit_if("radius[Called-Station-Id] == aa"))
        self.assertEqual(self.access(client, [(CALLED_STATION_ID, "aa")]), "Access-Accept")
        self.assertEqual(self.access(client, [(CALLED_STATION_ID, "bb")]), "Access-Reject")

    def test_integer_attribute(self):
        client = self.client(permit_if("radius[NAS-Port-Type] == 15"))
        self.assertEqual(self.access(client, [(NAS_PORT_TYPE, struct.pack("!I", 15))]), "Access-Accept")
        self.assertEqual(self.access(client, [(NAS_PORT_TYPE, struct.pack("!I", 19))]), "Access-Reject")


@needs_loopback_net
class CallCheckRewrite(DaemonTestCase):
    """MAB requests from one MAC with one User-Name on one RADIUS/TCP connection."""

    CONFIG = None

    def test_device_rewrite_flag(self):
        """A device script rewrite of the first request stops the ruleset rewrite; the second request has none."""
        d = self.start_daemon(f"""
	include = "{DICTIONARY}"
	rewrite same {{ rewrite /^112233445566$$/ 112233445566 }}
	rewrite other {{ rewrite /^112233445566$$/ x }}
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
		script {{ if (radius[Called-Station-Id] == mark) rewrite user = same }}
	}}
	endpoint {MAC} {{ }}
	profile ok {{ script {{ permit }} }}
	ruleset {{
		rule {{ script {{ rewrite user = other if (user == x) deny profile = ok permit }} }}
	}}
""")
        client = self.radius(SECRET, daemon=d, source=NAS, tcp=True)
        r = client.access_request("allowed", "allowed", attributes=[(6, struct.pack("!I", 10)), (31, MAC),
                                                                    (CALLED_STATION_ID, "mark")],
                                  message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        r = call_check(client, "allowed", "allowed", MAC)
        self.assertEqual(r.code_name, "Access-Reject", r)


    def test_rewrite_to_the_user_name_of_the_request(self):
        """The rule rewrites the MAC to the User-Name of the request, so the rewrite flag stays off."""
        d = self.start_daemon(f"""
	include = "{DICTIONARY}"
	rewrite to-name {{ rewrite /^112233445566$$/ allowed }}
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
	}}
	endpoint {MAC} {{ }}
	profile ok {{ script {{ if (user == allowed) permit deny }} }}
	ruleset {{
		rule {{ script {{ rewrite user = to-name profile = ok permit }} }}
	}}
""")
        client = self.radius(SECRET, daemon=d, source=NAS, tcp=True)
        for i in range(2):
            with self.subTest(request=i):
                r = call_check(client, "allowed", "allowed", MAC)
                self.assertEqual(r.code_name, "Access-Accept", r)

    def test_rewrite_to_the_same_name(self):
        """The rule rewrites the MAC to itself; that sets the rewrite flag, which stops the rewrite of the profile."""
        d = self.start_daemon(f"""
	include = "{DICTIONARY}"
	rewrite same {{ rewrite /^112233445566$$/ 112233445566 }}
	rewrite other {{ rewrite /^112233445566$$/ x }}
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
	}}
	endpoint {MAC} {{ }}
	profile ok {{ script {{ rewrite user = other if (user == x) deny permit }} }}
	ruleset {{
		rule {{ script {{ rewrite user = same profile = ok permit }} }}
	}}
""")
        client = self.radius(SECRET, daemon=d, source=NAS, tcp=True)
        for i in range(2):
            with self.subTest(request=i):
                r = call_check(client, "allowed", "allowed", MAC)
                self.assertEqual(r.code_name, "Access-Accept", r)

if __name__ == "__main__":
    unittest.main()

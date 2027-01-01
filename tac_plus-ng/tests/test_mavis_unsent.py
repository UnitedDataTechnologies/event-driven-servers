"""A MAVIS request that gets no answer: the daemon goes on without one.

mavis_send() gives MAVIS_IGNORE when the module does not send the request:
a "remote" module without a server, or a sendto() that fails (a broadcast
address without SO_BROADCAST). mavis_lookup(), mavis_ctx_lookup() and
mavis_dacl_lookup() then waited for an answer that never came: the login
got no reply and no log line, the connection from a device with
"mavis backend = yes" got no reply either. Now a login goes on as for a
module that passes the request on.

A request that is sent and gets no answer in time (MAVIS_TIMEOUT) gives
the same results, with one difference: a password in the MAVIS cache
decides a login whose AUTH request times out. A user lookup without an
answer does not count as "user not found" ("permit if-authenticated",
the enable password of the device), and a host lookup without an answer
refuses the connection.
"""

import socket
import ssl

from tactest import Closed, DaemonTestCase, needs_loopback_net
from test_radius import DACLS, DICTIONARY, NAS, POLICY, SECRET, DaclName
from test_tls import TLS_REALM, TlsTestCase

# the two causes, as "mavis module" blocks
NO_SERVER = """
	mavis module = remote {
		timeout = 1
		tries = 1
	}
"""
# a request that is sent after all gets no answer before the client gives up (5 s)
SENDTO_FAILS = """
	mavis module = remote {
		server { address = 255.255.255.255 port = 9 }
		timeout = 30
		tries = 1
	}
"""
# a cache entry, and "user not found", from answers of the module script; see CachedUser
CACHE_NAC = "10.1.1.1"
NOT_FOUND_NAC = "10.2.2.2"
HOST_DEVICE = "127.0.0.7"
# devices that decide for a user that the backend does not know
AUTHZ_DEVICE = "127.0.0.71"
AUTHZ_FALLBACK_DEVICE = "127.0.0.72"
ENABLE_DEVICE = "127.0.0.73"


class SilentServer:
    """A "remote" module whose server gets each request and never answers; DaemonTestCase mixin."""

    @classmethod
    def silent_module(cls, script=""):
        """The "mavis module" block; the requests wait in the socket for requests()."""
        cls.silent = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        cls.silent.bind(("127.0.0.1", 0))
        cls.addClassCleanup(cls.silent.close)
        return f"""
	mavis module = remote {{
{script}		server {{ address = 127.0.0.1 port = {cls.silent.getsockname()[1]} }}
		timeout = 1
		tries = 1
	}}
"""

    def setUp(self):
        super().setUp()
        self.requests()

    def requests(self):
        """The requests that the server got since the last call, as {attribute number: value}."""
        got = []
        while True:
            try:
                data = self.silent.recv(65536, socket.MSG_DONTWAIT)
            except BlockingIOError:
                return got
            got.append(dict(line.split(" ", 1) for line in data.decode().split("\n") if " " in line))

    def assertAsked(self, *expected):
        """The server got these requests, as (TACTYPE, USER), and no others."""
        self.assertEqual([(r.get("49"), r.get("4")) for r in self.requests()], list(expected))


def config(module, rule="permit"):
    """The policy around a "mavis module" block."""
    return module + f"""
	include = "{DICTIONARY}"
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
	}}
	device host-lookup {{
		address = {HOST_DEVICE}
		key = tactest
		mavis backend = yes
	}}
	device authz {{
		address = {AUTHZ_DEVICE}
		key = tactest
		permit if-authenticated = yes
	}}
	device authz-fallback {{
		address = {AUTHZ_FALLBACK_DEVICE}
		key = tactest
		permit if-authenticated = yes
		authentication fallback = permit
	}}
	device enable {{
		address = {ENABLE_DEVICE}
		key = tactest
		enable 15 = clear devicepw
	}}
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	user alice {{
		password login = clear alicepw
		password pap = login
		mfa = yes
	}}
	user carol {{
		password login = clear carolpw
		password pap = login
	}}
	log result {{
		destination = "$tmp/result.log"
		authentication format = "$${{user}} $${{result}}"
		authorization format = "$${{user}} $${{result}}"
		radius.access format = "$${{user}} $${{result}}"
	}}
	log connection {{
		destination = "$tmp/connection.log"
		connection format = "$${{msgid}} $${{hint}}"
	}}
	connection log = connection
	authentication log = result
	authorization log = result
	radius.access log = result
	profile shell {{ script {{ if (service == shell) permit }} }}
	# a placeholder user name of enable requests, like the names of the default enable user acl
	acl placeholder {{ if (user =~ ^demo$$) permit deny }}
	enable user acl = placeholder
	ruleset {{ rule {{ script {{ {rule} }} }} }}
"""


@needs_loopback_net
class EnableUserAclLabel(DaemonTestCase):
    """do_enable() evaluates "enable user acl" before the device script only: a label of the script stays."""

    CONFIG = f"""
	device enable {{
		address = {ENABLE_DEVICE}
		key = tactest
		enable 15 = clear devicepw
		script {{ label = restricted }}
	}}
	acl placeholder {{ label = normal if (user =~ ^demo$$) permit deny }}
	enable user acl = placeholder
	ruleset {{ rule {{ script {{ if ("$${{label}}" == restricted) deny permit }} }} }}
"""

    def test_label_of_the_device_script(self):
        r = self.connect(source=ENABLE_DEVICE).enable("devicepw", user="bob")
        self.assertEqual(r.statuses, ["GETPASS", "FAIL"], r)


class UnsentRequests:
    """Logins that need a MAVIS request that gets no answer; DaemonTestCase mixin."""

    UDP = True

    def assertAsked(self, *expected):
        """A module without a server: no request goes out; see SilentServer."""

    def logged(self, offset, user, result=None):
        """The login has a log line, with the result if one is given."""
        self.daemon.wait_log("result", f"{user} {result}\n" if result else f"{user} ", offset=offset)

    def test_local_user(self):
        """carol has a local password: her login needs no MAVIS request and passes."""
        offset = self.daemon.log_end("result")
        self.assertEqual(self.connect().pap("carol", "carolpw").status_name, "PASS")
        self.logged(offset, "carol", "permit")

    def test_auth(self):
        """bob is a user of the backend: TACACS+ PAP and ASCII login send AUTH."""
        for kind in ("pap", "ascii_login"):
            with self.subTest(kind=kind):
                offset = self.daemon.log_end("result")
                self.assertEqual(getattr(self.connect(), kind)("bob", "bobpw").status_name, "FAIL")
                self.logged(offset, "bob", "deny")

    @needs_loopback_net
    def test_radius_auth(self):
        offset = self.daemon.log_end("result")
        r = self.radius(SECRET, source=NAS).access_request("bob", "bobpw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.logged(offset, "bob", "deny")

    def test_info(self):
        """Authorization for a user of the backend sends INFO."""
        offset = self.daemon.log_end("result")
        self.assertEqual(self.connect().author("bob", ["service=shell", "cmd="]).status_name, "FAIL")
        self.logged(offset, "bob", "deny")

    @needs_loopback_net
    def test_info_permit_if_authenticated(self):
        """"permit if-authenticated" is for a user that the backend does not know, not for a lookup without an answer."""
        for source in (AUTHZ_DEVICE, AUTHZ_FALLBACK_DEVICE):
            with self.subTest(source=source):
                offset = self.daemon.log_end("result")
                self.assertEqual(self.connect(source=source).author("bob", ["service=shell", "cmd="]).status_name, "FAIL")
                self.logged(offset, "bob", "deny")
                self.assertAsked(("INFO", "bob"))

    @needs_loopback_net
    def test_enable_with_the_device_password(self):
        """The enable password of the device is for a user that the backend does not know."""
        offset = self.daemon.log_end("result")
        self.assertEqual(self.connect(source=ENABLE_DEVICE).enable("devicepw", user="bob").status_name, "FAIL")
        self.logged(offset, "bob", "deny")
        self.assertAsked(("INFO", "bob"))

    @needs_loopback_net
    def test_enable_without_a_user_name(self):
        """Without a user name, or with a placeholder name, there is no user to find: the enable password of the device decides."""
        for user in ("", "demo"):
            for password, status in (("devicepw", "PASS"), ("wrong", "FAIL")):
                with self.subTest(user=user, password=password):
                    r = self.connect(source=ENABLE_DEVICE).enable(password, user=user)
                    self.assertEqual(r.statuses, ["GETPASS", status], r)
        self.assertAsked(("INFO", ""), ("INFO", ""), ("INFO", "demo"), ("INFO", "demo"))

    @needs_loopback_net
    def test_mfa(self):
        """alice has a local password and MFA: the MFA request gets no answer."""
        for kind in ("pap", "ascii_login", "radius"):
            with self.subTest(kind=kind):
                offset = self.daemon.log_end("result")
                if kind == "radius":
                    r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw", message_authenticator=True)
                    self.assertEqual(r.code_name, "Access-Reject", r)
                else:
                    self.assertEqual(getattr(self.connect(), kind)("alice", "alicepw").status_name, "FAIL")
                # the result of a missing MFA answer: see test_mfa.py
                self.logged(offset, "alice")

    @needs_loopback_net
    def test_host_lookup(self):
        """A device with "mavis backend = yes": a host lookup without an answer refuses the connection."""
        offset = self.daemon.log_end("connection")
        self.assertRejected(source=HOST_DEVICE)
        self.daemon.wait_log("connection", "CONN-REJECT by MAVIS backend\n", offset=offset)
        self.assertAsked(("HOST", HOST_DEVICE))


class NoServer(UnsentRequests, DaemonTestCase):
    CONFIG = config(NO_SERVER)


class SendtoFails(UnsentRequests, DaemonTestCase):
    CONFIG = config(SENDTO_FAILS)


class NoAnswer(SilentServer, UnsentRequests, DaemonTestCase):
    """The module sends each request and gets no answer: MAVIS_TIMEOUT."""

    @classmethod
    def setUpClass(cls):
        cls.CONFIG = config(cls.silent_module())
        super().setUpClass()


class CachedUser(SilentServer, DaemonTestCase):
    """A user in the MAVIS cache needs no lookup: authorization and the device enable password go on as for a known user."""

    UDP = True

    @classmethod
    def setUpClass(cls):
        # the script answers INFO from CACHE_NAC at once (the cache gets the user), and "not found" from NOT_FOUND_NAC
        script = f"""		script in {{
			if ($$TACTYPE == INFO && $$IPADDR == "{CACHE_NAC}") {{
				set $$RESULT = ACK
				return
			}}
			if ($$TACTYPE == INFO && $$IPADDR == "{NOT_FOUND_NAC}") {{
				set $$RESULT = NFD
				return
			}}
		}}
"""
        cls.CONFIG = config(cls.silent_module(script), "profile = shell permit") + "\tmavis cache timeout = 60\n"
        super().setUpClass()

    @needs_loopback_net
    def test_user_not_found(self):
        """The control: "permit if-authenticated" permits a user that the backend does not know."""
        for source, status in ((AUTHZ_DEVICE, "PASS_ADD"), (AUTHZ_FALLBACK_DEVICE, "PASS_ADD"), ("127.0.0.1", "FAIL")):
            with self.subTest(source=source):
                r = self.connect(source=source).author("gina", ["service=shell", "cmd="], rem_addr=NOT_FOUND_NAC)
                self.assertEqual(r.status_name, status)
        self.assertAsked()

    @needs_loopback_net
    def test_permit_if_authenticated(self):
        for source in (AUTHZ_DEVICE, AUTHZ_FALLBACK_DEVICE):
            with self.subTest(source=source):
                self.assertEqual(self.connect(source=source).author("dave", ["service=shell", "cmd="], rem_addr=CACHE_NAC).status_name,
                                 "PASS_ADD")
                # from the cache: the lookup without an answer would deny
                self.assertEqual(self.connect(source=source).author("dave", ["service=shell", "cmd="]).status_name, "PASS_ADD")
                self.assertEqual(self.connect(source=source).author("erin", ["service=shell", "cmd="]).status_name, "FAIL")
                self.assertAsked(("INFO", "erin"))

    @needs_loopback_net
    def test_enable_with_the_device_password(self):
        self.assertEqual(self.connect().author("frank", ["service=shell", "cmd="], rem_addr=CACHE_NAC).status_name, "PASS_ADD")
        self.assertEqual(self.connect(source=ENABLE_DEVICE).enable("devicepw", user="frank").status_name, "PASS")
        self.assertEqual(self.connect(source=ENABLE_DEVICE).enable("devicepw", user="erin").status_name, "FAIL")
        self.assertAsked(("INFO", "erin"))


# the script answers AUTH from NAC address 10.1.1.1 at once; the other requests go to the server of the module
CACHED_PASSWORD_SCRIPT = """		script in {
			if ($$TACTYPE == AUTH && $$IPADDR == "10.1.1.1") {
				set $$RESULT = ACK
				return
			}
		}
"""
CACHED_PASSWORD_POLICY = """
	mavis cache timeout = 60
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	ruleset { rule { script { permit } } }
"""


class CachedPassword(DaemonTestCase):
    """A password in the MAVIS cache does not decide a login whose AUTH request is not sent."""

    # the module has no server
    CONFIG = "\tmavis module = remote {\n" + CACHED_PASSWORD_SCRIPT + "\t\ttimeout = 1\n\t\ttries = 1\n\t}\n" + CACHED_PASSWORD_POLICY

    def test_ascii_login_after_pap(self):
        # PAP puts the password of bob in the cache; ASCII login still asks the backend
        self.assertEqual(self.connect().pap("bob", "bobpw", rem_addr="10.1.1.1").status_name, "PASS")
        # the cache answers PAP from another address: the module without a server is not asked
        self.assertEqual(self.connect().pap("bob", "bobpw").status_name, "PASS")
        self.assertEqual(self.connect().ascii_login("bob", "bobpw").status_name, "FAIL")


class CachedPasswordTimeout(SilentServer, DaemonTestCase):
    """A password in the MAVIS cache decides a login whose AUTH request times out (intended, unchanged)."""

    @classmethod
    def setUpClass(cls):
        cls.CONFIG = cls.silent_module(CACHED_PASSWORD_SCRIPT) + CACHED_PASSWORD_POLICY
        super().setUpClass()

    def test_ascii_login_after_pap(self):
        self.assertEqual(self.connect().pap("bob", "bobpw", rem_addr="10.1.1.1").status_name, "PASS")
        self.assertEqual(self.connect().ascii_login("bob", "bobpw").status_name, "PASS")
        self.assertAsked(("AUTH", "bob"))


@needs_loopback_net
class DaclNameUnsent(DaclName, DaemonTestCase):
    """The dACL request cannot go to the backend: the static dACL is used, as without a MAVIS module."""

    CONFIG = NO_SERVER + POLICY + DACLS + "\tuser backend = mavis\n"


@needs_loopback_net
class DaclNameTimeout(SilentServer, DaclName, DaemonTestCase):
    """The dACL request gets no answer in time: the static dACL is used."""

    @classmethod
    def setUpClass(cls):
        cls.CONFIG = cls.silent_module() + POLICY + DACLS + "\tuser backend = mavis\n"
        super().setUpClass()


# the script answers the address lookup (no certificate yet) at once; from PERMITTED also the second lookup
HOST_SCRIPT = """		script in {
			if ($$TACTYPE == HOST && (undef($$CERTSUBJ) || $$USER == "127.0.0.75")) {
				set $$RESULT = ACK
				return
			}
		}
"""
HOST_POLICY = """
	device second-lookup {
		address = 127.0.0.74
		address = 127.0.0.75
		key = tactest
		mavis backend = yes
	}
	log connection {
		destination = "$tmp/connection.log"
		connection format = "$${msgid} $${hint}"
	}
	connection log = connection
	user alice {
		password pap = clear alicepw
	}
	ruleset { rule { script { permit } } }
"""


@needs_loopback_net
class HostLookupAfterAPermit(TlsTestCase):
    """A TLS connection has a second host lookup, with the client certificate: a permit of the first does not apply."""

    LISTEN = {"tls": "tls = yes"}
    # the module has no server: the second lookup of NO_ANSWER is not sent
    BODY = TLS_REALM + "\n\tmavis module = remote {\n" + HOST_SCRIPT + "\t\ttimeout = 1\n\t\ttries = 1\n\t}\n" + HOST_POLICY
    PERMITTED, NO_ANSWER = "127.0.0.75", "127.0.0.74"

    def test_second_lookup_without_an_answer(self):
        self.assertEqual(self.connect_tls(client="nobody", source=self.PERMITTED).pap("alice", "alicepw").status_name,
                         "PASS")
        offset = self.daemon.log_end("connection")
        # the handshake ends, so the address lookup permitted; the daemon refuses after the second lookup
        c = self.connect_tls(client="nobody", source=self.NO_ANSWER)
        with self.assertRaises((Closed, ssl.SSLError, ConnectionError)):
            c.pap("alice", "alicepw")
        self.daemon.wait_log("connection", "CONN-REJECT by MAVIS backend\n", offset=offset)


class HostLookupAfterAPermitTimeout(SilentServer, HostLookupAfterAPermit):
    """The second lookup of NO_ANSWER is sent and gets no answer in time."""

    @classmethod
    def setUpClass(cls):
        cls.BODY = TLS_REALM + cls.silent_module(HOST_SCRIPT) + HOST_POLICY
        super().setUpClass()

    def test_second_lookup_without_an_answer(self):
        super().test_second_lookup_without_an_answer()
        # only the second lookup of NO_ANSWER goes to the server: it has the certificate
        requests = self.requests()
        self.assertEqual([(r.get("49"), r.get("4"), "44" in r) for r in requests], [("HOST", self.NO_ANSWER, True)], requests)

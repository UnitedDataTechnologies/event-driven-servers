"""radmavis-mt and radmavis: daemon A authenticates through external-mt or external against daemon B.

B is a tac_plus-ng that answers RADIUS over UDP, RADIUS/TCP or RADIUS over
TLS. The backend sends an Access-Request with PAP to B and maps the Class
attribute of the Access-Accept to TACMEMBER ("group_attribute=Class").
For the answers B does not give
-- none at all, an Access-Challenge, many Class attributes, a Class
value with a NUL or with "CACS:" -- a RADIUS responder of the test
takes the place of B. All tests run with radmavis (one request at a
time, module "external") as well. A backend built with freeradius-client
runs only the tests of FreeradiusClient.

A backend error opens the fallback of the realm ("authentication
fallback period"): the fallback-only user rescue can log in. As
"authentication fallback = permit" turns an error into a deny for the
user under test, rescue is what tells a failed login from a backend
error.
"""

import functools
import hashlib
import hmac
import os
import re
import select
import shlex
import shutil
import socket
import string
import subprocess
import tempfile
import threading
import unittest

from tactest import LINUX, SOURCE, DaemonTestCase, features, needs_loopback_net, prefix, radius, tls
from tactest.daemon import sanitizer_env
from test_core_files import check_backends, known_limits

RADMAVIS_MT = os.path.join(prefix(), "sbin", "radmavis-mt")
RADMAVIS = os.path.join(prefix(), "sbin", "radmavis")
DICTIONARY = os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")
SECRET = "radsecret"
NAS = "127.0.0.6"
RADCLI_DICTIONARY = "/etc/radcli/dictionary"
ACCESS_ACCEPT = 2
ACCESS_CHALLENGE = 11
CLASS = 25
STATE = 24
PERL = shutil.which("perl")
MAVIS_LIB = os.path.join(prefix(), "lib", "mavis")

# radcli 1.2 and 1.3 send no Message-Authenticator: B must not require it (bug compatibility 32)
SERVER = string.Template("""
	include = "$dictionary"
	device nas {
		address = $nas
		radius.key = $secret
		bug compatibility = 32
	}
	user alice { password login = clear alicepw }
	user bob { password login = clear bobpw }
	user carol { password login = clear carolpw }
	user dan { password login = clear danpw }
	user erin { password login = clear push }
	user frank { password login = clear frankpw }
	user grace { password login = clear gracepw }
	user hank { password login = clear hankpw }
	profile reply {
		script {
			if (user == carol) permit
			if (user == alice) set radius[Class] = "netadmins"
			if (user == erin) set radius[Class] = "netadmins"
			# a quote and a comma, a line break, a backslash at the end: the characters of the TACMEMBER list
			if (user == dan) set radius[Class] = "x\\",\\"netadmins"
			if (user == frank) set radius[Class] = "x\\nnetadmins"
			if (user == grace) set radius[Class] = "Engineering, \\"Lab\\" East"
			if (user == hank) set radius[Class] = "ops\\\\"
			set radius[Reply-Message] = "welcome"
			permit
		}
	}
	ruleset {
		rule { script { profile = reply permit } }
	}
""").substitute(dictionary=DICTIONARY, nas=NAS, secret=SECRET)

# RADIUS over TLS (RFC 6614): the certificate selects the device of B, and the shared secret is "radsec"
SERVER_TLS = """
	tls cert-file = "{server_crt}"
	tls key-file = "{server_key}"
	tls ca-file = "{ca}"
	device certnas.tactest {{ }}
"""

RADIUSCLIENT_CONF = """\
nas-identifier tactest
authserver {server}
acctserver {server}
bindaddr {nas}
dictionary {dictionary}
seqfile {seqfile}
mapfile /dev/null
auth_order radius
login_tries 1
radius_timeout 1
radius_retries 1
serv-type {transport}
"""

# rc_send_server() takes the secret from authserver or the servers file, then uses "radsec" over TLS
RADIUSCLIENT_TLS = """\
servers {servers}
tls-ca-file {ca}
tls-cert-file {cert}
tls-key-file {key}
"""

# freeradius-client refuses the radcli keywords and the radcli dictionary, and requires these keywords
FREERADIUS_CLIENT_CONF = """\
authserver 127.0.0.1:{port}:{secret}
acctserver 127.0.0.1:{port}:{secret}
servers /dev/null
bindaddr {nas}
dictionary {dictionary}
mapfile /dev/null
auth_order radius
login_tries 1
login_timeout 5
radius_timeout 1
radius_retries 1
radius_deadtime 0
nologin /dev/null
issue /dev/null
login_radius /bin/false
login_local /bin/false
"""

FREERADIUS_CLIENT_DICTIONARY = """\
ATTRIBUTE User-Name 1 string
ATTRIBUTE User-Password 2 string
ATTRIBUTE NAS-IP-Address 4 ipaddr
ATTRIBUTE NAS-Port 5 integer
ATTRIBUTE Service-Type 6 integer
ATTRIBUTE Reply-Message 18 string
ATTRIBUTE State 24 string
ATTRIBUTE Class 25 string
VALUE Service-Type Authenticate-Only 8
"""

NETADMINS_MOTD = "Member of netadmins.\n"

# The radcli messages of a failed TLS start (lib/tls.c), through syslog with LOG_PERROR
TLS_START_ERROR = r"error in certificate verification|error in handshake|cannot connect to"
REQUEST = b"0 TACPLUS\n4 alice\n8 alicepw\n49 AUTH\n"

# "mavis module = external-mt { exec = ... }" with radmavis-mt, or "external" with radmavis
MODULE = string.Template("""
	mavis module = $module {
		exec = "$path" "$name" "-c" "$conf" $args
	}
""")

CLIENT = string.Template("""$module
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	authentication fallback = permit
	user rescue {
		fallback-only
		password pap = clear rescuepw
	}
	group netadmins { }
	ruleset {
		rule netadmins {
			script { if (member == netadmins) { motd banner = "Member of netadmins.\\n" permit } }
		}
		rule everyone { script { permit } }
	}
""")

# the first factor is local, the second (TACTYPE MFA) goes to the backend
MFA_CLIENT = string.Template("""$module
	authentication fallback = permit
	user alice {
		password login = clear alicepw
		mfa = yes
	}
	user rescue {
		fallback-only
		password pap = clear rescuepw
	}
	ruleset { rule { script { permit } } }
""")

# local first factor of erin and bob; B accepts the second factor ("push") for erin only
CLIENT_MFA = string.Template("""$module
	user erin {
		password login = clear erinpw
		password pap = clear erinpw
		mfa = yes
	}
	user bob {
		password login = clear bobpw
		password pap = clear bobpw
		mfa = yes
	}
	ruleset { rule { script { permit } } }
""")


# the second factor in the authorization script of A, for erin and bob; the MFA request has no password
AUTHZ_MFA_CLIENT = string.Template("""$module
	user erin { password pap = clear erinpw }
	user bob { password pap = clear bobpw }
	profile mfa { script { if (service == shell) { mfa = yes permit } } }
	ruleset { rule { script { profile = mfa permit } } }
""")


def need_tls():
    if not tls.openssl_available():
        raise unittest.SkipTest("no openssl command to make certificates")
    if "openssl" not in features():
        raise unittest.SkipTest("tac_plus-ng built without OpenSSL: B has no RADIUS over TLS")


@functools.cache
def radcli_version(backend):
    """The radcli version of the backend as a tuple, from the Version line of its usage; None for freeradius-client."""
    usage = subprocess.run([backend], capture_output=True, timeout=30, env=sanitizer_env(), check=False).stderr
    m = re.search(rb"^Version: \S+/(?:radcli (\d+)\.(\d+)\.(\d+)|freeradius-client)$", usage, re.MULTILINE)
    if m is None:
        raise AssertionError(f"no library version in the usage of {backend}: {usage!r}")
    return None if m[1] is None else tuple(int(n) for n in m.groups())


def need_apply_config(backend):
    """Skip unless the backend applies the radcli options of the command line: radcli 1.2.10 has rc_apply_config()."""
    version = radcli_version(backend)
    if version is None or version < (1, 2, 10):
        raise unittest.SkipTest(f"{os.path.basename(backend)} is built without rc_apply_config(): radcli {version}")


def tls_at_first_request(backend):
    """radcli 1.5.2 connects to a TLS server at the first request, not when it reads its configuration."""
    return radcli_version(backend) >= (1, 5, 2)


@functools.cache
def library(backend):
    """The RADIUS client library of the backend, from the Version line of its usage: radcli or freeradius-client."""
    usage = subprocess.run([backend], capture_output=True, timeout=30, env=sanitizer_env(), check=False).stderr
    m = re.search(rb"^Version: \S+/(radcli|freeradius-client)\b", usage, re.MULTILINE)
    if m is None:
        raise AssertionError(f"no library in the usage of {backend}: {usage!r}")
    return m[1].decode()


def exchange(backend, conf, body, options=()):
    """One request to the backend in the legacy protocol, without tac_plus-ng.

    SIGPIPE stays ignored, as in a child of the external module (libmavis_external.c).
    """
    return subprocess.run([backend, "-c", conf, "group_attribute=Class", *options], input=body + b"=\n",
                          capture_output=True, timeout=30, env=sanitizer_env(), check=False, restore_signals=False)


def reply_pairs(p):
    """The AV pairs of a legacy reply, {attribute number: value}; None without a result line."""
    lines = p.stdout.decode(errors="replace").splitlines()
    if not lines or not lines[-1].startswith("="):
        return None
    # radmavis adds a newline to the Reply-Message text of radcli, which ends with one already
    return dict(line.split(" ", 1) for line in lines[:-1] if line)


class Responder:
    """A RADIUS server on a free UDP port that answers every request with reply = (code, attributes).

    reply None: it never answers. requests counts what it got. secret signs the replies.
    """

    def __init__(self, reply=None, secret=SECRET):
        self.reply, self.requests, self.secret = reply, 0, secret
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.sock.bind(("127.0.0.1", 0))
        self.port = self.sock.getsockname()[1]
        self.stop = threading.Event()
        self.thread = threading.Thread(target=self.serve, daemon=True)
        self.thread.start()

    def serve(self):
        while not self.stop.is_set():
            if select.select([self.sock], [], [], 0.1)[0]:
                data, peer = self.sock.recvfrom(4096)
                request = radius.Packet.decode(data)
                self.requests += 1
                if self.reply:
                    code, attributes = self.reply
                    # the Message-Authenticator first, as radcli 1.5 requires (RFC 3579 3.2: over the zero value)
                    attributes = [(radius.MESSAGE_AUTHENTICATOR, bytes(16)), *attributes]
                    raw = radius.Packet(code, request.identifier, request.authenticator, attributes).encode()
                    mac = hmac.new(self.secret.encode(), raw, hashlib.md5).digest()
                    raw = raw[:22] + mac + raw[38:]
                    # Response Authenticator, RFC 2865 3
                    raw = raw[:4] + hashlib.md5(raw + self.secret.encode()).digest() + raw[20:]
                    self.sock.sendto(raw, peer)

    def close(self):
        self.stop.set()
        self.thread.join()
        self.sock.close()


# radcli binds NAS ("bindaddr")
@needs_loopback_net
class RadmavisTestCase(DaemonTestCase):
    """Daemon A per test, with BACKEND in its MAVIS module."""

    CONFIG = None
    BACKEND = RADMAVIS_MT
    LIBRARY = "radcli"

    def setUp(self):
        if library(self.BACKEND) != self.LIBRARY:
            self.skipTest(f"{os.path.basename(self.BACKEND)} is built with {library(self.BACKEND)}")
        super().setUp()

    def tls_ca(self, name="ca"):
        need_tls()
        ca = tls.CA(self.id().split(".")[-1] + "-" + name)
        self.addCleanup(ca.remove)
        return ca

    def start_server(self, transport="udp", check=True):
        """B, the tac_plus-ng that answers RADIUS; with a TLS listener for transport "tls"."""
        body, listen = SERVER, {}
        if transport == "tls":
            self.ca = self.tls_ca()
            body = SERVER_TLS.format(ca=self.ca.cert, server_crt=self.ca.server[0], server_key=self.ca.server[1]) + body
            listen = {"tls": "tls = yes"}
        return self.start_daemon(body, udp=True, listen=listen, name=self.id().split(".")[-1] + "-server",
                                 check=check)

    def radcli_conf(self, port, transport="udp", dictionary=RADCLI_DICTIONARY, trust=None, serv_type=None):
        """trust: the CA whose certificates A accepts from B (radcli "tls-ca-file"), for transport "tls".

        serv_type: the "serv-type" line of the file, if it is not the transport.
        """
        text = RADIUSCLIENT_CONF.format(server=f"127.0.0.1:{port}" + ("" if transport == "tls" else ":" + SECRET),
                                        transport=serv_type or transport, nas=NAS, dictionary=dictionary,
                                        seqfile=self.scratch_file("radius.seq", ""))
        if transport == "tls":
            crt, key = self.ca.issue("certnas", "/CN=certnas.tactest")
            text += RADIUSCLIENT_TLS.format(servers=self.scratch_file("servers", "127.0.0.1 radsec\n"),
                                            ca=(trust or self.ca).cert, cert=crt, key=key)
        return self.scratch_file("radiusclient.conf", text)

    def start_client(self, port, template=CLIENT, dictionary=RADCLI_DICTIONARY, transport="udp", serv_type=None,
                     options=(), coredump=True):
        """Daemon A, with the backend asking the RADIUS server on port.

        options: radcli options for the command line of the backend, "option=value".
        coredump=False: no "coredump directory"; the worker is not dumpable, so the detectors that read it are off.
        """
        conf = self.radcli_conf(port, transport, dictionary, serv_type=serv_type)
        name = os.path.basename(self.BACKEND)
        args = (["group_attribute=Class"] if template in (CLIENT, CLIENT_MFA) else []) + list(options)
        module = MODULE.substitute(module="external-mt" if name == "radmavis-mt" else "external",
                                   path=self.BACKEND, name=name, conf=conf, args=" ".join(f'"{a}"' for a in args))
        if coredump:
            return self.start_daemon(template.substitute(module=module))
        with known_limits(kw := {}):
            return self.start_daemon(template.substitute(module=module), sockets=False, coredump=False, **kw)

    def start_pair(self, check_server=True, dictionary=RADCLI_DICTIONARY, transport="udp", template=CLIENT,
                   serv_type=None, options=()):
        """B first, then A with a radcli configuration that points at B over the transport of the test."""
        server = self.start_server(transport, check_server)
        port = {"udp": server.udp_port, "tcp": server.port, "tls": server.ports.get("tls")}[transport]
        return server, self.start_client(port, template=template, dictionary=dictionary, transport=transport,
                                         serv_type=serv_type, options=options)

    def responder(self, reply=None, secret=SECRET):
        r = Responder(reply, secret)
        self.addCleanup(r.close)
        return r


class FailedLogin:
    """Answers of the RADIUS server that are a failed login, not a backend error that opens the fallback."""

    def test_mfa_timeout_is_a_failed_login(self):
        """No answer to the second factor is a push nobody approved, not a backend error: no fallback."""
        r = self.responder()
        a = self.start_client(r.port, template=MFA_CLIENT)
        with a.connect(timeout=10.0) as c:
            self.assertEqual(c.ascii_login("alice", "alicepw").status_name, "FAIL")
        self.assertGreater(r.requests, 0)
        with a.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")

    def test_access_challenge_is_a_failed_login(self):
        """The backend can't pass a challenge on: an Access-Challenge is a failed login, not a backend error."""
        r = self.responder((ACCESS_CHALLENGE, [(STATE, "otp"), (radius.REPLY_MESSAGE, "Enter OTP")]))
        a = self.start_client(r.port)
        with a.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "FAIL")
        self.assertGreater(r.requests, 0)
        with a.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")

    def test_mfa_challenge_is_a_failed_login(self):
        """An Access-Challenge to the second factor: a failed login, not a backend error."""
        r = self.responder((ACCESS_CHALLENGE, [(STATE, "otp"), (radius.REPLY_MESSAGE, "Enter OTP")]))
        a = self.start_client(r.port, template=MFA_CLIENT)
        with a.connect() as c:
            self.assertEqual(c.ascii_login("alice", "alicepw").status_name, "FAIL")
        self.assertGreater(r.requests, 0)
        with a.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")


class NoCoreFiles:
    """The backend with each RADIUS client library."""

    @unittest.skipUnless(LINUX, "prctl(PR_SET_DUMPABLE) and /proc are Linux only")
    def test_backend_core_files(self):
        """Without "coredump directory", the backend has a core file size limit of 0 and is not dumpable."""
        r = self.responder((ACCESS_ACCEPT, [(CLASS, "netadmins")]))
        a = self.start_client(r.port, coredump=False)
        with a.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        check_backends(self, a, os.path.basename(self.BACKEND), False)


class RadiusTests(FailedLogin, NoCoreFiles):
    """Each test starts B first, then A with a radcli configuration that points at the RADIUS port of B."""

    def test_pap(self):
        _, a = self.start_pair()
        for password, status in (("alicepw", "PASS"), ("wrong", "FAIL")):
            with self.subTest(password=password), a.connect() as c:
                self.assertEqual(c.pap("alice", password).status_name, status)

    def test_ascii_login(self):
        _, a = self.start_pair()
        for password, status in (("bobpw", "PASS"), ("wrong", "FAIL")):
            with self.subTest(password=password), a.connect() as c:
                self.assertEqual(c.ascii_login("bob", password).status_name, status)

    def test_last_request_type_decides(self):
        """A request with two TACTYPE lines: the backend answers the last one, as the reply says."""
        b = self.start_server()
        p = exchange(self.BACKEND, self.radcli_conf(b.udp_port), b"0 TACPLUS\n4 bob\n8 bobpw\n49 CHPW\n49 AUTH\n")
        self.assertEqual(reply_pairs(p).get("6"), "ACK", p)

    def test_reply_message_with_a_line_feed(self):
        """The text of the Reply-Message attributes stays in COMMENT: a line feed starts no line of the answer.

        radmavis printed the text as it was. The text after a line feed was a line of the answer: an attribute line
        added that attribute (here a group), and other text made the answer malformed (a failed login).
        """
        for messages in ((b'welcome\n47 "netadmins"',), (b"welcome", b"to the lab")):
            with self.subTest(messages=messages):
                r = self.responder((ACCESS_ACCEPT, [(radius.REPLY_MESSAGE, m) for m in messages]))
                with self.start_client(r.port).connect() as c:
                    reply = c.ascii_login("alice", "alicepw")
                    self.assertEqual((reply.status_name, reply.server_msg), ("PASS", ""), reply)
                # radcli ends each message with a LF; the answer carries each LF as a CR
                p = exchange(self.BACKEND, self.radcli_conf(r.port), b"0 TACPLUS\n4 alice\n8 alicepw\n49 AUTH\n")
                comments = [line for line in p.stdout.split(b"\n") if line.startswith(b"17 ")]
                self.assertEqual(comments, [b"17 " + b"".join(m.replace(b"\n", b"\r") + b"\r" for m in messages)], p)

    def test_unknown_user(self):
        _, a = self.start_pair()
        with a.connect() as c:
            self.assertEqual(c.pap("mallory", "alicepw").status_name, "FAIL")

    def test_class_attribute_becomes_a_group(self):
        """The rule for members of netadmins sets the MOTD; bob gets no Class and so no MOTD."""
        _, a = self.start_pair()
        for user, password, motd in (("alice", "alicepw", NETADMINS_MOTD), ("bob", "bobpw", "")):
            with self.subTest(user=user), a.connect() as c:
                r = c.ascii_login(user, password)
                self.assertEqual((r.status_name, r.server_msg), ("PASS", motd), r)

    def test_many_class_attributes(self):
        """More Class values than 4 KB of group list hold: each one is a group, the last one too.

        radmavis-mt wrote the list into a stack buffer of 4 KB and, once a
        value did not fit, past its end.
        """
        r = self.responder((ACCESS_ACCEPT, [(CLASS, "x")] * 1300 + [(CLASS, "netadmins")]))
        a = self.start_client(r.port)
        with a.connect() as c:
            reply = c.ascii_login("alice", "alicepw")
            self.assertEqual((reply.status_name, reply.server_msg), ("PASS", NETADMINS_MOTD), reply)

    def test_list_values(self):
        """A quote and a comma in a Class value stay in that one value of TACMEMBER: dan is not a member of netadmins.

        The list cannot carry the Class value of frank (a line break) or of
        hank (a backslash at the end): the back-end refuses the answer.
        """
        _, a = self.start_pair()
        for user, status in (("dan", "PASS"), ("frank", "FAIL"), ("hank", "FAIL")):
            with self.subTest(user=user), a.connect() as c:
                r = c.ascii_login(user, user + "pw")
                self.assertEqual(r.status_name, status, r)
                if status == "PASS":
                    self.assertEqual(r.server_msg, "", r)

    def test_class_attribute_preserves_special_characters(self):
        """A Class value with a comma and quotes is returned as one TACMEMBER entry."""
        conf = self.radcli_conf(self.start_server().udp_port)
        for user, tacmember in (("grace", r'"Engineering, \"Lab\" East"'), ("dan", r'"x\",\"netadmins"')):
            with self.subTest(user=user):
                p = exchange(self.BACKEND, conf, f"0 TACPLUS\n4 {user}\n8 {user}pw\n49 AUTH\n".encode())
                pairs = reply_pairs(p) or {}
                self.assertEqual((pairs.get("6"), pairs.get("47")), ("ACK", tacmember), p)

    def test_class_value_the_list_cannot_carry(self):
        """A Class value that the list cannot carry fails the answer: the back-end does not drop only that group."""
        conf = self.radcli_conf(self.start_server().udp_port)
        for user in ("frank", "hank"):
            with self.subTest(user=user):
                p = exchange(self.BACKEND, conf, f"0 TACPLUS\n4 {user}\n8 {user}pw\n49 AUTH\n".encode())
                pairs = reply_pairs(p) or {}
                self.assertEqual((pairs.get("6"), pairs.get("47")), ("NAK", None), p)
                self.assertIn(f"user {user}: a TACMEMBER value cannot be quoted, the answer fails", p.stderr.decode(), p)

    def class_reply(self, *values):
        """The answer of the back-end to alice when the RADIUS server accepts her with these Class values."""
        r = self.responder((ACCESS_ACCEPT, [(CLASS, v) for v in values]))
        p = exchange(self.BACKEND, self.radcli_conf(r.port), b"0 TACPLUS\n4 alice\n8 alicepw\n49 AUTH\n")
        return reply_pairs(p) or {}, p

    def test_class_values_with_one_that_the_list_cannot_carry(self):
        """A Class value with a NUL, or one next to a valid value: the answer fails and has no TACMEMBER."""
        for values in ((b"admins\0x",), (b"ops", b"x\\")):
            with self.subTest(values=values):
                pairs, p = self.class_reply(*values)
                self.assertEqual((pairs.get("6"), pairs.get("47")), ("NAK", None), p)

    def test_cacs_prefix(self):
        """A Class value that starts with "CACS:" is no group, also one that the list cannot carry; "CACS-ops" is one."""
        pairs, p = self.class_reply(b"CACS:x\\", b"CACS-ops")
        self.assertEqual((pairs.get("6"), pairs.get("47")), ("ACK", '"CACS-ops"'), p)

    def test_access_accept_without_attributes(self):
        """B adds no attribute for carol, and radcli keeps no Message-Authenticator: the back-end gets no pairs.

        radcli drops the attributes that its dictionary does not have.
        """
        with open(RADCLI_DICTIONARY) as f:
            lines = [line for line in f if "Message-Authenticator" not in line]
        _, a = self.start_pair(dictionary=self.scratch_file("dictionary", "".join(lines)))
        with a.connect() as c:
            self.assertEqual(c.pap("carol", "carolpw").status_name, "PASS")

    def test_pap_over_tcp(self):
        """RADIUS/TCP (RFC 6613) on the TACACS+ port of B. radcli sends no Message-Authenticator here either."""
        _, a = self.start_pair(transport="tcp")
        for password, status in (("alicepw", "PASS"), ("wrong", "FAIL")):
            with self.subTest(password=password), a.connect() as c:
                self.assertEqual(c.pap("alice", password).status_name, status)

    def test_pap_over_tls(self):
        """RADIUS over TLS: A checks the certificate of B against the test CA, B checks the one of A."""
        _, a = self.start_pair(transport="tls")
        for password, status in (("alicepw", "PASS"), ("wrong", "FAIL")):
            with self.subTest(password=password), a.connect() as c:
                self.assertEqual(c.pap("alice", password).status_name, status)

    def test_class_attribute_over_tls(self):
        _, a = self.start_pair(transport="tls")
        with a.connect() as c:
            r = c.ascii_login("alice", "alicepw")
            self.assertEqual((r.status_name, r.server_msg), ("PASS", NETADMINS_MOTD), r)

    def test_option_on_the_command_line(self):
        """The option "serv-type=tcp" on the command line overrides "serv-type udp" in the file."""
        need_apply_config(self.BACKEND)
        _, a = self.start_pair(transport="tcp", serv_type="udp", options=["serv-type=tcp"])
        for password, status in (("alicepw", "PASS"), ("wrong", "FAIL")):
            with self.subTest(password=password), a.connect() as c:
                self.assertEqual(c.pap("alice", password).status_name, status)

    def test_bad_option_on_the_command_line(self):
        """The backend exits when radcli cannot apply an option of the command line."""
        need_apply_config(self.BACKEND)
        conf = self.radcli_conf(self.start_server().udp_port)
        p = exchange(self.BACKEND, conf, REQUEST, ["serv-type=bogus"])
        self.assertEqual((p.returncode, reply_pairs(p)), (255, None), p)
        self.assertIn(b"Applying the command line options failed.", p.stderr)

    def test_tls_option_on_the_command_line(self):
        """"tls-ca-file" of another CA on the command line fails the TLS session: at start, or at the first request
        (radcli 1.5.2)."""
        need_apply_config(self.BACKEND)
        b = self.start_server("tls")
        conf = self.radcli_conf(b.ports.get("tls"), "tls")
        p = exchange(self.BACKEND, conf, REQUEST, ["radius_timeout=2"])
        self.assertEqual(reply_pairs(p).get("6"), "ACK", p)
        if tls_at_first_request(self.BACKEND):
            self.tls_request_error(conf, ["tls-ca-file=" + self.tls_ca("other").cert],
                                   "error in certificate verification|error in handshake")
            return
        p = exchange(self.BACKEND, conf, REQUEST, ["tls-ca-file=" + self.tls_ca("other").cert])
        self.assertEqual((p.returncode, reply_pairs(p)), (255, None), p)
        self.assertIn(b"Applying the command line options failed.", p.stderr)

    def radcli_start_error(self, conf, reason):
        """The backend exits at start. stderr has the radcli reason (LOG_PERROR only), then the backend line.

        Returns stderr.
        """
        p = exchange(self.BACKEND, conf, REQUEST)
        self.assertEqual((p.returncode, reply_pairs(p)), (255, None), p)
        err = p.stderr.decode(errors="replace")
        failed = err.find(f"Reading or applying {conf} failed. See the radcli log for details.\n")
        self.assertGreater(failed, -1, err)
        if log_perror():
            self.assertRegex(err[:failed], r"radmavis\[\d+\]: radcli: .*(" + reason + ")")
        return err

    def tls_request_error(self, conf, options, reason):
        """The TLS connection of radcli 1.5.2 fails at the first request: the answer is a backend error (ERR).

        stderr has the radcli reason (LOG_PERROR only). The backend exits at the end of its input.
        """
        p = exchange(self.BACKEND, conf, REQUEST, options)
        final = p.stdout.decode(errors="replace").endswith("\n=%s\n" % MAVIS_FINAL)
        self.assertEqual((p.returncode, (reply_pairs(p) or {}).get("6"), final), (255, "ERR", True), p)
        if log_perror():
            self.assertRegex(p.stderr.decode(errors="replace"), r"radmavis\[\d+\]: radcli: .*(" + reason + ")")

    def tls_start_error(self, conf, reason):
        """radcli before 1.5.2 connects when it reads the configuration, so the backend exits at start."""
        if tls_at_first_request(self.BACKEND):
            self.tls_request_error(conf, [], reason)
        else:
            self.radcli_start_error(conf, reason)

    def test_tls_server_not_trusted(self):
        """Without trust in B, the TLS handshake of radcli fails: the backend exits, or answers ERR (radcli 1.5.2).

        Through A, such a login waits until A closes the connection, so the
        backend runs here without A.
        """
        b = self.start_server("tls")
        port = b.ports.get("tls")
        p = exchange(self.BACKEND, self.radcli_conf(port, "tls"), REQUEST)
        self.assertEqual(reply_pairs(p).get("6"), "ACK", p)
        self.tls_start_error(self.radcli_conf(port, "tls", trust=self.tls_ca("other")),
                             "error in certificate verification|error in handshake")

    def test_tls_server_down(self):
        """The backend cannot connect to B: it fails to start, or answers ERR (radcli 1.5.2)."""
        b = self.start_server("tls", check=False)
        conf = self.radcli_conf(b.ports.get("tls"), "tls")
        self.assertEqual(b.stop(remove=False), [])
        self.tls_start_error(conf, "cannot connect to")

    def test_config_file_error(self):
        """An unknown configuration keyword fails before TLS starts."""
        conf = self.scratch_file("radiusclient.conf", "no-such-keyword yes\n")
        err = self.radcli_start_error(conf, "unrecognized keyword: no-such-keyword")
        self.assertNotRegex(err, TLS_START_ERROR)

    def test_server_stopped(self):
        """No answer from the RADIUS server is a backend error: the fallback-only user can log in."""
        b, a = self.start_pair(check_server=False)
        with a.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        with a.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        self.assertEqual(b.stop(remove=False), [])
        with a.connect(timeout=10.0) as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "FAIL")
        with a.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")

    def test_password_timeout_is_a_backend_error(self):
        """The RADIUS server gets the Access-Request and never answers: the fallback opens."""
        r = self.responder()
        a = self.start_client(r.port)
        with a.connect(timeout=10.0) as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "FAIL")
        with a.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")
        self.assertGreater(r.requests, 0)


# a subclass inherits the skip of its TestCase base, so the two backends share only a mixin
@unittest.skipUnless(os.path.exists(RADMAVIS_MT), "the build has no radmavis-mt (radcli or pthreads missing)")
class RadiusServer(RadiusTests, RadmavisTestCase):
    """The tests with radmavis-mt, in "mavis module = external-mt"."""

    def test_class_replaces_the_tacmember_of_the_request(self):
        """The Class values of the answer replace a TACMEMBER of the request; an answer without Class keeps it."""
        conf = self.radcli_conf(self.start_server().udp_port)
        for user, tacmember in (("alice", '"netadmins"'), ("carol", '"stale"')):
            with self.subTest(user=user):
                request = f'0 TACPLUS\n4 {user}\n8 {user}pw\n49 AUTH\n47 "stale"\n'
                p = exchange(RADMAVIS_MT, conf, request.encode())
                self.assertEqual((reply_pairs(p) or {}).get("47"), tacmember, p)


class MfaTests:
    """MFA: after the local password of A, the backend sends B an Access-Request with the password "push".

    B is the MFA proxy: it accepts "push" for erin (the user confirms) and
    not for bob (the user declines).
    """

    def test_pap_with_the_second_factor(self):
        _, a = self.start_pair(template=CLIENT_MFA)
        for user, password, status in (("erin", "erinpw", "PASS"), ("bob", "bobpw", "FAIL")):
            with self.subTest(user=user), a.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, status)

    def test_ascii_login_with_the_second_factor(self):
        _, a = self.start_pair(template=CLIENT_MFA)
        for user, password, status in (("erin", "erinpw", "PASS"), ("bob", "bobpw", "FAIL")):
            with self.subTest(user=user), a.connect() as c:
                r = c.ascii_login(user, password)
                self.assertEqual(r.statuses, ["GETPASS", status], r)

    def test_authorization_with_the_second_factor(self):
        """"mfa = yes" in the authorization script: the MFA request has no password, the backend sends "push"."""
        _, a = self.start_pair(template=AUTHZ_MFA_CLIENT)
        for user, status in (("erin", "PASS_ADD"), ("bob", "FAIL")):
            with self.subTest(user=user), a.connect() as c:
                self.assertEqual(c.author(user, ["service=shell", "cmd="]).status_name, status)

    def test_mfa_reply_has_no_groups(self):
        """B sends the same Access-Accept with Class for both: only the AUTH reply has TACMEMBER.

        tac_plus-ng ignores TACMEMBER in an MFA reply, so the backend runs
        here without A. For MFA, the backend sends "push" and leaves PASSWORD
        out of the reply: the first factor does not come back.
        """
        conf = self.radcli_conf(self.start_server().udp_port)
        auth = exchange(self.BACKEND, conf, b"0 TACPLUS\n4 erin\n8 push\n49 AUTH\n")
        self.assertEqual(reply_pairs(auth), {"0": "TACPLUS", "4": "erin", "8": "push", "49": "AUTH",
                                             "17": "welcome", "47": '"netadmins"', "52": "1", "36": "push",
                                             "6": "ACK"}, auth)
        mfa = exchange(self.BACKEND, conf, b"0 TACPLUS\n4 erin\n8 erinpw\n49 MFA\n")
        self.assertEqual(reply_pairs(mfa), {"0": "TACPLUS", "4": "erin", "49": "MFA", "17": "welcome", "6": "ACK"},
                         mfa)

    def test_refused_mfa_reply_keeps_the_password(self):
        """B refuses "push" for bob: the reply is NAK with the password of the request, or without one."""
        conf = self.radcli_conf(self.start_server().udp_port)
        for request, password in ((b"0 TACPLUS\n4 bob\n8 bobpw\n49 MFA\n", "bobpw"), (b"0 TACPLUS\n4 bob\n49 MFA\n", None)):
            with self.subTest(password=password):
                pairs = reply_pairs(exchange(self.BACKEND, conf, request))
                self.assertEqual((pairs.get("6"), pairs.get("8")), ("NAK", password), pairs)


@unittest.skipUnless(os.path.exists(RADMAVIS_MT), "the build has no radmavis-mt (radcli or pthreads missing)")
class RadiusMfa(MfaTests, RadmavisTestCase):
    """The MFA tests with radmavis-mt."""


@unittest.skipUnless(os.path.exists(RADMAVIS), "the build has no radmavis (radcli missing)")
class RadmavisMfa(MfaTests, RadmavisTestCase):
    """The MFA tests with radmavis: it sends "push" too, not the first factor again."""

    BACKEND = RADMAVIS


@unittest.skipUnless(os.path.exists(RADMAVIS), "the build has no radmavis (radcli missing)")
class Radmavis(RadiusTests, RadmavisTestCase):
    """The same tests with radmavis, in "mavis module = external"."""

    BACKEND = RADMAVIS


class FreeradiusClient(FailedLogin, NoCoreFiles):
    """freeradius-client has no CHALLENGE_RC: rc_auth() gives BADRESP_RC for an Access-Challenge."""

    LIBRARY = "freeradius-client"

    def radcli_conf(self, port, transport="udp", dictionary=None, trust=None, serv_type=None):
        """port: one port, or a tuple of ports: freeradius-client takes one server from each authserver line."""
        ports = port if isinstance(port, tuple) else (port,)
        dictionary = self.scratch_file("dictionary", FREERADIUS_CLIENT_DICTIONARY)
        text = FREERADIUS_CLIENT_CONF.format(port=ports[0], secret=SECRET, nas=NAS, dictionary=dictionary)
        return self.scratch_file("radiusclient.conf", text + "".join(f"authserver 127.0.0.1:{p}:{SECRET}\n"
                                                                     for p in ports[1:]))

    def test_access_accept(self):
        r = self.responder((ACCESS_ACCEPT, [(CLASS, "netadmins")]))
        a = self.start_client(r.port)
        with a.connect() as c:
            reply = c.ascii_login("alice", "alicepw")
            self.assertEqual((reply.status_name, reply.server_msg), ("PASS", NETADMINS_MOTD), reply)

    def test_reply_with_a_bad_authenticator_is_a_failed_login(self):
        """rc_auth() gives the BADRESP_RC of a challenge for it too: the backend cannot tell them apart."""
        r = self.responder((ACCESS_ACCEPT, []), secret="othersecret")
        a = self.start_client(r.port)
        with a.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "FAIL")
        self.assertGreater(r.requests, 0)
        with a.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")

    def test_challenge_then_no_answer_is_a_failed_login(self):
        """rc_auth() asks the next server after a challenge: its TIMEOUT_RC must not open the fallback."""
        challenge = self.responder((ACCESS_CHALLENGE, [(STATE, "otp")]))
        silent = self.responder()
        a = self.start_client((challenge.port, silent.port))
        with a.connect(timeout=10.0) as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "FAIL")
        self.assertGreater(challenge.requests, 0)
        self.assertGreater(silent.requests, 0)
        with a.connect(timeout=10.0) as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")


@unittest.skipUnless(os.path.exists(RADMAVIS_MT), "the build has no radmavis-mt")
class FreeradiusClientMt(FreeradiusClient, RadmavisTestCase):
    """radmavis-mt built with freeradius-client."""


@unittest.skipUnless(os.path.exists(RADMAVIS), "the build has no radmavis")
class FreeradiusClientRadmavis(FreeradiusClient, RadmavisTestCase):
    """radmavis built with freeradius-client."""

    BACKEND = RADMAVIS


def build_flags():
    """The DEF and INC* flags of a run-tests build with matching compiler and configure settings.

    The build directory is build/<OS><branch suffix> (print-builddir); run-tests installs into its tests-prefix.
    """
    build = os.path.dirname(prefix())
    if os.path.basename(prefix()) != "tests-prefix" or os.path.dirname(build) != os.path.join(SOURCE, "build"):
        return None
    # Match the settings run-tests records when it builds and installs these binaries.
    settings = " ".join(
        f"{name}={os.environ.get(name, '')}" for name in ("CC", "TACTEST_CC", "TACTEST_CONFIGURE"))
    try:
        with open(os.path.join(build, "tests-build-flags")) as f:
            if f.read().rstrip("\n") != settings:
                return None
        with open(os.path.join(SOURCE, "build", "Makefile.inc." + os.path.basename(build))) as f:
            values = dict(line.rstrip("\n").split("=", 1) for line in f if "=" in line and not line.startswith("#"))
    except FileNotFoundError:
        return None
    # as Makefile.inc: the generated headers (mavis/token.h) are in the build directory
    return ["-I" + os.path.join(build, "mavis"), "-I" + build] + [
        flag for key, value in values.items() if key == "DEF" or key.startswith("INC") for flag in shlex.split(value)]


def c_compiler():
    """The compiler command of the build (TACTEST_CC, else CC, else cc), or None if it is not there."""
    cc = shlex.split(os.environ.get("TACTEST_CC") or os.environ.get("CC") or "cc")
    return cc if shutil.which(cc[0]) else None


@functools.cache
def log_perror():
    """True if syslog.h of the build defines LOG_PERROR, as the backends then copy the radcli messages to stderr.

    None if the backend build flags or compiler are unavailable.
    """
    flags = build_flags()
    if flags is None:
        return None
    cc = c_compiler()
    if cc is None:
        return None
    with tempfile.TemporaryDirectory(prefix="tactest-logperror-") as tmp:
        probe = os.path.join(tmp, "probe.c")
        with open(probe, "w") as f:
            f.write("#include <syslog.h>\n#ifndef LOG_PERROR\n#error no LOG_PERROR\n#endif\n")
        p = subprocess.run([*cc, "-fsyntax-only", *flags, probe], capture_output=True, text=True,
                           check=False)
    if p.returncode and "no LOG_PERROR" not in p.stderr:
        raise AssertionError(f"the LOG_PERROR probe did not compile: {p.stderr[-2000:]}")
    return p.returncode == 0


@unittest.skipUnless(os.path.exists(RADMAVIS) or os.path.exists(RADMAVIS_MT), "the build has no radmavis")
class NoLogPerror(unittest.TestCase):
    """LOG_PERROR is not POSIX, and some syslog.h files do not define it: the backends must compile without it."""

    def test_backends_compile_without_log_perror(self):
        flags = build_flags()
        if flags is None:
            self.skipTest("no build flags for TACTEST_PREFIX")
        cc = c_compiler()
        if cc is None:
            self.skipTest("no C compiler")
        with tempfile.TemporaryDirectory(prefix="tactest-logperror-") as tmp:
            shim = os.path.join(tmp, "no_log_perror.h")
            with open(shim, "w") as f:
                f.write("#include <syslog.h>\n#undef LOG_PERROR\n")
            for name, binary in (("radmavis.c", RADMAVIS), ("radmavis-mt.c", RADMAVIS_MT)):
                if not os.path.exists(binary):
                    continue
                with self.subTest(source=name):
                    source = os.path.join(SOURCE, "mavis", name)
                    p = subprocess.run([*cc, "-fsyntax-only", "-include", shim, *flags, source],
                                       capture_output=True, text=True, check=False)
                    self.assertEqual(p.returncode, 0, p.stderr[-2000:])


# a stand-in for the RADIUS client of mavis_tacplus_radius.pl: it accepts each request, with the Class values of
# TACTEST_CLASS (separated by RS)
# the result codes of mavis.h: the answer is final, or the next module gets the request
MAVIS_FINAL, MAVIS_DOWN = "0", "16"
FAKE_AUTHEN_RADIUS = """package Authen::Radius;
sub new { return bless {}, shift }
sub load_dictionary { }
sub clear_attributes { }
sub add_attributes { }
sub send_packet { }
sub recv_packet { return 2 }
sub get_attributes { return map { { Name => 'Class', Value => $_ } } split /\\x1e/, $ENV{TACTEST_CLASS} }
1;
"""


@unittest.skipUnless(PERL and os.path.isfile(os.path.join(MAVIS_LIB, "mavis_tacplus_radius.pl")),
                     "no perl or no installed mavis_tacplus_radius.pl")
class PerlRadius(unittest.TestCase):
    """mavis_tacplus_radius.pl with a stand-in Authen::Radius, through its standard input and output."""

    def answer(self, values):
        """The attributes of the answer to alice, and the stderr of the back-end."""
        lib = tempfile.mkdtemp(prefix="perl-")
        self.addCleanup(shutil.rmtree, lib)
        os.mkdir(os.path.join(lib, "Authen"))
        with open(os.path.join(lib, "Authen", "Radius.pm"), "w") as f:
            f.write(FAKE_AUTHEN_RADIUS)
        env = dict(os.environ, PERL5LIB=os.pathsep.join((lib, MAVIS_LIB)),
                   RADIUS_GROUP_ATTR="Class", TACTEST_CLASS="\x1e".join(values))
        p = subprocess.run([PERL, os.path.join(MAVIS_LIB, "mavis_tacplus_radius.pl")],
                           input=b"0 TACPLUS\n4 alice\n8 alicepw\n49 AUTH\n=\n", capture_output=True, env=env,
                           timeout=30, check=False)
        lines = p.stdout.decode().splitlines()
        av = dict(line.split(" ", 1) for line in lines if " " in line and not line.startswith("="))
        return av, next((line[1:] for line in lines if line.startswith("=")), None), p.stderr.decode()

    def test_class_values(self):
        """A group that the list cannot carry fails the answer as the final one (MAVIS_FINAL), with no TACMEMBER."""
        for values, result, tacmember, final in ((['x","netadmins', "ops"], "ACK", r'"x\",\"netadmins","ops"', MAVIS_DOWN),
                                                 (["ops", "x\\"], "NAK", None, MAVIS_FINAL),
                                                 (["ops", "a\nb"], "NAK", None, MAVIS_FINAL)):
            with self.subTest(values=values):
                av, code, err = self.answer(values)
                self.assertEqual((av.get("6"), av.get("47"), code), (result, tacmember, final), (av, err))


if __name__ == "__main__":
    unittest.main()

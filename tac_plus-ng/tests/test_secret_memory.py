"""tac_plus-ng keeps the secrets of its configuration out of core dumps, and erases the secrets of a back-end profile.

The tests read the memory of the worker as test_password_copies does. A
secret of the configuration stays in use until the process ends, so it must
be in memory that a core dump leaves out: the "dd" flag in /proc/<pid>/smaps.
A reload starts a new process image (execve), so no process frees an old
configuration while it runs. "coredump directory" keeps the worker dumpable,
so the test can read its memory.
"""

import base64
import os
import re
import subprocess
import unittest

from tactest import DaemonTestCase, Stub, features, needs_loopback_net, tacacs
from tactest.failing_alloc import FailingAlloc
from test_eap import EAP_USERS, EapTlsPeer, EapTlsTestCase, eap_policy
from test_password_copies import PasswordCopiesCase, copies
from test_radius import DICTIONARY
from test_tacng_crypt import tacng_crypt
from test_tls import POLICY, TlsTestCase, tls_realm

C7 = b"dsfd;kfoA,.iyewrkldJKDHSUBsgvca69834ncxv9873254k;fg87"
TYPE6 = "openssl" in features()
PSK = "psk" in features()
NAS = "127.0.0.6"


def marker(name):
    """A secret that occurs nowhere else."""
    return f"{name}-{os.urandom(12).hex()}"


def type7(secret, seed=5):
    """secret in the reversible type 7 form."""
    return f"{seed:02d}" + "".join(f"{c ^ C7[(seed + i) % len(C7)]:02X}" for i, c in enumerate(secret.encode()))


def dontdump_regions(pid):
    """[(start, end)] of the regions of pid that a core dump leaves out."""
    regions, start = [], None
    with open(f"/proc/{pid}/smaps") as f:
        for line in f:
            m = re.match(r"([0-9a-f]+)-([0-9a-f]+) ", line)
            if m:
                start, end = int(m.group(1), 16), int(m.group(2), 16)
            elif line.startswith("VmFlags:") and " dd" in line:
                regions.append((start, end))
    return regions


def assert_not_in_a_core_dump(test, pid, *secrets, kept=True):
    """Each copy of a secret in pid is in a "dd" region; with kept, the scan must see each secret."""
    dd = dontdump_regions(pid)
    found = copies(pid, *secrets)
    if kept:
        test.assertEqual({secret for secret, _ in found}, set(secrets), "the scan does not see each secret")
    test.assertEqual([(secret, at) for secret, at in found if not any(s <= int(at, 16) < e for s, e in dd)], [],
                     "a core dump has secrets of the configuration")


def encrypted_key(ca, key, passphrase):
    """A copy of the PEM private key file key, encrypted with passphrase."""
    path = ca.path(f"encrypted-{os.path.basename(key)}")
    subprocess.run(["openssl", "pkey", "-in", key, "-out", path, "-aes256", "-passout", "pass:" + passphrase],
                   check=True, stdout=subprocess.DEVNULL)
    return path


# in the body, where the test expands $tmp
DUMPABLE = '\tcoredump directory = "$tmp"\n'


@unittest.skipUnless(os.path.exists("/proc/self/smaps"), "the kernel has no /proc/<pid>/smaps")
class ConfigSecrets(PasswordCopiesCase):
    KEY = marker("key")
    KEY7 = marker("key7")
    RADIUS = marker("radius")
    PASSWORD = marker("password")
    ENABLE7 = marker("enable7")
    TACNG_KEY = marker("tacng-key")
    ENABLE_TACNG = marker("enable-tacng")
    PSK, PSK_HEX, PSK_BASE64 = marker("psk"), marker("psk-hex"), marker("psk-base64")
    UDP = True

    @classmethod
    def secrets(cls):
        return ([cls.KEY, cls.KEY7, cls.RADIUS, cls.PASSWORD, cls.ENABLE7]
                + ([cls.TACNG_KEY, cls.ENABLE_TACNG] if TYPE6 else [])
                + ([cls.PSK, cls.PSK_HEX, cls.PSK_BASE64] if PSK else []))

    @classmethod
    def setUpClass(cls):
        tacng = ""
        if TYPE6:
            code, out, err = tacng_crypt("-v", "1", "-e", cls.TACNG_KEY, cls.ENABLE_TACNG)
            if code:
                raise RuntimeError("tacng_crypt: " + err)
            tacng = f"enable 14 = tacng '{out.strip().replace('$', '$$')}'"  # $ starts a variable in the test config
        psk = "".join(f"""
	device psk-{name} {{
		address = {address}
		tls psk id = {name}
		tls psk key = {value}
	}}""" for name, address, value in (
            ("clear", "127.0.0.8", f"clear {cls.PSK}"),
            ("hex", "127.0.0.9", f"hex {cls.PSK_HEX.encode().hex()}"),
            ("base64", "127.0.0.10", f'base64 "{base64.b64encode(cls.PSK_BASE64.encode()).decode()}"'))) if PSK else ""
        cls.CONFIG = DUMPABLE + f"""
	include = "{DICTIONARY}"
	{f"tacng-key = {cls.TACNG_KEY}" if TYPE6 else ""}
	device secret-nas {{
		address = {NAS}
		key = {cls.KEY}
		key = 7 {type7(cls.KEY7)}
		radius.key = {cls.RADIUS}
	}}{psk}
	user alice {{
		password login = clear {cls.PASSWORD}
		enable 15 = 7 {type7(cls.ENABLE7)}
		{tacng}
	}}
	ruleset {{ rule {{ script {{ permit }} }} }}
"""
        super().setUpClass()

    @needs_loopback_net
    def test_not_in_a_core_dump(self):
        """Each copy of a secret, also a type 7 or tacng one after the decryption, is in a "dd" region."""
        with self.connect(source=NAS, key=self.KEY) as c:
            self.assertEqual(c.ascii_login("alice", self.PASSWORD).status_name, "PASS")
        with self.connect(source=NAS, key=self.KEY7) as c:
            self.assertEqual(c.enable(self.ENABLE7, user="alice").status_name, "PASS")
        if TYPE6:
            with self.connect(source=NAS, key=self.KEY) as c:
                self.assertEqual(c.enable(self.ENABLE_TACNG, user="alice", priv_lvl=14).status_name, "PASS")
        c = self.radius(self.RADIUS, source=NAS)
        self.assertEqual(c.access_request("alice", self.PASSWORD, message_authenticator=True).code_name,
                         "Access-Accept")
        c.close()
        (pid,) = self.daemon.workers()
        assert_not_in_a_core_dump(self, pid, *self.secrets())


@unittest.skipUnless(os.path.exists("/proc/self/smaps"), "the kernel has no /proc/<pid>/smaps")
class AliasSecrets(PasswordCopiesCase):
    """An alias keeps its tokens until the process ends: back-end text can use it. Any token can be a secret."""

    KEY = marker("alias-key")
    CONFIG = DUMPABLE + f"""
	alias nas-key {{ {KEY} }}
	device alias-nas {{
		address = {NAS}
		key = nas-key
	}}
	user alice {{
		password login = clear alicepw
	}}
	ruleset {{ rule {{ script {{ permit }} }} }}
"""

    @needs_loopback_net
    def test_device_key(self):
        with self.connect(source=NAS, key=self.KEY) as c:
            self.assertEqual(c.ascii_login("alice", "alicepw").status_name, "PASS")
        (pid,) = self.daemon.workers()
        assert_not_in_a_core_dump(self, pid, self.KEY)

    @needs_loopback_net
    def test_single_process(self):
        """With "single process", one process reads the configuration two times: the second read drops the first aliases."""
        key = marker("alias-key-top")
        d = self.start_daemon(self.CONFIG.replace("key = nas-key", "key = top-key"), top=f"alias top-key {{ {key} }}\n",
                              spawnd="\tsingle process = yes\n")
        with self.connect(daemon=d, source=NAS, key=key) as c:
            self.assertEqual(c.ascii_login("alice", "alicepw").status_name, "PASS")
        assert_not_in_a_core_dump(self, d.pid, key)


@unittest.skipUnless(os.path.exists("/proc/self/smaps"), "the kernel has no /proc/<pid>/smaps")
class TlsPassphrase(TlsTestCase):
    """The passphrase of the TLS private key ("tls passphrase") is a configuration secret; the realm erases it after use."""

    BODY = None

    def test_not_in_a_core_dump(self):
        """Also the value of an earlier "tls passphrase" in the realm, which the next one replaces."""
        earlier, passphrase = marker("tls-passphrase-earlier"), marker("tls-passphrase")
        key = encrypted_key(self.ca, self.paths["server_key"], passphrase)
        d = self.start_daemon(DUMPABLE + tls_realm(passphrase=earlier)
                              + tls_realm(cert=self.paths["server_crt"], key=key, ca=self.paths["ca"], passphrase=passphrase)
                              + POLICY, listen={"tls": "tls = yes"})
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok, "the key did not open")
        (pid,) = d.workers()
        assert_not_in_a_core_dump(self, pid, earlier, passphrase, kept=False)

    def test_alias(self):
        """The alias keeps its copy of the passphrase, after the erase of the realm value."""
        passphrase = marker("tls-passphrase-alias")
        key = encrypted_key(self.ca, self.paths["server_key"], passphrase)
        d = self.start_daemon(DUMPABLE + f"\talias tls-pass {{ {passphrase} }}\n\ttls passphrase = tls-pass\n"
                              + tls_realm(cert=self.paths["server_crt"], key=key, ca=self.paths["ca"]) + POLICY,
                              listen={"tls": "tls = yes"})
        self.assertTrue(self.connect_tls(daemon=d).pap("alice", "alicepw").ok, "the key did not open")
        (pid,) = d.workers()
        assert_not_in_a_core_dump(self, pid, passphrase)


@unittest.skipUnless(os.path.exists("/proc/self/smaps"), "the kernel has no /proc/<pid>/smaps")
class EapPassphrase(EapTlsTestCase):
    """The passphrase of the EAP-TLS private key ("passphrase" in "eap {}") is a configuration secret."""

    PASSPHRASE = marker("eap-passphrase")
    POLICY = DUMPABLE + eap_policy(users=EAP_USERS, extra=f'\t\tpassphrase = "{PASSPHRASE}"\n')

    @classmethod
    def server_certificate(cls):
        cert, key = cls.ca.server
        return cert, encrypted_key(cls.ca, key, cls.PASSPHRASE)

    @needs_loopback_net
    def test_not_in_a_core_dump(self):
        peer = EapTlsPeer(self.radius("radsecret"), self.ca, "cert-user", cert=self.client_cert)
        self.assertGreater(peer.handshake(), 0, "the key did not open")
        (pid,) = self.daemon.workers()
        assert_not_in_a_core_dump(self, pid, self.PASSPHRASE)


@unittest.skipUnless(os.path.exists("/proc/self/smaps"), "the kernel has no /proc/<pid>/smaps")
@unittest.skipUnless("openssl3" in features(), "before OpenSSL 3, the realm gives each URI to OpenSSL as a file name")
class Pkcs11Pin(TlsTestCase):
    """A "pkcs11:" URI can hold the PIN in a "pin-value" (RFC 7512): the realm keeps each URI as a configuration secret.

    Without "tls passphrase", the realm refuses TLS before OpenSSL opens a URI, so the scan sees only the copies of
    tac_plus-ng. OpenSSL keeps copies of a URI that it opens, which the daemon cannot erase.
    """

    BODY = None

    def test_not_in_a_core_dump(self):
        pins = {name: marker(f"{name}-pin") for name in ("cert", "chain", "key", "ca")}
        uris = {name: f"pkcs11:token=t;object={name};pin-value={pin}" for name, pin in pins.items()}
        d = self.start_daemon(DUMPABLE + tls_realm(**uris) + POLICY)
        with self.connect(daemon=d) as c:
            self.assertTrue(c.pap("alice", "alicepw").ok)
        (pid,) = d.workers()
        assert_not_in_a_core_dump(self, pid, *pins.values())


class BackendProfile(PasswordCopiesCase):
    """A back-end profile lives as long as the MAVIS user or the connection of its device: its secrets go with it."""

    HOST = "127.0.0.7"
    CONFIG = DUMPABLE + Stub.module(childs=(1, 1)) + f"""
	mavis cache timeout = 0
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	device mavis7 {{
		address = {HOST}
		mavis backend = yes
	}}
	ruleset {{ rule {{ script {{ permit }} }} }}
"""

    @needs_loopback_net
    def test_device_key(self):
        key = marker("profile-key")
        Stub(self.daemon).set(users={"bob": {"password": "bobpw"}}, hosts={self.HOST: f"{{ key = {key} }}"})
        with self.connect(source=self.HOST, key=key) as c:
            self.assertEqual(c.pap("bob", "bobpw").status_name, "PASS")
        self.assert_no_copies(passwords=(key,))

    @needs_loopback_net
    def test_rejected_device_key(self):
        """A host profile with a parse error after the key leaves no copy of the key in the parse buffer."""
        key = marker("profile-key")
        Stub(self.daemon).set(users={"bob": {"password": "bobpw"}}, hosts={self.HOST: f"{{ key = {key} bogus }}"})
        self.assertRejected(source=self.HOST, msg="the daemon accepted the host")
        self.assert_no_copies(passwords=(key,))

    @unittest.skipUnless(PSK, "a build without TLS-PSK")
    @needs_loopback_net
    def test_rejected_base64_psk(self):
        """The base64 PSK parse erases its decode buffer also when the PSK is malformed or too long."""
        for name, tail in (("malformed", "."), ("too-long", "")):
            with self.subTest(name):
                psk = marker("profile-psk-" + name).encode()
                # a length of 3n, so no "=" ends the decode; the start of a large stack buffer stays longest
                value = base64.b64encode(psk + b"p" * (3000 - len(psk))).decode() + tail
                Stub(self.daemon).set(users={"bob": {"password": "bobpw"}},
                                      hosts={self.HOST: f'{{ tls psk key = base64 "{value}" }}'})
                self.assertRejected(source=self.HOST, msg="the daemon accepted the host")
                self.assert_no_copies(passwords=(psk,))

    def test_enable_password(self):
        enable = marker("profile-enable")
        Stub(self.daemon).set(users={"bob": {"password": "bobpw", "profile": f"{{ enable 15 = clear {enable} }}"}})
        with self.connect() as c:
            self.assertEqual(c.pap("bob", "bobpw").status_name, "PASS")
        with self.connect() as c:
            self.assertEqual(c.enable(enable, user="bob").status_name, "PASS")
        self.assert_no_copies(passwords=(enable,))


class ProfileSecretWithoutMemory(DaemonTestCase):
    """Without memory for a secret of a back-end profile, the worker exits with EX_OSERR; a new worker serves."""

    CONFIG = None

    def test_enable_password(self):
        enable = marker("enable-" + "x" * 180)      # a length that no other allocation of the login has
        alloc = FailingAlloc("calloc", 8 + len(enable))     # sizeof(struct pwdat) and the password
        self.addCleanup(alloc.remove)
        with alloc.environ():
            d = self.start_daemon(BackendProfile.CONFIG)
        Stub(d).set(users={"bob": {"password": "bobpw", "profile": f"{{ enable 15 = clear {enable} }}"}})
        with self.connect(daemon=d) as c:
            self.assertEqual(c.pap("bob", "bobpw").status_name, "PASS")     # the worker has read its configuration
        alloc.arm()
        with self.connect(daemon=d) as c, self.assertRaises(tacacs.Closed):
            c.pap("bob", "bobpw")
        pid = alloc.failed()
        d.baseline.forget(pid)
        d.baseline.forget_mavis_children()
        self.assertEqual(alloc.exit_code(pid), os.EX_OSERR)
        with self.connect(daemon=d) as c:
            self.assertEqual(c.pap("bob", "bobpw").status_name, "PASS")
        self.assertNotIn(pid, d.workers())


if __name__ == "__main__":
    unittest.main()

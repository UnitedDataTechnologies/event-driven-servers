"""The MAVIS cache of a realm with a back-end whose answer depends on the device (tac_plus-ng/doc/manual.xml).

The back-end of these tests answers AUTH only, with a group that depends on the
device address (SERVERIP), as a RADIUS server with a policy per NAS does behind
mavis_tacplus_radius.pl. It gives INFO requests to the next module, as a RADIUS
back-end does: tacinfo_cache answers them from the kept AUTH answer. Only for
the client address CLIENT_Y, the group also depends on IPADDR.
"""

import json
import os
import re
import shutil
import sys

from tactest import DaemonTestCase, config, needs_loopback_net, prefix, sample
from tactest.daemon import scratch_dir
from test_mavis import BACKEND

DEVICE_A = "127.0.0.41"
DEVICE_B = "127.0.0.42"
CLIENT = "127.0.0.1"
CLIENT_X = "192.0.2.1"
CLIENT_Y = "192.0.2.2"

# argv[1]: the directory of mavis.py; argv[2]: the journal, one JSON line [TACTYPE, SERVERIP, IPADDR] for each request.
# The verdicts are those of mavis_tacplus_radius.pl: an ACK goes down the module chain, a FAIL is final.
DEVICE_BACKEND = r"""
import json, os, sys
sys.path.insert(0, sys.argv[1])
import mavis as M

GROUPS = {"%s": "readonly", "%s": "admins"}
OTHER_CLIENT = "%s"  # this client address gets admins on each device
journal = os.open(sys.argv[2], os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
while True:
    d = M.Mavis()
    av = d.av_pairs
    tactype, device = av.get(M.AV_A_TACTYPE), av.get(M.AV_A_SERVERIP)
    os.write(journal, (json.dumps([tactype, device, av.get(M.AV_A_IPADDR)]) + "\n").encode())
    if tactype != M.AV_V_TACTYPE_AUTH:
        d.write(M.MAVIS_DOWN, av.get(M.AV_A_RESULT), None)
    elif av.get(M.AV_A_USER) == "alice" and av.get(M.AV_A_PASSWORD) == "alicepw" and device in GROUPS:
        d.set_tacmember('"%%s"' %% ("admins" if av.get(M.AV_A_IPADDR) == OTHER_CLIENT else GROUPS[device]))
        d.remember_password(False)
        d.write(M.MAVIS_DOWN, M.AV_V_RESULT_OK, None)
    else:
        d.write(M.MAVIS_FINAL, M.AV_V_RESULT_FAIL, None)
""" % (DEVICE_A, DEVICE_B, CLIENT_Y)

TACINFO_CACHE = """
	mavis module = tacinfo_cache {
		directory = "@CACHE@"
		user cache timeout = none
@HASH@
	}
"""

POLICY = """
	mavis module = external {
		exec = "@PYTHON@" "@PYTHON@" "-u" "@SCRIPT@" "@LIB@" "$tmp/device.log"
		childs min = 1
		childs max = 1
	}
""" + BACKEND + """
	group readonly { }
	group admins { }
	profile shell1 {
		script { if (service == shell) { set priv-lvl = 1 permit } }
	}
	profile shell15 {
		script { if (service == shell) { set priv-lvl = 15 permit } }
	}
	ruleset {
		rule {
			script {
				if (member == admins) { profile = shell15 permit }
				if (member == readonly) { profile = shell1 permit }
				deny
			}
		}
	}
"""

# the realm cache at its default (120 seconds), as in the RADIUS sample configuration of the manual before this change
DEFAULT_CACHE = config.BASE.replace("\tmavis cache timeout = 0\n", "")
NO_REALM_CACHE = "\tmavis cache timeout = 0\n"
READONLY = ("PASS_ADD", ["priv-lvl=1"])
ADMIN = ("PASS_ADD", ["priv-lvl=15"])


def manual_cache_config():
    """The RADIUS sample of the manual up to the end of its tacinfo_cache block, with "@CACHE@" as the directory."""
    screen = sample.manual_screen("tac_plus-ng", "directory = /tmp/tacinfo")
    text = re.match(r"(.*?\nmavis module = tacinfo_cache \{\n.*?\n\}\n)", screen, re.S).group(1)
    return text.replace("/tmp/tacinfo", '"@CACHE@"')


@needs_loopback_net
class DeviceAnswers(DaemonTestCase):
    """alice is in group readonly on device A and in group admins on device B."""

    CONFIG = None

    def start(self, realm="", hash_line="", cache_config=None):
        """realm and hash_line go into the configuration with TACINFO_CACHE; cache_config replaces the three"""
        self.assertNotEqual(DEFAULT_CACHE, config.BASE)
        top = scratch_dir("cache-device")
        self.addCleanup(shutil.rmtree, top)
        cache = os.path.join(top, "tacinfo")
        os.mkdir(cache, 0o700)
        script = self.scratch_file("device_backend.py", DEVICE_BACKEND)
        body = (realm + TACINFO_CACHE if cache_config is None else cache_config) + POLICY
        for key, value in (("@CACHE@", cache), ("@HASH@", hash_line), ("@PYTHON@", sys.executable), ("@SCRIPT@", script),
                           ("@LIB@", os.path.join(prefix(), "lib", "mavis"))):
            body = body.replace(key, value)
        d = self.start_daemon(body, template=DEFAULT_CACHE)
        return d

    def login(self, d, device, rem_addr=CLIENT):
        self.assertEqual(self.connect(d, source=device).pap("alice", "alicepw", rem_addr=rem_addr).status_name, "PASS")

    def shell(self, d, device, rem_addr=CLIENT):
        r = self.connect(d, source=device).author("alice", ["service=shell", "cmd="], rem_addr=rem_addr)
        return r.status_name, r.args

    def requests(self, d):
        """[TACTYPE, SERVERIP, IPADDR] of each request that got to the back-end (IPADDR None when absent)"""
        with open(os.path.join(d.tmp, "device.log")) as f:
            return [json.loads(line) for line in f]

    def test_no_realm_cache_keeps_the_answer_of_each_device(self):
        """The RADIUS sample of the manual: tacinfo_cache with its default hash, and no realm cache."""
        d = self.start(cache_config=manual_cache_config())
        self.login(d, DEVICE_A)
        self.assertEqual(self.shell(d, DEVICE_A), READONLY)
        self.login(d, DEVICE_B)
        self.assertEqual(self.shell(d, DEVICE_B), ADMIN)
        self.assertEqual(self.shell(d, DEVICE_A), READONLY, "device A got the answer of device B")
        # tacinfo_cache answers the authorizations from the AUTH answer of each device
        self.assertEqual(self.requests(d), [["AUTH", DEVICE_A, CLIENT], ["AUTH", DEVICE_B, CLIENT]])

    def test_realm_cache_gives_the_answer_of_the_last_login(self):
        """The limit that the manual tells: the realm cache keeps one answer for the user, the answer of the last login."""
        d = self.start()
        self.login(d, DEVICE_A)
        self.login(d, DEVICE_B)
        self.assertEqual(self.shell(d, DEVICE_A), ADMIN)
        # the answer replaces the cached entry: the groups of the earlier answer do not stay
        self.login(d, DEVICE_A)
        self.assertEqual(self.shell(d, DEVICE_B), READONLY)
        self.assertEqual(self.requests(d), [["AUTH", DEVICE_A, CLIENT], ["AUTH", DEVICE_B, CLIENT], ["AUTH", DEVICE_A, CLIENT]])

    def test_authcache_login_gets_the_cached_answer(self):
        """With "mavis authcache", the login on device B sends no AUTH: B gets the cached answer of device A."""
        d = self.start("\tmavis authcache\n")
        self.login(d, DEVICE_A)
        self.login(d, DEVICE_B)
        self.assertEqual(self.shell(d, DEVICE_B), READONLY)
        self.assertEqual(self.requests(d), [["AUTH", DEVICE_A, CLIENT]])

    def test_other_client_address_misses_the_default_hash(self):
        """The default hash has IPADDR: an authorization with another client address than the login, or none, sends INFO.

        The file of an earlier login with the client address of the authorization still answers it.
        """
        d = self.start(NO_REALM_CACHE)
        self.login(d, DEVICE_A, rem_addr=CLIENT_X)
        self.assertEqual(self.shell(d, DEVICE_A, rem_addr=CLIENT_X), READONLY)
        expected = [["AUTH", DEVICE_A, CLIENT_X]]
        self.assertEqual(self.requests(d), expected)
        for rem_addr, ipaddr in ((CLIENT_Y, CLIENT_Y), ("", None)):
            with self.subTest(rem_addr=rem_addr):
                self.assertEqual(self.shell(d, DEVICE_A, rem_addr=rem_addr)[0], "FAIL")
                expected.append(["INFO", DEVICE_A, ipaddr])
                self.assertEqual(self.requests(d), expected)
        # the back-end gives CLIENT_Y another group: each client address keeps the answer of its own login
        self.login(d, DEVICE_A, rem_addr=CLIENT_Y)
        self.assertEqual(self.shell(d, DEVICE_A, rem_addr=CLIENT_X), READONLY)
        self.assertEqual(self.shell(d, DEVICE_A, rem_addr=CLIENT_Y), ADMIN)
        self.assertEqual(self.requests(d), expected + [["AUTH", DEVICE_A, CLIENT_Y]])

    def test_hash_without_the_client_address(self):
        """hash = USER,REALM,SERVERIP: the files stay apart for each device, but not for each client address."""
        d = self.start(NO_REALM_CACHE, "\t\thash = USER,REALM,SERVERIP")
        self.login(d, DEVICE_A, rem_addr=CLIENT_X)
        self.login(d, DEVICE_B, rem_addr=CLIENT_X)
        self.assertEqual(self.shell(d, DEVICE_A, rem_addr=CLIENT_Y), READONLY)
        self.assertEqual(self.shell(d, DEVICE_B, rem_addr=CLIENT_Y), ADMIN)
        self.assertEqual(self.requests(d), [["AUTH", DEVICE_A, CLIENT_X], ["AUTH", DEVICE_B, CLIENT_X]])

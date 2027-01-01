"""Linux VRFs: a spawnd listener bound to a VRF ("vrf = name"), the VRF name as realm and as ${vrf}.

A VRF device needs CAP_NET_ADMIN, so these tests run in a user and network
namespace of their own: Namespace runs this module again under "unshare
--user --net --map-root-user" with TACTEST_NETNS set, and only there the
VRF tests load (load_tests). In the namespace, 10.10.10.1 is on blue0 in
VRF vrf-blue and also on plain0 in the default VRF: the same address and
port reach other sockets, depending on the VRF of the client.

TACTEST_REQUIRE_VRF=1 turns the skip into a failure when the namespace or
the VRF device cannot be made (CI sets it, so that a skip cannot pass).
"""

import os
import re
import shutil
import socket
import subprocess
import sys
import time
import unittest

from tactest import LINUX, SOURCE, DaemonTestCase, dns, features, radius, tacacs
from tactest.daemon import EX_TEMPFAIL, DaemonError

NETNS = "TACTEST_NETNS"
REQUIRE = "TACTEST_REQUIRE_VRF"
REPLY_MESSAGE = 18
UNSHARE = ["unshare", "--user", "--net", "--map-root-user"]
ADDRESS = "10.10.10.1"
VRF = "vrf-blue"
DNS_PORT = 5353
INNER_TIMEOUT = 300
# __name__ is __main__ when the file runs directly
MODULE = os.path.splitext(os.path.basename(__file__))[0]

# the local table after the l3mdev rule (pref 1000), so that the VRF finds its own local address first
NETWORK = f"""\
rule add pref 32765 table local
rule del pref 0
link set lo up
link add {VRF} type vrf table 10
link set {VRF} up
link add blue0 type dummy
link set blue0 master {VRF}
addr add {ADDRESS}/24 dev blue0
link set blue0 up
link add plain0 type dummy
addr add {ADDRESS}/24 dev plain0
link set plain0 up
"""


def setUpModule():
    if os.environ.get(NETNS):
        subprocess.run(["ip", "-batch", "-"], input=NETWORK.encode(), check=True)


def namespace_problem():
    """Why no namespace with a VRF device can be made here, or None."""
    if not LINUX:
        return "Linux only"
    for tool in ("unshare", "ip"):
        if not shutil.which(tool):
            return f"no {tool} command"
    p = subprocess.run(UNSHARE + ["ip", "link", "add", VRF, "type", "vrf", "table", "10"],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, timeout=30,
                       check=False)
    if p.returncode:
        return "no VRF device in a user namespace: " + p.stdout.decode("utf-8", "replace").strip()
    return None


class Namespace(unittest.TestCase):
    patterns = ()

    def test_vrf_tests_in_a_network_namespace(self):
        problem = namespace_problem()
        if problem:
            if os.environ.get(REQUIRE):
                self.fail(f"{REQUIRE} is set, but {problem}")
            self.skipTest(problem)
        env = dict(os.environ, **{NETNS: "1"})
        selection = [arg for pattern in self.patterns for arg in ("-k", pattern)]
        p = subprocess.run(UNSHARE + [sys.executable, "-m", "unittest", "-v", *selection, MODULE],
                           cwd=os.path.dirname(os.path.abspath(__file__)), env=env, stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=INNER_TIMEOUT, check=False)
        out = p.stdout.decode("utf-8", "replace")
        self.assertEqual(p.returncode, 0, "VRF tests in the namespace failed:\n" + out)
        self.assertRegex(out, r"\nRan [1-9]", out)
        skipped = [line for line in out.splitlines() if " ... skipped " in line]
        if skipped:
            print("\nskipped in the namespace:\n" + "\n".join(skipped), file=sys.stderr)


# each realm tells the realm and the VRF of the connection; "vrf == ..." is the condition on the VRF
POLICY = """
		profile shell {
			script {
				if (service == shell) {
					set tactest-realm = "$${realm}"
					set tactest-vrf = "$${vrf}"
					if (vrf == "vrf-blue") set tactest-in-vrf = yes
					permit
				}
			}
		}
		ruleset {
			rule { script { profile = shell permit } }
		}
"""

REALMS = """
	realm vrf-blue {
		device blue {
			address = 10.10.10.0/24
			key = bluekey
		}
		user alice {
			password pap = clear bluepw
		}
""" + POLICY + """
	}
	realm tenant {
		device tenant {
			address = 10.10.10.0/24
			key = tenantkey
		}
		user alice {
			password pap = clear tenantpw
		}
""" + POLICY + """
	}
"""


class VrfTestCase(DaemonTestCase):
    # Pytest selects these cases, then runs them together inside the namespace.
    namespace_runner = Namespace

    def connect_vrf(self, port, key, device=None):
        """A connection to ADDRESS:port from the VRF device, or from the default VRF."""
        c = tacacs.Connection((ADDRESS, port), key, timeout=5.0, device=device)
        self.addCleanup(c.close)
        return c

    def seen(self, c, user="alice"):
        r = c.author(user, ["service=shell", "cmd="])
        self.assertTrue(r.ok, r)
        return sorted(a for a in r.args if a.startswith("tactest-"))


class VrfListener(VrfTestCase):
    """A listener with "vrf = vrf-blue" binds to the VRF device: only clients in that VRF reach it."""

    SPAWND = """
	listen { address = 10.10.10.1 port = 49 vrf = vrf-blue }
	listen { address = 10.10.10.1 port = 50 vrf = vrf-blue realm = tenant }
"""
    CONFIG = REALMS

    def test_client_in_the_vrf_gets_the_realm_of_the_vrf_name(self):
        c = self.connect_vrf(49, "bluekey", device=VRF)
        self.assertEqual(c.pap("alice", "bluepw").status_name, "PASS")
        self.assertEqual(self.seen(c), ["tactest-in-vrf=yes", "tactest-realm=" + VRF, "tactest-vrf=" + VRF])

    def test_realm_of_the_listener_wins_over_the_vrf_name(self):
        c = self.connect_vrf(50, "tenantkey", device=VRF)
        self.assertEqual(c.pap("alice", "tenantpw").status_name, "PASS")
        self.assertEqual(self.seen(c), ["tactest-in-vrf=yes", "tactest-realm=tenant", "tactest-vrf=" + VRF])

    def test_client_in_the_default_vrf_does_not_reach_the_listener(self):
        # plain0 has the same address in the default VRF, with no listener on it
        with self.assertRaises(ConnectionRefusedError):
            self.connect_vrf(49, "bluekey")


# the Reply-Message tells the realm and the VRF of the request
RADIUS_POLICY = """
		profile radius {
			script {
				if (aaa.protocol == radius) {
					set radius[Reply-Message] = "$${realm} $${vrf}"
					permit
				}
			}
		}
		ruleset {
			rule { script { profile = radius permit } }
		}
"""

RADIUS_REALMS = """
	include = "%s"
	device plain {
		address = 10.10.10.0/24
		radius.key = plainkey
	}
	user alice {
		password login = clear plainpw
		password pap = login
	}
""" % os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg") + RADIUS_POLICY + """
	realm vrf-blue {
		device blue {
			address = 10.10.10.0/24
			radius.key = bluekey
		}
		user alice {
			password login = clear bluepw
			password pap = login
		}
""" + RADIUS_POLICY + """
	}
"""


class VrfUdpListener(VrfTestCase):
    """A RADIUS/UDP listener with "vrf = vrf-blue" answers a client in that VRF from the VRF.

    spawnd makes a reply socket for each client; that socket must be in the VRF of the listener too.
    """

    SPAWND = """
	listen { address = 10.10.10.1 port = 1812 protocol = UDP vrf = vrf-blue }
	listen { address = 10.10.10.1 port = 1813 protocol = UDP }
"""
    CONFIG = RADIUS_REALMS

    def access_request(self, port, key, password, device=None):
        with radius.Client((ADDRESS, port), key, timeout=5.0, device=device) as c:
            return c.access_request("alice", password, message_authenticator=True)

    def test_client_in_the_vrf_gets_a_reply(self):
        r = self.access_request(1812, "bluekey", "bluepw", device=VRF)
        self.assertEqual((r.code_name, r.get(REPLY_MESSAGE)), ("Access-Accept", [f"{VRF} {VRF}".encode()]), r)

    def test_client_in_the_vrf_gets_a_reject(self):
        r = self.access_request(1812, "bluekey", "wrong", device=VRF)
        self.assertEqual(r.code_name, "Access-Reject", r)

    def test_client_in_the_default_vrf_gets_a_reply_from_the_listener_without_vrf(self):
        r = self.access_request(1813, "plainkey", "plainpw")
        self.assertEqual((r.code_name, r.get(REPLY_MESSAGE)), ("Access-Accept", [b"default "]), r)

    def test_client_in_the_default_vrf_does_not_reach_the_listener(self):
        # plain0 has the same address in the default VRF, with no listener on port 1812
        with self.assertRaises(ConnectionRefusedError):
            self.access_request(1812, "plainkey", "plainpw")


PLAIN = """
	device plain {
		address = 10.10.10.0/24
		key = plainkey
	}
	user alice {
		password pap = clear plainpw
	}
""" + POLICY


# only the device tree of the realm vrf-blue has the trusted proxy (the client in the VRF) and the device of the header
HAPROXY_REALMS = """
	realm vrf-blue {
		device proxy {
			address = 10.10.10.0/24
			key = bluekey
			haproxy auto-detect = yes
		}
		device proxied {
			address = 10.1.2.0/24
			key = proxiedkey
		}
		user alice {
			password pap = clear bluepw
		}
""" + POLICY + """
	}
	realm tenant {
		log connection {
			destination = "$tmp/connection.log"
			connection format = "$${msgid} $${peer.address} $${hint}"
		}
		connection log = connection
		device tenant {
			address = 10.10.10.0/24
			key = tenantkey
		}
		device proxied {
			address = 10.1.2.0/24
			key = proxiedkey
		}
	}
"""


class VrfHaproxyListener(VrfTestCase):
    """A "haproxy = yes" listener in a VRF: the realm of the VRF name decides which peer is a trusted proxy."""

    SPAWND = """
	listen { address = 10.10.10.1 port = 49 vrf = vrf-blue haproxy = yes }
	listen { address = 10.10.10.1 port = 50 vrf = vrf-blue realm = tenant haproxy = yes }
"""
    CONFIG = HAPROXY_REALMS

    def proxied(self, port):
        c = tacacs.Connection((ADDRESS, port), "proxiedkey", timeout=5.0, device=VRF,
                              proxy=tacacs.proxy_v2("10.1.2.3", "10.0.0.1", 40000, 49))
        self.addCleanup(c.close)
        return c

    def test_trusted_proxy_of_the_realm_of_the_vrf(self):
        c = self.proxied(49)
        self.assertEqual(c.pap("alice", "bluepw").status_name, "PASS")
        self.assertEqual(self.seen(c), ["tactest-in-vrf=yes", "tactest-realm=" + VRF, "tactest-vrf=" + VRF])

    def test_device_of_the_realm_of_the_listener_is_no_proxy(self):
        """The listener on port 50 has the realm tenant, where the device of the client has no "haproxy auto-detect".

        The realm has a device for the address in the header too: only the check of the proxy refuses the connection.
        """
        try:
            c = self.proxied(50)
            self.assertTrue(c.closed(), "the daemon kept the connection open")
        except (ConnectionResetError, BrokenPipeError):
            pass
        self.wait_log("connection", "CONN-REJECT 10.10.10.1 peer without haproxy auto-detect = yes\n")


class VrfHaproxyListenerSingleProcess(VrfHaproxyListener):
    """The same with "single process = yes": the worker took the default realm for the check of the proxy."""

    SPAWND = VrfHaproxyListener.SPAWND + "\tsingle process = yes\n"


class VrfListenerUnknownVrf(VrfTestCase):
    """A listener whose VRF does not exist is not bound: it does not take the clients of the default VRF.

    With "bind retry delay", spawnd starts and runs on with the other listeners.
    """

    SPAWND = """
	listen { address = 10.10.10.1 port = 49 vrf = vrf-none bind retry delay = 60 }
	listen { address = 10.10.10.1 port = 50 vrf = vrf-blue }
"""
    CONFIG = REALMS + PLAIN

    def test_client_in_the_default_vrf_does_not_reach_the_listener(self):
        with self.assertRaises(ConnectionRefusedError):
            self.connect_vrf(49, "plainkey")

    def test_the_other_listeners_work(self):
        c = self.connect_vrf(50, "bluekey", device=VRF)
        self.assertEqual(c.pap("alice", "bluepw").status_name, "PASS")


class VrfListenerUnknownVrfAtTheStart(VrfTestCase):
    """At its start, spawnd exits if a listener without "bind retry delay" has a VRF that does not exist."""

    CONFIG = None

    def test_spawnd_exits(self):
        with self.assertRaises(DaemonError) as e:
            self.start_daemon(REALMS + PLAIN, address=ADDRESS,
                              spawnd="\tlisten { address = 10.10.10.1 port = 49 vrf = vrf-none }\n")
        self.assertIn("exited with code %d" % EX_TEMPFAIL, str(e.exception))
        d = self._scratch[-1]
        self.assertEqual(d.exit_code, EX_TEMPFAIL)
        with open(d.stderr_path, errors="replace") as f:
            self.assertIn('listener [10.10.10.1]:49 is not bound and has no "bind retry delay". Exiting.\n', f.read())


class VrfListenerLateVrf(VrfTestCase):
    """With "bind retry delay", a listener whose VRF does not exist yet binds into it once it exists."""

    LATE = "vrf-late"
    SPAWND = f"\tlisten {{ address = 10.10.10.1 port = 49 vrf = {LATE} bind retry delay = 1 }}\n"
    CONFIG = PLAIN

    @classmethod
    def tearDownClass(cls):
        try:
            super().tearDownClass()
        finally:
            subprocess.run(["ip", "link", "del", cls.LATE], check=False, stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL)

    def test_listener_binds_into_the_vrf_once_it_exists(self):
        with self.assertRaises(ConnectionRefusedError):
            self.connect_vrf(49, "plainkey")
        late = f"""\
link add {self.LATE} type vrf table 30
link set {self.LATE} up
link add late0 type dummy
link set late0 master {self.LATE}
addr add {ADDRESS}/24 dev late0
link set late0 up
"""
        subprocess.run(["ip", "-batch", "-"], input=late.encode(), check=True)
        deadline = time.monotonic() + 10
        while True:
            try:
                c = self.connect_vrf(49, "plainkey", device=self.LATE)
                break
            except ConnectionRefusedError:
                if time.monotonic() > deadline:
                    raise
                time.sleep(0.2)
        self.assertEqual(c.pap("alice", "plainpw").status_name, "PASS")
        # still not in the default VRF
        with self.assertRaises(ConnectionRefusedError):
            self.connect_vrf(49, "plainkey")


class L3mdevAccept(VrfTestCase):
    """With net.ipv4.tcp_l3mdev_accept=1 a listener without "vrf" takes the clients of every VRF.

    The daemon then takes the VRF name of the client as realm.
    """

    SPAWND = "\tlisten { address = 10.10.10.1 port = 49 }\n"
    CONFIG = REALMS + """
	device plain {
		address = 10.10.10.0/24
		key = plainkey
	}
	user alice {
		password pap = clear plainpw
	}
""" + POLICY

    SYSCTL = "/proc/sys/net/ipv4/tcp_l3mdev_accept"

    @classmethod
    def setUpClass(cls):
        with open(cls.SYSCTL, "w") as f:
            f.write("1")
        super().setUpClass()

    @classmethod
    def tearDownClass(cls):
        try:
            super().tearDownClass()
        finally:
            with open(cls.SYSCTL, "w") as f:
                f.write("0")

    def test_client_in_the_vrf_gets_the_realm_of_the_vrf_name(self):
        c = self.connect_vrf(49, "bluekey", device=VRF)
        self.assertEqual(c.pap("alice", "bluepw").status_name, "PASS")
        self.assertEqual(self.seen(c), ["tactest-in-vrf=yes", "tactest-realm=" + VRF, "tactest-vrf=" + VRF])

    def test_client_in_the_default_vrf_gets_the_default_realm(self):
        c = self.connect_vrf(49, "plainkey")
        self.assertEqual(c.pap("alice", "plainpw").status_name, "PASS")
        self.assertEqual(self.seen(c), ["tactest-realm=default", "tactest-vrf="])


class VrfListenerProtocolWarning(VrfTestCase):
    """The start-up warning for a listener that takes TACACS+ and RADIUS checks the realm of the VRF name."""

    CONFIG = None
    SPAWND = """
	listen { address = 10.10.10.1 port = 49 vrf = vrf-blue }
	listen { address = 10.10.10.1 port = 50 vrf = vrf-blue realm = tenant }
	listen { address = 10.10.10.1 port = 51 }
"""
    BODY = """
	include = "%s"
	aaa.protocol.allowed = tacacs.tcp
	user alice {
		password pap = clear alicepw
	}
	ruleset {
		rule { script { permit } }
	}
	realm vrf-blue {
		aaa.protocol.allowed = tacacs.tcp, radius.tcp
		device blue {
			address = 10.10.10.0/24
			key = bluekey
		}
		user alice {
			password pap = clear bluepw
		}
		ruleset {
			rule { script { permit } }
		}
	}
	realm tenant { }
""" % os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")
    WARNING = re.compile(r'listener \[([^]]+)\]:(\d+) accepts TACACS\+ and RADIUS; set "aaa\.protocol" to limit it$')

    def warned(self, d):
        with d.connect() as c:      # one worker: it read the listeners before this connection
            self.assertTrue(c.pap("alice", "alicepw").ok)
        with open(d.stderr_path) as f:
            return [m.groups() for m in map(self.WARNING.search, f.read().splitlines()) if m]

    def test_warning_for_the_listener_in_the_realm_of_its_vrf(self):
        d = self.start_daemon(self.BODY, spawnd=self.SPAWND, debug=1 << 14)
        self.assertEqual(self.warned(d), [(ADDRESS, "49")])

    def alternative_name(self):
        """"blue" as an alternative name of the device vrf-blue."""
        add = subprocess.run(["ip", "link", "property", "add", "dev", VRF, "altname", "blue"], stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, check=False)
        if add.returncode:
            self.skipTest("no alternative interface name: " + add.stdout.decode("utf-8", "replace").strip())
        self.addCleanup(subprocess.run, ["ip", "link", "property", "del", "dev", VRF, "altname", "blue"], check=False)

    def take_port(self, port):
        """Port of ADDRESS in the VRF, taken by another socket: a listener there waits for its bind."""
        taken = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.addCleanup(taken.close)
        taken.setsockopt(socket.SOL_SOCKET, socket.SO_BINDTODEVICE, VRF.encode())
        taken.bind((ADDRESS, port))
        taken.listen()

    def test_warning_for_a_listener_with_the_alternative_name_of_its_vrf(self):
        """A connection gets the name of the VRF device, also for "vrf = <alternative name>": the check too."""
        self.alternative_name()
        d = self.start_daemon(self.BODY + "\trealm blue { }\n", spawnd="\tlisten { address = 10.10.10.1 port = 49 vrf = blue }\n",
                              debug=1 << 14)
        self.assertEqual(self.warned(d), [(ADDRESS, "49")])

    def test_warning_for_a_listener_in_a_vrf_that_waits_for_its_bind(self):
        """A listener that cannot bind yet has no socket: the check takes the VRF name of its "vrf" setting."""
        self.take_port(49)
        d = self.start_daemon(self.BODY, spawnd="\tlisten { address = 10.10.10.1 port = 49 vrf = vrf-blue bind retry delay = 60 }\n",
                              debug=1 << 14)
        self.assertEqual(self.warned(d), [(ADDRESS, "49")])

    def test_no_warning_for_the_vrf_of_a_client_with_l3mdev_accept(self):
        """As the manual tells: a listener without "vrf" takes the clients of each VRF, and the check knows no client."""
        def sysctl(value):
            with open(L3mdevAccept.SYSCTL, "w") as f:
                f.write(value)
        sysctl("1")
        self.addCleanup(sysctl, "0")
        d = self.start_daemon(self.BODY, spawnd="\tlisten { address = 10.10.10.1 port = 49 }\n", debug=1 << 14)
        c = self.connect_vrf(49, "bluekey", device=VRF)
        self.assertEqual(c.pap("alice", "bluepw").status_name, "PASS")     # the realm of the VRF of the client
        self.assertEqual(self.warned(d), [])

    def test_warning_for_a_listener_from_inetd_in_a_vrf(self):
        """spawnd started by inetd: the listener from inetd has no "vrf" setting, but its socket is in the VRF."""
        inetd = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.addCleanup(inetd.close)
        inetd.setsockopt(socket.SOL_SOCKET, socket.SO_BINDTODEVICE, VRF.encode())
        inetd.bind((ADDRESS, 52))
        inetd.listen()
        d = self.start_daemon(self.BODY, stdin=inetd, debug=1 << 14)
        self.assertEqual(self.warned(d), [(ADDRESS, "52")])


DNS_POLICY = """
	dns reverse-lookup = yes
	dns timeout = 5
	device plain {
		address = 10.10.10.0/24
		key = plainkey
	}
	user alice {
		password pap = clear plainpw
	}
	profile shell {
		script {
			if (service == shell) {
				set tactest-dnsname = "$${device.dnsname}"
				permit
			}
		}
	}
	ruleset {
		rule { script { profile = shell permit } }
	}
"""


@unittest.skipUnless("ares" in features(), "the DNS code needs a build with c-ares")
class DnsTestCase(VrfTestCase):
    """DNS servers on the same address and port in the VRF and in the default VRF, with other names in their replies."""

    SPAWND = "\tlisten { address = 10.10.10.1 port = 49 }\n"

    @classmethod
    def setUpClass(cls):
        cls.servers = {"vrf": dns.Server("vrf.example", ADDRESS, DNS_PORT, device=VRF),
                       "default": dns.Server("default.example", ADDRESS, DNS_PORT)}
        try:
            super().setUpClass()
        except Exception:
            cls.close_servers()
            raise

    @classmethod
    def close_servers(cls):
        for server in cls.servers.values():
            server.close()

    @classmethod
    def tearDownClass(cls):
        try:
            super().tearDownClass()
        finally:
            cls.close_servers()

    def lookup(self):
        """(the reverse name of the device, {server: queries it got})."""
        seen = self.seen(self.connect_vrf(49, "plainkey"))
        return seen, {name: server.queries for name, server in self.servers.items()}


class DnsServersVrf(DnsTestCase):
    """With "dns servers vrf vrf-blue = ...", the DNS queries of the realm leave from the VRF."""

    CONFIG = """
	dns servers vrf vrf-blue = "10.10.10.1:5353"
""" + DNS_POLICY

    def test_reverse_lookup_goes_to_the_server_in_the_vrf(self):
        seen, queries = self.lookup()
        self.assertEqual((seen, queries["default"]), (["tactest-dnsname=vrf.example"], 0), queries)
        self.assertGreater(queries["vrf"], 0)


class DnsServersVrfChildRealm(DnsTestCase):
    """A child realm that turns reverse lookups on itself uses the "dns servers vrf" of its parent."""

    SPAWND = "\tlisten { address = 10.10.10.1 port = 49 realm = child }\n"
    CONFIG = """
	dns servers vrf vrf-blue = "10.10.10.1:5353"
	realm child {
""" + DNS_POLICY + """
	}
"""

    def test_reverse_lookup_goes_to_the_server_in_the_vrf(self):
        seen, queries = self.lookup()
        self.assertEqual((seen, queries["default"]), (["tactest-dnsname=vrf.example"], 0), queries)
        self.assertGreater(queries["vrf"], 0)


class DnsServersVrfChildRealmDevice(DnsTestCase):
    """The same for a device of a child realm that turns reverse lookups on."""

    SPAWND = "\tlisten { address = 10.10.10.1 port = 49 realm = child }\n"
    CONFIG = """
	dns servers vrf vrf-blue = "10.10.10.1:5353"
	realm child {
		dns timeout = 5
		device plain {
			address = 10.10.10.0/24
			key = plainkey
			dns reverse-lookup = yes
		}
		user alice {
			password pap = clear plainpw
		}
		profile shell {
			script {
				if (service == shell) {
					set tactest-dnsname = "$${device.dnsname}"
					permit
				}
			}
		}
		ruleset {
			rule { script { profile = shell permit } }
		}
	}
"""

    def test_reverse_lookup_goes_to_the_server_in_the_vrf(self):
        seen, queries = self.lookup()
        self.assertEqual((seen, queries["default"]), (["tactest-dnsname=vrf.example"], 0), queries)
        self.assertGreater(queries["vrf"], 0)


class DnsServersVrfTwice(DnsTestCase):
    """A second "dns servers vrf" line replaces the VRF of the first one."""

    CONFIG = """
	dns servers vrf vrf-other = "10.10.10.1:5353"
	dns servers vrf vrf-blue = "10.10.10.1:5353"
""" + DNS_POLICY

    def test_reverse_lookup_goes_to_the_server_in_the_last_vrf(self):
        seen, queries = self.lookup()
        self.assertEqual((seen, queries["default"]), (["tactest-dnsname=vrf.example"], 0), queries)
        self.assertGreater(queries["vrf"], 0)


class DnsServersUnknownVrf(DnsTestCase):
    """A VRF that does not exist: the DNS queries do not leave through the default VRF."""

    CONFIG = """
	dns servers vrf vrf-none = "10.10.10.1:5353"
""" + DNS_POLICY

    def test_no_query_leaves(self):
        self.assertEqual(self.lookup(), (["tactest-dnsname="], {"vrf": 0, "default": 0}))



def load_tests(loader, tests, pattern):
    """The VRF tests only in the namespace; outside it, the test that runs the selected ones there."""
    classes = [VrfListener, VrfUdpListener, VrfHaproxyListener, VrfHaproxyListenerSingleProcess, VrfListenerUnknownVrf,
               VrfListenerUnknownVrfAtTheStart, VrfListenerLateVrf, L3mdevAccept, VrfListenerProtocolWarning, DnsServersVrf,
               DnsServersVrfChildRealm, DnsServersVrfChildRealmDevice, DnsServersVrfTwice, DnsServersUnknownVrf]
    if os.environ.get(NETNS):
        return unittest.TestSuite(loader.loadTestsFromTestCase(cls) for cls in classes)
    test = Namespace("test_vrf_tests_in_a_network_namespace")
    if loader.testNamePatterns and any(loader.getTestCaseNames(cls) for cls in classes):
        test.patterns = loader.testNamePatterns
    elif loader.testNamePatterns and not loader.getTestCaseNames(Namespace):
        return unittest.TestSuite()
    return unittest.TestSuite([test])


if __name__ == "__main__":
    unittest.main()

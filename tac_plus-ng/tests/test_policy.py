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


"""Policy conditions on the device and client address: net objects, their nesting, device tags.

Two addresses without network setup: on Linux all of 127.0.0.0/8 is local,
so a client binds to 127.0.x.y (source=) and the daemon sees another
device address. The client address (rem_addr) is a field of the packet.
Each condition that holds adds an AV pair "tactest-<name>=yes" to the
shell authorization, so one request shows all of them.
"""

import ipaddress
import os
import select
import socket
import threading
import time
import unittest
from unittest import mock

from tactest import LINUX, DaemonTestCase, detect, dns, features, ipv6_available, needs_loopback_net, tacacs

USER = """
	user alice {
		password login = clear alicepw
		password pap = login
	}
"""


def shell_profile(conditions):
    """A profile that sets tactest-<name>=yes for every condition that holds, then permits."""
    lines = "".join("\t\t\t\tif (%s) set tactest-%s = yes\n" % (cond, name) for name, cond in conditions)
    return """
	profile shell {
		script {
			if (service == shell) {
%s				permit
			}
		}
	}
	ruleset {
		rule { script { profile = shell permit } }
	}
""" % lines


class PolicyTestCase(DaemonTestCase):
    def holds(self, source=None, rem_addr="127.0.0.1"):
        """Names of the conditions that hold for a request from source with this rem_addr."""
        r = self.connect(source=source).author("alice", ["service=shell", "cmd="], rem_addr=rem_addr)
        self.assertTrue(r.ok, r)
        return sorted(a[len("tactest-"):-len("=yes")] for a in r.args if a.startswith("tactest-"))


@needs_loopback_net
class NestedNets(PolicyTestCase):
    """#16 and #166: a net matches its own addresses and those of its children, never those of its parent.

    #16: "nas == access-switches" also held for an address only the parent
    net "switches" has. #166 asked for the opposite with "parent = ":
    ef14e36 let a net inherit its parent's addresses, 479e732 took that
    back -- addresses go bottom-up, from a child into its parent, both for
    nested nets and for "parent =".
    """

    CONFIG = USER + """
	net switches {
		address = 127.0.3.0/24
		net access-switches {
			address = 127.0.3.100
		}
	}
	net jump-hosts {
		address = 127.0.4.1
	}
	net automation-hosts {
		address = 127.0.4.3
		parent = jump-hosts
	}
""" + shell_profile([
        ("switches", "device == switches"),
        ("access", "device == access-switches"),
        ("nas-access", "nas == access-switches"),
        ("jump", "device == jump-hosts"),
        ("automation", "device == automation-hosts"),
        ("client-access", "client == access-switches"),
        ("client-automation", "client == automation-hosts"),
        ("client-jump", "client == jump-hosts"),
    ])

    def test_issue16_child_net_does_not_match_an_address_of_its_parent(self):
        self.assertEqual(self.holds("127.0.3.20"), ["switches"])

    def test_issue16_parent_net_matches_an_address_of_its_child(self):
        self.assertEqual(self.holds("127.0.3.100"), ["access", "nas-access", "switches"])

    def test_issue166_net_with_parent_does_not_match_an_address_of_the_parent(self):
        self.assertEqual(self.holds("127.0.4.1"), ["jump"])

    def test_issue166_parent_matches_an_address_of_a_net_naming_it(self):
        self.assertEqual(self.holds("127.0.4.3"), ["automation", "jump"])

    def test_issue16_client_address(self):
        """The same rules for the client address (rem_addr)."""
        self.assertEqual(self.holds(rem_addr="127.0.3.20"), [])
        self.assertEqual(self.holds(rem_addr="127.0.3.100"), ["client-access"])
        self.assertEqual(self.holds(rem_addr="127.0.4.1"), ["client-jump"])
        self.assertEqual(self.holds(rem_addr="127.0.4.3"), ["client-automation", "client-jump"])


@needs_loopback_net
class DeviceAddress(PolicyTestCase):
    """#134: "nas == <net>" stopped matching: the device address kept for the rules was not the one looked up.

    Fixed in 7b112b5: accept_control_common() converted the address to IPv4
    but then copied the IPv6 member of it into the context.
    """

    CONFIG = USER + """
	net net_local {
		address = 127.0.5.7
	}
	device nas5 {
		address = 127.0.5.0/24
		key = tactest
	}
	device nas57 {
		address = 127.0.5.7
		key = tactest
	}
""" + shell_profile([
        ("nas", "nas == net_local"),
        ("device", "device == net_local"),
        ("address", "device.address == 127.0.5.7"),
        ("nas57", "device == nas57"),
        ("nas5", "device == nas5"),
    ])

    def test_issue134_nas_matches_a_net(self):
        self.assertEqual(self.holds("127.0.5.7"), ["address", "device", "nas", "nas57"])

    def test_issue134_other_address_does_not_match(self):
        self.assertEqual(self.holds("127.0.5.8"), ["nas5"])

    def test_most_specific_device_wins(self):
        holds = self.holds("127.0.5.7")
        self.assertIn("nas57", holds)
        self.assertNotIn("nas5", holds)
        self.assertEqual(self.holds("127.0.0.1"), [])


class DeviceTagWithoutTags(PolicyTestCase):
    """#104: "device.tag" in a script while no device has a tag broke authentication and authorization.

    The tree of tag names existed only once a "tag =" had been parsed; the
    condition looked its name up in a tree that wasn't there. No "tag =" in
    this whole configuration, on purpose.
    """

    CONFIG = USER + shell_profile([("bar", "device.tag == bar")])

    def test_issue104_device_tag_without_any_tag(self):
        self.assertTrue(self.connect().pap("alice", "alicepw").ok)
        self.assertEqual(self.holds(), [])


@needs_loopback_net
class DeviceAddressFromHostsFile(DaemonTestCase):
    """A device name in "dns preload file" gives the device those addresses."""

    CONFIG = None

    def test_connection_from_that_address_uses_the_device(self):
        hosts = self.scratch_file("hosts", "127.0.0.9 nas\n")
        d = self.start_daemon("""
	dns preload file = "%s"
	device nas {
		key = naskey
	}
	user alice {
		password pap = clear alicepw
	}
	ruleset {
		rule { script { permit } }
	}
""" % hosts)
        with d.connect(source="127.0.0.9", key="naskey") as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")


@needs_loopback_net
class DeviceAddressFromParentRealmHostsFile(DaemonTestCase):
    """A device in a realm gets the addresses that "dns preload file" of the parent realm gives its name."""

    CONFIG = None

    def test_connection_from_that_address_uses_the_device(self):
        hosts = self.scratch_file("hosts", "127.0.0.9 nas\n")
        d = self.start_daemon("""
	dns preload file = "%s"
	realm lab {
		device nas {
			key = naskey
		}
		user alice {
			password pap = clear alicepw
		}
		ruleset {
			rule { script { permit } }
		}
	}
""" % hosts, listen={"lab": "realm = lab"})
        with d.connect(listener="lab", source="127.0.0.9", key="naskey") as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")


@needs_loopback_net
class DeviceAddressFromOwnRealmHostsFile(DaemonTestCase):
    """A mapping in the realm of the device has priority over the mapping of the parent realm."""

    CONFIG = None

    def test_only_the_address_of_the_own_realm_uses_the_device(self):
        parent_hosts = self.scratch_file("parent-hosts", "127.0.0.9 nas\n")
        lab_hosts = self.scratch_file("lab-hosts", "127.0.0.10 nas\n")
        d = self.start_daemon("""
	dns preload file = "%s"
	realm lab {
		dns preload file = "%s"
		device nas {
			key = naskey
		}
		user alice {
			password pap = clear alicepw
		}
		ruleset {
			rule { script { permit } }
		}
	}
""" % (parent_hosts, lab_hosts), listen={"lab": "realm = lab"})
        with d.connect(listener="lab", source="127.0.0.10", key="naskey") as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        self.assertRejected(daemon=d, listener="lab", source="127.0.0.9", key="naskey", timeout=10.0,
                            request=tacacs.Packet.authen_start(user="alice"))


@needs_loopback_net
@unittest.skipUnless("ares" in features(), "the reverse map needs a build with c-ares")
class DeviceDnsNameFromHostsFile(PolicyTestCase):
    """The first name on a "dns preload file" line is the reverse name of the address (device.dnsname)."""

    CONFIG = None

    def test_first_name_is_the_reverse_name(self):
        hosts = self.scratch_file("hosts", "127.0.6.1 primary alias1\n")
        # add_revmap() keeps nothing without a DNS context; "dns servers" creates it
        self.daemon = self.start_daemon(USER + """
	dns servers = "127.0.0.1"
	dns preload file = "%s"
	device nas {
		address = 127.0.6.0/24
		key = tactest
	}
""" % hosts + shell_profile([
            ("primary", "device.dnsname == primary"),
            ("alias1", "device.dnsname == alias1"),
        ]))
        self.assertEqual(self.holds("127.0.6.1"), ["primary"])
        self.assertEqual(self.holds("127.0.6.2"), [])


@needs_loopback_net
class DnsNameFromPreloadAddress(PolicyTestCase):
    """"dns preload address" gives the reverse name of the address (device.dnsname, client.dnsname).

    The parser stored the bare name where the readers expect a struct revmap, so a
    connection from that address crashed the worker (fixed upstream in 58a4246).
    """

    CONFIG = USER + """
	dns preload address 127.0.6.1 = router.example.com
	dns preload address 127.0.6.32/27 = clients.example.com
	device nas {
		address = 127.0.6.0/24
		key = tactest
	}
""" + shell_profile([
        ("device", "device.dnsname == router.example.com"),
        ("client", "client.dnsname == clients.example.com"),
    ])

    def test_long_names_are_the_reverse_names(self):
        self.assertEqual(self.holds("127.0.6.1"), ["device"])
        self.assertEqual(self.holds("127.0.6.2", rem_addr="127.0.6.33"), ["client"])
        self.assertEqual(self.holds("127.0.6.1", rem_addr="127.0.6.63"), ["client", "device"])
        self.assertEqual(self.holds("127.0.6.2"), [])


class AclAndTimeNegation(PolicyTestCase):
    """"acl != NAME" and "time != NAME" are the negation of "==", as for every other condition.

    The parser built the "!" node for both but returned the condition without it.
    """

    CONFIG = USER + """
	acl trusted {
		if (client.address == 127.0.7.1)
			permit
		deny
	}
	time always { "* * * * *" }
	time never { "* * 30 2 *" }
""" + shell_profile([
        ("acl-eq", "acl == trusted"),
        ("acl-ne", "acl != trusted"),
        ("acl-not-eq", "!(acl == trusted)"),
        ("time-always-eq", "time == always"),
        ("time-always-ne", "time != always"),
        ("time-never-eq", "time == never"),
        ("time-never-ne", "time != never"),
    ])

    def holds_of(self, kind, rem_addr="127.0.0.1"):
        return [h for h in self.holds(rem_addr=rem_addr) if h.startswith(kind + "-")]

    def test_acl_ne_is_the_negation_of_acl_eq(self):
        self.assertEqual(self.holds_of("acl", rem_addr="127.0.7.1"), ["acl-eq"])
        self.assertEqual(self.holds_of("acl", rem_addr="127.0.7.2"), ["acl-ne", "acl-not-eq"])

    def test_time_ne_is_the_negation_of_time_eq(self):
        self.assertEqual(self.holds_of("time"), ["time-always-eq", "time-never-ne"])


@needs_loopback_net
@unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
class DeviceDnsNameFromDnsServer(PolicyTestCase):
    """With "dns reverse-lookup = yes", device.dnsname is the PTR name that the DNS server sends back."""

    CONFIG = None

    def test_reverse_name_of_the_device(self):
        server = dns.Server("nas.example")
        self.addCleanup(server.close)
        # "dns timeout" lets the request wait for the answer; an answer used only after it expires is too late
        self.daemon = self.start_daemon(USER + """
	dns servers = "127.0.0.1:""" + str(server.addr[1]) + """"
	dns reverse-lookup = yes
	dns timeout = 5
	device nas {
		address = 127.0.6.0/24
		key = tactest
	}
""" + shell_profile([
            ("nas-example", "device.dnsname == nas.example"),
        ]))
        start = time.monotonic()
        self.assertEqual(self.holds("127.0.6.1"), ["nas-example"])
        self.assertLess(time.monotonic() - start, 4.0)
        self.assertGreater(server.queries, 0)


@needs_loopback_net
@unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
class DeviceDnsNameFromSecondDnsServer(PolicyTestCase):
    """A first DNS server that never answers: c-ares times out, asks the second one, and the name comes from there."""

    CONFIG = None

    def test_reverse_name_from_the_second_server(self):
        # bound, so no ICMP error tells c-ares that nobody is there; it never reads
        silent = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(silent.close)
        silent.bind(("127.0.0.1", 0))
        server = dns.Server("nas.example")
        self.addCleanup(server.close)
        self.daemon = self.start_daemon(USER + """
	dns servers = "127.0.0.1:%d,127.0.0.1:%d"
	dns reverse-lookup = yes
	dns timeout = 1
	device nas {
		address = 127.0.6.0/24
		key = tactest
	}
""" % (silent.getsockname()[1], server.addr[1]) + shell_profile([
            ("nas-example", "device.dnsname == nas.example"),
        ]))
        # the first requests may go without the name; once c-ares has moved on, the answer is cached
        deadline = time.monotonic() + 20
        while self.holds("127.0.6.1") != ["nas-example"]:
            if time.monotonic() > deadline:
                self.fail("no name after 20 s, %d queries to the second server" % server.queries)
            time.sleep(1)
        self.assertGreater(server.queries, 0)


class HeldDnsServer(dns.Server):
    """A DNS server that answers the queries for a name only once the test released that name."""

    def __init__(self, name):
        self.held, self.released, self.lock = {}, set(), threading.Lock()
        super().__init__(name)

    def serve(self):
        while not self.stop.is_set():
            if select.select([self.sock], [], [], 0.1)[0]:
                query, peer = self.sock.recvfrom(4096)
                qname = dns.question(query)[0]
                with self.lock:
                    self.queries += 1
                    if qname not in self.released:
                        self.held.setdefault(qname, []).append((query, peer))
                        continue
                self.sock.sendto(dns.ptr_reply(query, self.name), peer)

    def wait(self, qname, timeout=10):
        deadline = time.monotonic() + timeout
        while qname not in self.held:
            if time.monotonic() > deadline:
                raise AssertionError(f"no query for {qname}")
            time.sleep(0.01)

    def release(self, qname):
        with self.lock:
            self.released.add(qname)
            held = self.held.pop(qname, [])
        for query, peer in held:
            self.sock.sendto(dns.ptr_reply(query, self.name), peer)


@needs_loopback_net
@unittest.skipUnless(LINUX, "the worker and its TCP sockets from /proc")
@unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
class CanceledReverseLookup(PolicyTestCase):
    """The answer for the device of a closed connection must not end the lookup of a newer connection.

    The worker can give the context of the closed connection to the next one, and the lookups of both have
    that context as their key.
    """

    CONFIG = None

    def test_answer_after_cancel(self):
        server = HeldDnsServer("nas.example")
        self.addCleanup(server.close)
        # quarantine_size_mb=0: ASan gives a released context to the next connection, as glibc can
        # "dns timeout = 0": requests do not wait, so each lookup is still held when its connection closes
        with mock.patch.dict(os.environ, {"ASAN_OPTIONS": "quarantine_size_mb=0"}):
            d = self.start_daemon(USER + """
	dns servers = "127.0.0.1:""" + str(server.addr[1]) + """"
	dns reverse-lookup = yes
	dns timeout = 0
	device nas {
		address = 127.0.6.0/24
		key = tactest
		single-connection = yes
	}
""" + shell_profile([]))
        (worker,) = d.workers()

        def qname(n):
            return f"{n}.6.0.127.in-addr.arpa"

        for n in range(1, 21):
            with d.connect(source=f"127.0.6.{n}", single_connect=True) as c:
                # the worker starts the lookup for the device with the first packet
                self.assertTrue(c.author("alice", ["service=shell", "cmd="]).ok)
                server.wait(qname(n))
                # the answer for the connection before; the reply to the next request comes after the worker read it
                server.release(qname(n - 1))
                self.assertTrue(c.author("alice", ["service=shell", "cmd="]).ok)
            deadline = time.monotonic() + 10
            while detect.tcp_sockets(worker):
                self.assertLess(time.monotonic(), deadline, "the worker did not close the connection")
                time.sleep(0.01)
        server.release(qname(20))
        time.sleep(1)
        with d.connect(source="127.0.6.21") as c:
            self.assertTrue(c.author("alice", ["service=shell", "cmd="]).ok)


@needs_loopback_net
@unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
class ReverseLookupQueryName(PolicyTestCase):
    """The PTR query name has the octets (IPv4) or the nibbles (IPv6) of the whole address in reverse order.

    The DNS server gives the names that the conditions compare only for the expected PTR questions.
    """

    CONFIG = None

    def check(self, device, client, **kw):
        # type PTR (12), class IN (1)
        ptr = {a: (ipaddress.ip_address(a).reverse_pointer, 12, 1) for a in (device, client)}
        server = dns.Server("other.example", answers={ptr[device]: "device.example", ptr[client]: "client.example"})
        self.addCleanup(server.close)
        self.daemon = self.start_daemon(USER + """
	dns servers = "127.0.0.1:%d"
	dns reverse-lookup = yes
	dns timeout = 5
	device nas {
		address = 127.0.6.0/24
		key = tactest
	}
""" % server.addr[1] + shell_profile([
            ("client", "client.dnsname == client.example"),
            ("device", "device.dnsname == device.example"),
        ]), **kw)
        self.assertEqual(self.holds(device, rem_addr=client), ["client", "device"])

    def test_ipv6_client(self):
        self.check("127.0.6.1", "2001:db8:89ab:cdef:123:4567:89ab:cdef")

    def test_ipv4_client(self):
        self.check("127.0.6.1", "192.0.2.10")

    @unittest.skipUnless(ipv6_available(), "no IPv6 on the loopback interface")
    def test_ipv6_device(self):
        self.check("::1", "192.0.2.10", address="::1")


class Alias(PolicyTestCase):
    """An alias puts its tokens where its name is: each token of the alias keeps its whole text."""

    CONFIG = USER + """
	alias shell_attributes { set tactest-alias-with-a-long-token = yes }
	profile shell {
		script {
			if (service == shell) { shell_attributes permit }
		}
	}
	ruleset {
		rule { script { profile = shell permit } }
	}
"""

    def test_alias(self):
        self.assertEqual(self.holds(), ["alias-with-a-long-token"])



class RealmScriptFromAlias(DaemonTestCase):
    """An alias with a whole realm script: the script of the alias runs for each request of the realm."""

    # the condition is outside the alias: sym_normalize_cond_start() copies the text of the file, not of the alias
    CONFIG = USER + """
	acl blocked { if (cmd =~ "^reload") deny }
	alias device_policy { script { acl blocked } }
	device_policy
""" + shell_profile([])

    def test_script_of_the_alias_runs(self):
        for cmd, status in (("show", "PASS_ADD"), ("reload", "FAIL")):
            with self.subTest(cmd=cmd):
                r = self.connect().author("alice", ["service=shell", "cmd=" + cmd])
                self.assertEqual(r.status_name, status, r)


class RegexMatchCaseScope(PolicyTestCase):
    """The regex-match-case of a realm ends with the realm, also after a "script { ... }" of the realm."""

    CONFIG = USER + """
	regex-match-case = yes
	realm other {
		regex-match-case = no
		script { permit }
	}
""" + shell_profile([("upper", 'user =~ "^ALICE"'), ("lower", 'user =~ "^alice"')])

    def test_case_sensitive_after_the_realm(self):
        self.assertEqual(self.holds(), ["lower"])


class RegexMatchCaseAndInclude(PolicyTestCase):
    """A "regex-match-case" setting applies in the order of the text, also before, in and after an included file."""

    CONFIG = None
    RULES = shell_profile([("upper", 'user =~ "^ALICE"'), ("lower", 'user =~ "^alice"')])

    def test_order(self):
        for name, body, inc, holds in (
                ("setting before the include", 'regex-match-case = yes include = "%s"\n',
                 "regex-match-case = no\n" + self.RULES, ["lower", "upper"]),
                ("other setting before the include", 'regex-match-case = no include = "%s"\n',
                 "regex-match-case = yes\n" + self.RULES, ["lower"]),
                ("setting after the include", 'regex-match-case = yes\n\tinclude = "%s"\n\tregex-match-case = no\n' + self.RULES,
                 "# empty\n", ["lower", "upper"]),
                ("setting at the end of the included file", 'include = "%s"\n\tregex-match-case = yes\n' + self.RULES,
                 "regex-match-case = no\n", ["lower"])):
            with self.subTest(name):
                self.daemon = self.start_daemon(USER + "\t" + body % self.scratch_file(name.replace(" ", "-") + ".cfg", inc))
                self.assertEqual(self.holds(), holds)

if __name__ == "__main__":
    unittest.main()

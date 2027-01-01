"""RADIUS/UDP from IPv6 link-local clients.

The interface is the scope of a link-local address (sin6_scope_id). spawnd
binds the reply socket to the destination address of the datagram; for a
link-local address, bind() needs its scope too.

The tests need an interface with link-local addresses. They run again in
a user and network namespace of their own ("unshare --user --net
--map-root-user"), where root of the namespace can make dummy devices;
each has fe80::1 (the clients) and fe80::2 (the server). The whole test
process is in the namespace, so the crash detectors see the daemon as in
every other test.
"""

import os
import select
import shutil
import signal
import socket
import subprocess
import sys
import time
import unittest

from tactest import LINUX, SOURCE, DaemonTestCase, radius, udp_diag_missing
from tactest.daemon import free_udp_port, sigstop, udp_queues_by_inode, udp_sockets

NETNS = "TACTEST_LINKLOCAL_NETNS"
UNSHARE = ["unshare", "--user", "--net", "--map-root-user"]
MODULE = os.path.splitext(os.path.basename(__file__))[0]
DEVICES = ("ll0", "ll1")
CLIENT, SERVER = "fe80::1", "fe80::2"
# one address on both devices: GLOBAL_CLIENT for clients that differ only in the local scope, GLOBAL_SERVER for
# clients that differ only in the remote scope
GLOBAL_CLIENT, GLOBAL_SERVER = "fd00:7ac:11::1", "fd00:7ac:11::2"
SECRET = "radsecret"

NETWORK = "link set lo up\n" + "".join(
    "link add %s type dummy\nlink set %s up\naddr add %s/64 dev %s nodad\naddr add %s/64 dev %s nodad\naddr add %s/64 dev %s nodad\n"
    "addr add %s/64 dev %s nodad\n" % (d, d, CLIENT, d, SERVER, d, GLOBAL_CLIENT, d, GLOBAL_SERVER, d) for d in DEVICES)

POLICY = """
	include = "%s"
	device link-local {
		address = fe80::/10
		address = fd00:7ac:11::/64
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	ruleset {
		rule { script { permit } }
	}
""" % (os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg"), SECRET)


def fresh_namespace():
    """True in a network namespace that nothing has set up: lo, down, is its only interface."""
    return socket.if_nameindex() == [(1, "lo")] and not subprocess.run(
        ["ip", "-o", "link", "show", "up"], stdout=subprocess.PIPE, check=True).stdout.strip()


def setUpModule():
    # never in the namespace of the caller, also if NETNS came from the environment
    if os.environ.get(NETNS) and LINUX and fresh_namespace():
        subprocess.run(["ip", "-batch", "-"], input=NETWORK.encode(), check=True)


def namespace_problem():
    """Why no namespace with dummy devices can be made here, or None."""
    if not LINUX:
        return "Linux only"
    for tool in ("unshare", "ip"):
        if not shutil.which(tool):
            return "no %s command" % tool
    # the IPv6 address too: a kernel without IPv6 makes the device, but not the address
    probe = b"link add ll0 type dummy\naddr add fe80::1/64 dev ll0 nodad\n"
    p = subprocess.run(UNSHARE + ["ip", "-batch", "-"], input=probe, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=30, check=False)
    if p.returncode:
        return "no dummy device with IPv6 in a user namespace: " + p.stdout.decode("utf-8", "replace").strip()
    return None


class Namespace(unittest.TestCase):
    def test_link_local_tests_in_a_network_namespace(self):
        problem = namespace_problem()
        if problem:
            self.skipTest(problem)
        # a session of its own: at the timeout, the daemon of the child goes too, and with it the namespace
        # the queue tests list sockets with sock_diag (CONFIG_INET_UDP_DIAG is optional)
        classes = [MODULE + ".LinkLocal"] + ([] if udp_diag_missing() else [MODULE + ".LinkLocalQueue"])
        from test_radius_udp_queue import c_compiler
        if not udp_diag_missing() and c_compiler():     # the hook of the test is a C build
            classes.append(MODULE + ".LinkLocalReplySocket")
        p = subprocess.Popen(UNSHARE + [sys.executable, "-m", "unittest", "-v"] + classes,
                             cwd=os.path.dirname(os.path.abspath(__file__)), env=dict(os.environ, **{NETNS: "1"}),
                             stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             start_new_session=True)
        try:
            out = p.communicate(timeout=300)[0].decode("utf-8", "replace")
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.communicate()
            raise
        self.assertEqual(p.returncode, 0, "link-local tests in the namespace failed:\n" + out)
        self.assertNotIn("skipped", out, out)
        self.assertRegex(out, r"\nRan [1-9]", out)


class LinkLocalBase(DaemonTestCase):
    CONFIG = None

    def client(self, device, port):
        s = socket.socket(socket.AF_INET6, socket.SOCK_DGRAM)
        self.addCleanup(s.close)
        s.bind((CLIENT, port, 0, socket.if_nametoindex(device)))
        s.settimeout(5.0)
        return s

    def access_request(self, s, device, port):
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"alice"),
                          (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECRET, req.authenticator))]
        s.sendto(req.encode(SECRET, message_authenticator=True), (SERVER, port, 0, socket.if_nametoindex(device)))
        try:
            data, sender = s.recvfrom(65535)
        except TimeoutError:
            self.fail("no reply for the client on %s" % device)
        # a connected RADIUS client takes a reply only from the address and port it sent to
        self.assertEqual((sender[0].split("%")[0], sender[1], sender[3]), (SERVER, port, socket.if_nametoindex(device)))
        r = radius.Packet.decode(data)
        self.assertEqual((r.code_name, r.identifier), ("Access-Accept", req.identifier))


@unittest.skipUnless(os.environ.get(NETNS), "runs in the namespace of Namespace")
class LinkLocal(LinkLocalBase):
    def test_link_local_destination(self):
        port = free_udp_port("::1")   # a new namespace: no other socket has this port on any address
        self.start_daemon(POLICY, spawnd="\tlisten { address = :: port = %d protocol = UDP }\n" % port)
        self.access_request(self.client(DEVICES[0], 0), DEVICES[0], port)


@unittest.skipUnless(os.environ.get(NETNS), "runs in the namespace of Namespace")
class LinkLocalQueue(LinkLocalBase):
    """Two clients with the same address and port on two links send while spawnd is stopped: each gets its reply.

    spawnd must not take the datagram of the second client as one of the first client.
    """

    def same_address_clients(self, port, bind, server):
        clients = []
        for device in DEVICES:
            s = socket.socket(socket.AF_INET6, socket.SOCK_DGRAM)
            self.addCleanup(s.close)
            bind(s, device)
            s.settimeout(5.0)
            clients.append((s, device))
        requests = []

        def listener_queue():
            return sum(q for remote, q in udp_sockets("::", port) if remote is None)
        d_pid = self.daemon.pid
        sigstop(d_pid)
        try:
            for s, device in clients:
                req = radius.Packet(radius.ACCESS_REQUEST)
                req.attributes = [(radius.USER_NAME, b"alice"),
                                  (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECRET, req.authenticator))]
                requests.append(req)
                before = listener_queue()
                s.sendto(req.encode(SECRET, message_authenticator=True), server(device))
                deadline = time.monotonic() + 5.0
                while listener_queue() <= before:
                    self.assertLess(time.monotonic(), deadline, "the datagram from %s is not on the listener" % device)
                    select.select([], [], [], 0.005)
        finally:
            os.kill(d_pid, signal.SIGCONT)
        got = []
        for (s, device), req in zip(clients, requests):
            try:
                r = radius.Packet.decode(s.recvfrom(65535)[0])
                got.append((device, r.code_name, r.identifier == req.identifier))
            except TimeoutError:
                got.append((device, None, False))
        return got

    def start(self):
        port = free_udp_port("::1")
        self.daemon = self.start_daemon(POLICY, spawnd="\tlisten { address = :: port = %d protocol = UDP }\n" % port)
        return port, free_udp_port("::1")

    def test_same_link_local_client_on_two_links(self):
        """The clients differ only in the scope of their address (fe80::1 on each link, to one fd00: server address)."""
        port, cport = self.start()
        got = self.same_address_clients(port, lambda s, device: s.bind((CLIENT, cport, 0, socket.if_nametoindex(device))),
                                        lambda device: (GLOBAL_SERVER, port))
        self.assertEqual(got, [(device, "Access-Accept", True) for device in DEVICES])

    def test_same_global_client_on_two_links(self):
        """The clients differ only in the scope of the server address (one fd00: address on both links)."""
        port, cport = self.start()

        def bind(s, device):
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_BINDTODEVICE, device.encode())
            s.bind((GLOBAL_CLIENT, cport))
        got = self.same_address_clients(port, bind, lambda device: (SERVER, port, 0, socket.if_nametoindex(device)))
        self.assertEqual(got, [(device, "Access-Accept", True) for device in DEVICES])



@unittest.skipUnless(os.environ.get(NETNS), "runs in the namespace of Namespace")
class LinkLocalReplySocket(LinkLocalBase):
    def test_same_link_local_client_of_another_link_on_the_reply_socket(self):
        """Requests of fe80::1 on the second link wait on the reply socket for fe80::1 on the first link.

        They came between bind() and connect() (the hook holds the connect()), and spawnd reads only 32 of them. The
        worker of the first client gets the others; the scope ids differ, so it gives them back to spawnd.
        """
        from test_radius_udp_queue import SpawndHook
        hook = SpawndHook(self)
        port = free_udp_port("::1")
        hook.start_daemon(POLICY, spawnd="\tlisten { address = :: port = %d protocol = UDP }\n"
                          "\tspawn { instances min = 1 instances max = 1 }\n" % port)
        cport = free_udp_port("::1")
        a, b = [self.link_local_client(device, cport) for device in DEVICES]
        hook.arm("pause-before")
        a.sendto(link_local_request(1), (GLOBAL_SERVER, port))
        hook.wait(True)
        held = hook.held_inode()
        ids = set(range(100, 140))
        for i in sorted(ids):
            b.sendto(link_local_request(i), (GLOBAL_SERVER, port))
        size = len(link_local_request(1)) * len(ids)
        deadline = time.monotonic() + 5.0
        while udp_queues_by_inode(GLOBAL_SERVER, port).get(held, 0) < size:
            self.assertLess(time.monotonic(), deadline, "the requests of b are not on the reply socket of a")
            select.select([], [], [], 0.005)
        hook.go()
        self.assertEqual((link_local_replies(b, len(ids), 5.0), link_local_replies(a, 2, 1.0)), (ids, {1}))

    def link_local_client(self, device, port):
        s = socket.socket(socket.AF_INET6, socket.SOCK_DGRAM)
        self.addCleanup(s.close)
        s.bind((CLIENT, port, 0, socket.if_nametoindex(device)))
        return s


def link_local_request(identifier):
    req = radius.Packet(radius.ACCESS_REQUEST, identifier=identifier)
    req.attributes = [(radius.USER_NAME, b"alice"),
                      (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECRET, req.authenticator))]
    return req.encode(SECRET, message_authenticator=True)


def link_local_replies(sock, count, timeout):
    """The identifiers of the replies that come within timeout."""
    got = set()
    deadline = time.monotonic() + timeout
    while len(got) < count and time.monotonic() < deadline:
        r, _, _ = select.select([sock], [], [], max(0.0, deadline - time.monotonic()))
        if r:
            got.add(radius.Packet.decode(sock.recv(4096)).identifier)
    return got

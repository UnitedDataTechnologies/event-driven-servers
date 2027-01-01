"""spawnd gives the datagrams of a new UDP client to one worker: the first datagram and the datagrams of the same
client that wait behind it (SCM_UDPDATA_MORE). The worker reads them before the datagrams on its socket.

The tests stop spawnd (SIGSTOP) while a client sends, and wait until each datagram is on the listener, so spawnd
finds them all in one read.
"""

import os
import select
import shutil
import signal
import socket
import subprocess
import tempfile
import threading
import time
import unittest
import unittest.mock

from tactest import (LINUX, DaemonTestCase, blocked_wchan, features, needs_epoll, needs_loopback_net, needs_udp_diag,
                     needs_unix_diag, needs_wchan, radius, tls, wchan)
from tactest.daemon import (READY_TIMEOUT, cpu_seconds, free_udp_port, sanitizers, sigstop,
                            udp_queues_by_inode, udp_sockets, unix_socket)
import test_tls
from test_process import epoll_set, wait_for
from test_radius import NAS, POLICY, SECRET


def access_request(identifier, secret=SECRET):
    req = radius.Packet(radius.ACCESS_REQUEST, identifier=identifier)
    req.attributes = [(radius.USER_NAME, b"alice"),
                      (radius.USER_PASSWORD, radius.encrypt_password("alicepw", secret.encode(), req.authenticator))]
    return req.encode(secret.encode(), message_authenticator=True)


def replies(sock, count, timeout):
    """The identifiers of the replies that come within timeout."""
    got = set()
    deadline = time.monotonic() + timeout
    while len(got) < count and time.monotonic() < deadline:
        r, _, _ = select.select([sock], [], [], max(0.0, deadline - time.monotonic()))
        if r:
            got.add(radius.Packet.decode(sock.recv(4096)).identifier)
    return got


def listener_queue(address, port):
    """The bytes that wait on the listener (the socket that is not connected) of address and port."""
    return sum(queue for remote, queue in udp_sockets(address, port) if remote is None)


def socket_fds(pid):
    """{fd: socket inode} of pid."""
    out = {}
    for name in os.listdir("/proc/%d/fd" % pid):
        try:
            target = os.readlink("/proc/%d/fd/%s" % (pid, name))
        except FileNotFoundError:   # closed since listdir()
            continue
        if target.startswith("socket:["):
            out[int(name)] = int(target[8:-1])
    return out


def follower_read_tried(master_end, worker, poll_name):
    """True when the worker read the first message of spawnd, and then waits in poll() or closed its socket to spawnd.

    master_end is the inode of the socket of spawnd to the worker.
    """
    peer = unix_socket(master_end)
    worker_end = unix_socket(peer[0]) if peer and peer[0] else None
    if worker_end is None:      # the worker closed its socket
        return True
    return not worker_end[1] and wchan(worker) == poll_name


def send_to_listener(sends):
    """Send each (socket, datagram), and wait until it is on a socket of the listener port that is not connected."""
    for sock, data in sends:
        address, port = sock.getpeername()[:2]
        before = listener_queue(address, port)
        sock.send(data)
        deadline = time.monotonic() + 5.0
        while listener_queue(address, port) <= before:
            if time.monotonic() > deadline:
                raise AssertionError("the datagram is not on the listener %s:%d" % (address, port))
            select.select([], [], [], 0.005)


def send_while_stopped(pid, sends):
    """Stop spawnd (pid), send_to_listener(sends), then let spawnd go on: it finds them all in one read."""
    sigstop(pid)
    try:
        send_to_listener(sends)
    finally:
        os.kill(pid, signal.SIGCONT)


def udp_client(test, d, port=None):
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    test.addCleanup(s.close)
    s.bind((NAS, 0))
    s.connect((d.address, port) if port else d.udp_addr)
    return s


@unittest.skipUnless(LINUX, "SIGSTOP")
@needs_loopback_net
@needs_udp_diag
class RequestsOfOneClient(DaemonTestCase):
    """Requests of one RADIUS client that wait on the listener together: the worker answers each of them."""

    CONFIG = None

    def test_two_requests_get_two_replies(self):
        d = self.start_daemon(POLICY, udp=True)
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, access_request(i)) for i in (1, 2)])
        self.assertEqual(replies(s, 2, 5.0), {1, 2})

    def test_three_requests_get_three_replies(self):
        d = self.start_daemon(POLICY, udp=True)
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, access_request(i)) for i in (1, 2, 3)])
        self.assertEqual(replies(s, 3, 5.0), {1, 2, 3})

    def test_clients_one_after_the_other(self):
        """The queue is empty after each round: the next round appends to it again."""
        d = self.start_daemon(POLICY, udp=True)
        got = []
        for rnd in range(3):
            s = udp_client(self, d)
            ids = {rnd * 10 + i for i in (1, 2)}
            send_while_stopped(d.pid, [(s, access_request(i)) for i in sorted(ids)])
            got.append(replies(s, 2, 5.0))
        self.assertEqual(got, [{1, 2}, {11, 12}, {21, 22}])

    def test_later_request_of_the_client(self):
        """A request after the queued ones comes on the socket of the context."""
        d = self.start_daemon(POLICY, udp=True)
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, access_request(i)) for i in (1, 2)])
        got = replies(s, 2, 5.0)
        s.send(access_request(3))
        self.assertEqual(got | replies(s, 1, 5.0), {1, 2, 3})


    def test_large_second_datagram(self):
        """The second datagram is larger than a RADIUS packet can be: the worker reads past no buffer."""
        d = self.start_daemon(POLICY, udp=True)
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, access_request(1)), (s, b"\x01\x05" + b"\x00" * 4498)])
        self.assertEqual(replies(s, 1, 5.0), {1})

    def test_short_datagram_between_requests(self):
        """A datagram that is no RADIUS packet waits between two requests: the worker drops it, not the next one."""
        d = self.start_daemon(POLICY, udp=True)
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, access_request(1)), (s, b"\x01\x05\x00\x14abcd"), (s, access_request(3))])
        self.assertEqual(replies(s, 2, 5.0), {1, 3})

    def test_datagram_of_another_code_between_requests(self):
        """A datagram with a code that is no RADIUS request waits between two requests: the worker drops only it."""
        d = self.start_daemon(POLICY, udp=True)
        for name, other in (("code 38, Length below the size", DTLS13_RECORD),
                            ("Disconnect-Request, Length equal to the size", b"\x28" + access_request(2)[1:])):
            with self.subTest(name):
                s = udp_client(self, d)
                send_while_stopped(d.pid, [(s, access_request(1)), (s, other), (s, access_request(3))])
                self.assertEqual(replies(s, 2, 5.0), {1, 3})

    def test_short_first_datagram(self):
        """The first datagram of the client is no RADIUS packet: the worker drops it, and answers the requests behind it."""
        d = self.start_daemon(POLICY, udp=True)
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, b"\x01\x05\x00\x14abcd"), (s, access_request(2)), (s, access_request(3))])
        self.assertEqual(replies(s, 2, 5.0), {2, 3})

    def test_may_close_after_each_request(self):
        """"single-connection may-close = yes": the context stays until the worker read all queued requests."""
        d = self.start_daemon(POLICY.replace("radius.key =", "single-connection may-close = yes\n\t\tradius.key ="),
                              udp=True)
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, access_request(i)) for i in (1, 2, 3)])
        self.assertEqual(replies(s, 3, 5.0), {1, 2, 3})


@unittest.skipUnless(LINUX, "workers through /proc")
@needs_loopback_net
class LargeDatagram(DaemonTestCase):
    """A first datagram larger than a RADIUS packet can be (4096 bytes, RFC 2865 3): the worker stays."""

    CONFIG = None
    SPAWND = "\tspawn { instances min = 1 instances max = 1 }\n"

    def check_worker_stays(self, size):
        d = self.start_daemon(POLICY, udp=True, spawnd=self.SPAWND)
        deadline = time.monotonic() + 5.0
        while not d.workers() and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        before = d.workers()
        udp_client(self, d).send(b"\x01\x05" + b"\x00" * (size - 2))
        s = udp_client(self, d)
        s.send(access_request(2))
        self.assertEqual(replies(s, 1, 5.0), {2})
        self.assertEqual(d.workers(), before, d.stderr_tail())

    def test_datagram_of_4500_bytes(self):
        self.check_worker_stays(4500)

    def test_datagram_of_4096_bytes(self):
        self.check_worker_stays(4096)

@unittest.skipUnless(LINUX, "SIGSTOP")
@needs_loopback_net
@needs_udp_diag
class SingleProcessRequestsOfOneClient(DaemonTestCase):
    """"single process = yes": requests of one client that wait together, and a later one."""

    CONFIG = None

    def test_each_request_gets_a_reply(self):
        d = self.start_daemon(POLICY, udp=True, spawnd="\tsingle process = yes\n")
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, access_request(i)) for i in (1, 2)])
        got = replies(s, 2, 5.0)
        s.send(access_request(3))
        self.assertEqual(got | replies(s, 1, 5.0), {1, 2, 3})

    def test_short_first_datagram(self):
        d = self.start_daemon(POLICY, udp=True, spawnd="\tsingle process = yes\n")
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, b"\x01\x05\x00\x14abcd"), (s, access_request(2)), (s, access_request(3))])
        self.assertEqual(replies(s, 2, 5.0), {2, 3})

    def test_datagram_of_another_code_between_requests(self):
        d = self.start_daemon(POLICY, udp=True, spawnd="\tsingle process = yes\n")
        for name, other in (("code 38, Length below the size", DTLS13_RECORD),
                            ("Disconnect-Request, Length equal to the size", b"\x28" + access_request(2)[1:])):
            with self.subTest(name):
                s = udp_client(self, d)
                send_while_stopped(d.pid, [(s, access_request(1)), (s, other), (s, access_request(3))])
                self.assertEqual(replies(s, 2, 5.0), {1, 3})

    def test_short_datagram_between_requests(self):
        d = self.start_daemon(POLICY, udp=True, spawnd="\tsingle process = yes\n")
        s = udp_client(self, d)
        send_while_stopped(d.pid, [(s, access_request(1)), (s, b"\x01\x05\x00\x14abcd"), (s, access_request(3))])
        self.assertEqual(replies(s, 2, 5.0), {1, 3})


def with_length(datagram, length):
    """datagram with another RADIUS Length field."""
    return datagram[:2] + length.to_bytes(2, "big") + datagram[4:]


def large_request(identifier, size, secret=SECRET):
    """A valid Access-Request of size bytes, filled with Reply-Message attributes."""
    req = radius.Packet(radius.ACCESS_REQUEST, identifier=identifier)
    req.attributes = [(radius.USER_NAME, b"alice"),
                      (radius.USER_PASSWORD, radius.encrypt_password("alicepw", secret.encode(), req.authenticator))]
    fill = size - 20 - 7 - 18 - 18     # header, User-Name, User-Password, Message-Authenticator
    while fill:
        n = min(fill, 250) if fill - min(fill, 250) not in (1, 2) else fill - 3
        req.attributes.append((radius.REPLY_MESSAGE, b"x" * (n - 2)))
        fill -= n
    data = req.encode(secret.encode(), message_authenticator=True)
    assert len(data) == size, len(data)
    return data


# a DTLS 1.3 record (unified header 0x26: 8-bit sequence number, length 32): read as RADIUS, code 38 and Length 32
DTLS13_RECORD = b"\x26\x00\x00\x20" + bytes(32)


@needs_loopback_net
class DatagramsOfOneSourcePort(DaemonTestCase):
    """Datagrams of one client port that come one after the other: rad_read() reads each datagram as one packet.

    RFC 2865 3: the receiver drops a packet shorter than its Length field, and ignores the octets after it.
    """

    CONFIG = None
    SPAWND = ""
    PADDING = bytes(7)

    def client(self):
        d = self.start_daemon(POLICY, udp=True, spawnd=self.SPAWND)
        return udp_client(self, d)

    def test_request_after_a_datagram_that_is_no_packet(self):
        """One daemon for all cases; each case sends from a port of its own."""
        d = self.start_daemon(POLICY, udp=True, spawnd=self.SPAWND)
        for name, bad in (("1 byte", b"\x01"), ("19 bytes", access_request(2)[:19]),
                          ("Length 200", with_length(access_request(2), 200)),
                          ("Length 10", with_length(access_request(2), 10)),
                          ("larger than RFC 2865 3 allows", large_request(2, 4500)),
                          ("code 38, Length below the size", DTLS13_RECORD)):
            with self.subTest(name):
                s = udp_client(self, d)
                s.send(access_request(1))
                self.assertEqual(replies(s, 1, 5.0), {1})
                s.send(bad)
                s.send(access_request(3))
                self.assertEqual(replies(s, 1, 5.0), {3})

    def test_later_request_with_padding(self):
        s = self.client()
        s.send(access_request(1))
        self.assertEqual(replies(s, 1, 5.0), {1})
        s.send(access_request(2) + self.PADDING)
        s.send(access_request(3))
        self.assertEqual(replies(s, 2, 5.0), {2, 3})

    def test_first_request_with_padding(self):
        s = self.client()
        s.send(access_request(1) + self.PADDING)
        self.assertEqual(replies(s, 1, 5.0), {1})

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    @needs_udp_diag
    def test_request_after_a_first_datagram_that_is_no_packet(self):
        """The request is on the reply socket when the worker drops the first datagram.

        Worker mode: the request comes after the read of spawnd (the hook holds SCM_UDPDATA). Single process mode: the
        hook holds the connect(); spawnd reads 32 datagrams of the client from the reply socket, and the request
        comes after them.
        """
        hook = SpawndHook(self)
        d = hook.start_daemon(POLICY, udp=True, spawnd=self.SPAWND)
        s = udp_client(self, d)
        hook.arm("pause-after" if self.SPAWND else "pause-send-%d" % SCM_UDPDATA)
        s.send(b"\x01")
        hook.wait(True)
        for _ in range(32 if self.SPAWND else 0):
            s.send(b"\x01")
        s.send(access_request(2))
        wait_queue(*d.udp_addr, s.getsockname())
        hook.go()
        self.assertEqual(replies(s, 1, 5.0), {2})


class DatagramsOfOneSourcePortSingleProcess(DatagramsOfOneSourcePort):
    SPAWND = "\tsingle process = yes\n"


SCM_UDPDATA_MORE = 8     # enum scm_token in mavis/scm.h
SCM_UDPDATA = 7
HOOK_SOURCE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "tactest", "spawnd_hook.c")


def c_compiler():
    """The C compiler for the hook, or None."""
    return shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")


class SpawndHook:
    """tactest/spawnd_hook.c (LD_PRELOAD) in the spawnd of one test: it holds or fails connect() of a reply socket,
    or holds sendmsg() of an SCM message."""

    def __init__(self, test):
        cc = c_compiler()
        if not cc:
            test.skipTest("no C compiler for the LD_PRELOAD hook")
        self.test = test
        self.dir = tempfile.mkdtemp(prefix="tactest-connect-hook-")
        test.addCleanup(shutil.rmtree, self.dir, True)
        self.lib = os.path.join(self.dir, "spawnd_hook.so")
        subprocess.run([cc, "-shared", "-fPIC", "-o", self.lib, HOOK_SOURCE, "-ldl"], check=True, timeout=120,
                       stdin=subprocess.DEVNULL, capture_output=True)

    def start_daemon(self, *args, **kw):
        env = {"LD_PRELOAD": self.lib, "TACTEST_SPAWND_HOOK": self.dir,      # a gcc build: the hook comes before libasan
               "ASAN_OPTIONS": ":".join(filter(None, (os.environ.get("ASAN_OPTIONS"), "verify_asan_link_order=0")))}
        saved = {k: os.environ.get(k) for k in env}
        os.environ.update(env)
        try:
            d = self.test.start_daemon(*args, **kw)
            self.test.addCleanup(self.release)      # before the checks and the stop of the daemon
            return d
        finally:
            for k, v in saved.items():
                if v is None:
                    os.environ.pop(k)
                else:
                    os.environ[k] = v

    def path(self, name):
        return os.path.join(self.dir, name)

    def arm(self, name):
        open(self.path(name), "w").close()

    def release(self):
        """Let a held spawnd go on, for the end of a test that failed."""
        if os.path.exists(self.path("paused")):
            self.arm("go")

    def held_inode(self):
        """The inode of the socket that the hook holds."""
        with open(self.path("paused")) as f:
            return int(f.read())

    def wait(self, exists, timeout=5.0):
        deadline = time.monotonic() + timeout
        while os.path.exists(self.path("paused")) != exists:
            if time.monotonic() > deadline:
                raise AssertionError("spawnd is %s held" % ("not" if exists else "still"))
            select.select([], [], [], 0.005)

    def go(self):
        self.test.assertTrue(os.path.exists(self.path("paused")), "the hook let spawnd go before the test")
        self.arm("go")
        self.wait(False)


def wait_queue(address, port, remote, timeout=5.0):
    """Wait until a datagram is on the socket of address and port that is connected to remote."""
    deadline = time.monotonic() + timeout
    while not any(r == remote and q for r, q in udp_sockets(address, port)):
        if time.monotonic() > deadline:
            raise AssertionError("no datagram on the socket for %s" % (remote,))
        select.select([], [], [], 0.005)


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
@needs_loopback_net
@needs_udp_diag
class DatagramOnTheReplySocket(DaemonTestCase):
    """A datagram of the client on the new reply socket, before spawnd gives that socket to the worker.

    The reply socket has no IP_PKTINFO: spawnd takes the destination address of the first datagram, to which the
    socket is bound. The datagram goes to the worker with the first one, and its reply comes from that address.
    """

    CONFIG = None

    def test_reply_from_the_address_of_the_request(self):
        hook = SpawndHook(self)
        port = free_udp_port("0.0.0.0")
        hook.start_daemon(POLICY, spawnd="\tlisten { address = 0.0.0.0 port = %d protocol = UDP }\n" % port)
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(s.close)
        s.bind((NAS, 0))
        s.connect(("127.0.0.2", port))
        hook.arm("pause-after")
        s.send(access_request(1))
        hook.wait(True)
        s.send(access_request(2))
        wait_queue("127.0.0.2", port, s.getsockname())
        hook.go()
        self.assertEqual(replies(s, 2, 5.0), {1, 2})


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build, /proc")
@needs_loopback_net
@needs_udp_diag
@needs_unix_diag
@needs_wchan
class FollowerAfterTheWorkerRead(DaemonTestCase):
    """The worker reads the first datagram of a client before spawnd sent the next one (SCM_UDPDATA_MORE)."""

    CONFIG = None
    SPAWND = "\tspawn { instances min = 1 instances max = 1 }\n"

    def test_worker_waits_for_the_next_datagram(self):
        poll_name = blocked_wchan("select.poll().poll()")
        hook = SpawndHook(self)
        d = hook.start_daemon(POLICY, udp=True, spawnd=self.SPAWND)
        (worker,) = d.workers()
        a = udp_client(self, d)
        hook.arm("pause-send-%d" % SCM_UDPDATA_MORE)
        send_while_stopped(d.pid, [(a, access_request(i)) for i in (1, 2)])
        hook.wait(True)
        master_end = hook.held_inode()     # the hook holds the send of the follower on it
        deadline = time.monotonic() + 5.0
        while not follower_read_tried(master_end, worker, poll_name):
            self.assertLess(time.monotonic(), deadline, "the worker does not read the first datagram")
            select.select([], [], [], 0.005)
        hook.go()
        self.assertEqual((replies(a, 2, 5.0), list(d.workers())), ({1, 2}, [worker]))


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
@needs_loopback_net
@needs_udp_diag
class NextDatagramOnTheListener(DaemonTestCase):
    """The next datagram of a queued client waits on the listener: spawnd reads it with the queued one."""

    CONFIG = None

    def test_one_socket_for_the_client(self):
        hook = SpawndHook(self)
        d = hook.start_daemon(POLICY, udp=True)
        a, b = udp_client(self, d), udp_client(self, d)
        hook.arm("pause-send-%d" % SCM_UDPDATA)
        send_while_stopped(d.pid, [(a, access_request(1)), (b, access_request(2))])
        hook.wait(True)     # spawnd has the socket of a, and b waits in its queue
        send_to_listener([(b, access_request(3))])
        hook.go()
        got = replies(a, 1, 5.0) | replies(b, 2, 5.0)
        client = b.getsockname()
        sockets = [remote for remote, _ in udp_sockets(*d.udp_addr) if remote == client]
        self.assertEqual((got, len(sockets)), ({1, 2, 3}, 1))


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
@needs_loopback_net
@needs_udp_diag
class DatagramsOfAnotherClientOnTheReplySocket(DaemonTestCase):
    """Datagrams of client B that come between bind() and connect() of the reply socket for client A.

    That socket is bound to the address and port of the listener, and it is newer, so it gets them. spawnd reads up to
    32 of them from it after the connect(). The worker of A gets the others, and gives them back to spawnd. (The
    kernel can also put a datagram there after the read of spawnd: from a lookup on another CPU before the connect().)
    """

    CONFIG = None
    SPAWND = "\tspawn { instances min = 1 instances max = 1 }\n"

    def replies_of_both(self, first):
        """The replies to a (first datagram first) and to 40 requests of b that wait on the reply socket of a."""
        hook = SpawndHook(self)
        d = hook.start_daemon(POLICY, udp=True, spawnd=self.SPAWND)
        a, b = udp_client(self, d), udp_client(self, d)
        hook.arm("pause-before")
        a.send(first)
        hook.wait(True)
        held = hook.held_inode()
        ids = set(range(100, 140))
        send_to_listener([(b, access_request(i)) for i in sorted(ids)])
        queues = udp_queues_by_inode(*d.udp_addr)
        self.assertEqual(queues.get(held, 0), sum(queues.values()), "the datagrams of b are not all on the reply socket")
        hook.go()
        got_b = replies(b, len(ids), 5.0)
        return replies(a, 2, 1.0), got_b, ids

    def test_each_client_gets_its_replies(self):
        got_a, got_b, ids = self.replies_of_both(access_request(1))
        self.assertEqual((got_a, got_b), ({1}, ids))

    def test_first_datagram_that_is_no_packet(self):
        """The worker of a drops its first datagram and reads the reply socket: the requests of b go back to spawnd."""
        got_a, got_b, ids = self.replies_of_both(b"\x01")
        self.assertEqual((got_a, got_b), (set(), ids))


class DatagramsOfAnotherClientOnTheReplySocketSingleProcess(DatagramsOfAnotherClientOnTheReplySocket):
    SPAWND = "\tsingle process = yes\n"


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build, /proc")
@needs_loopback_net
@needs_udp_diag
class ReplySocketError(DaemonTestCase):
    """connect() of the reply socket fails for a queued datagram: spawnd stops its timer and reads the listener again."""

    CONFIG = None

    def test_spawnd_waits_for_the_next_datagram(self):
        hook = SpawndHook(self)
        d = hook.start_daemon(POLICY, udp=True)
        a, b, c = udp_client(self, d), udp_client(self, d), udp_client(self, d)
        hook.arm("pause-after")
        a.send(access_request(1))
        hook.wait(True)
        send_to_listener([(b, access_request(2))])     # queued behind a: the timer of spawnd reads it
        hook.arm("fail")
        hook.go()
        deadline = time.monotonic() + 5.0
        while not os.path.exists(hook.path("failed")):
            self.assertLess(time.monotonic(), deadline, "spawnd did not connect the reply socket of b")
            select.select([], [], [], 0.01)
        os.unlink(hook.path("fail"))
        before = cpu_seconds(d.pid)
        time.sleep(1.0)
        busy = cpu_seconds(d.pid) - before
        c.send(access_request(3))
        self.assertEqual((replies(a, 1, 5.0), replies(c, 1, 5.0), busy < 0.5), ({1}, {3}, True), busy)


@unittest.skipUnless(LINUX, "SIGSTOP")
@needs_loopback_net
@needs_udp_diag
class UserLimit(DaemonTestCase):
    """"users max" with datagrams in the queue (overload = queue). The end of the worker frees the slots."""

    CONFIG = None

    def served_after_the_worker_ends(self, d, clients):
        """The number of replies before the end of the first worker, and the replies of the clients after it.

        Client i sends request i.
        """
        (worker,) = d.workers()
        send_while_stopped(d.pid, [(c, access_request(i)) for i, c in enumerate(clients)])
        before = [replies(c, 1, 2.0) for c in clients]
        self.assertEqual(list(d.workers()), [worker])
        os.kill(worker, signal.SIGKILL)
        return sum(map(bool, before)), [b or replies(c, 1, 10.0) for b, c in zip(before, clients)]

    def test_queued_datagram_after_a_free_slot(self):
        """The queued datagram gets its context when a slot is free again, without a new datagram."""
        d = self.start_daemon(POLICY, udp=True, check=False,
                              spawnd="\tspawn { instances min = 1 instances max = 1 users max = 1 }\n")
        before, after = self.served_after_the_worker_ends(d, [udp_client(self, d), udp_client(self, d)])
        self.assertEqual((before, after), (1, [{0}, {1}]))

    def test_queue_of_another_listener_at_the_limit(self):
        """The timer of another listener does not give a datagram to a worker without a free slot."""
        d = self.start_daemon(POLICY, udp=True, listen={"udp2": "protocol = UDP"}, check=False,
                              spawnd="\tspawn { instances min = 1 instances max = 1 users max = 2 }\n")
        clients = [udp_client(self, d), udp_client(self, d), udp_client(self, d, d.ports["udp2"]),
                   udp_client(self, d, d.ports["udp2"])]
        before, after = self.served_after_the_worker_ends(d, clients)
        self.assertEqual((before, after, d.proc.poll()), (2, [{0}, {1}, {2}, {3}], None))

    @needs_epoll
    def test_no_slot_at_all(self):
        """"users max = 0": spawnd turns the UDP listener off (epoll) and does not read it again and again."""
        with unittest.mock.patch.dict(os.environ, {"IO_POLL_MECHANISM": "4"}):
            d = self.start_daemon(POLICY, udp=True, check=False,
                                  spawnd="\tspawn { instances min = 1 instances max = 1 users max = 0 }\n")
        (fd,) = [fd for fd, inode in socket_fds(d.pid).items() if inode in udp_queues_by_inode(*d.udp_addr)]
        deadline = time.monotonic() + 5.0
        while not epoll_set(d.pid)[1].get(fd, 0) & select.EPOLLIN:     # the first epoll_wait() sets the events
            self.assertLess(time.monotonic(), deadline, "spawnd does not read its UDP listener")
            select.select([], [], [], 0.01)
        c = udp_client(self, d)
        c.send(access_request(1))
        while not listener_queue(*d.udp_addr):
            self.assertLess(time.monotonic(), deadline, "the datagram is not on the listener")
            select.select([], [], [], 0.01)
        while epoll_set(d.pid)[1][fd] & select.EPOLLIN:
            self.assertLess(time.monotonic(), deadline, "spawnd reads the listener without a free slot")
            select.select([], [], [], 0.01)
        before = cpu_seconds(d.pid)
        time.sleep(1.0)
        busy = cpu_seconds(d.pid) - before
        self.assertEqual((replies(c, 1, 1.0), busy < 0.5, d.proc.poll()), (set(), True, None), busy)


@unittest.skipUnless(LINUX, "SIGSTOP")
@needs_loopback_net
@needs_udp_diag
class UserLimitClose(DaemonTestCase):
    """"overload = close" at the user limit: spawnd drops the datagrams, as it closes TCP connections."""

    CONFIG = None

    def test_datagrams_dropped_at_the_limit(self):
        """The timer of the queue takes the last slot (b): spawnd reads and drops the datagram of c."""
        d = self.start_daemon(POLICY, udp=True, check=False,
                              spawnd="\toverload = close\n\tspawn { instances min = 1 instances max = 1 users max = 2 }\n")
        (worker,) = d.workers()
        a, b, c = udp_client(self, d), udp_client(self, d), udp_client(self, d)
        send_while_stopped(d.pid, [(a, access_request(1)), (b, access_request(2))])
        got = replies(a, 1, 5.0) | replies(b, 1, 5.0)
        c.send(access_request(3))
        deadline = time.monotonic() + 5.0
        while listener_queue(*d.udp_addr):
            self.assertLess(time.monotonic(), deadline, "spawnd does not read the listener at the limit")
            select.select([], [], [], 0.01)
        os.kill(worker, signal.SIGKILL)
        served = self.served(d)
        self.assertEqual((got, served, replies(c, 1, 0.5)), ({1, 2}, True, set()))

    def test_queued_datagram_dropped_at_the_limit(self):
        """The first datagram takes the last slot: spawnd drops the datagram of b, which waits in the queue."""
        d = self.start_daemon(POLICY, udp=True, check=False,
                              spawnd="\toverload = close\n\tspawn { instances min = 1 instances max = 1 users max = 1 }\n")
        (worker,) = d.workers()
        a, b = udp_client(self, d), udp_client(self, d)
        send_while_stopped(d.pid, [(a, access_request(1)), (b, access_request(2))])
        got_a = replies(a, 1, 5.0)
        # spawnd counts the user after it passed the datagram: served() must not see the count from before
        wait_for(self, lambda: d.users() == 1, "spawnd does not count the user of the first datagram")
        os.kill(worker, signal.SIGKILL)
        served = self.served(d)
        self.assertEqual((got_a, served, replies(b, 1, 0.5)), ({1}, True, set()))

    def served(self, d):
        """A new client gets a reply: the slots are free again after the end of the worker.

        spawnd passes its queue in order: a dropped datagram that it kept would get its reply before this one.
        """
        # spawnd sees the end of the worker only at a tick of periodics(); at the limit it drops this request too
        wait_for(self, lambda: d.users() == 0, "spawnd did not release the slots of the worker", READY_TIMEOUT)
        s = udp_client(self, d)
        s.send(access_request(9))
        return replies(s, 1, 10.0) == {9}


@unittest.skipUnless(LINUX, "SIGSTOP, the user count from the process title")
@needs_loopback_net
@needs_udp_diag
class SingleProcessUserLimit(DaemonTestCase):
    """"single process = yes": spawnd opens its listeners again when a user ends after the user limit.

    In single-process mode no SCM_DONE came to spawnd, so it kept its listeners off after the limit: with
    "overload = queue" no new client got a reply, and with "overload = close" spawnd dropped the datagrams of other
    clients that waited in the queue of a UDP listener below the limit.
    """

    CONFIG = None

    def after_the_limit(self, overload):
        """A daemon whose two TACACS+ connections took both user slots and then ended."""
        d = self.start_daemon(POLICY, udp=True, check=False,
                              spawnd="\tsingle process = yes\n\toverload = %s\n\tspawn { users max = 2 }\n" % overload)
        with d.connect() as c1, d.connect() as c2:
            self.assertFalse(c1.pap("nobody", "x").ok)
            self.assertFalse(c2.pap("nobody", "x").ok)
        deadline = time.monotonic() + 5.0
        while d.users() and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertEqual(d.users(), 0, "users after the end of the TACACS+ connections")
        return d

    def test_queue(self):
        d = self.after_the_limit("queue")
        s = udp_client(self, d)
        s.send(access_request(1))
        self.assertEqual(replies(s, 1, 5.0), {1})

    def test_close(self):
        d = self.after_the_limit("close")
        b, c = udp_client(self, d), udp_client(self, d)
        send_while_stopped(d.pid, [(b, access_request(1)), (c, access_request(2))])
        self.assertEqual((replies(b, 1, 5.0), replies(c, 1, 5.0)), ({1}, {2}))


@unittest.skipUnless(LINUX, "SIGSTOP")
@needs_loopback_net
@needs_udp_diag
class RequestsOnTheReplySocket(DaemonTestCase):
    """Requests that wait on the reply socket of a client in the worker: the worker answers each of them.

    The socket stays readable until the worker read the last request. The worker must send the replies meanwhile:
    at 64 replies in the output queue it ends the context, and the client gets no reply.
    """

    CONFIG = None

    def test_100_requests_get_100_replies(self):
        d = self.start_daemon(POLICY, udp=True)
        s = udp_client(self, d)
        s.send(access_request(0))
        self.assertEqual(replies(s, 1, 5.0), {0})     # the worker has the reply socket now
        (worker,) = d.workers()

        def queue():
            return sum(q for remote, q in udp_sockets(*d.udp_addr) if remote == s.getsockname())
        sigstop(worker)
        try:
            for i in range(1, 101):
                before = queue()
                s.send(access_request(i))
                deadline = time.monotonic() + 5.0
                while queue() <= before:
                    self.assertLess(time.monotonic(), deadline, "request %d is not on the reply socket" % i)
                    select.select([], [], [], 0.005)
        finally:
            os.kill(worker, signal.SIGCONT)
        self.assertEqual(replies(s, 100, 10.0), set(range(1, 101)))


@unittest.skipUnless(LINUX, "/proc")
@needs_loopback_net
class FloodFromOneClient(DaemonTestCase):
    """A client that sends without a pause: the memory of spawnd stays, and other clients get replies."""

    CONFIG = None

    def test_spawnd_memory_and_other_clients(self):
        d = self.start_daemon(POLICY, udp=True)

        def rss():
            with open("/proc/%d/status" % d.pid) as f:
                return next(int(line.split()[1]) for line in f if line.startswith("VmRSS:"))
        before = rss()
        done = threading.Event()
        sent = [0]
        errors = []

        def flood():
            packets = [access_request(i) for i in range(256)]
            try:
                with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as f:
                    f.bind((NAS, 0))
                    f.connect(d.udp_addr)
                    f.setblocking(False)
                    i = 0
                    while not done.is_set():
                        try:
                            f.send(packets[i & 0xff])
                            sent[0] += 1
                        except BlockingIOError:
                            pass
                        i += 1
            except Exception as e:      # for the test, after join()
                errors.append(e)
        t = threading.Thread(target=flood)
        t.start()
        try:
            served = []
            for i in range(4):
                start = sent[0]
                select.select([], [], [], 1.0)
                self.assertGreater(sent[0] - start, 1000, "the flood stopped: %r" % errors)
                s = udp_client(self, d)
                s.send(access_request(i))
                served.append(replies(s, 1, 3.0) == {i})
        finally:
            done.set()
            t.join()
        self.assertEqual(errors, [])
        if "address" not in sanitizers("tac_plus-ng"):     # ASan keeps freed memory in its quarantine
            self.assertLess(rss() - before, 16 * 1024, "kB more in spawnd after the flood")
        self.assertEqual(served, [True] * 4)


def client_hello_fragment(data):
    """(message length, fragment offset, fragment length) of a datagram with a DTLS ClientHello fragment, or None."""
    if len(data) < 25 or data[0] != 22 or data[13] != 1:     # record type handshake, message type ClientHello
        return None
    return tuple(int.from_bytes(data[i:i + 3], "big") for i in (14, 19, 22))


def covers(ranges, length):
    """True if the fragments {(offset, length)} cover bytes 0 to length of a message."""
    end = 0
    for offset, size in sorted(ranges):
        if offset > end:
            return False
        end = max(end, offset + size)
    return end >= length


class FirstFlightRelay:
    """A UDP relay from s_client to a DTLS listener.

    It keeps the datagrams of the ClientHello until its fragments cover it, sends them while spawnd is stopped, and
    then passes all datagrams in both directions. It drops a retransmission of the first flight before the first
    answer of the daemon: the daemon must not need it.
    """

    def __init__(self, test, daemon, port):
        self.daemon = daemon
        self.front = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        test.addCleanup(self.front.close)
        self.front.bind((daemon.address, 0))
        self.back = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        test.addCleanup(self.back.close)
        # a test port: the daemon ignores a new handshake from the port of a session that it still has
        self.back.bind((daemon.address, free_udp_port(daemon.address)))
        self.back.connect((daemon.address, port))
        self.first_flight = []      # the sizes of the ClientHello datagrams
        self.error = None
        self.done = threading.Event()
        self.thread = threading.Thread(target=self.run, daemon=True)
        self.thread.start()
        test.addCleanup(self.close)

    @property
    def addr(self):
        return self.front.getsockname()

    def run(self):
        client, held, ranges, answered = None, [], set(), False
        try:
            while not self.done.is_set():
                r, _, _ = select.select([self.front, self.back], [], [], 0.05)
                if self.front in r:
                    data, client = self.front.recvfrom(65536)
                    if self.first_flight:
                        if answered or client_hello_fragment(data) is None:
                            self.back.send(data)
                    else:
                        fragment = client_hello_fragment(data)
                        if fragment is None:
                            raise AssertionError("the first datagram of s_client is no ClientHello: %r" % data[:32])
                        held.append(data)
                        ranges.add(fragment[1:])
                        if covers(ranges, fragment[0]):
                            send_while_stopped(self.daemon.pid, [(self.back, h) for h in held])
                            self.first_flight = [len(h) for h in held]
                if self.back in r:
                    data = self.back.recv(65536)
                    answered = True
                    if client:
                        self.front.sendto(data, client)
        except Exception as e:      # for the test, in close()
            self.error = e

    def close(self):
        self.done.set()
        self.thread.join(10.0)
        if self.thread.is_alive():
            raise AssertionError("the relay thread does not stop")


@unittest.skipUnless(LINUX, "SIGSTOP")
@needs_udp_diag
class DtlsClientHelloInMoreDatagrams(test_tls.TlsTestCase):
    """A ClientHello in 2 or 3 datagrams: spawnd gives them to the worker together, and the worker reads them all.

    DTLS 1.3 with the key share of X25519MLKEM768 is 2 datagrams at a path MTU of 1280. A
    DTLS 1.2 ClientHello with all cipher suites is 2 datagrams at an MTU of 256, and 3 with a long server name.
    """

    BODY = None     # a daemon for each test: a test must not leave spawnd a queue for the next one

    @classmethod
    def setUpClass(cls):
        if not tls.dtls_client_available():
            raise unittest.SkipTest("openssl s_client has no DTLS or no -bind")
        super().setUpClass()

    def login(self, version, options):
        """The reply code, the number of ClientHello datagrams, and the number of sockets of the client in the daemon."""
        d = self.start_daemon(test_tls.RadiusOverDtls.BODY % self.paths, listen=test_tls.RadiusOverDtls.LISTEN)
        before = d.workers()
        relay = FirstFlightRelay(self, d, d.ports["dtls"])
        sock = tls.DtlsSocket(relay.addr, self.ca.cert, self.certs["certnas"], timeout=10.0, version=version,
                              cipher="ALL", options=options)
        c = self.radius("radius/dtls", daemon=d, listener="dtls", sock=sock, timeout=10.0)
        try:
            code = c.access_request("alice", "alicepw").code_name
        except (TimeoutError, ConnectionError) as e:
            code = repr(e)[:300]
        self.assertIsNone(relay.error)
        self.assertEqual(set(before) - set(d.workers()), set(), "a worker is gone:\n" + d.stderr_tail())
        client = relay.back.getsockname()
        sockets = [remote for remote, _ in udp_sockets(d.address, d.ports["dtls"]) if remote == client]
        return code, len(relay.first_flight), len(sockets)

    def test_dtls12_one_datagram(self):
        self.assertEqual(self.login("-dtls1_2", ["-mtu", "1500"]), ("Access-Accept", 1, 1))

    def test_dtls12_two_datagrams(self):
        self.assertEqual(self.login("-dtls1_2", ["-mtu", "256"]), ("Access-Accept", 2, 1))

    def test_dtls13_two_datagrams(self):
        """The key share of X25519MLKEM768 makes the two datagrams, not the default groups of the client."""
        if "dtls1.3" not in features() or not tls.dtls_client_available("-dtls1_3"):
            self.skipTest("no DTLS 1.3 in tac_plus-ng or in openssl s_client")
        if not tls.client_has_group("X25519MLKEM768"):
            self.skipTest("openssl s_client has no group X25519MLKEM768")
        self.assertEqual(self.login("-dtls1_3", ["-mtu", "1280", "-groups", test_tls.MLKEM_GROUPS]),
                         ("Access-Accept", 2, 1))

    @needs_loopback_net
    def test_plain_radius_behind_a_short_dtls_record(self):
        """"tls = auto": a datagram that starts as a DTLS record waits between two plain RADIUS requests."""
        d = self.start_daemon(test_tls.RadiusOverDtls.BODY % self.paths, listen={"dtls": "protocol = UDP tls = auto"})
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(s.close)
        s.bind(("127.0.0.9", 0))
        s.connect((d.address, d.ports["dtls"]))
        send_while_stopped(d.pid, [(s, access_request(1, "radsecret")), (s, b"\x16\xfe\xfd\x00\x00\x00"),
                                   (s, access_request(3, "radsecret"))])
        self.assertEqual(replies(s, 2, 5.0), {1, 3})

    def test_dtls12_three_datagrams(self):
        """Two datagrams wait behind the first one: both go with it."""
        name = ".".join(c * 60 for c in "abc") + ".tactest"
        self.assertEqual(self.login("-dtls1_2", ["-mtu", "256", "-servername", name]), ("Access-Accept", 3, 1))

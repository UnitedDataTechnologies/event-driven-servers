"""The output queue of a TCP connection: its limit, and a burst of requests below the kernel buffers.

ReplyQueueLimit: a client that does not read its replies. Past the limit of queued replies the daemon drops the
connection. The daemon finds the full queue while it still handles a request, so it must not free the connection
there. A crash is invisible to the client (spawnd starts a new worker); the crash detectors that run after every test
(tactest/detect.py) find it.

The queue grows only while the kernel buffers of the connection are full. On loopback the send buffer of the daemon
grows to several MB, so these tests run in a user and network namespace of their own: Namespace runs this module again
under "unshare --user --net --map-root-user" with TACTEST_REPLY_QUEUE_NETNS set and a small tcp_wmem, and only there
the ReplyQueueLimit tests load (load_tests). The client has a small receive buffer and a large send buffer: it sends
far ahead of the daemon, so its requests do not wait for the acknowledgements of the daemon.
ReplyQueueLimit also ends the least recently used connection while its replies wait in the context.

BurstWithReplies: a client that sends more requests than the queue limit in one burst, and then reads its replies.
"""

import os
import shutil
import signal
import socket
import struct
import subprocess
import sys
import time
import unittest
from unittest import mock

from tactest import (LINUX, SOURCE, DaemonTestCase, epoll_missing, needs_loopback_net, radius, stop_in_epoll_wait,
                     tacacs, wchan_missing)
from tactest.daemon import spawnd_queue, unix_diag_missing

NETNS = "TACTEST_REPLY_QUEUE_NETNS"
LRU_PROBLEM = "TACTEST_REPLY_QUEUE_LRU_PROBLEM"     # why the LRU end test cannot run here
LRU_TEST = "test_ended_connection_sends_no_queued_reply_at_its_write_event"
UNSHARE = ["unshare", "--user", "--net", "--map-root-user"]
# min, default and max of the send buffer of each TCP socket; a small tcp_rmem makes the daemon drop requests
TCP_WMEM = "4096 4096 4096"
INNER_TIMEOUT = 300
# __name__ is __main__ when the file runs directly
MODULE = os.path.splitext(os.path.basename(__file__))[0]

SECRET = "radsecret"
POLICY = """
	include = "%s"
	debug redirect = "$tmp/report.log"
	debug = 1
	device radius-nas {
		address = 127.0.0.6
		key = tactest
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
# the longest flood; the requests that the send buffer of the client holds are not yet read by the daemon
FLOOD_TIME = 20.0
BURST = 200             # more than the queue limit
TIMEOUT = 10.0

SLOW_RTO = "127.0.0.7"  # the daemon address of the LRU end test: the route to it has rto_min 60 s


def network(slow_route):
    """The setup of the namespace: lo up, then the small send buffers, and with slow_route the route to SLOW_RTO.

    sh gets the command as "$@"."""
    route = " && ip route add local %s dev lo table local rto_min 60s" % SLOW_RTO if slow_route else ""
    return 'ip link set lo up && echo "%s" > /proc/sys/net/ipv4/tcp_wmem%s && exec "$@"' % (TCP_WMEM, route)


AUTHOR_REPLY = 18       # bytes of an authorization reply without arguments: the header and 6


def tcp_queues(sport, dport):
    """(Send-Q of the TCP socket with local port sport and peer port dport, Recv-Q of its peer), from ss."""
    out = subprocess.run(["ss", "-tnH"], stdout=subprocess.PIPE, text=True, check=True).stdout
    send = recv = None
    for line in out.splitlines():
        f = line.split()
        if len(f) >= 5 and f[3].endswith(":%d" % sport) and f[4].endswith(":%d" % dport):
            send = int(f[2])
        if len(f) >= 5 and f[3].endswith(":%d" % dport) and f[4].endswith(":%d" % sport):
            recv = int(f[1])
    if send is None or recv is None:
        raise AssertionError("no connection %d - %d in:\n%s" % (sport, dport, out))
    return send, recv


def read_until_quiet(s, quiet):
    """Read until nothing comes for quiet seconds. The number of bytes, and True at the end of the stream."""
    count = 0
    s.settimeout(quiet)
    while True:
        try:
            data = s.recv(65536)
        except TimeoutError:
            return count, False
        except ConnectionError:
            return count, True
        if not data:
            return count, True
        count += len(data)


def namespace_problem():
    """Why no network namespace with small TCP buffers can be made here, or None."""
    if not LINUX:
        return "Linux only"
    for tool in ("unshare", "ip"):
        if not shutil.which(tool):
            return "no %s command" % tool
    p = subprocess.run(UNSHARE + ["sh", "-c", network(False), "sh", "true"], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, timeout=30, check=False)
    if p.returncode:
        return "no network namespace with TCP buffers of its own: " + p.stdout.decode("utf-8", "replace").strip()
    return None


def lru_problem():
    """Why the LRU end test cannot run here, or None: it reads the TCP queues with ss and the spawnd queue with
    sock_diag, it needs epoll, it reads the wchan of the worker, and it needs the route to SLOW_RTO."""
    if not shutil.which("ss"):
        return "no ss command"
    problem = unix_diag_missing() or epoll_missing() or wchan_missing()
    if problem:
        return problem
    p = subprocess.run(UNSHARE + ["sh", "-c", network(True), "sh", "true"], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, timeout=30, check=False)
    if p.returncode:
        return "no route with rto_min: " + p.stdout.decode("utf-8", "replace").strip()
    return None


class Namespace(unittest.TestCase):
    patterns = ()

    def test_reply_queue_tests_in_a_network_namespace(self):
        problem = namespace_problem()
        if problem:
            self.skipTest(problem)
        selection = [arg for pattern in self.patterns for arg in ("-k", pattern)]
        env = dict(os.environ, **{NETNS: "1"})
        lru = lru_problem()
        if lru:
            env[LRU_PROBLEM] = lru
        p = subprocess.run(UNSHARE + ["sh", "-c", network(not lru), "sh", sys.executable, "-m", "unittest", "-v",
                                      *selection, MODULE],
                           cwd=os.path.dirname(os.path.abspath(__file__)), env=env,
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=INNER_TIMEOUT, check=False)
        out = p.stdout.decode("utf-8", "replace")
        self.assertEqual(p.returncode, 0, "reply queue tests in the namespace failed:\n" + out)
        self.assertRegex(out, r"\nRan [1-9]", out)
        skipped = [line for line in out.splitlines() if " ... skipped " in line]
        # only the LRU end test gets the reason in LRU_PROBLEM; unittest -v can print its docstring in the line
        self.assertEqual(skipped, [line for line in skipped if lru and line.endswith(" ... skipped %r" % lru)], out)
        self.assertLessEqual(len(skipped), 1, out)
        if skipped:
            with self.subTest(LRU_TEST):
                self.skipTest(lru)


class ReplyQueueLimit(DaemonTestCase):
    # Pytest selects these cases, then runs them together inside the namespace.
    namespace_runner = Namespace
    CONFIG = None

    def flood(self, packet, source=None, log=None):
        """Send packet(0), packet(1) ... on one connection without a read, until the daemon closes it."""
        d = self.start_daemon(POLICY)
        s = socket.socket()
        s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 2048)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 1 << 20)     # Linux caps it at 2 * net.core.wmem_max
        if source:
            s.bind((source, 0))
        s.settimeout(TIMEOUT)
        s.connect(d.addr)
        with s:
            sent = 0
            deadline = time.monotonic() + FLOOD_TIME
            try:
                while time.monotonic() < deadline:
                    s.sendall(packet(sent))
                    sent += 1
            except ConnectionError:
                pass
            else:
                self.fail("the daemon kept the connection of a client that reads no reply for %.0f s, %d requests"
                          % (FLOOD_TIME, sent))
        if log:
            self.wait_log("report", log, daemon=d)
        # the worker still serves other clients
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")

    def test_authentication_errors_without_a_key(self):
        # a packet that no key decrypts gets an "Illegal packet" reply
        self.flood(lambda i: b"\xc0\x01\x01\x00" + struct.pack("!I", 0x1000 + i) + b"\x00\x00\x00\x01\x00")

    def test_delayed_authentication_failures(self):
        # a failed login delays its reply: the delayed queue fills without a write
        self.flood(lambda i: tacacs.Packet.authen_start(user="alice", data=b"wrong", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                        version=tacacs.VERSION_ONE, session_id=0x2000 + i)
                   .encode(self.KEY))

    def test_authorization_replies(self):
        self.flood(lambda i: tacacs.Packet.author_request("alice", ["service=shell", "cmd="], session_id=0x3000 + i)
                   .encode(self.KEY))

    def test_accounting_replies(self):
        self.flood(lambda i: tacacs.Packet.acct_request("alice", ["service=shell", "task_id=%d" % i],
                                                        session_id=0x4000 + i).encode(self.KEY))

    def failed_logins(self, count):
        """count PAP logins with a wrong password in one write on one connection; the connection and the write time."""
        d = self.start_daemon(POLICY)
        c = d.connect()
        self.addCleanup(c.close)
        c.send_raw(b"".join(tacacs.Packet.authen_start(user="alice", data=b"wrong", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                       version=tacacs.VERSION_ONE, session_id=0x5000 + i)
                            .encode(self.KEY) for i in range(count)))
        return c, time.monotonic()

    def test_64_delayed_replies_on_one_connection(self):
        # manual.xml, "password max-attempts": each session gets its FAIL after the delay of its own first failure
        c, sent = self.failed_logins(64)
        self.assertEqual({tacacs.AuthenReply(c.recv()).status_name for _ in range(64)}, {"FAIL"})
        elapsed = time.monotonic() - sent
        self.assertGreaterEqual(elapsed, 0.9, "the replies have no delay")
        self.assertLess(elapsed, 10.0, "the delays add up")

    def test_65th_delayed_reply_closes_the_connection(self):
        # manual.xml, "password max-attempts": the daemon closes the connection and drops the queued replies
        c, _ = self.failed_logins(65)
        self.assertTrue(c.closed(timeout=TIMEOUT), "a reply came, or the connection stays open")

    @needs_loopback_net
    def test_radius_over_tcp_replies(self):
        self.flood(lambda i: radius.Packet(radius.ACCESS_REQUEST, identifier=i % 256,
                                           attributes=[(radius.USER_NAME, b"alice")])
                   .encode(SECRET, message_authenticator=True), source="127.0.0.6", log="output queue full")

    def test_ended_connection_sends_no_queued_reply_at_its_write_event(self):
        """The least recently used connection ends while its replies wait in the context and its socket is ready
        for output, in the same event batch: no byte of these replies goes out after the end."""
        if os.environ.get(LRU_PROBLEM):
            self.skipTest(os.environ[LRU_PROBLEM])
        with mock.patch.dict(os.environ, IO_POLL_MECHANISM="4"):    # epoll: the events in the order they came
            d = self.start_daemon("\tlast-recently-used limit = 1\n" + POLICY, address=SLOW_RTO)
        (worker,) = d.workers()
        a = socket.socket()
        self.addCleanup(a.close)
        a.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 2048)
        a.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 1 << 20)
        # Linux 6.17+ can drop the ACKs to a client with a full receive buffer: no request waits for an ACK (Nagle,
        # one segment for each batch), and no retransmission timeout (SLOW_RTO) cuts the congestion window of the client
        a.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        a.bind(("127.0.0.1", 0))    # the replies take the route with the usual rto_min
        a.settimeout(TIMEOUT)
        a.connect(d.addr)
        port = a.getsockname()[1]
        sent = 0

        def held():     # the bytes of replies that are in no kernel queue: the context holds them
            return sent * AUTHOR_REPLY - sum(tcp_queues(d.addr[1], port))
        while True:     # 16 requests more, until the socket of the daemon takes no more replies
            a.sendall(b"".join(tacacs.Packet.author_request("alice", ["service=shell", "cmd="],
                                                            session_id=0x6000 + sent + i).encode(self.KEY)
                               for i in range(16)))
            sent += 16
            deadline = time.monotonic() + TIMEOUT
            while len(d.read_log("authorization").splitlines()) < sent and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertEqual(len(d.read_log("authorization").splitlines()), sent)
            time.sleep(0.3)
            first = held()
            time.sleep(0.3)
            if first > 0 and held() == first:   # not replies that wait only for the next write event
                break
            self.assertLess(sent, 4000)
        in_context = held()
        self.assertGreater(in_context, 0, "no reply waits in the context")
        self.assertLessEqual(in_context, 64 * AUTHOR_REPLY)     # 64: the limit of that queue
        stop_in_epoll_wait(worker)
        try:
            b = d.connect()
            self.addCleanup(b.close)
            deadline = time.monotonic() + TIMEOUT
            while not spawnd_queue(d.pid, worker) and time.monotonic() < deadline:
                time.sleep(0.01)
            self.assertTrue(spawnd_queue(d.pid, worker), "spawnd did not pass the connection to the worker")
            # read until the send queue of the daemon's socket is empty: the socket gets ready for output
            before = 0
            deadline = time.monotonic() + 30
            while time.monotonic() < deadline:
                count, end = read_until_quiet(a, 0.3)
                self.assertFalse(end)
                before += count
                if not count and not tcp_queues(d.addr[1], port)[0]:
                    break
            self.assertEqual(tcp_queues(d.addr[1], port)[0], 0)
            self.assertGreater(before, 0)
            time.sleep(0.3)
        finally:
            os.kill(worker, signal.SIGCONT)
        self.assertEqual(b.pap("alice", "alicepw").status_name, "PASS")     # the worker handled the batch
        after, end = read_until_quiet(a, 2.0)
        self.assertEqual(before, sent * AUTHOR_REPLY - in_context)
        self.assertTrue(end, "the ended connection stays open")
        self.assertEqual(after, 0, "bytes for the ended connection after its end")


class BurstWithReplies(DaemonTestCase):
    """The requests of the burst keep the connection readable until the worker read the last one.

    The worker must send the replies meanwhile, else its output queue gets full and it closes the connection.
    """

    CONFIG = POLICY

    def test_authorization_burst(self):
        c = self.connect()
        c.sock.sendall(b"".join(tacacs.Packet.author_request("alice", ["service=shell", "cmd="], session_id=0x5000 + i)
                                .encode(self.KEY) for i in range(BURST)))
        self.assertEqual([c.recv().session_id for _ in range(BURST)], [0x5000 + i for i in range(BURST)])

    @needs_loopback_net
    def test_radius_over_tcp_burst(self):
        c = self.radius(SECRET, tcp=True, source="127.0.0.6", timeout=TIMEOUT)
        requests = [radius.Packet(radius.ACCESS_REQUEST, identifier=i, attributes=[(radius.USER_NAME, b"alice")])
                    for i in range(BURST)]
        c.sock.sendall(b"".join(r.encode(SECRET, message_authenticator=True) for r in requests))
        self.assertEqual([radius.Packet.decode(c.recv_raw()).identifier for _ in range(BURST)], list(range(BURST)))


def load_tests(loader, tests, pattern):
    """ReplyQueueLimit only in the namespace; outside it, the test that runs the selected ones there."""
    if os.environ.get(NETNS):
        return loader.loadTestsFromTestCase(ReplyQueueLimit)
    suite = loader.loadTestsFromTestCase(BurstWithReplies)
    test = Namespace("test_reply_queue_tests_in_a_network_namespace")
    if loader.testNamePatterns and loader.getTestCaseNames(ReplyQueueLimit):
        test.patterns = loader.testNamePatterns
    elif loader.testNamePatterns and not loader.getTestCaseNames(Namespace):
        return suite
    suite.addTest(test)
    return suite


if __name__ == "__main__":
    unittest.main()

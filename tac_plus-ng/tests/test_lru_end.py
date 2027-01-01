"""The end of the least recently used connection: no event of the same batch reaches the ended connection.

Each test stops the worker, queues the new connection (spawnd passes it: the
spawnd socket of the worker gets readable), then makes a second event for the
least recently used connection, and lets the worker go on. epoll reports the
sockets in the order they got ready, so the worker handles the end first and
the event of the ended connection second, in one batch.
"""

import os
import shutil
import signal
import socket
import subprocess
import threading
import time
import unittest
from unittest import mock

from tactest import (LINUX, Closed, DaemonTestCase, Stub, features, needs_epoll, needs_unix_diag, needs_wchan,
                     stop_in_epoll_wait, tacacs)
from tactest.daemon import spawnd_queue
from tactest.dns import ptr_reply

PERMIT = """
	ruleset {
		rule { script { permit } }
	}
"""
LRU = "\tlast-recently-used limit = 1\n"


def tcp_receive_queue(port, peer_port):
    """Recv-Q of the TCP socket with local port port and peer port peer_port, from ss."""
    out = subprocess.run(["ss", "-tnH"], stdout=subprocess.PIPE, text=True, check=True).stdout
    for f in (line.split() for line in out.splitlines()):
        if len(f) >= 5 and f[3].endswith(":%d" % port) and f[4].endswith(":%d" % peer_port):
            return int(f[1])
    raise AssertionError("no connection %d - %d in:\n%s" % (port, peer_port, out))


def batch(test):
    """For a test that uses end_then(): wchan, the spawnd queue from sock_diag, and the order of epoll."""
    return needs_wchan(needs_unix_diag(needs_epoll(test)))


@unittest.skipUnless(LINUX, "the worker from /proc")
class LruEnd(DaemonTestCase):
    CONFIG = None

    def start(self, body):
        with mock.patch.dict(os.environ, IO_POLL_MECHANISM="4"):
            self.d = self.start_daemon(LRU + body)
        (self.worker,) = self.d.workers()

    def wait_for_requests(self, count):
        deadline = time.monotonic() + 5
        while self.stub.count() < count and time.monotonic() < deadline:
            time.sleep(0.02)
        self.assertEqual(self.stub.count(), count, self.stub.requests())

    def end_then(self, event, ready=None):
        """Stop the worker, queue a new connection, run event(), wait until ready() (the event is on its way to
        the worker), let the worker go on. The new connection."""
        # before epoll_wait(), the socket of the last event of the worker is still first in the ready list
        stop_in_epoll_wait(self.worker)
        try:
            c = self.d.connect()
            self.addCleanup(c.close)
            deadline = time.monotonic() + 5
            while not spawnd_queue(self.d.pid, self.worker) and time.monotonic() < deadline:
                time.sleep(0.01)
            self.assertTrue(spawnd_queue(self.d.pid, self.worker), "spawnd did not pass the connection to the worker")
            event()
            if ready:
                deadline = time.monotonic() + 10
                while not ready() and time.monotonic() < deadline:
                    time.sleep(0.02)
                self.assertTrue(ready(), "the event did not reach the worker")
            time.sleep(0.3)
        finally:
            os.kill(self.worker, signal.SIGCONT)
        return c

    def backend(self, backend, **state):
        self.start("\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + backend + PERMIT)
        self.stub = Stub(self.d)
        self.stub.set(users={"alice": {"password": "apw"}, "bob": {"password": "bpw"}}, answered=True, **state)

    def answered(self, type, user):
        """The stub wrote its answer to the request of this type for user: the worker can read it."""
        return any(e.get("result") == "answered" for e in self.stub.requests(type=type, user=user))

    @batch
    def test_pap_prefetch_answer_after_the_end(self):
        self.backend("\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis prefetch\n", hold=1)
        old = self.d.connect()
        self.addCleanup(old.close)
        old.send(tacacs.Packet.authen_start(user="alice", data=b"apw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                            version=tacacs.VERSION_ONE))
        self.wait_for_requests(1)       # INFO for alice, held
        new = self.end_then(lambda: self.stub.release(1), lambda: self.answered("INFO", "alice"))
        self.assertEqual(new.pap("bob", "bpw").status_name, "PASS")     # the worker handled the batch
        self.assertTrue(old.closed(2.0), "the ended connection got bytes or stays open")
        self.assertEqual([r["type"] for r in self.stub.requests(user="alice") if r.get("result") != "answered"], ["INFO"])

    @batch
    def test_chpw_answer_after_the_end(self):
        users = {"alice": {"password": "old", "new_password": "new"}, "bob": {"password": "bpw"}}
        self.start("\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1))
                   + "\tuser backend = mavis\n\tlogin backend = mavis chpass\n\tpap backend = mavis\n" + PERMIT)
        self.stub = Stub(self.d)
        self.stub.set(users=users, hold=list(range(1, 20)), answered=True)
        old = self.d.connect(timeout=30)    # longer than end_then() can hold the worker
        self.addCleanup(old.close)
        outcome = []

        def dialog():
            try:
                outcome.append(old.session().ascii_login("alice", "", data=["old", "new", "new"]))
            except Exception as e:
                outcome.append(e)
        t = threading.Thread(target=dialog, daemon=True)
        t.start()
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            requests = [r for r in self.stub.requests() if r.get("result") != "answered"]
            if any(r["type"] == "CHPW" for r in requests):
                break
            self.stub.release(len(requests))        # the requests before the change go on
            time.sleep(0.05)
        requests = [r for r in self.stub.requests() if r.get("result") != "answered"]
        self.assertEqual(requests[-1]["type"], "CHPW", requests)
        self.assertEqual(outcome, [])
        new = self.end_then(lambda: self.stub.release(len(requests)), lambda: self.answered("CHPW", "alice"))
        self.stub.set(users=users, release=99)
        self.assertEqual(new.pap("bob", "bpw").status_name, "PASS")
        t.join(5)
        self.assertEqual(len(outcome), 1)
        self.assertIsInstance(outcome[0], Closed, "the ended connection got a reply or stays open")
        time.sleep(0.5)
        self.assertNotIn("password change", self.d.read_log("authentication"))
        self.assertEqual(len([r for r in self.stub.requests(type="CHPW") if r.get("result") != "answered"]), 1)

    @batch
    def test_delayed_fail_reply_at_the_end(self):
        self.backend("\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n", hold=1)
        old = self.d.connect(single_connect=True)
        self.addCleanup(old.close)
        old.send(tacacs.Packet.authen_start(user="alice", data=b"wrong", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                            version=tacacs.VERSION_ONE))
        self.wait_for_requests(1)       # AUTH for alice, held
        new = self.end_then(lambda: self.stub.release(1), lambda: self.answered("AUTH", "alice"))
        self.assertEqual(new.pap("bob", "bpw").status_name, "PASS")
        # the FAIL has a delay of 1 s: its timer must not keep the ended connection
        self.assertTrue(old.closed(0.5), "the ended connection got bytes or stays open")
        # also the proof of the order: an answer before the end makes this record
        self.assertNotIn("alice", self.d.read_log("authentication"))

    @batch
    def test_request_in_the_socket_at_the_end(self):
        self.backend("\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n")
        old = self.d.connect(single_connect=True)
        self.addCleanup(old.close)
        self.assertEqual(old.pap("bob", "bpw").status_name, "PASS")
        new = self.end_then(lambda: old.send(tacacs.Packet.authen_start(
            user="alice", data=b"apw", authen_type=tacacs.AUTHEN_TYPE_PAP, version=tacacs.VERSION_ONE)))
        self.assertTrue(old.closed(2.0), "the ended connection got bytes or stays open")
        self.assertEqual(new.pap("bob", "bpw").status_name, "PASS")
        self.assertEqual(self.stub.requests(user="alice"), [], "a request of the ended connection")

    def dns_start(self, lru=LRU):
        dns = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        dns.bind(("127.0.0.1", 0))
        dns.settimeout(5)
        self.addCleanup(dns.close)
        body = """
	dns servers = "127.0.0.1:%d"
	dns reverse-lookup = yes
	dns timeout = 30
	user alice { password login = clear apw password pap = login }
""" % dns.getsockname()[1] + PERMIT
        with mock.patch.dict(os.environ, {"IO_POLL_MECHANISM": "4"} if lru else {}):     # the order: end_then()
            self.d = self.start_daemon(lru + body)
        (self.worker,) = self.d.workers()
        return dns

    @unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
    @unittest.skipUnless(shutil.which("ss"), "the TCP queue from ss")
    def test_full_reply_queue_in_the_nas_lookup_walk(self):
        """The 65th reply of the walk fills the queue: the connection ends inside the walk, 5 sessions are left."""
        dns = self.dns_start(lru="")
        old = self.d.connect(single_connect=True)
        self.addCleanup(old.close)
        for i in range(70):
            old.send(tacacs.Packet.acct_request("alice", ["service=shell", "task_id=%d" % i], rem_addr=""))
        query, peer = dns.recvfrom(4096)
        deadline = time.monotonic() + 10       # the worker read all 70 requests: 70 sessions wait for the lookup
        while tcp_receive_queue(self.d.addr[1], old.sock.getsockname()[1]) and time.monotonic() < deadline:
            time.sleep(0.02)
        self.assertEqual(tcp_receive_queue(self.d.addr[1], old.sock.getsockname()[1]), 0)
        time.sleep(0.3)
        self.assertEqual(self.d.read_log("accounting"), "")
        dns.sendto(ptr_reply(query, "nas.example.net"), peer)
        received, closed = b"", False
        old.sock.settimeout(5)
        while not closed:
            try:
                data = old.sock.recv(65536)
            except ConnectionError:
                data = b""
            except TimeoutError:
                self.fail("the connection stays open after its reply queue got full")
            received += data
            closed = not data
        self.assertEqual(received, b"", "the ended connection sent its queued replies")
        deadline = time.monotonic() + 5     # the event loop writes the asynchronous accounting log
        while len(self.d.read_log("accounting").splitlines()) < 65 and time.monotonic() < deadline:
            time.sleep(0.05)
        time.sleep(0.5)
        self.assertEqual(len(self.d.read_log("accounting").splitlines()), 65)

    @unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
    @batch
    def test_nas_reverse_lookup_answer_after_the_end(self):
        dns = self.dns_start()
        old = self.d.connect(single_connect=True)
        self.addCleanup(old.close)
        for i in range(3):      # no rem_addr: the sessions wait for the lookup of the device only
            old.send(tacacs.Packet.acct_request("alice", ["service=shell", "task_id=%d" % i], rem_addr=""))
        query, peer = dns.recvfrom(4096)        # the lookup of the device address, at the first packet
        time.sleep(0.5)
        self.assertEqual(self.d.read_log("accounting"), "")
        new = self.end_then(lambda: dns.sendto(ptr_reply(query, "nas.example.net"), peer))

        def answer():       # the lookup of the new connection, if it has no cached name
            try:
                while True:
                    q, p = dns.recvfrom(4096)
                    dns.sendto(ptr_reply(q, "nas.example.net"), p)
            except OSError:
                pass
        threading.Thread(target=answer, daemon=True).start()
        self.assertEqual(new.pap("alice", "apw").status_name, "PASS")
        self.assertTrue(old.closed(2.0), "the ended connection got bytes or stays open")
        self.assertEqual(self.d.read_log("accounting"), "", "a session of the ended connection went on")

if __name__ == "__main__":
    unittest.main()

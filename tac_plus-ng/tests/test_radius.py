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


"""RADIUS: Access-Request with PAP over UDP and RADIUS/TCP."""

import fcntl
import hashlib
import os
import re
import select
import signal
import socket
import struct
import subprocess
import tempfile
import termios
import time
import unittest
from unittest import mock

from tactest import (LINUX, PARSE_ERROR_FIRST_LINE, SOURCE, DaemonTestCase, Stub, config, features, ipv6_available,
                     local_address, needs_loopback_net, needs_tcp_diag, needs_udp_diag, needs_unix_diag, needs_wchan,
                     radius, tacacs, udp_diag_missing, wchan)
from tactest.crypto import challenge_response, mschapv2_challenge_hash, nt_hash
from tactest.daemon import (alive, binary, bind_shared, children, cpu_seconds, free_udp_port, parse_only, sanitizer_env,
                            sanitizers, sock_diag, spawnd_queue, udp_sockets)

DICTIONARY = os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")
SECRET = "radsecret"
NAS = "127.0.0.6"
CLOSE_TIMEOUT = 10.0    # waiting for the daemon to close a connection: generous, it does come
REPLY_WAIT = 30.0       # a reply that needs a new worker: its start takes long under load
EXIT_WAIT = 30.0        # a retired worker exits: under load long after its retire timeout
DAEMON_CPU = 3.0        # the CPU time of the daemon for a test: with the long waits, a slow daemon still fails
PIPE_READ = ("pipe_wait", "pipe_read", "anon_pipe_read")     # wchan of a read from an empty pipe: Linux 5.5, 6.14, 6.15
# Linux: the time when the kernel got a datagram; Python has no constant for it, and PA-RISC has its own value
SO_TIMESTAMP = getattr(socket, "SO_TIMESTAMP", 0x4012 if os.uname().machine.startswith("parisc") else 29)


def daemon_cpu(d):
    """The CPU time in s of the master, of the workers that it waited for, and of its other children (Linux).

    The children come first: a child that the master waits for in between counts two times, not zero times.
    """
    used = 0.0
    for pid in children(d.pid):
        try:
            used += cpu_seconds(pid)
        except ProcessLookupError:
            pass    # the master waited for it: in its cutime
    # the CPU time of the children that the master waited for is only in /proc/<pid>/stat
    with open("/proc/%d/stat" % d.pid) as f:
        fields = f.read().rsplit(")", 1)[1].split()
    return used + cpu_seconds(d.pid) + sum(int(t) for t in fields[13:15]) / os.sysconf("SC_CLK_TCK")    # cutime cstime


def answers(reply, request, secret):
    """True if reply is the reply to request: its identifier, and its Response Authenticator."""
    raw = reply.raw
    return (reply.identifier == request.identifier
            and hashlib.md5(raw[:4] + request.authenticator + raw[20:] + secret).digest() == reply.authenticator)


def pipe_bytes(pid, fd):
    """The bytes in the pipe of descriptor fd of pid that its reader did not read yet (Linux)."""
    reader = os.open("/proc/%d/fd/%d" % (pid, fd), os.O_RDONLY | os.O_NONBLOCK)
    try:
        return struct.unpack("i", fcntl.ioctl(reader, termios.FIONREAD, b"\0" * 4))[0]
    finally:
        os.close(reader)

POLICY = """
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if (aaa.protocol == radius) {
				set radius[Reply-Message] = "welcome"
				permit
			}
			if (service == shell) permit
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, SECRET)


# a second local IPv6 address: tests/loopback-aliases adds it
NAS6 = "fd00:7ac::6"


@unittest.skipUnless(ipv6_available() and local_address(NAS6), "no local address %s (tests/loopback-aliases)" % NAS6)
class PapOverIpv6(DaemonTestCase):
    """The reply to a datagram for [::1] comes from [::1], also for a client with another local source address.

    spawnd binds the reply socket to the destination address of the datagram (IPV6_RECVPKTINFO).
    Without it, the system picks the source address, and the client, connected to [::1], drops the reply.
    """

    CONFIG = POLICY.replace("address = 127.0.0.6", "address = %s" % NAS6)
    ADDRESS = "::1"
    UDP = True

    def test_access_accept(self):
        r = self.radius(SECRET, source=NAS6).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)


@unittest.skipUnless(ipv6_available() and local_address(NAS6), "no local address %s (tests/loopback-aliases)" % NAS6)
class AdoptedUdpListener(DaemonTestCase):
    """spawnd takes over a UDP listener at a SIGHUP, and sets the options that a new listener gets.

    An older image can have made the listener without IPV6_RECVPKTINFO. spawnd then had no destination
    address for the reply socket, and the reply came from the address of the client (see PapOverIpv6).
    """

    CONFIG = None

    def test_reply_from_the_address_of_the_listener(self):
        listener = socket.socket(socket.AF_INET6, socket.SOCK_DGRAM)   # as su_bind() made it, no IPV6_RECVPKTINFO
        self.addCleanup(listener.close)
        bind_shared(listener, "::1")
        d = self.start_daemon(PapOverIpv6.CONFIG, address="::1", udp=True, inherit=listener)
        if not udp_diag_missing():  # spawnd took the socket over and made none of its own (it could, with SO_REUSEADDR)
            self.assertEqual(len(udp_sockets("::1", d.udp_port)), 1)
        r = self.radius(SECRET, daemon=d, source=NAS6, timeout=2.0).access_request("alice", "alicepw",
                                                                                   message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)


@unittest.skipUnless(hasattr(socket, "SO_REUSEPORT"), "no SO_REUSEPORT on this system")
class TakenUdpPort(DaemonTestCase):
    """The UDP listener does not bind a port that another socket holds, also if that socket has SO_REUSEPORT.

    On the BSDs the listener gets SO_REUSEPORT for the reply sockets of spawnd_accepted(). spawnd set it
    before bind(), so the listener bound the port together with the other socket and took some of its datagrams.
    """

    CONFIG = None

    def test_other_socket_gets_all_datagrams(self):
        other = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(other.close)
        other.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
        other.bind(("127.0.0.1", free_udp_port("127.0.0.1")))     # not ephemeral: no other socket gets it after close()
        other.settimeout(2.0)
        port = other.getsockname()[1]
        tcp = "\tlisten { address = $address port = $port }\n"
        # "bind retry delay": spawnd starts without the listener (no retry within the test)
        udp = "\tlisten { address = 127.0.0.1 port = %d protocol = UDP bind retry delay = 600 }\n" % port
        self.assertIn(tcp, config.BASE)
        # spawnd binds in the order of the configuration: the start waits for TCP, so the UDP bind comes first
        self.start_daemon(POLICY, template=config.BASE.replace(tcp, udp + tcp))
        for i in range(16):     # each from a new source port: Linux spreads the datagrams of a shared port by the source port
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as c:
                c.sendto(b"datagram %d" % i, ("127.0.0.1", port))
                try:
                    data = other.recv(64)
                except TimeoutError:
                    self.fail("datagram %d did not come to the socket that held the port first" % i)
                self.assertEqual(data, b"datagram %d" % i)
        # some systems give all these datagrams to the first socket: a bind without SO_REUSEPORT fails if spawnd holds the port
        other.close()
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.bind(("127.0.0.1", port))


@needs_loopback_net
class UdpClientOfAnOldWorker(DaemonTestCase):
    """A RADIUS/UDP client of a worker that gets no new clients from spawnd goes on with a new worker.

    spawnd gives the first datagram of a client to a worker, with a socket that is connected to the
    client. The kernel gives the later datagrams of the client to that socket. After SIGHUP, or at
    the "retire timeout", the old worker kept a client that sent again within "udp timeout", with the
    policy before the reload, and did not exit.
    """

    CONFIG = None

    def welcome(self, c):
        r = c.access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        return r.get(radius.REPLY_MESSAGE)

    def assert_daemon_cpu(self, d):
        """The daemon used less than DAEMON_CPU s of CPU time since its start."""
        used = daemon_cpu(d)
        self.assertLess(used, DAEMON_CPU, "the daemon used %.2f s of CPU time" % used)

    def wait_exit(self, d, pid, deadline):
        """Wait until the worker pid exits normally (its "Exiting." debug line)."""
        while alive(pid) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertFalse(alive(pid), "worker %d did not exit" % pid)
        with open(d.stderr_path) as f:  # not a crash
            self.assertRegex(f.read(), r"(?m)^%d: .* Exiting\.$" % pid, "worker %d did not exit normally" % pid)

    def welcome_sent_again(self, c, deadline=None):
        """welcome() with one request. Without a reply in c.timeout, the same request goes again until the deadline.

        The old worker can drop the request when it ends the context. Each extra send of a request allows one more
        reply to it, the same as the first; the next calls skip that reply. deadline None: the request goes once.
        """
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"alice"),
                          (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECRET, req.authenticator))]
        data = req.encode(SECRET, message_authenticator=True)
        sends, end = 0, deadline or time.monotonic() + c.timeout
        while True:
            c.send_raw(data)
            sends += 1
            reply = self.reply_to(c, req, min(time.monotonic() + c.timeout, end))
            if reply is not None:
                break
            if time.monotonic() >= end:
                raise TimeoutError("no RADIUS reply to a request that went %d times" % sends)
        answer = (reply.code_name, reply.get(radius.REPLY_MESSAGE))
        self.__dict__.setdefault("extra_replies", []).append([req, sends - 1, answer])
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        return answer[1]

    def reply_to(self, c, req, until):
        """The reply to req before the time until, or None. A reply that an earlier request allows is skipped."""
        try:
            while (left := until - time.monotonic()) > 0:
                c.sock.settimeout(left)
                try:
                    reply = radius.Packet.decode(c.sock.recv(65535))
                except TimeoutError:
                    return None
                if answers(reply, req, c.secret):
                    return reply
                allowed = [e for e in self.__dict__.get("extra_replies", []) if e[1] and answers(reply, e[0], c.secret)]
                self.assertTrue(allowed, "a reply to no request, or one reply too many to a request")
                self.assertEqual((reply.code_name, reply.get(radius.REPLY_MESSAGE)), allowed[0][2], "another reply")
                allowed[0][1] -= 1
            return None
        finally:
            c.sock.settimeout(c.timeout)

    def wait_debug(self, d, pattern, timeout=10.0):
        """Wait until a line of the debug output (stderr_path) matches pattern."""
        deadline = time.monotonic() + timeout
        while True:
            with open(d.stderr_path) as f:
                if re.search(pattern, f.read(), re.M):
                    return
            if time.monotonic() >= deadline:
                self.fail("no line %r in the debug output after %.0f s" % (pattern, timeout))
            select.select([], [], [], 0.05)

    def wait_until(self, condition, message, timeout=10.0):
        """Wait until condition() is true."""
        deadline = time.monotonic() + timeout
        while not condition():
            if time.monotonic() >= deadline:
                self.fail("%s after %.0f s" % (message, timeout))
            select.select([], [], [], 0.05)

    def wait_stub(self, stub, user, timeout=10.0):
        """Wait until the MAVIS stub has the request for user (journal entry before the hold)."""
        deadline = time.monotonic() + timeout
        while not stub.count(user=user):
            if time.monotonic() >= deadline:
                self.fail("the MAVIS stub got no request for %s after %.0f s" % (user, timeout))
            select.select([], [], [], 0.05)

    def test_client_gets_the_new_policy_after_sighup(self):
        """The reload changes the reply message and removes bob."""
        bob = "\tuser bob {\n\t\tpassword login = clear bobpw\n\t\tpassword pap = login\n\t}\n"
        policy = POLICY.replace("\tuser alice {", bob + "\tuser alice {")
        d = self.start_daemon(policy, udp=True)
        for pid in d.workers():     # the reload retires the worker: it exits after its last context
            d.baseline.forget(pid)
        c = self.radius(SECRET, daemon=d, source=NAS)
        self.assertEqual(self.welcome(c), [b"welcome"])
        self.assertEqual(c.access_request("bob", "bobpw", message_authenticator=True).code_name, "Access-Accept")
        d.reload(POLICY.replace('"welcome"', '"welcome back"'))
        self.assertEqual(self.welcome(c), [b"welcome back"], "the client stayed with the old worker")
        self.assertEqual(c.access_request("bob", "bobpw", message_authenticator=True).code_name, "Access-Reject")

    @unittest.skipUnless(LINUX, "workers through /proc")
    def test_worker_exits_at_the_retire_timeout(self):
        """The worker that serves the first request of the client retires after its retire timeout, and exits.

        The worker checks the timeout every 2 s. Under load, a worker of the start can retire before the first request:
        a new worker then serves it.
        """
        # a debug mask (DNS: no output here) makes cleanup_spawnd() write "Exiting." to stderr_path
        d = self.start_daemon("\tretire timeout = 2\n" + POLICY, udp=True, debug=1 << 20)
        retired = set(d.seen)   # no MAVIS children: each process of the start is a worker
        c = self.radius(SECRET, daemon=d, source=NAS, timeout=REPLY_WAIT)
        self.assertEqual(self.welcome_sent_again(c), [b"welcome"])     # the client of one worker
        served = r"(?m)^(\d+): .* radius pap login for 'alice' succeeded"
        self.wait_debug(d, served)
        with open(d.stderr_path) as f:
            old = int(re.search(served, f.read()).group(1))
        retired.add(old)
        for pid in retired:
            d.baseline.forget(pid)
        c.timeout = 5.0     # the old worker can end the context before a reply: send again
        c.sock.settimeout(c.timeout)
        deadline = time.monotonic() + EXIT_WAIT
        while alive(old) and time.monotonic() < deadline:
            self.assertEqual(self.welcome_sent_again(c, deadline), [b"welcome"])
            select.select([], [], [], 0.2)
        self.assertFalse(alive(old), "the retired worker still serves the client")
        for pid in retired:
            self.wait_exit(d, pid, deadline)
        c.timeout = REPLY_WAIT
        c.sock.settimeout(c.timeout)
        self.assertEqual(self.welcome_sent_again(c), [b"welcome"])
        self.assert_daemon_cpu(d)

    @unittest.skipUnless(LINUX, "workers through /proc")
    def test_replies_of_requests_in_progress_at_the_retire_timeout(self):
        """The MAVIS answers for two requests of a client come after the retire timeout: both replies go out."""
        backend = "\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n"
        d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tretire timeout = 2\n" + backend + POLICY,
                              udp=True, debug=1 << 20)
        (old,) = d.workers()
        for pid in d.descendants():     # the old worker and its MAVIS child exit
            d.baseline.forget(pid)
        stub = Stub(d)
        users = ("carol", "dave")
        stub.set(users={u: {"password": u + "pw"} for u in users + ("eve",)}, hold=[1, 2])
        c = self.radius(SECRET, daemon=d, source=NAS, timeout=CLOSE_TIMEOUT)
        self.assertEqual(self.welcome(c), [b"welcome"])   # alice is local: the context of the client is there
        sent = {}
        for identifier, user in enumerate(users):
            req = radius.Packet(radius.ACCESS_REQUEST, identifier=identifier)
            req.attributes = [(radius.USER_NAME, user.encode()),
                              (radius.USER_PASSWORD, radius.encrypt_password(user + "pw", SECRET, req.authenticator))]
            c.send_raw(req.encode(SECRET, message_authenticator=True))     # once: not sent again
            sent[identifier] = user
        for user in users:  # the old worker has both requests
            self.wait_debug(d, r"^%d: .* looking for user %s in MAVIS backend" % (old, user))
        self.wait_debug(d, r"^%d: .* Retire timeout is up\." % old)
        late = radius.Packet(radius.ACCESS_REQUEST, identifier=len(users))     # the old worker does not read it
        late.attributes = [(radius.USER_NAME, b"eve"),
                           (radius.USER_PASSWORD, radius.encrypt_password("evepw", SECRET, late.authenticator))]
        c.send_raw(late.encode(SECRET, message_authenticator=True))
        for n, user in enumerate(users, 1):     # dave waits for MAVIS while the reply for carol goes out
            stub.release(n)
            r = radius.Packet.decode(c.recv_raw())
            self.assertEqual((sent.get(r.identifier), r.code_name, r.get(radius.REPLY_MESSAGE)),
                             (user, "Access-Accept", [b"welcome"]))
        deadline = time.monotonic() + 10.0
        while alive(old) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertFalse(alive(old), "the retired worker did not exit after the replies")
        with open(d.stderr_path) as f:
            log = f.read()
        self.assertRegex(log, r"(?m)^%d: .* Exiting\.$" % old, "the retired worker did not exit normally")
        self.assertNotRegex(log, r"(?m)^%d: .* user eve" % old, "the retired worker read a new request")
        self.assertEqual(stub.count(user="eve"), 0)
        self.assertEqual(c.access_request("carol", "carolpw", message_authenticator=True).code_name, "Access-Accept")

    @unittest.skipUnless(LINUX, "workers through /proc")
    def test_reply_queued_at_the_retire_timeout(self):
        """The reply is in the output queue and the session is gone when the retire timeout comes: it goes out.

        The worker is stopped while the MAVIS answer comes and the retire timeout passes. select() restarts
        after SIGCONT (epoll_wait() can fail with EINTR) and gives the answer first. periodics() runs next,
        before the poll that writes the reply.
        """
        self.poll_with_select()
        backend = "\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n"
        d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tretire timeout = 3\n" + backend + POLICY,
                              udp=True, debug=1 << 20)
        (old,) = d.workers()
        for pid in d.descendants():     # the old worker and its MAVIS child exit
            d.baseline.forget(pid)
        stub = Stub(d)
        stub.set(users={"carol": {"password": "carolpw"}}, hold=1)
        c = self.radius(SECRET, daemon=d, source=NAS, timeout=CLOSE_TIMEOUT)
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"carol"),
                          (radius.USER_PASSWORD, radius.encrypt_password("carolpw", SECRET, req.authenticator))]
        c.send_raw(req.encode(SECRET, message_authenticator=True))
        self.wait_stub(stub, "carol")   # the log line comes before mavis_send()
        self.stop_in_select(old)
        stub.release(1)
        time.sleep(5)   # past the retire timeout and the next periodics() tick
        os.kill(old, signal.SIGCONT)
        r = radius.Packet.decode(c.recv_raw())
        self.assertEqual((r.identifier, r.code_name), (req.identifier, "Access-Accept"), r)
        deadline = time.monotonic() + 10.0
        while alive(old) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertFalse(alive(old), "the retired worker did not exit after the reply")
        with open(d.stderr_path) as f:
            log = f.read()
        self.assertRegex(log, r"(?ms)^%d: .* result for user carol .*^%d: .* Retire timeout is up\..*^%d: .* Exiting\.$"
                         % (old, old, old), "not the order answer, retire timeout, exit")

    @unittest.skipUnless(LINUX, "workers through /proc")
    @unittest.skipUnless(os.environ.get("TACTEST_SLOW"),
                         "slow test: set TACTEST_SLOW=1; holds a request past a 60 s periodics_ctx() tick")
    def test_reply_of_a_request_in_progress_past_the_context_check(self):
        """periodics_ctx() of the retired context runs while a request waits for MAVIS: the reply still goes out.

        The request comes 10 s after the start of the context, so at the check 60 s after that start the
        context is longer idle than "udp timeout" (30 s).
        """
        backend = "\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n"
        d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tretire timeout = 15\n" + backend + POLICY,
                              udp=True, debug=1 << 20)
        (old,) = d.workers()
        for pid in d.descendants():     # the old worker and its MAVIS child exit
            d.baseline.forget(pid)
        stub = Stub(d)
        stub.set(users={"carol": {"password": "carolpw"}}, hold=1)
        c = self.radius(SECRET, daemon=d, source=NAS, timeout=CLOSE_TIMEOUT)
        self.assertEqual(self.welcome(c), [b"welcome"])   # the context starts: periodics_ctx() runs 60 s later
        start = time.monotonic()
        time.sleep(10)
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"carol"),
                          (radius.USER_PASSWORD, radius.encrypt_password("carolpw", SECRET, req.authenticator))]
        c.send_raw(req.encode(SECRET, message_authenticator=True))
        self.wait_debug(d, r"^%d: .* looking for user carol in MAVIS backend" % old)
        self.wait_debug(d, r"^%d: .* Retire timeout is up\." % old, timeout=20.0)
        time.sleep(max(0.0, start + 65 - time.monotonic()))
        stub.release(1)
        r = radius.Packet.decode(c.recv_raw())
        self.assertEqual((r.identifier, r.code_name), (req.identifier, "Access-Accept"), r)
        deadline = time.monotonic() + 10.0
        while alive(old) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        with open(d.stderr_path) as f:
            self.assertRegex(f.read(), r"(?m)^%d: .* Exiting\.$" % old, "the retired worker did not exit normally")

    @unittest.skipUnless(LINUX, "workers through /proc")
    @unittest.skipUnless(os.environ.get("TACTEST_SLOW"),
                         "slow test: set TACTEST_SLOW=1; waits for a 60 s periodics_ctx() tick")
    def test_retired_context_ends_at_the_check_that_expires_its_last_session(self):
        """The request of the retired context gets no MAVIS answer: the context ends when its session expires.

        "single-connection may-close = no" keeps the context after its last session, and "cleanup interval = 30"
        puts the next periodics() 30 s after that check. Until the context ends, the old worker does not read
        the datagrams of the client.
        """
        backend = "\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n"
        policy = POLICY.replace("\t\tradius.key = %s\n" % SECRET, "\t\tradius.key = %s\n"
                                "\t\tsingle-connection may-close = no\n\t\tsession timeout = 5\n" % SECRET)
        d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tcleanup interval = 30\n\tretire timeout = 15\n"
                              + backend + policy, udp=True, debug=1 << 20)
        (old,) = d.workers()    # periodics() at 30 s (retire timeout), 60 s and 90 s
        time.sleep(10)  # the check of the context at 70 s: 10 s from each periodics()
        for pid in d.descendants():     # the old worker and its MAVIS child exit
            d.baseline.forget(pid)
        stub = Stub(d)
        stub.set(users={"carol": {"password": "carolpw"}}, hold=1)
        self.addCleanup(stub.release, 1)
        c = self.radius(SECRET, daemon=d, source=NAS, timeout=5.0)
        self.assertEqual(self.welcome(c), [b"welcome"])   # the context starts: periodics_ctx() runs 60 s later
        start = time.monotonic()
        time.sleep(10)
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"carol"),
                          (radius.USER_PASSWORD, radius.encrypt_password("carolpw", SECRET, req.authenticator))]
        c.send_raw(req.encode(SECRET, message_authenticator=True))
        self.wait_stub(stub, "carol")
        self.wait_debug(d, r"^%d: .* Retire timeout is up\." % old, timeout=30.0)
        time.sleep(max(0.0, start + 63 - time.monotonic()))     # the session expired at start + 60
        self.assertEqual(self.welcome(c), [b"welcome"], "the old worker kept the client after its last session")
        deadline = start + 100
        while alive(old) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertFalse(alive(old), "the retired worker did not exit")
        with open(d.stderr_path) as f:
            self.assertRegex(f.read(), r"(?m)^%d: .* Exiting\.$" % old, "the retired worker did not exit normally")

    @unittest.skipUnless(LINUX, "workers through /proc")
    def test_reply_of_a_request_in_progress_on_a_context_that_closes_after_a_reply(self):
        """The context closes after its queued reply (may-close) when the retire timeout comes: the held request gets its reply.

        The worker is stopped in select() while the second request comes and the retire timeout passes.
        After SIGCONT it answers that request first, and the reply waits in the output queue when periodics() runs.
        """
        self.poll_with_select()
        backend = "\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n"
        policy = POLICY.replace("\t\tradius.key = %s\n" % SECRET,
                                "\t\tradius.key = %s\n\t\tsingle-connection may-close = yes\n" % SECRET)
        d = self.start_daemon(Stub.module(childs=(1, 1)) + "\tretire timeout = 4\n" + backend + policy,
                              udp=True, debug=1 << 20)
        (old,) = d.workers()
        for pid in d.descendants():     # the old worker and its MAVIS child exit
            d.baseline.forget(pid)
        stub = Stub(d)
        stub.set(users={"carol": {"password": "carolpw"}}, hold=1)
        c = self.radius(SECRET, daemon=d, source=NAS, timeout=CLOSE_TIMEOUT)
        held = radius.Packet(radius.ACCESS_REQUEST, identifier=1)
        held.attributes = [(radius.USER_NAME, b"carol"),
                           (radius.USER_PASSWORD, radius.encrypt_password("carolpw", SECRET, held.authenticator))]
        c.send_raw(held.encode(SECRET, message_authenticator=True))
        self.wait_stub(stub, "carol")
        self.stop_in_select(old)
        local = radius.Packet(radius.ACCESS_REQUEST, identifier=2)
        local.attributes = [(radius.USER_NAME, b"alice"),
                            (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECRET, local.authenticator))]
        c.send_raw(local.encode(SECRET, message_authenticator=True))
        time.sleep(6)   # past the retire timeout and the next periodics() tick
        os.kill(old, signal.SIGCONT)
        r = radius.Packet.decode(c.recv_raw())
        self.assertEqual((r.identifier, r.code_name), (local.identifier, "Access-Accept"), r)
        stub.release(1)
        r = radius.Packet.decode(c.recv_raw())
        self.assertEqual((r.identifier, r.code_name), (held.identifier, "Access-Accept"), r)
        deadline = time.monotonic() + 10.0
        while alive(old) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertFalse(alive(old), "the retired worker did not exit after the replies")
        with open(d.stderr_path) as f:
            log = f.read()
        self.assertRegex(log, r"(?ms)^%d: .* login for 'alice' .*^%d: .* Retire timeout is up\..*^%d: .* Exiting\.$"
                         % (old, old, old), "not the order reply, retire timeout, exit")

    @unittest.skipUnless(LINUX, "workers through /proc")
    @needs_unix_diag
    @needs_wchan
    def test_no_reply_from_the_old_worker_after_the_answer_of_its_host_lookup(self):
        """The old worker gets the MAVIS answer of the host lookup of a new client after the end of its contexts.

        The answer set the input of the context again, so the old worker answered with the policy before the
        reload. The worker is stopped while the answer and SCM_MAY_DIE come; select() gives the socket to
        spawnd (dup(0) at the start) before the MAVIS child.
        """
        self.poll_with_select()
        policy = Stub.module(childs=(1, 1)) + POLICY.replace("\t\tradius.key = %s\n" % SECRET,
                                                             "\t\tradius.key = %s\n\t\tmavis backend = yes\n" % SECRET)
        d = self.start_daemon(policy, udp=True, debug=1 << 20)
        (old,) = d.workers()
        for pid in d.descendants():     # the old worker and its MAVIS child exit
            d.baseline.forget(pid)
        stub = Stub(d)
        stub.set(hosts={NAS: "{ }"}, hold=1)
        c = self.radius(SECRET, daemon=d, source=NAS, timeout=3.0)
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"alice"),
                          (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECRET, req.authenticator))]
        c.send_raw(req.encode(SECRET, message_authenticator=True))
        self.wait_stub(stub, NAS)   # the log line comes before mavis_send()
        self.stop_in_select(old)
        (child,) = set(children(old)) & set(d.descendants())
        stub.release(1)
        # the stub writes the answer in lines: it is complete when the stub reads the next request
        self.wait_until(lambda: wchan(child) in PIPE_READ and pipe_bytes(child, 1),
                        "the MAVIS child did not write its answer")
        # a probe through spawnd would queue a connection for the old worker before SCM_MAY_DIE
        d.reload(policy.replace('"welcome"', '"welcome back"'), probe=lambda: set(d.workers()) - {old})
        self.wait_until(lambda: spawnd_queue(d.pid, old), "spawnd did not send SCM_MAY_DIE to the old worker")
        queued = spawnd_queue(d.pid, old)   # SCM_MAY_DIE alone: 8 bytes
        os.kill(old, signal.SIGCONT)
        with self.assertRaises(TimeoutError, msg="the old worker answered after the end of its contexts (%d bytes from "
                               "spawnd in its queue)" % queued):
            c.recv_raw()
        self.wait_exit(d, old, time.monotonic() + EXIT_WAIT)
        c.sock.setblocking(False)
        with self.assertRaises(BlockingIOError, msg="the old worker answered before its exit"):
            c.sock.recv(65535)
        c.timeout = REPLY_WAIT
        c.sock.settimeout(c.timeout)
        self.assertEqual(self.welcome_sent_again(c), [b"welcome back"])
        self.assert_daemon_cpu(d)

    @unittest.skipUnless(LINUX, "workers through /proc")
    def test_reply_after_sighup_with_a_request_in_the_same_loop_turn(self):
        """SCM_MAY_DIE and a new request of a busy client come in one loop turn: the held request still gets its reply.

        SCM_MAY_DIE stops the input of the client socket before io_poll() looks at its event, so no event
        of the socket is left. The worker is stopped while both come; select() gives the socket to spawnd first.
        """
        self.poll_with_select()
        backend = "\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n"
        policy = Stub.module(childs=(1, 1)) + backend + POLICY
        d = self.start_daemon(policy, udp=True, debug=1 << 20)
        (old,) = d.workers()
        for pid in d.descendants():     # the old worker and its MAVIS child exit
            d.baseline.forget(pid)
        stub = Stub(d)
        stub.set(users={u: {"password": u + "pw"} for u in ("carol", "dave")}, hold=1)
        c = self.radius(SECRET, daemon=d, source=NAS, timeout=CLOSE_TIMEOUT)
        packets = {}
        for identifier, user in enumerate(("carol", "dave"), 1):
            req = radius.Packet(radius.ACCESS_REQUEST, identifier=identifier)
            req.attributes = [(radius.USER_NAME, user.encode()),
                              (radius.USER_PASSWORD, radius.encrypt_password(user + "pw", SECRET, req.authenticator))]
            packets[user] = req.encode(SECRET, message_authenticator=True)
        c.send_raw(packets["carol"])
        self.wait_stub(stub, "carol")
        self.stop_in_select(old)
        c.send_raw(packets["dave"])     # the old worker does not read it
        d.reload(policy.replace('"welcome"', '"welcome back"'), probe=lambda: set(d.workers()) - {old})
        os.kill(old, signal.SIGCONT)
        stub.release(1)
        r = radius.Packet.decode(c.recv_raw())
        self.assertEqual((r.identifier, r.code_name, r.get(radius.REPLY_MESSAGE)), (1, "Access-Accept", [b"welcome"]))
        deadline = time.monotonic() + 10.0
        while alive(old) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        with open(d.stderr_path) as f:
            log = f.read()
        self.assertRegex(log, r"(?m)^%d: .* Exiting\.$" % old, "the old worker did not exit normally")
        self.assertNotRegex(log, r"(?m)^%d: .* user dave" % old, "the old worker read the new request")
        self.assertEqual(self.welcome(c), [b"welcome back"])


@needs_loopback_net
class Pap(DaemonTestCase):
    CONFIG = POLICY
    UDP = True

    def radius(self, secret, **kw):
        kw.setdefault("source", NAS)
        return super().radius(secret, **kw)

    def test_access_accept(self):
        r = self.radius(SECRET).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(r.get(radius.REPLY_MESSAGE), [b"welcome"])

    def test_access_reject(self):
        r = self.radius(SECRET).access_request("alice", "wrong", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Reject", r)

    def test_message_authenticator_accepted(self):
        r = self.radius(SECRET).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)

    def test_request_authenticator_with_one_wrong_byte_gets_no_answer(self):
        """RFC 2866 3: an Accounting-Request with a wrong Request Authenticator is discarded, also with only one byte wrong."""
        def right():
            req = radius.Packet(radius.ACCOUNTING_REQUEST, authenticator=bytes(16), attributes=ACCT_START)
            req.authenticator = hashlib.md5(req.encode(SECRET) + SECRET.encode()).digest()
            return req

        for byte in (0, 15):
            with self.subTest(byte=byte):
                req = right()
                wrong = bytearray(req.authenticator)
                wrong[byte] ^= 1
                req.authenticator = bytes(wrong)
                c = self.radius(SECRET, timeout=2.0)
                c.send_raw(req.encode(SECRET))
                with self.assertRaises(TimeoutError):
                    c.recv_raw()
        self.assertEqual(self.radius(SECRET).exchange(right()).code_name, "Accounting-Response")

    def test_message_authenticator_is_the_first_attribute(self):
        """radcli 1.5 refuses a reply without a Message-Authenticator as its first attribute."""
        for password, code in (("alicepw", "Access-Accept"), ("wrong", "Access-Reject")):
            with self.subTest(code=code):
                r = self.radius(SECRET).access_request("alice", password, message_authenticator=True)
                self.assertEqual(r.code_name, code, r)
                self.assertEqual(r.attributes[0][0], radius.MESSAGE_AUTHENTICATOR, r)
                self.assertIs(r.message_authenticator, True)

    def test_wrong_secret_gets_no_accept(self):
        """The User-Password decodes to garbage: a reject or no answer, never an accept.

        The reply is read without the check of the Response Authenticator,
        which a reply under the daemon's secret could not pass anyway. The
        Message-Authenticator is computed with the daemon's secret, so that
        the request gets past it to the password check.
        """
        c = self.radius(SECRET, timeout=2.0)
        req = radius.Packet(radius.ACCESS_REQUEST)
        password = radius.encrypt_password("alicepw", "not-the-secret", req.authenticator)
        req.attributes = [(radius.USER_NAME, b"alice"), (radius.USER_PASSWORD, password)]
        c.send_raw(req.encode(SECRET, message_authenticator=True))
        try:
            r = radius.Packet.decode(c.recv_raw())
        except TimeoutError:
            return
        self.assertNotEqual(r.code_name, "Access-Accept", r)

    def test_password_that_is_not_utf8(self):
        """#247 was first blamed on a password that doesn't decode as UTF-8: it is just a wrong password."""
        for password in (b"\xff\xfe\xfd", b"caf\xe9", bytes(range(1, 40))):
            with self.subTest(password=password):
                r = self.radius(SECRET).access_request("alice", password, message_authenticator=True)
                self.assertEqual(r.code_name, "Access-Reject", r)

    def test_radius_over_tcp(self):
        """RADIUS/TCP (RFC 6613) on the TACACS+ port: the daemon recognizes the protocol."""
        r = self.radius(SECRET, tcp=True).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)

    def test_radius_over_tcp_length_below_the_header(self):
        """f02d3bc: a RADIUS/TCP length field below 20 made the data length negative, read as unsigned.

        The daemon allocated about 4 GB for the packet and waited for the
        rest of it. It must drop the connection instead.
        """
        for length in (0, 4, 19):
            with self.subTest(length=length):
                c = self.radius(SECRET, tcp=True, timeout=CLOSE_TIMEOUT)
                req = radius.Packet(radius.ACCESS_REQUEST, attributes=[(radius.USER_NAME, b"alice")])
                c.send_raw(req.encode(SECRET, message_authenticator=True, length=length))
                with self.assertRaises(ConnectionError):
                    c.recv_raw()


@needs_loopback_net
class RejectWithoutDelay(DaemonTestCase):
    """A failed TACACS+ login delays its reply (1 second, then 2, ...); an Access-Reject comes at once."""

    CONFIG = "\tpassword max-attempts = 3\n" + POLICY
    UDP = True
    REJECTS = 5

    def test_rejects_of_one_client_come_at_once(self):
        c = self.radius(SECRET, source=NAS)
        start = time.monotonic()
        for _ in range(self.REJECTS):
            self.assertEqual(c.access_request("alice", "wrong", message_authenticator=True).code_name, "Access-Reject")
        self.assertLess(time.monotonic() - start, self.REJECTS / 2, "the rejects wait for a delay")


@needs_loopback_net
class ReplyAttributes(DaemonTestCase):
    """A Reply-Message is appended after the profile attributes; an Access-Reject has no profile attributes.

    The Reply-Message used to start at offset 0 of the attribute buffer,
    overwriting the first profile attribute and leaving a malformed
    attribute list. A profile that sets an attribute and then denies sent
    the attribute in the Access-Reject. bob is a user of the backend, which
    gives the message.
    """

    CONFIG = Stub.module(childs=(1, 1)) + """
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if (aaa.protocol == radius) {
				set radius[Framed-IP-Address] = 192.0.2.1
				if (user == alice) deny
				permit
			}
			if (service == shell) permit
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, SECRET)
    UDP = True

    def radius(self, secret, **kw):
        kw.setdefault("source", NAS)
        return super().radius(secret, **kw)

    def test_reply_message_follows_profile_attributes(self):
        Stub(self.daemon).set(users={"bob": {"password": "bobpw"}}, message="hello")
        r = self.radius(SECRET).access_request("bob", "bobpw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(r.get(radius.FRAMED_IP_ADDRESS), [socket.inet_aton("192.0.2.1")], r)
        self.assertEqual(r.get(radius.REPLY_MESSAGE), [b"hello\n"], r)
        if "openssl" in features():
            self.assertIs(r.message_authenticator, True, "Message-Authenticator missing or wrong")

    def test_reject_without_profile_attributes(self):
        r = self.radius(SECRET).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(r.get(radius.FRAMED_IP_ADDRESS), [], r)
        messages = r.get(radius.REPLY_MESSAGE)
        self.assertEqual(len(messages), 1, r)
        self.assertTrue(messages[0], r)
        self.assertIs(r.message_authenticator, True, "Message-Authenticator missing or wrong")


class ProfilePasswordCondition(DaemonTestCase):
    """A "password" condition of the profile sees the password of a RADIUS PAP login.

    check_access() erased the password after the local comparison, and
    do_radius_login() evaluates the profile after check_access(): the
    condition saw an empty password, and the permit did not match.
    """

    CONFIG = """
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if (password == alicepw) permit
			deny
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, SECRET)
    UDP = True

    @needs_loopback_net
    def test_password_condition_of_the_profile(self):
        r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)

    @needs_loopback_net
    def test_wrong_password_is_rejected(self):
        r = self.radius(SECRET, source=NAS).access_request("alice", "wrong", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Reject", r)


ACCT_START = [(radius.USER_NAME, b"alice"), (radius.ACCT_STATUS_TYPE, struct.pack("!I", 1))]
# A Cisco-AVPair is an 8-byte vendor header plus its value. Fifteen pairs
# with a 247-byte value are 15 * 255 bytes. With the 18-byte
# Message-Authenticator, a 16th value of 225 bytes ends the attributes
# exactly at the 4058-byte boundary: 20 + 4058 + 18 = 4096. One more value
# byte does not fit.
REPLY_BOUNDARY_VALUES = [247] * 15 + [225]
REPLY_OVERFLOW_VALUES = [247] * 15 + [226]

VENDOR_SPECIFIC = 26
VID_CISCO = 9
CISCO_AVPAIR = 1

MICROSOFT = 311
MS_CHAP_CHALLENGE = 11
MS_CHAP2_RESPONSE = 25
MS_CHAP2_SUCCESS = 26
MS_MPPE_SEND_KEY = 16
MS_MPPE_RECV_KEY = 17


def cisco_avpairs(packet):
    """Cisco-AVPair values (vendor 9, sub-type 1) in a RADIUS reply."""
    values = []
    for value in packet.get(VENDOR_SPECIFIC):
        if len(value) < 8 or struct.unpack("!I", value[:4])[0] != VID_CISCO:
            continue
        p = 4
        while p + 2 <= len(value):
            sub_type, sub_len = value[p], value[p + 1]
            if sub_len < 2 or p + sub_len > len(value):
                break
            if sub_type == CISCO_AVPAIR:
                values.append(value[p + 2:p + sub_len])
            p += sub_len
    return values


def reply_capacity_policy():
    """Profiles whose attributes end at, and one byte past, the boundary."""
    def profile(name, values):
        return ("\tprofile %s {\n\t\tscript {\n" % name
                + "".join('\t\t\tset radius[Cisco:Cisco-AVPair] = "%s"\n' % ("y" * n)
                          for n in values)
                + "\t\t\tpermit\n\t\t}\n\t}\n")

    return ("\tinclude = \"%s\"\n" % DICTIONARY
            + "\tdevice radius-nas {\n\t\taddress = 127.0.0.6\n\t\tkey = tactest\n"
              "\t\tradius.key = %s\n\t}\n" % SECRET
            + profile("boundary", REPLY_BOUNDARY_VALUES)
            + profile("overflow", REPLY_OVERFLOW_VALUES)
            + "\tuser boundary-user {\n\t\tpassword login = clear boundarypw\n"
              "\t\tpassword pap = login\n\t\tprofile = boundary\n\t}\n"
            + "\tuser overflow-user {\n\t\tpassword login = clear overflowpw\n"
              "\t\tpassword pap = login\n\t\tprofile = overflow\n\t}\n")


REPLY_CAPACITY_POLICY = reply_capacity_policy()


@needs_loopback_net
class ReplyCapacity(DaemonTestCase):
    """rad_attr_add() must keep an attribute ending exactly at the usable boundary.

    The reply reserves the 20-byte header and the 18-byte
    Message-Authenticator, leaving 4058 attribute bytes. A profile whose
    attributes end exactly at the boundary makes a legal 4096-byte packet;
    the ">=" guard dropped its final attribute (EAP review finding 1). One
    byte past the boundary gives an Access-Reject.
    """

    CONFIG = REPLY_CAPACITY_POLICY
    UDP = True

    def radius(self, secret, **kw):
        kw.setdefault("source", NAS)
        return super().radius(secret, **kw)

    def test_attribute_ending_at_the_boundary_is_sent(self):
        r = self.radius(SECRET).access_request("boundary-user", "boundarypw",
                                               message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual([len(v) for v in cisco_avpairs(r)], REPLY_BOUNDARY_VALUES,
                         "the attribute ending at the 4058-byte boundary was dropped")
        self.assertEqual(len(r.raw), 4096, "the boundary reply is not exactly 4096 bytes")
        self.assertIs(r.message_authenticator, True)

    def test_attribute_past_the_boundary_rejects(self):
        """An Access-Accept without the last attribute is not sent (see test_radius_reply.py)."""
        r = self.radius(SECRET).access_request("overflow-user", "overflowpw",
                                               message_authenticator=True)
        self.assertEqual((r.code_name, cisco_avpairs(r)), ("Access-Reject", []), r)


# MS-CHAPv2 appends MS-CHAP2-Success (51 bytes) after the profile attributes.
# Fifteen pairs with a 247-byte value are 3825 bytes; a 16th with a 174-byte
# value is 182 bytes. The profile ends at 4007 bytes, leaving exactly 89:
# 4007 + 51 + 20 (header) + 18 (Message-Authenticator) = 4096. The success
# attribute ends at the last usable byte, so it must be sent.
MSCHAP_BOUNDARY_VALUES = [247] * 15 + [174]


def mschap_boundary_policy():
    def profile(name, values):
        return ("\tprofile %s {\n\t\tscript {\n" % name
                + "".join('\t\t\tset radius[Cisco:Cisco-AVPair] = "%s"\n' % ("y" * n)
                          for n in values)
                + "\t\t\tpermit\n\t\t}\n\t}\n")

    return ("\tinclude = \"%s\"\n" % DICTIONARY
            + "\tdevice radius-nas {\n\t\taddress = 127.0.0.6\n\t\tkey = tactest\n"
              "\t\tradius.key = %s\n\t}\n" % SECRET
            + profile("mschap-boundary", MSCHAP_BOUNDARY_VALUES)
            + "\tuser mschap-boundary-user {\n\t\tpassword ms-chap = clear boundarypw\n"
              "\t\tprofile = mschap-boundary\n\t}\n")


MSCHAP_BOUNDARY_POLICY = mschap_boundary_policy()


def mschapv2_request(user, password):
    authenticator_challenge, peer_challenge = os.urandom(16), os.urandom(16)
    challenge = mschapv2_challenge_hash(peer_challenge, authenticator_challenge, user.encode())
    response = bytes([1, 0]) + peer_challenge + bytes(8) + challenge_response(challenge, nt_hash(password))
    req = radius.Packet(radius.ACCESS_REQUEST)
    req.attributes = [
        (radius.USER_NAME, user.encode()),
        (VENDOR_SPECIFIC, struct.pack("!I", MICROSOFT) + bytes([MS_CHAP_CHALLENGE, 18])
         + authenticator_challenge),
        (VENDOR_SPECIFIC, struct.pack("!I", MICROSOFT) + bytes([MS_CHAP2_RESPONSE, len(response) + 2])
         + response),
    ]
    return req


def microsoft_values(packet, attribute):
    """Values of one Microsoft vendor sub-attribute in a RADIUS reply."""
    values = []
    for value in packet.get(VENDOR_SPECIFIC):
        if len(value) < 6 or struct.unpack("!I", value[:4])[0] != MICROSOFT:
            continue
        rest = value[4:]
        while len(rest) >= 2:
            if rest[1] < 2:
                break
            if rest[1] > len(rest):
                raise AssertionError("sub-attribute %d claims %d bytes, %d left"
                                     % (rest[0], rest[1], len(rest)))
            if rest[0] == attribute:
                values.append(rest[2:rest[1]])
            rest = rest[rest[1]:]
    return values


@unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
@needs_loopback_net
class MschapReplyCapacity(DaemonTestCase):
    """The MS-CHAPv2 reply checks must let an attribute end exactly at the boundary."""

    CONFIG = MSCHAP_BOUNDARY_POLICY
    UDP = True

    def radius(self, secret, **kw):
        kw.setdefault("source", NAS)
        return super().radius(secret, **kw)

    def test_mschap2_success_ending_at_the_boundary_is_sent(self):
        r = self.radius(SECRET).exchange(mschapv2_request("mschap-boundary-user", "boundarypw"),
                                         message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual([len(v) for v in cisco_avpairs(r)], MSCHAP_BOUNDARY_VALUES,
                         "a profile attribute was dropped")
        self.assertEqual(len(r.raw), 4096, "the boundary reply is not exactly 4096 bytes")
        self.assertIs(r.message_authenticator, True)
        success = microsoft_values(r, MS_CHAP2_SUCCESS)
        self.assertEqual(len(success), 1, r)
        self.assertEqual(len(success[0]), 43, r)     # ident + "S=" + 40 hex digits
        self.assertEqual(success[0][1:3], b"S=", r)
        self.assertEqual(microsoft_values(r, MS_MPPE_SEND_KEY), [],
                         "the MS-MPPE keys must not fit after the success attribute")
        self.assertEqual(microsoft_values(r, MS_MPPE_RECV_KEY), [],
                         "the MS-MPPE keys must not fit after the success attribute")


@needs_loopback_net
class MessageAuthenticator(DaemonTestCase):
    """Message-Authenticator (RFC 3579 3.2): checked in requests, set in replies (in an Accounting-Response only if the request had one)."""

    CONFIG = POLICY
    UDP = True

    def radius(self, secret, **kw):
        kw.setdefault("source", NAS)
        return super().radius(secret, **kw)

    def request(self):
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"alice"),
                          (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECRET, req.authenticator))]
        return req

    def test_wrong_message_authenticator_gets_no_answer(self):
        """RFC 3579 3.2: a request with a wrong Message-Authenticator is silently discarded."""
        c = self.radius(SECRET, timeout=2.0)
        c.send_raw(self.request().encode(SECRET, message_authenticator=bytes(range(16))))
        with self.assertRaises(TimeoutError):
            c.recv_raw()
        # the same request with the right one is answered
        r = self.radius(SECRET).exchange(self.request(), message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept")

    def test_message_authenticator_with_one_wrong_byte_gets_no_answer(self):
        """The first and the last byte: a Message-Authenticator that differs in one byte only is wrong too."""
        for byte in (0, 15):
            with self.subTest(byte=byte):
                req = self.request()
                wrong = bytearray(req.encode(SECRET, message_authenticator=True)[-16:])
                wrong[byte] ^= 1
                c = self.radius(SECRET, timeout=2.0)
                c.send_raw(req.encode(SECRET, message_authenticator=bytes(wrong)))
                with self.assertRaises(TimeoutError):
                    c.recv_raw()
        r = self.radius(SECRET).exchange(self.request(), message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept")

    def test_issue200_reply_has_a_message_authenticator(self):
        """#200: clients with "Require Message-Authenticator" need it in the reply (RFC 3579 3.2, BLAST)."""
        for password, code in (("alicepw", "Access-Accept"), ("wrong", "Access-Reject")):
            with self.subTest(reply=code):
                r = self.radius(SECRET).access_request("alice", password, message_authenticator=True)
                self.assertEqual(r.code_name, code, r)
                self.assertIs(r.message_authenticator, True, "Message-Authenticator missing or wrong")

    def test_radius_over_tcp_wrong_message_authenticator_closes(self):
        c = self.radius(SECRET, tcp=True, timeout=CLOSE_TIMEOUT)
        c.send_raw(self.request().encode(SECRET, message_authenticator=bytes(16)))
        with self.assertRaises(ConnectionError):
            c.recv_raw()

    def test_issue200_reply_over_tcp_has_a_message_authenticator(self):
        r = self.radius(SECRET, tcp=True).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertIs(r.message_authenticator, True)

    def test_accounting_request_with_a_message_authenticator(self):
        """The Message-Authenticator of an Accounting-Request signs a zero Request Authenticator, as FreeRADIUS sends it."""
        for tcp in (False, True):
            with self.subTest(tcp=tcp):
                r = self.radius(SECRET, tcp=tcp).accounting_request(ACCT_START, message_authenticator=True)
                self.assertEqual(r.code_name, "Accounting-Response", r)
                self.assertIs(r.message_authenticator, True)

    def test_accounting_request_with_a_wrong_message_authenticator_gets_no_answer(self):
        """The Request Authenticator is right, the Message-Authenticator is not."""
        with self.assertRaises(TimeoutError):
            self.radius(SECRET, timeout=2.0).accounting_request(ACCT_START, message_authenticator=bytes(range(16)))


@needs_loopback_net
class MessageAuthenticatorRequired(DaemonTestCase):
    """#281 (3): an Access-Request without Message-Authenticator is dropped, unless bug compatibility 32.

    BLAST mitigation as documented for bug compatibility bit 5 (32). The
    check in rad_check_failed() listed only reply codes (Access-Accept,
    -Reject, -Challenge), which the daemon never receives, so every
    request was answered. Over TLS/DTLS the attribute stays optional (see
    test_tls.RadiusOverTls).
    """

    CONFIG = """
	include = "%s"
	device strict {
		address = 127.0.0.6
		radius.key = %s
	}
	device lenient {
		address = 127.0.0.7
		radius.key = %s
		bug compatibility = 32
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	ruleset {
		rule { script { permit } }
	}
""" % (DICTIONARY, SECRET, SECRET)
    UDP = True

    def test_issue281_access_request_without_it_is_dropped(self):
        c = self.radius(SECRET, source="127.0.0.6", timeout=2.0)
        with self.assertRaises(TimeoutError, msg="answered an Access-Request without Message-Authenticator"):
            c.access_request("alice", "alicepw")

    def test_issue281_access_request_without_it_over_tcp_closes(self):
        c = self.radius(SECRET, tcp=True, source="127.0.0.6", timeout=CLOSE_TIMEOUT)
        with self.assertRaises(ConnectionError):
            c.access_request("alice", "alicepw")

    def test_issue281_access_request_with_it(self):
        for tcp in (False, True):
            with self.subTest(tcp=tcp):
                r = self.radius(SECRET, tcp=tcp, source="127.0.0.6").access_request("alice", "alicepw",
                                                                                    message_authenticator=True)
                self.assertEqual(r.code_name, "Access-Accept", r)

    def test_issue281_bug_compatibility_32_accepts_it_without(self):
        for tcp in (False, True):
            with self.subTest(tcp=tcp):
                r = self.radius(SECRET, tcp=tcp, source="127.0.0.7").access_request("alice", "alicepw")
                self.assertEqual(r.code_name, "Access-Accept", r)
                self.assertIs(r.message_authenticator, True)

    def test_issue281_accounting_request_needs_none(self):
        """RFC 2866 has no Message-Authenticator in accounting; not required there."""
        c = self.radius(SECRET, source="127.0.0.6")
        r = c.accounting_request([(radius.USER_NAME, b"alice"), (radius.ACCT_STATUS_TYPE, struct.pack("!I", 1))])
        self.assertEqual(r.code_name, "Accounting-Response", r)
        self.assertIsNone(r.message_authenticator, "an Accounting-Response to a request without one has one")

    def test_eap_message_without_it_is_dropped_also_with_bug_compatibility_32(self):
        """RFC 3579 3.2: EAP-Message needs a Message-Authenticator, also in a build without EAP."""
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"alice")]
        req.attributes += radius.eap_attributes(radius.eap_packet(radius.EAP_RESPONSE, 1, radius.EAP_TYPE_IDENTITY, b"alice"))
        for source in ("127.0.0.6", "127.0.0.7"):
            with self.subTest(source=source):
                c = self.radius(SECRET, source=source, timeout=2.0)
                c.send_raw(req.encode(SECRET))
                with self.assertRaises(TimeoutError, msg="answered EAP-Message without Message-Authenticator"):
                    c.recv_raw()


class DroppedDatagram(DaemonTestCase):
    """The worker drops a UDP datagram that is not RADIUS; it must close the socket that spawnd passed with it.

    spawnd passes each new source address and port with a socket connected
    to it. A socket the worker kept open after a drop got the later
    datagrams of that source, and nobody read them.
    """

    CONFIG = POLICY
    UDP = True

    def bad(self, client):
        """A datagram whose RADIUS length field is not its size."""
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[(radius.USER_NAME, b"alice")])
        client.send_raw(req.encode(length=200))

    def fds(self, daemon=None):
        (worker,) = (daemon or self.daemon).workers()
        # the title gets the user count when the worker started: its MAVIS children run, and their pipe ends are closed here
        deadline = time.monotonic() + 10.0
        while not re.search(rb": -?\d+ connection", open("/proc/%d/cmdline" % worker, "rb").read()) and time.monotonic() < deadline:
            select.select([], [], [], 0.02)
        return len(os.listdir("/proc/%d/fd" % worker))

    def assertFdsBack(self, before, daemon=None):
        deadline = time.monotonic() + 5.0
        while self.fds(daemon) > before and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertLessEqual(self.fds(daemon), before, "the worker keeps the sockets of dropped datagrams")

    def wait_fds_above(self, before, daemon=None):
        deadline = time.monotonic() + 5.0
        while self.fds(daemon) <= before and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertGreater(self.fds(daemon), before, "the worker did not get the TACACS+ connection")

    def udp_sockets(self, daemon):
        """(remote, receive queue) of each socket on the UDP port; the remote of the listener is None."""
        found = udp_sockets(daemon.address, daemon.udp_port)
        self.assertIn(None, [remote for remote, _ in found], "no UDP listener on port %d" % daemon.udp_port)
        return found

    def reply_sockets(self, daemon):
        return {remote for remote, _ in self.udp_sockets(daemon) if remote}

    def wait_udp_listener_read(self, daemon):
        """Wait until spawnd has read every datagram that waits on its UDP listener."""
        deadline = time.monotonic() + 5.0
        while any(q for remote, q in self.udp_sockets(daemon) if remote is None) and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertFalse(any(q for remote, q in self.udp_sockets(daemon) if remote is None), "spawnd did not read the datagrams")

    def accepted_request(self, daemon):
        """The address of a new client whose request gets an Access-Accept.

        spawnd passes the datagrams of its queue in order: the datagrams before the request went to a worker.
        """
        c = self.radius(SECRET, daemon=daemon, source=NAS)
        r = c.access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        return c.sock.getsockname()

    def assertReplySocketsClosed(self, before, daemon):
        """spawnd passed every datagram, and of the reply sockets only those in before and of a new client are left."""
        before = before | {self.accepted_request(daemon)}
        deadline = time.monotonic() + 5.0
        while self.reply_sockets(daemon) - before and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertEqual(self.reply_sockets(daemon) - before, set(), "the worker keeps the sockets of dropped datagrams")

    def assertLruConnectionKept(self, body, datagram, source=NAS):
        """users_inc() at "last-recently-used limit" evicts the oldest context; a dropped datagram must not."""
        d = self.start_daemon(body + "\tlast-recently-used limit = 1\n", udp=True)
        before = self.fds(d)
        c = self.connect(daemon=d)
        self.wait_fds_above(before, d)
        self.radius(SECRET, daemon=d, source=source).send_raw(datagram)
        self.assertFalse(c.closed(timeout=2.0), "a dropped datagram evicted the TACACS+ connection")
        return c

    @needs_loopback_net
    def test_same_source_port_is_answered_after_a_bad_datagram(self):
        c = self.radius(SECRET, source=NAS, timeout=1.0)
        self.bad(c)
        with self.assertRaises(TimeoutError):
            c.recv_raw()
        c.timeout = 5.0
        c.sock.settimeout(5.0)
        r = c.access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)

    @needs_udp_diag
    @needs_loopback_net
    def test_bad_datagrams_leave_no_socket_open(self):
        before = self.reply_sockets(self.daemon)
        for _ in range(10):
            self.bad(self.radius(SECRET, source=NAS))
        self.assertReplySocketsClosed(before, self.daemon)

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @needs_udp_diag
    @needs_loopback_net
    def test_datagrams_without_a_dictionary_leave_no_socket_open(self):
        d = self.start_daemon("", udp=True)
        with d.connect() as c:
            self.assertFalse(c.pap("nobody", "x").ok)  # opens authentication.log before the count
        before = self.fds(d)
        for _ in range(10):
            req = radius.Packet(radius.ACCESS_REQUEST, attributes=[(radius.USER_NAME, b"alice")])
            self.radius(SECRET, daemon=d, source=NAS).send_raw(req.encode())
        # spawnd has read the datagrams; a datagram that it passes after the connection only opens a socket for a short time
        self.wait_udp_listener_read(d)
        # no RADIUS answer without a dictionary: a TACACS+ answer shows that the worker read its control socket
        with d.connect() as c:
            self.assertFalse(c.pap("nobody", "x").ok)
        self.assertFdsBack(before, d)

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @needs_loopback_net
    def test_bad_datagram_keeps_the_least_recently_used_connection(self):
        c = self.assertLruConnectionKept(POLICY, radius.Packet(radius.ACCESS_REQUEST).encode(length=200))
        self.assertTrue(c.pap("alice", "alicepw").ok)

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @needs_loopback_net
    def test_datagram_without_a_dictionary_keeps_the_least_recently_used_connection(self):
        self.assertLruConnectionKept("", radius.Packet(radius.ACCESS_REQUEST).encode())

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @needs_loopback_net
    def test_request_of_no_device_keeps_the_least_recently_used_connection(self):
        """A datagram can come from any source address: one from an address of no device ends no context."""
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[(radius.USER_NAME, b"alice")])
        c = self.assertLruConnectionKept(POLICY, req.encode(SECRET, message_authenticator=True), source="127.0.0.9")
        self.assertTrue(c.pap("alice", "alicepw").ok)

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @unittest.skipUnless("openssl" in features(), "the Message-Authenticator needs a build with OpenSSL")
    @needs_loopback_net
    def test_request_with_another_key_keeps_the_least_recently_used_connection(self):
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[(radius.USER_NAME, b"alice")])
        self.assertLruConnectionKept(POLICY, req.encode("not" + SECRET, message_authenticator=True))

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @unittest.skipUnless("openssl" in features(), "the Message-Authenticator needs a build with OpenSSL")
    @needs_loopback_net
    def test_header_only_request_keeps_the_least_recently_used_connection(self):
        """20 octets with Length 20: a RADIUS packet, but no Message-Authenticator."""
        self.assertLruConnectionKept(POLICY, radius.Packet(radius.ACCESS_REQUEST).encode())

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @needs_loopback_net
    def test_request_of_a_refused_protocol_keeps_the_least_recently_used_connection(self):
        req = radius.Packet(radius.ACCESS_REQUEST, attributes=[(radius.USER_NAME, b"alice")])
        self.assertLruConnectionKept(POLICY + "\taaa.protocol.allowed = tacacs.tcp\n", req.encode(SECRET, message_authenticator=True))

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @needs_loopback_net
    def test_accepted_request_ends_the_least_recently_used_connection(self):
        d = self.start_daemon(POLICY + "\tlast-recently-used limit = 1\n", udp=True)
        before = self.fds(d)
        c = self.connect(daemon=d)
        self.wait_fds_above(before, d)
        r = self.radius(SECRET, daemon=d, source=NAS).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertTrue(c.closed(timeout=CLOSE_TIMEOUT), "the TACACS+ connection stays above the limit")

    @unittest.skipUnless(LINUX, "file descriptors through /proc")
    @needs_loopback_net
    def test_accepted_request_does_not_end_its_own_context(self):
        """A connection that waits for its PROXY header is a user, but not in the LRU list."""
        proxy = "\tdevice proxy {\n\t\taddress = 127.0.0.1\n\t\tkey = tactest\n\t\thaproxy auto-detect = yes\n\t}\n"    # a trusted proxy
        d = self.start_daemon(POLICY + proxy + "\tlast-recently-used limit = 1\n", udp=True, listen={"proxy": "haproxy = yes"})
        before = self.fds(d)
        self.connect(daemon=d, listener="proxy")
        self.wait_fds_above(before, d)
        r = self.radius(SECRET, daemon=d, source=NAS).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)

    @unittest.skipUnless(LINUX, "file descriptors and workers through /proc")
    @needs_loopback_net
    def test_two_accepted_requests_end_only_one_connection(self):
        """Two RADIUS clients come at a limit of 3 with two TACACS+ connections: one connection ends, not two.

        Both clients count from their accept. Their requests pass the checks in one event batch, after the
        MAVIS device lookups, before the cleanup() of the first connection runs.
        """
        policy = (Stub.module(childs=(2, 2)) + "\tlast-recently-used limit = 3\n"
                  + POLICY.replace("\t\tradius.key = %s\n" % SECRET, "\t\tradius.key = %s\n\t\tmavis backend = yes\n" % SECRET))
        d = self.start_daemon(policy, udp=True)
        (worker,) = d.workers()
        stub = Stub(d)
        stub.set(hosts={NAS: "{ }"}, hold=1, answered=True)   # hold: the first request of each MAVIS child
        before = self.fds(d)
        oldest = self.connect(daemon=d)
        self.wait_fds_above(before, d)
        before = self.fds(d)
        newer = self.connect(daemon=d)
        self.wait_fds_above(before, d)
        clients = [self.radius(SECRET, daemon=d, source=NAS, timeout=CLOSE_TIMEOUT) for _ in range(2)]
        for c in clients:
            req = radius.Packet(radius.ACCESS_REQUEST)
            req.attributes = [(radius.USER_NAME, b"alice"),
                              (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECRET, req.authenticator))]
            c.send_raw(req.encode(SECRET, message_authenticator=True))
        def journal(result=None):
            return [e for e in stub.requests(type="HOST") if result is None or e["result"] == result]
        deadline = time.monotonic() + 10.0
        while len(journal()) < 2 and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertEqual(len(journal()), 2, "the MAVIS children did not get both device lookups")
        self.stop_in_select(worker)     # stopped: it cannot read one answer before the other is written
        try:
            stub.release(1)
            deadline = time.monotonic() + 10.0
            while len(journal("answered")) < 2 and time.monotonic() < deadline:
                select.select([], [], [], 0.05)
            # the worker reads both answers in one event batch
            self.assertEqual(len(journal("answered")), 2, "the MAVIS children did not write both answers")
        finally:
            os.kill(worker, signal.SIGCONT)
        for c in clients:
            self.assertEqual(radius.Packet.decode(c.recv_raw()).code_name, "Access-Accept")
        self.assertTrue(oldest.closed(timeout=CLOSE_TIMEOUT), "the least recently used connection stays above the limit")
        self.assertFalse(newer.closed(timeout=2.0), "a context whose cleanup() was due counted: a second connection ended")

    def remote_peer(self):
        """A UDP socket for "mavis module = remote" that answers only when the test sends."""
        peer = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.addCleanup(peer.close)
        peer.bind(("127.0.0.1", 0))
        peer.settimeout(10.0)
        return peer

    @staticmethod
    def remote_module(peer, timeout):
        return "\tmavis module = remote {\n\t\tserver { address = 127.0.0.1 port = %d }\n\t\ttimeout = %d\n\t\ttries = 1\n\t}\n" \
            % (peer.getsockname()[1], timeout)

    @staticmethod
    def answer(peer, request, source, result):
        av = dict(line.split(b" ", 1) for line in request.split(b"\n") if b" " in line)
        av[b"6"] = result
        peer.sendto(b"".join(b"%s %s\n" % kv for kv in av.items()), source)

    def end_in_one_batch(self, body, before_stop):
        """At limit 1, one TACACS+ connection; before_stop(daemon) opens it and returns it. The worker stops in
        select() (the ready descriptors in the order of their numbers), and a correct RADIUS request waits in its
        spawnd queue, whose descriptor comes before the others: the request ends the connection first in the next
        event batch. Returns the worker, the connection, the RADIUS client; self.stopped is the time of the stop.
        """
        self.poll_with_select()
        d = self.start_daemon(body + "\tlast-recently-used limit = 1\n" + POLICY, udp=True)
        (worker,) = d.workers()
        c = before_stop(d)
        self.stop_in_select(worker)
        self.stopped = time.time()
        client = self.radius(SECRET, daemon=d, source=NAS, timeout=CLOSE_TIMEOUT)
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"alice"),
                          (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECRET, req.authenticator))]
        client.send_raw(req.encode(SECRET, message_authenticator=True))
        deadline = time.monotonic() + 10.0
        while spawnd_queue(d.pid, worker) == 0 and time.monotonic() < deadline:
            select.select([], [], [], 0.02)
        self.assertGreater(spawnd_queue(d.pid, worker), 0, "spawnd did not pass the RADIUS client to the stopped worker")
        return worker, c, client

    def assertEndedConnectionCloses(self, worker, c, client):
        os.kill(worker, signal.SIGCONT)
        self.assertEqual(radius.Packet.decode(client.recv_raw()).code_name, "Access-Accept")
        self.assertTrue(c.closed(timeout=CLOSE_TIMEOUT), "the ended connection went on, or sent a reply")

    LOOKUP = "\tdevice lookup {\n\t\taddress = 127.0.0.7\n\t\tkey = tactest\n\t\tmavis backend = yes\n\t}\n"

    @unittest.skipUnless(LINUX, "the spawnd queue and the state of the worker through /proc")
    @needs_unix_diag
    @needs_loopback_net
    def test_connection_whose_device_lookup_answers_after_its_end_closes(self):
        """The answer of the device lookup comes in the event batch of the request, after it."""
        peer, lookup = self.remote_peer(), []

        def connect(d):
            c = self.connect(daemon=d, source="127.0.0.7")
            lookup.extend(peer.recvfrom(65536))
            return c
        worker, c, client = self.end_in_one_batch(self.remote_module(peer, 10) + self.LOOKUP, connect)
        self.answer(peer, *lookup, b"ACK")
        self.assertEndedConnectionCloses(worker, c, client)

    @unittest.skipUnless(LINUX, "the spawnd queue and the state of the worker through /proc")
    @needs_unix_diag
    @needs_loopback_net
    def test_connection_whose_device_lookup_times_out_after_its_end_closes(self):
        """The MAVIS timeout of the device lookup runs after the request, before the cleanup() of the connection."""
        peer, sent = self.remote_peer(), []
        peer.setsockopt(socket.SOL_SOCKET, SO_TIMESTAMP, 1)

        def connect(d):
            c = self.connect(daemon=d, source="127.0.0.7")
            _, ancillary, _, _ = peer.recvmsg(65536, 64)
            (_, _, stamp), = ancillary
            seconds, microseconds = struct.unpack("=qq" if len(stamp) >= 16 else "=ll", stamp[:16] if len(stamp) >= 16 else stamp[:8])
            sent.append(seconds + microseconds / 1e6)   # the worker sets the timer of 5 s after it sends the lookup
            return c
        worker, c, client = self.end_in_one_batch(self.remote_module(peer, 5) + self.LOOKUP, connect)
        self.assertLess(self.stopped - sent[0], 4.5, "the worker stopped too late: the timeout of the lookup ran before")
        stopped = time.monotonic()
        # the worker slept in select() after it set the timer: the timer is due when the worker goes on
        while time.monotonic() < stopped + 5.5:
            select.select([], [], [], 0.05)
        self.assertEndedConnectionCloses(worker, c, client)

    @unittest.skipUnless(LINUX, "the spawnd queue and the state of the worker through /proc")
    @needs_unix_diag
    @needs_loopback_net
    def test_ended_connection_reads_no_request(self):
        """A PAP request for a MAVIS user is on the socket of the connection when the request ends it.

        A read of it would send the AUTH request to the peer at once, in that event batch, before the cleanup().
        """
        peer = self.remote_peer()

        def connect(d):
            c = self.connect(daemon=d)
            self.assertTrue(c.pap("alice", "alicepw").ok)   # a local user: the connection reads with tac_read()
            return c
        body = self.remote_module(peer, 10) + "\tuser backend = mavis\n\tpap backend = mavis\n"
        worker, c, client = self.end_in_one_batch(body, connect)
        c.session().send(tacacs.Packet.authen_start(user="bob", data="pw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                    version=tacacs.VERSION_ONE))
        self.assertEndedConnectionCloses(worker, c, client)
        peer.setblocking(False)
        try:
            request = peer.recv(65536)
        except BlockingIOError:
            request = None
        self.assertTrue(request is None, "the ended connection read the PAP request and asked MAVIS")

    @unittest.skipUnless(LINUX, "the spawnd queue and the state of the worker through /proc")
    @needs_unix_diag
    @needs_loopback_net
    def test_ended_connection_sends_no_delayed_reply(self):
        """A MAVIS NAK for a PAP request of the connection comes in the event batch of the request, after it.

        The FAIL reply waits for its authentication failure delay: its timer must not send it on the ended connection.
        "may-close = yes": the same with a connection that the end of its last session can close.
        """
        for may_close in ("", "\t\tsingle-connection may-close = yes\n"):
            with self.subTest(may_close=bool(may_close)):
                peer, auth = self.remote_peer(), []

                def connect(d, peer=peer, auth=auth):
                    c = self.connect(daemon=d, source="127.0.0.7")
                    c.session().send(tacacs.Packet.authen_start(user="bob", data="pw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                                version=tacacs.VERSION_ONE))
                    auth.extend(peer.recvfrom(65536))
                    return c
                body = (self.remote_module(peer, 10) + "\tuser backend = mavis\n\tpap backend = mavis\n"
                        + "\tdevice nas {\n\t\taddress = 127.0.0.7\n\t\tkey = tactest\n%s\t}\n" % may_close)
                worker, c, client = self.end_in_one_batch(body, connect)
                self.answer(peer, *auth, b"NAK")
                self.assertEndedConnectionCloses(worker, c, client)

    @unittest.skipUnless(LINUX, "the spawnd queue and the state of the worker through /proc")
    @unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
    @needs_tcp_diag
    @needs_unix_diag
    @needs_loopback_net
    def test_ended_connection_with_sessions_that_wait_for_the_device_name(self):
        """Two PAP sessions with a wrong password wait for the reverse lookup of the device; its answer comes in the
        event batch of the request that ends the connection, after it. "may-close = yes": the end of a session must
        not end the connection while set_revmap_nas() goes through the sessions.
        """
        dns, query = socket.socket(socket.AF_INET, socket.SOCK_DGRAM), []
        self.addCleanup(dns.close)
        dns.bind(("127.0.0.1", 0))
        dns.settimeout(10.0)

        def connect(d):
            c = self.connect(daemon=d, source="127.0.0.7")
            for _ in range(2):
                c.session().send(tacacs.Packet.authen_start(user="alice", data="wrong", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                                            version=tacacs.VERSION_ONE))
            query.extend(dns.recvfrom(512))     # the lookup of 127.0.0.7, after the first bytes

            def unread():   # bytes in the receive queue of the connection in the worker
                return sum(q for remote, q in sock_diag(d.address, d.port, socket.IPPROTO_TCP) if remote and remote[0] == "127.0.0.7")
            deadline = time.monotonic() + 10.0
            while unread():
                self.assertLess(time.monotonic(), deadline, "the worker did not read the PAP requests")
                select.select([], [], [], 0.02)
            return c
        body = ('\tdns servers = "127.0.0.1:%d"\n' % dns.getsockname()[1]
                + "\tdevice nas {\n\t\taddress = 127.0.0.7\n\t\tkey = tactest\n\t\tsingle-connection may-close = yes\n"
                + "\t\tdns reverse-lookup device = yes\n\t\tdns timeout = 30\n\t}\n")
        worker, c, client = self.end_in_one_batch(body, connect)
        request, source = query
        end = 12
        while request[end]:
            end += request[end] + 1
        end += 5    # the end of the name, QTYPE, QCLASS
        dns.sendto(request[:2] + b"\x81\x83" + request[4:6] + bytes(6) + request[12:end], source)     # NXDOMAIN
        self.assertEndedConnectionCloses(worker, c, client)

    @needs_udp_diag
    @needs_loopback_net
    def test_bad_datagrams_do_not_use_up_the_user_limit(self):
        """spawnd counts each passed datagram as a user until the worker reports it done."""
        d = self.start_daemon(POLICY, udp=True, spawnd="\tspawn { users max = 4 }\n")
        before = self.reply_sockets(d)
        for _ in range(6):
            self.bad(self.radius(SECRET, daemon=d, source=NAS))
        self.assertReplySocketsClosed(before, d)


def shared_sockets(pid):
    """The descriptors of pid that share one socket, other than its socket to spawnd (descriptor 0 and a dup())."""
    links = {}
    for fd in os.listdir("/proc/%d/fd" % pid):
        try:
            link = os.readlink("/proc/%d/fd/%s" % (pid, fd))
        except FileNotFoundError:
            continue
        if link.startswith("socket:"):
            links.setdefault(link, []).append(int(fd))
    return sorted(fds for fds in links.values() if len(fds) > 1 and 0 not in fds)


@needs_loopback_net
@unittest.skipUnless(LINUX, "descriptors through /proc")
class NewWorkerForADatagram(DaemonTestCase):
    """spawnd starts a worker for the datagram of a new UDP client: that worker must not get a copy of the client socket.

    spawnd made the socket of a UDP client without FD_CLOEXEC. A worker that
    spawnd started while the socket was open kept a copy across exec(). The
    copy kept the socket open after the context ended, and the later
    datagrams of that client address and port went to a socket nobody read.
    """

    def test_new_worker_has_one_copy_of_the_client_socket(self):
        d = self.start_daemon(POLICY, udp=True, spawnd="\tspawn { instances min = 1 instances max = 2 users min = 1 }\n")
        (first,) = d.workers()
        c = self.connect(daemon=d)  # the only worker reaches "users min"
        deadline = time.monotonic() + 5.0
        while d.users() != 1 and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        r = self.radius(SECRET, daemon=d, source=NAS).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        (new,) = [pid for pid in d.workers() if pid != first]
        # the context of the client is open: the worker has the socket that spawnd passed, and nothing more
        self.assertEqual(shared_sockets(new), [], "descriptors of the new worker that share one socket")
        c.close()


@needs_loopback_net
class ConditionTypes(DaemonTestCase):
    """A condition on a "time" or "enum" attribute compares numbers, as for "integer"."""

    VENDOR = 99999
    MODE = 1
    EVENT_TIMESTAMP = 55
    SERVICE_TYPE = 6
    VENDOR_SPECIFIC = 26
    CONFIG = """
	include = "%s"
	radius.dictionary tactest %d {
		attribute Mode %d enum {
			On 1
			Off 2
			Max 4294967295
		}
	}
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if (radius[Event-Timestamp] == 1234) set radius[Reply-Message] = "time"
			if (radius[tactest:Mode] == On) set radius[Reply-Message] = "enum by name"
			if (radius[tactest:Mode] == 2) set radius[Reply-Message] = "enum by number"
			if (radius[Service-Type] == Login-User) set radius[Reply-Message] = "integer"
			if (radius[Event-Timestamp] == 4294967295) set radius[Reply-Message] = "max time"
			if (radius[tactest:Mode] == Max) set radius[Reply-Message] = "max enum by name"
			if (radius[tactest:Mode] == 0x80000000) set radius[Reply-Message] = "high enum by number"
			if (radius[Event-Timestamp] == 1K) set radius[Reply-Message] = "scaled time"
			if (service == Callback-Login-User) set radius[Reply-Message] = "service by name"
			permit
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, VENDOR, MODE, SECRET)
    UDP = True

    def messages(self, *attributes):
        r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw", attributes=attributes,
                                                           message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        return r.get(radius.REPLY_MESSAGE)

    def mode(self, value):
        value = struct.pack("!I", value)
        vsa = bytes([self.MODE, 2 + len(value)]) + value
        return (self.VENDOR_SPECIFIC, struct.pack("!I", self.VENDOR) + vsa)

    def test_time(self):
        self.assertEqual(self.messages((self.EVENT_TIMESTAMP, struct.pack("!I", 1234))), [b"time"])
        self.assertEqual(self.messages((self.EVENT_TIMESTAMP, struct.pack("!I", 1235))), [])

    def test_enum_by_name(self):
        self.assertEqual(self.messages(self.mode(1)), [b"enum by name"])

    def test_enum_by_number(self):
        self.assertEqual(self.messages(self.mode(2)), [b"enum by number"])
        self.assertEqual(self.messages(self.mode(3)), [])

    def test_integer_still_compares(self):
        self.assertEqual(self.messages((self.SERVICE_TYPE, struct.pack("!I", 1))), [b"integer"])
        self.assertEqual(self.messages((self.SERVICE_TYPE, struct.pack("!I", 2))), [])

    def test_full_unsigned_range(self):
        self.assertEqual(self.messages((self.EVENT_TIMESTAMP, struct.pack("!I", 0xffffffff))), [b"max time"])
        self.assertEqual(self.messages(self.mode(0xffffffff)), [b"max enum by name"])
        self.assertEqual(self.messages(self.mode(0x80000000)), [b"high enum by number"])
        self.assertEqual(self.messages(self.mode(0x7fffffff)), [])

    def test_scaled_value(self):
        self.assertEqual(self.messages((self.EVENT_TIMESTAMP, struct.pack("!I", 1024))), [b"scaled time"])
        self.assertEqual(self.messages((self.EVENT_TIMESTAMP, struct.pack("!I", 1))), [])

    def test_service_from_service_type(self):
        """The Service-Type value names the service; the lookup started at value 6, so 1 to 5 got no name."""
        self.assertEqual(self.messages((self.SERVICE_TYPE, struct.pack("!I", 3))), [b"service by name"])
        self.assertEqual(self.messages((self.SERVICE_TYPE, struct.pack("!I", 4))), [])


class NumberOutOfRange(unittest.TestCase):
    """A RADIUS number above 4294967295 wrapped silently, "4294967296" compared as 0."""

    def error_of(self, value, condition_value="1"):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "range.cfg")
            with open(path, "w") as f:
                f.write("""id = spawnd { listen = { port = 4949 } }
id = tac_plus-ng {
	include = "%s"
	radius.dictionary tactest 99999 {
		attribute Mode 1 enum {
			On %s
		}
	}
	profile admin {
		script {
			if (radius[Event-Timestamp] == %s) permit
		}
	}
}
""" % (DICTIONARY, value, condition_value))
            code, out = parse_only(path)
            self.assertGreater(code, 0, out)
            return out

    def test_condition_value(self):
        self.assertIn("expected an unsigned integer from 0 to 4294967295, but got '4294967296'",
                      self.error_of("1", "4294967296"))

    def test_condition_value_with_suffix(self):
        self.assertIn("expected an unsigned integer from 0 to 4294967295, but got '4G'", self.error_of("1", "4G"))
        self.assertIn("expected an unsigned integer from 0 to 4294967295, but got '1Kjunk'",
                      self.error_of("1", "1Kjunk"))

    def test_condition_hex_value(self):
        self.assertIn("expected an unsigned integer from 0 to 4294967295, but got '0x100000000'",
                      self.error_of("1", "0x100000000"))

    def test_dictionary_value(self):
        self.assertIn("expected an unsigned integer from 0 to 4294967295, but got '4294967296'",
                      self.error_of("4294967296"))


class DictionaryFormat(unittest.TestCase):
    """A dictionary "format" outside the sizes of FreeRADIUS shifted by 32 bits or more."""

    def parse(self, fmt, attribute="Mode 1"):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "format.cfg")
            with open(path, "w") as f:
                f.write("""id = spawnd { listen = { port = 4949 } }
id = tac_plus-ng {
	radius.dictionary tactest 99999 format = %s {
		attribute %s integer
	}
}
""" % (fmt, attribute))
            return parse_only(path)

    def error_of(self, fmt, attribute="Mode 1"):
        code, out = self.parse(fmt, attribute)
        self.assertGreater(code, 0, out)
        return out

    def test_attribute_bytes(self):
        for fmt, value in (("3, 1", "3"), ("5, 1", "5"), ("4294967295, 1", "4294967295")):
            self.assertIn("expected 1, 2 or 4 attribute bytes, but got '%s'" % value, self.error_of(fmt))
        self.assertIn("expected an unsigned integer from 0 to 4294967295, but got '4294967296'",
                      self.error_of("4294967296, 1"))

    def test_length_bytes(self):
        self.assertIn("expected 0, 1 or 2 length bytes, but got '3'", self.error_of("1, 3"))

    def test_four_attribute_bytes(self):
        """"format = 4, 1" rejected every attribute number."""
        code, out = self.parse("4, 1", "Big 70000")
        self.assertEqual(code, 0, out)

    def test_attribute_above_the_attribute_bytes(self):
        self.assertIn("Expected a number from 1 to 65535 but got '65536'",
                      self.error_of("2, 1", "Big 65536"))


class ConditionWithoutNamedValues(unittest.TestCase):
    """A name for an attribute that has no named values dereferenced a NULL value."""

    def error_of(self, attribute):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "cond.cfg")
            with open(path, "w") as f:
                f.write("""id = spawnd { listen = { port = 4949 } }
id = tac_plus-ng {
	include = "%s"
	profile admin {
		script {
			if (radius[%s] == bogus) permit
		}
	}
}
""" % (DICTIONARY, attribute))
            code, out = parse_only(path)
            self.assertGreater(code, 0, out)
            return out

    def test_integer(self):
        self.assertIn("RADIUS attribute 'NAS-Port' has no named values", self.error_of("NAS-Port"))

    def test_time(self):
        self.assertIn("RADIUS attribute 'Event-Timestamp' has no named values", self.error_of("Event-Timestamp"))


def condition_error(test, condition):
    """The output of a parse-only run of a profile script with this condition; the parse must fail."""
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "cond.cfg")
        with open(path, "w") as f:
            f.write("""id = spawnd { listen = { port = 4949 } }
id = tac_plus-ng {
	include = "%s"
	radius.dictionary tactest 99999 {
		attribute Mode 1 enum {
			On 1
		}
	}
	profile admin {
		script {
			if (%s) permit
		}
	}
}
""" % (DICTIONARY, condition))
        code, out = parse_only(path)
        test.assertGreater(code, 0, out)
        return out


class RegexOnNumericAttribute(unittest.TestCase):
    """A regex on a number compared the value with the pointer to the compiled regex."""

    def error_of(self, condition):
        return condition_error(self, condition)

    def test_integer(self):
        self.assertIn("REGEX matching isn't supported for numeric RADIUS attribute 'NAS-Port'",
                      self.error_of("radius[NAS-Port] =~ /1/"))

    def test_time(self):
        self.assertIn("REGEX matching isn't supported for numeric RADIUS attribute 'Event-Timestamp'",
                      self.error_of("radius[Event-Timestamp] =~ /1/"))

    def test_enum(self):
        self.assertIn("REGEX matching isn't supported for numeric RADIUS attribute 'Mode'",
                      self.error_of("radius[tactest:Mode] =~ /1/"))

    def test_negated_posix_regex(self):
        self.assertIn("REGEX matching isn't supported for numeric RADIUS attribute 'NAS-Port'",
                      self.error_of('radius[NAS-Port] !~ "1"'))


@needs_loopback_net
class RegexOnOtherAttributes(DaemonTestCase):
    """A regex on a string or address attribute matches its text."""

    NAS_IP_ADDRESS = 4
    CONFIG = """
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if (radius[User-Name] =~ /^ali/) set radius[Reply-Message] = "pcre"
			if (radius[User-Name] =~ "^ali") set radius[Reply-Message] = "posix"
			if (radius[User-Name] =~ /^bob/) set radius[Reply-Message] = "other name"
			if (radius[NAS-IP-Address] =~ /^10[.]0[.]0[.]1/) set radius[Reply-Message] = "address"
			permit
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, SECRET)
    UDP = True

    def messages(self, *attributes):
        r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw", attributes=attributes,
                                                           message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        return r.get(radius.REPLY_MESSAGE)

    def test_string(self):
        self.assertEqual(self.messages(), [b"pcre", b"posix"])

    def test_address(self):
        self.assertEqual(self.messages((self.NAS_IP_ADDRESS, bytes([10, 0, 0, 1]))), [b"pcre", b"posix", b"address"])
        self.assertEqual(self.messages((self.NAS_IP_ADDRESS, bytes([10, 0, 0, 2]))), [b"pcre", b"posix"])


@needs_loopback_net
class ArgsWithLongSeparator(DaemonTestCase):
    """"${args,separator}" in a script condition: a separator longer than the free space makes the dump grow, too."""

    NAS_IDENTIFIER = 32
    SEPARATOR = "S" * 2000
    CONFIG = """
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if ("$${args,%s}" =~ /SNAS-Identifier=n5/) set radius[Reply-Message] = "separated"
			permit
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, SECRET, SEPARATOR)
    UDP = True

    def test_each_attribute_has_its_separator(self):
        attributes = [(self.NAS_IDENTIFIER, b"n%d" % i) for i in range(1, 6)]
        r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw", attributes=attributes,
                                                           message_authenticator=True)
        self.assertEqual((r.code_name, r.get(radius.REPLY_MESSAGE)), ("Access-Accept", [b"separated"]), r)


@needs_loopback_net
class ArgsWithLongAttributeName(DaemonTestCase):
    """"${args}" in a script condition: a name longer than the free space makes the dump grow, too."""

    NAS_IDENTIFIER = 32
    LONG_ATTRIBUTE = 200
    LONG_NAME = "L" * 2000
    LONG_ENUM = 201
    VENDOR_SPECIFIC = 26
    LONG_VENDOR = 99999
    CONFIG = """
	include = "%s"
	radius.dictionary {
		attribute %s	%d	string
		attribute Long-Enum	%d	integer
		{
			%s	7
		}
	}
	radius.dictionary %s %d {
		attribute Short	1	string
	}
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if ("$${args}" =~ /L{2000}=x/) set radius[Reply-Message] = "named"
			if ("$${args}" =~ /Long-Enum=V{2000}/) set radius[Reply-Message] = "enum"
			if ("$${args}" =~ /W{2000}:Short=x/) set radius[Reply-Message] = "vendor"
			permit
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, LONG_NAME, LONG_ATTRIBUTE, LONG_ENUM, "V" * 2000, "W" * 2000, LONG_VENDOR, SECRET)
    UDP = True
    # six escaped values fill more than 6000 bytes: a 2000-byte name does not fit into the rest
    FILL = [(NAS_IDENTIFIER, b"\x01" * 253)] * 6

    def access_request(self, attribute):
        return self.radius(SECRET, source=NAS).access_request("alice", "alicepw", attributes=self.FILL + [attribute],
                                                              message_authenticator=True)

    def test_the_attribute_has_its_name(self):
        r = self.access_request((self.LONG_ATTRIBUTE, b"x"))
        self.assertEqual((r.code_name, r.get(radius.REPLY_MESSAGE)), ("Access-Accept", [b"named"]), r)

    def test_the_value_has_its_name(self):
        r = self.access_request((self.LONG_ENUM, (7).to_bytes(4, "big")))
        self.assertEqual((r.code_name, r.get(radius.REPLY_MESSAGE)), ("Access-Accept", [b"enum"]), r)

    def test_the_vendor_has_its_name(self):
        r = self.access_request((self.VENDOR_SPECIFIC, self.LONG_VENDOR.to_bytes(4, "big") + bytes([1, 3]) + b"x"))
        self.assertEqual((r.code_name, r.get(radius.REPLY_MESSAGE)), ("Access-Accept", [b"vendor"]), r)


@needs_loopback_net
class EqualOnOtherAttributes(DaemonTestCase):
    """"==" and "!=" on a string or address attribute compare its text."""

    NAS_IP_ADDRESS = 4
    CONFIG = """
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if (radius[User-Name] == alice) set radius[Reply-Message] = "name is alice"
			if (radius[User-Name] == bob) set radius[Reply-Message] = "name is bob"
			if (radius[User-Name] != alice) set radius[Reply-Message] = "name is not alice"
			if (radius[User-Name] != bob) set radius[Reply-Message] = "name is not bob"
			if (radius[NAS-IP-Address] == 10.0.0.1) set radius[Reply-Message] = "address is 10.0.0.1"
			if (radius[NAS-IP-Address] != 10.0.0.1) set radius[Reply-Message] = "address is not 10.0.0.1"
			permit
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, SECRET)
    UDP = True

    def messages(self, *attributes):
        r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw", attributes=attributes,
                                                           message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        return r.get(radius.REPLY_MESSAGE)

    def test_string(self):
        self.assertEqual(self.messages()[:2], [b"name is alice", b"name is not bob"])

    def test_address(self):
        self.assertEqual(self.messages((self.NAS_IP_ADDRESS, bytes([10, 0, 0, 1])))[2:], [b"address is 10.0.0.1"])
        self.assertEqual(self.messages((self.NAS_IP_ADDRESS, bytes([10, 0, 0, 2])))[2:], [b"address is not 10.0.0.1"])

    def test_missing_attribute_is_not_equal(self):
        self.assertEqual(self.messages()[2:], [b"address is not 10.0.0.1"])


@needs_loopback_net
class EqualOnIpv6Address(DaemonTestCase):
    """A missing IPv6 attribute compared as "::"."""

    NAS_IPV6_ADDRESS = 95
    CONFIG = """
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if (radius[NAS-IPv6-Address] == "::") set radius[Reply-Message] = "address is ::"
			if (radius[NAS-IPv6-Address] == "2001:db8::1") set radius[Reply-Message] = "address is 2001:db8::1"
			if (radius[NAS-IPv6-Address] != "2001:db8::1") set radius[Reply-Message] = "address is not 2001:db8::1"
			permit
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, SECRET)
    UDP = True

    def messages(self, *attributes):
        r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw", attributes=attributes,
                                                           message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        return r.get(radius.REPLY_MESSAGE)

    def test_address(self):
        address = bytes.fromhex("20010db8000000000000000000000001")
        self.assertEqual(self.messages((self.NAS_IPV6_ADDRESS, address)), [b"address is 2001:db8::1"])

    def test_unspecified_address(self):
        self.assertEqual(self.messages((self.NAS_IPV6_ADDRESS, bytes(16))),
                         [b"address is ::", b"address is not 2001:db8::1"])

    def test_missing_attribute_is_not_equal(self):
        self.assertEqual(self.messages(), [b"address is not 2001:db8::1"])


@needs_loopback_net
class StringWithNul(DaemonTestCase):
    """A RADIUS text value ends at its first NUL, as a TACACS+ value and User-Name do: "abc\\0suffix" is "abc"."""

    CALLING_STATION_ID = 31
    CONFIG = """
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin {
		script {
			if (radius[Calling-Station-Id] == abc) set radius[Reply-Message] = "equal"
			if (radius[Calling-Station-Id] != abc) set radius[Reply-Message] = "not equal"
			if (radius[Calling-Station-Id] =~ "^abc$$") set radius[Reply-Message] = "posix"
			if (radius[Calling-Station-Id] =~ /^abc$$/) set radius[Reply-Message] = "pcre"
			if (radius[Calling-Station-Id] =~ /suffix$$/) set radius[Reply-Message] = "pcre suffix"
			if (client.address =~ /^abc$$/) set radius[Reply-Message] = "client pcre"
			if (client.address =~ "^abc$$") set radius[Reply-Message] = "client posix"
			if (client == abc) set radius[Reply-Message] = "client text"
			if (client =~ /^abc$$/) set radius[Reply-Message] = "client text pcre"
			if (device.port =~ /^port42$$/) set radius[Reply-Message] = "port pcre"
			if (radius[Calling-Station-Id] != "") set radius[Reply-Message] = "attribute not equal to empty"
			if (client.address != "") set radius[Reply-Message] = "client not equal to empty"
			if (device.port == "5") set radius[Reply-Message] = "port number"
			permit
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % (DICTIONARY, SECRET)
    UDP = True

    NAS_PORT = 5
    NAS_PORT_ID = 87

    def messages(self, value, port=b"port42", *extra):
        r = self.radius(SECRET, source=NAS).access_request("alice", "alicepw",
                                                           attributes=[(self.CALLING_STATION_ID, value), (self.NAS_PORT_ID, port), *extra],
                                                           message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        return r.get(radius.REPLY_MESSAGE)

    ALL = [b"equal", b"posix", b"pcre", b"client pcre", b"client posix", b"client text", b"client text pcre", b"port pcre",
           b"attribute not equal to empty", b"client not equal to empty"]

    def test_without_nul(self):
        self.assertEqual(self.messages(b"abc"), self.ALL)

    def test_with_nul(self):
        self.assertEqual(self.messages(b"abc\0suffix", b"port42\0x"), self.ALL)

    def test_leading_nul_is_a_missing_value(self):
        """Nothing before the NUL: the value is missing, as for User-Name, so "!=" holds for both spellings."""
        self.assertEqual(self.messages(b"\0suffix"), [b"not equal", b"port pcre", b"attribute not equal to empty", b"client not equal to empty"])

    def test_nas_port_for_a_nas_port_id_with_no_text(self):
        """As for a missing NAS-Port-Id, NAS-Port gives the port."""
        nas_port = (self.NAS_PORT, struct.pack("!I", 5))
        self.assertEqual(self.messages(b"abc", b"\0x", nas_port)[-1], b"port number")
        self.assertEqual(self.messages(b"abc", b"port42", nas_port), self.ALL)



class ConditionOnOctetsOrVsa(unittest.TestCase):
    """A condition on an "octets" or "vsa" attribute had no text to compare and never matched."""

    def test_equal_on_octets(self):
        self.assertIn("Conditions aren't supported for RADIUS attribute 'State' (type octets)",
                      condition_error(self, "radius[State] == abc"))

    def test_not_equal_on_octets(self):
        self.assertIn("Conditions aren't supported for RADIUS attribute 'State' (type octets)",
                      condition_error(self, "radius[State] != abc"))

    def test_regex_on_octets(self):
        self.assertIn("Conditions aren't supported for RADIUS attribute 'State' (type octets)",
                      condition_error(self, "radius[State] =~ /abc/"))

    def test_vendor_octets(self):
        self.assertIn("Conditions aren't supported for RADIUS attribute 'MS-CHAP-Challenge' (type octets)",
                      condition_error(self, "radius[Microsoft:MS-CHAP-Challenge] == abc"))

    def test_vsa(self):
        self.assertIn("Conditions aren't supported for RADIUS attribute 'Vendor-Specific' (type vsa)",
                      condition_error(self, "radius[Vendor-Specific] == abc"))


@needs_loopback_net
class RealmOnUdpListener(DaemonTestCase):
    """#232: "realm =" on a UDP listener was ignored, every RADIUS request went to the default realm.

    struct scm_data_accept and scm_data_udp had their members in a different
    order (mavis/scm.h), so the worker read the realm name from the wrong
    place. The device and the user exist in realm "radius" only.
    """

    LISTEN = {"udp": "protocol = UDP realm = radius", "tcp": "realm = radius"}
    CONFIG = """
	include = "%s"
	realm radius {
		device radius-nas {
			address = 127.0.0.6
			radius.key = %s
		}
		user bob {
			password login = clear bobpw
			password pap = login
		}
		ruleset {
			rule { script { permit } }
		}
	}
""" % (DICTIONARY, SECRET)

    def test_issue232_realm_of_a_udp_listener(self):
        r = self.radius(SECRET, listener="udp", source=NAS).access_request("bob", "bobpw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)

    def test_issue232_realm_of_a_tcp_listener(self):
        r = self.radius(SECRET, listener="tcp", tcp=True, source=NAS).access_request("bob", "bobpw",
                                                                                     message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)


class ProtocolProbes:
    """One TACACS+ PAP, RADIUS over UDP or RADIUS/TCP request to a listener; DaemonTestCase mixin."""

    def tacacs_answers(self, listener=None, daemon=None):
        return self.connect(daemon=daemon, listener=listener).pap("alice", "alicepw").ok

    def tacacs_refused(self, listener):
        c = self.connect(listener=listener, timeout=CLOSE_TIMEOUT)
        c.send(tacacs.Packet.authen_start(user="alice"))
        return c.closed()

    def radius_udp(self, listener=None):
        c = self.radius(SECRET, listener=listener, source=NAS, timeout=2.0)
        return c.access_request("alice", "alicepw", message_authenticator=True).code_name

    def radius_tcp(self, listener=None, daemon=None):
        c = self.radius(SECRET, daemon=daemon, tcp=True, listener=listener, source=NAS, timeout=CLOSE_TIMEOUT)
        return c.access_request("alice", "alicepw", message_authenticator=True).code_name

    def assert_radius_refused(self, request, listener):
        with self.assertRaises((TimeoutError, ConnectionError)):
            request(listener)


class RadiusTcpWithoutKey(DaemonTestCase):
    """RADIUS/TCP from a device without "radius.key": tac_read() rejects the connection.

    reject_conn() already calls cleanup(), and tac_read() called cleanup()
    again on the freed context (24f3a24e).
    """

    CONFIG = POLICY + """
	device tacacs-only-nas {
		address = 127.0.0.7
		key = tactest
	}
"""

    @needs_loopback_net
    def test_refused_and_the_worker_lives_on(self):
        c = self.radius(SECRET, tcp=True, source="127.0.0.7", timeout=CLOSE_TIMEOUT)
        with self.assertRaises(ConnectionError):    # closed, not only unanswered (TimeoutError)
            c.access_request("alice", "alicepw", message_authenticator=True)
        c = self.radius(SECRET, tcp=True, source=NAS, timeout=CLOSE_TIMEOUT)
        self.assertEqual(c.access_request("alice", "alicepw", message_authenticator=True).code_name, "Access-Accept")


class AaaProtocolAllowed(ProtocolProbes, DaemonTestCase):
    """aaa.protocol.allowed in a realm: a protocol not in the list gets no answer.

    CHECK_PROTOCOL in packet.c rejected only if the protocol of the
    connection was already known, which it never is at the first packet,
    so every protocol was answered. Realm "inherited" has no keyword of its
    own and gets the list of its parent, realm "override" replaces that
    list with its own. The default realm has no keyword and answers all
    protocols (the default listeners).

    #342: a refusal is a CONN-REJECT record of the connection log, with
    the protocol as its hint; it was a plain CONN-STOP (TCP) or nothing
    (UDP), so nothing on the server told why a device got no answer.
    """

    UDP = True
    LISTEN = {
        "tacacs-only": "realm = tacacs-only",
        "tacacs-only-udp": "protocol = UDP realm = tacacs-only",
        "radius-udp-only": "realm = radius-udp-only",
        "radius-udp-only-udp": "protocol = UDP realm = radius-udp-only",
        "radius-tcp-only": "realm = radius-tcp-only",
        "radius-tcp-only-udp": "protocol = UDP realm = radius-tcp-only",
        "inherited": "realm = inherited",
        "inherited-udp": "protocol = UDP realm = inherited",
        "override": "realm = override",
        "override-udp": "protocol = UDP realm = override",
    }
    CONFIG = POLICY + """
	log connection {
		destination = "$tmp/connection.log"
		connection format = "$${msgid}$${FS}$${realm}$${FS}$${hint}"
	}
	connection log = connection
	realm tacacs-only {
		aaa.protocol.allowed = tacacs.tcp
		realm inherited { }
		realm override { aaa.protocol.allowed = radius.udp }
	}
	realm radius-udp-only { aaa.protocol.allowed = radius.udp }
	realm radius-tcp-only { aaa.protocol.allowed = radius.tcp }
"""

    @needs_loopback_net
    def test_tacacs_only(self):
        self.assertTrue(self.tacacs_answers("tacacs-only"))
        self.assert_radius_refused(self.radius_udp, "tacacs-only-udp")
        self.assert_radius_refused(self.radius_tcp, "tacacs-only")

    @needs_loopback_net
    def test_radius_udp_only(self):
        self.assertEqual(self.radius_udp("radius-udp-only-udp"), "Access-Accept")
        self.assertTrue(self.tacacs_refused("radius-udp-only"))
        self.assert_radius_refused(self.radius_tcp, "radius-udp-only")

    @needs_loopback_net
    def test_radius_tcp_only(self):
        self.assertEqual(self.radius_tcp("radius-tcp-only"), "Access-Accept")
        self.assertTrue(self.tacacs_refused("radius-tcp-only"))
        self.assert_radius_refused(self.radius_udp, "radius-tcp-only-udp")

    @needs_loopback_net
    def test_inherited_from_the_parent_realm(self):
        self.assertTrue(self.tacacs_answers("inherited"))
        self.assert_radius_refused(self.radius_udp, "inherited-udp")

    @needs_loopback_net
    def test_realm_without_the_keyword_answers_all(self):
        self.assertTrue(self.tacacs_answers())
        self.assertEqual(self.radius_udp(), "Access-Accept")
        self.assertEqual(self.radius_tcp(), "Access-Accept")

    @needs_loopback_net
    def test_child_realm_replaces_the_list_of_its_parent(self):
        self.assertEqual(self.radius_udp("override-udp"), "Access-Accept")
        self.assertTrue(self.tacacs_refused("override"))

    def assert_reject_logged(self, realm, protocol):
        self.wait_log("connection", "CONN-REJECT\t%s\t%s not in aaa.protocol.allowed\n" % (realm, protocol))

    def test_refused_tacacs_is_in_the_connection_log(self):
        self.assertTrue(self.tacacs_refused("radius-udp-only"))
        self.assert_reject_logged("radius-udp-only", "tacacs.tcp")

    @needs_loopback_net
    def test_refused_radius_tcp_is_in_the_connection_log(self):
        self.assert_radius_refused(self.radius_tcp, "tacacs-only")
        self.assert_reject_logged("tacacs-only", "radius.tcp")

    @needs_loopback_net
    def test_refused_radius_udp_is_in_the_connection_log(self):
        self.assert_radius_refused(self.radius_udp, "inherited-udp")
        self.assert_reject_logged("inherited", "radius.udp")


TRACE_CONFIG = """\
id = spawnd { listen { port = 4949 } }
id = tac_plus-ng {
	device all {
		address = 0.0.0.0/0
		key = tactest
	}
	user alice { password login = clear alicepw }
	profile admin { script { if (service == shell) permit } }
	ruleset { rule { script { profile = admin permit } } }
	realm tcp-only { aaa.protocol.allowed = tacacs.tcp }
	realm tls-only { aaa.protocol.allowed = tacacs.tls }
	realm radius-only { aaa.protocol.allowed = radius }
}
"""


@unittest.skipUnless(LINUX, "descriptor passing as tactrace.pl does it on Linux")
class AaaProtocolAllowedTactrace(DaemonTestCase):
    """#342: tactrace.pl tests the rules of a realm whatever aaa.protocol.allowed says.

    tactrace.pl starts tac_plus-ng without spawnd ("-d 4194304", the
    tactrace debug flag), takes the place of spawnd on its standard
    input and hands it one end of a stream socket pair (SCM_ACCEPT, with
    the realm), then sends a PROXY v2 header and the request. That
    connection is plain TACACS+ always, so since the realm list is
    enforced a realm without tacacs.tcp could not be traced any more.
    This test does the same without Perl.
    """

    CONFIG = None
    SCM_ACCEPT, SCM_FLAG_HAPROXY = 6, 1     # mavis/scm.h

    def trace(self, realm):
        cfg = self.scratch_file("tactrace.cfg", TRACE_CONFIG)
        ctl, ctl_daemon = socket.socketpair(socket.AF_UNIX, socket.SOCK_DGRAM)
        conn, conn_daemon = socket.socketpair(socket.AF_UNIX, socket.SOCK_STREAM)
        proc = subprocess.Popen([binary(), "-Dd", "802", "-d", "4194304", cfg, "tac_plus-ng"], stdin=ctl_daemon,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=sanitizer_env())
        ctl_daemon.close()
        try:
            # struct scm_data_accept: type, tls_versions, aaa_protocol, flags, realm[16], socktype, protocol
            accept = struct.pack("iIiI16sii", self.SCM_ACCEPT, 0, 0, self.SCM_FLAG_HAPROXY, realm.encode(), 0, 0)
            ctl.sendmsg([accept], [(socket.SOL_SOCKET, socket.SCM_RIGHTS, struct.pack("i", conn_daemon.fileno()))])
            conn_daemon.close()
            conn.sendall(tacacs.proxy_v2("127.0.0.1", "127.0.0.1"))
            c = tacacs.Connection(("127.0.0.1", 0), "tactest", sock=conn, timeout=10.0)
            c.tls, c.key = False, b"tactest"    # sock= is for TLS sockets; this one is plain
            try:
                return c.author("alice", ["service=shell", "cmd*"]).status_name
            except tacacs.Closed:
                return "closed"
        finally:
            conn.close()
            ctl.close()
            proc.kill()
            proc.wait()

    def test_trace_of_a_realm(self):
        for realm in ("tcp-only", "tls-only", "radius-only"):
            with self.subTest(realm=realm):
                self.assertEqual(self.trace(realm), "PASS_ADD")


class ListenerAaaProtocol(ProtocolProbes, DaemonTestCase):
    """aaa.protocol in a spawnd listen block: that listener answers only that protocol.

    spawnd sent the value to the worker, but the worker did not read it, so
    every listener answered every protocol. The realm allows all protocols.
    """

    UDP = True
    LISTEN = {
        "tacacs-tcp": "aaa.protocol = tacacs.tcp",
        "radius-tcp": "aaa.protocol = radius.tcp",
        "radius-udp-on-tcp": "aaa.protocol = radius.udp",
        "radius-udp": "protocol = UDP aaa.protocol = radius.udp",
        "radius-tcp-on-udp": "protocol = UDP aaa.protocol = radius.tcp",
    }
    CONFIG = POLICY + """
	log connection {
		destination = "$tmp/connection.log"
		connection format = "$${msgid}$${FS}$${hint}"
	}
	connection log = connection
"""

    @needs_loopback_net
    def test_tacacs_tcp(self):
        self.assertTrue(self.tacacs_answers("tacacs-tcp"))
        self.assert_radius_refused(self.radius_tcp, "tacacs-tcp")

    @needs_loopback_net
    def test_radius_tcp(self):
        self.assertEqual(self.radius_tcp("radius-tcp"), "Access-Accept")
        self.assertTrue(self.tacacs_refused("radius-tcp"))

    @needs_loopback_net
    def test_radius_udp(self):
        self.assertEqual(self.radius_udp("radius-udp"), "Access-Accept")

    @needs_loopback_net
    def test_other_protocol_on_the_transport(self):
        self.assertTrue(self.tacacs_refused("radius-udp-on-tcp"))
        self.assert_radius_refused(self.radius_tcp, "radius-udp-on-tcp")
        self.assert_radius_refused(self.radius_udp, "radius-tcp-on-udp")

    @needs_loopback_net
    def test_listener_without_the_keyword_answers_all(self):
        self.assertTrue(self.tacacs_answers())
        self.assertEqual(self.radius_udp(), "Access-Accept")
        self.assertEqual(self.radius_tcp(), "Access-Accept")

    def test_refused_tacacs_is_in_the_connection_log(self):
        self.assertTrue(self.tacacs_refused("radius-tcp"))
        self.wait_log("connection", "CONN-REJECT\ttacacs.tcp is not the aaa.protocol of the listener\n")

    @needs_loopback_net
    def test_refused_radius_is_in_the_connection_log(self):
        """RADIUS on a tacacs.tcp listener: the RADIUS auto-detection skipped it, so it was
        refused as a TACACS+ packet with a wrong major version, a CONN-STOP without a hint."""
        self.assert_radius_refused(self.radius_tcp, "tacacs-tcp")
        self.wait_log("connection", "CONN-REJECT\tradius.tcp is not the aaa.protocol of the listener\n")

    def test_tacacs_connection_is_not_taken_for_radius(self):
        """A packet with a major version below TACACS+ after a TACACS+ packet on the same
        connection is still a TACACS+ error, not RADIUS on the wrong listener."""
        c = self.connect(listener="tacacs-tcp", timeout=CLOSE_TIMEOUT)
        c.send(tacacs.Packet.authen_start(user="alice"))
        c.recv()
        c.send_raw(bytes([1, 1, 0, 12]) + bytes(8))
        self.assertTrue(c.closed())
        log = self.wait_log("connection", "CONN-STOP\t\n")
        self.assertNotIn("CONN-REJECT", log)


# no device for 127.0.0.2: the base configuration covers all of 127/8, NAS is 127.0.0.6
UNKNOWN_HOSTS = config.BASE.replace("address = 127.0.0.0/8", "address = 127.0.0.1/32")


class UnknownValue(unittest.TestCase):
    def test_set_with_an_unknown_value_names_value_and_attribute(self):
        """The format had '$s' for '%s', so the value appeared as the attribute and the attribute not at all."""
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "value.cfg")
            with open(path, "w") as f:
                f.write("""id = spawnd { listen = { port = 4949 } }
id = tac_plus-ng {
	include = "%s"
	profile admin {
		script {
			set radius[Service-Type] = bogus
			permit
		}
	}
}
""" % DICTIONARY)
            code, out = parse_only(path)
            self.assertGreater(code, 0, out)
            self.assertIn("RADIUS value 'bogus' not found (attribute: Service-Type)", out)


@needs_loopback_net
class UnknownHost(DaemonTestCase):
    """#247: a request from an address without a device crashed the worker (builds without OpenSSL)."""

    CONFIG = None

    def start(self):
        self.assertNotEqual(UNKNOWN_HOSTS, config.BASE, "config.BASE no longer has address = 127.0.0.0/8")
        return self.start_daemon(POLICY, template=UNKNOWN_HOSTS, udp=True)

    def test_issue247_radius_from_unknown_host(self):
        d = self.start()
        with d.radius(SECRET, source="127.0.0.2", timeout=2.0) as c:
            with self.assertRaises(TimeoutError):
                c.access_request("alice", "alicepw")

    def test_issue247_tacacs_from_unknown_host(self):
        d = self.start()
        self.assertRejected(daemon=d, source="127.0.0.2", timeout=2.0, request=tacacs.Packet.authen_start(user="alice"),
                            msg="the daemon answered a device it doesn't know")


VENDOR_SPECIFIC = 26
CISCO_VENDOR = 9
ACL_DOWNLOAD = b"aaa:event=acl-download"

DACLS = """
	dacl acl-voice { data = "permit ip any any" }
	dacl demoacl { data = "permit ip any any" }
	log rad-access { destination = "$tmp/rad-access.log" }
	radius.access log = rad-access
"""


class DaclName:
    """A dACL download "#ACSACL#<name>-<version>" gets the static dACL <name>; DaemonTestCase mixin.

    do_radius_dacl() cut the name at the last hyphen, also when there was
    none: str_set() then got the length NULL - name, and the access log
    read past the end of the user name. With "user backend = mavis", a
    MAVIS answer other than OK runs the handler a second time, on the name
    already cut: "acl-voice" became "acl", "demoacl" had no hyphen left.
    """

    UDP = True

    def download(self, user, name):
        off = self.daemon.log_end("rad-access")
        r = self.radius(SECRET, source=NAS).access_request(
            user, "", message_authenticator=True,
            attributes=[(VENDOR_SPECIFIC, struct.pack("!IBB", CISCO_VENDOR, 1, len(ACL_DOWNLOAD) + 2) + ACL_DOWNLOAD)])
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertIn(b"ip:inacl#1=permit ip any any", b"".join(r.get(VENDOR_SPECIFIC)), r)
        log = self.daemon.wait_log("rad-access", "User-Name=%s " % user, offset=off)
        line = next(line for line in log.splitlines() if "User-Name=%s " % user in line)
        self.assertEqual(line.split("\t")[1], name, line)
        self.assertIn("dacl request succeeded", line)

    @needs_loopback_net
    def test_hyphen_in_the_name(self):
        self.download("#ACSACL#acl-voice-00000000", "acl-voice")

    @needs_loopback_net
    def test_no_hyphen_in_the_name(self):
        self.download("#ACSACL#demoacl-00000000", "demoacl")

    @needs_loopback_net
    def test_no_version(self):
        self.download("#ACSACL#demoacl", "demoacl")


@needs_loopback_net
class DaclNameStatic(DaclName, DaemonTestCase):
    CONFIG = POLICY + DACLS


SERVICE_TYPE = 6
AUTHORIZE_ONLY = struct.pack("!I", 17)


@needs_loopback_net
class MessageAuthenticatorWithoutPassword(DaemonTestCase):
    """Authorize-Only and a dACL download have no password: the Message-Authenticator is their only check.

    A build without OpenSSL did not require or check the Message-Authenticator
    (a dACL download needed the attribute, but with any value), so both
    requests got an Access-Accept from a sender without the secret.
    """

    CONFIG = POLICY + DACLS
    UDP = True

    def authorize_only(self):
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"alice"), (SERVICE_TYPE, AUTHORIZE_ONLY)]
        return req

    def dacl_download(self):
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"#ACSACL#demoacl-00000000"),
                          (VENDOR_SPECIFIC, struct.pack("!IBB", CISCO_VENDOR, 1, len(ACL_DOWNLOAD) + 2) + ACL_DOWNLOAD)]
        return req

    def test_without_the_secret_gets_no_answer(self):
        sent = {}
        for kind, request in (("Authorize-Only", self.authorize_only), ("dACL download", self.dacl_download)):
            for how, secret, ma in (("no Message-Authenticator", None, False),
                                    ("a wrong Message-Authenticator", None, bytes(range(16))),
                                    ("a Message-Authenticator of another secret", "not-" + SECRET, True)):
                c = self.radius(SECRET, source=NAS)
                self.addCleanup(c.close)
                c.send_raw(request().encode(secret, message_authenticator=ma))
                sent[c.sock] = "%s with %s" % (kind, how)
        answered, _, _ = select.select(list(sent), [], [], 2.0)
        self.assertEqual([sent[sock] for sock in answered], [], "answered without the secret")

    def test_with_the_secret_gets_an_answer(self):
        r = self.radius(SECRET, source=NAS).exchange(self.authorize_only(), message_authenticator=True)
        self.assertEqual((r.code_name, r.get(radius.REPLY_MESSAGE)), ("Access-Accept", [b"welcome"]), r)
        self.assertIs(r.message_authenticator, True)
        r = self.radius(SECRET, source=NAS).exchange(self.dacl_download(), message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertIn(b"ip:inacl#1=permit ip any any", b"".join(r.get(VENDOR_SPECIFIC)), r)
        self.assertIs(r.message_authenticator, True)


LONG_SECRET = "s" * 63 + "-longer-than-the-64-byte-HMAC-block"


@needs_loopback_net
class MessageAuthenticatorLongSecret(DaemonTestCase):
    """RFC 2104: HMAC-MD5 uses MD5(secret) as the key when the secret is longer than the 64-byte block."""

    CONFIG = None

    def start(self, secret):
        return self.start_daemon(POLICY.replace("radius.key = %s" % SECRET, "radius.key = %s" % secret), udp=True)

    def test_secrets_at_the_block_size(self):
        for secret in ("b" * 64, "b" * 65, LONG_SECRET):
            d = self.start(secret)
            for tcp in (False, True):
                with self.subTest(length=len(secret), tcp=tcp):
                    r = self.radius(secret, daemon=d, source=NAS, tcp=tcp).access_request("alice", "alicepw",
                                                                                         message_authenticator=True)
                    self.assertEqual(r.code_name, "Access-Accept", r)
                    self.assertIs(r.message_authenticator, True)

    def test_first_64_bytes_of_a_long_secret_get_no_answer(self):
        d = self.start(LONG_SECRET)
        req = radius.Packet(radius.ACCESS_REQUEST)
        req.attributes = [(radius.USER_NAME, b"alice"),
                          (radius.USER_PASSWORD, radius.encrypt_password("alicepw", LONG_SECRET, req.authenticator))]
        c = self.radius(LONG_SECRET, daemon=d, source=NAS, timeout=2.0)
        c.send_raw(req.encode(LONG_SECRET[:64], message_authenticator=True))
        with self.assertRaises(TimeoutError):
            c.recv_raw()


SECOND_SECRET = "second-" + SECRET


@needs_loopback_net
class MessageAuthenticatorKeyChange(DaemonTestCase):
    """Two radius.key values: each request on one RADIUS/TCP connection may use either of them.

    After a request with the second key, a request with the first key reset
    the key list in rad_check_failed(), but the loop then went on with the
    second key, so the first key was never tried and the connection closed.
    """

    CONFIG = POLICY.replace("\t\tradius.key = %s\n" % SECRET,
                            "\t\tradius.key = %s\n\t\tradius.key = %s\n" % (SECRET, SECOND_SECRET))

    UDP = True

    def test_both_keys_in_both_orders_on_one_connection(self):
        a, b = SECRET, SECOND_SECRET
        for steps in ((("access", a), ("access", b), ("access", a)),
                      (("access", b), ("access", a), ("access", b)),
                      (("accounting", a), ("accounting", b), ("accounting", a)),
                      (("access", a), ("accounting", b), ("access", a), ("accounting", b), ("access", b))):
            with self.subTest(steps=steps):
                c = self.radius(SECRET, source=NAS, tcp=True)
                for kind, secret in steps:
                    c.secret = secret.encode()     # exchange() checks the reply with this secret
                    if kind == "access":
                        r = c.access_request("alice", "alicepw", message_authenticator=True)
                        self.assertEqual((r.code_name, r.message_authenticator), ("Access-Accept", True), (kind, secret))
                    else:
                        r = c.accounting_request(ACCT_START, message_authenticator=True)
                        self.assertEqual((r.code_name, r.message_authenticator), ("Accounting-Response", True), (kind, secret))

    def test_accounting_request_with_two_keys_gets_no_answer(self):
        """The Request Authenticator selects the key of an Accounting-Request: a Message-Authenticator of the other key does not verify."""
        sent = {}
        for authenticator_key, ma_key in ((SECRET, SECOND_SECRET), (SECOND_SECRET, SECRET)):
            req = radius.Packet(radius.ACCOUNTING_REQUEST, authenticator=bytes(16), attributes=ACCT_START)
            req.authenticator = hashlib.md5(req.encode(ma_key, message_authenticator=True) + authenticator_key.encode()).digest()
            c = self.radius(SECRET, source=NAS)
            c.send_raw(req.encode(ma_key, message_authenticator=True))
            sent[c.sock] = "Request Authenticator with %s, Message-Authenticator with %s" % (authenticator_key, ma_key)
        answered, _, _ = select.select(list(sent), [], [], 2.0)
        self.assertEqual([sent[sock] for sock in answered], [], "answered an Accounting-Request with two keys")


@needs_loopback_net
class KeyChangeWhileWaiting(DaemonTestCase):
    """A request with the second radius.key comes on the connection while a request with the first key waits.

    The waiting request used the key of the later request (ctx->key) for its
    User-Password and for the Response Authenticator, Message-Authenticator
    and MS-MPPE keys of its reply, so the NAS could not verify the reply.
    """

    CONFIG = None

    def start(self, users, backend):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + backend + MessageAuthenticatorKeyChange.CONFIG, udp=True)
        stub = Stub(d)
        stub.set(users=users, hold=1)
        return d, stub

    def wait_and_change_key(self, d, stub, user, req):
        """Send req with SECRET, wait until MAVIS holds it, then get an Access-Accept for alice with SECOND_SECRET."""
        c = self.radius(SECRET, daemon=d, source=NAS, tcp=True)
        c.send_raw(req.encode(SECRET, message_authenticator=True))
        deadline = time.monotonic() + 10.0
        while not stub.count(user=user):
            self.assertLess(time.monotonic(), deadline, "the MAVIS stub got no request for %s" % user)
            select.select([], [], [], 0.05)
        c.secret = SECOND_SECRET.encode()
        alice = radius.Packet(radius.ACCESS_REQUEST, identifier=2)     # another session: (code, identifier) differs
        alice.attributes = [(radius.USER_NAME, b"alice"),
                            (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECOND_SECRET, alice.authenticator))]
        r = c.exchange(alice, message_authenticator=True)
        self.assertEqual((r.code_name, r.message_authenticator), ("Access-Accept", True))
        stub.release(1)
        raw = c.recv_raw()
        reply = radius.Packet.decode(raw)
        self.assertEqual(reply.identifier, req.identifier, reply)
        self.assertEqual(reply.authenticator, hashlib.md5(raw[:4] + req.authenticator + raw[20:] + SECRET.encode()).digest(),
                         "the Response Authenticator does not use the key of the request")
        self.assertIs(radius.reply_message_authenticator(raw, req.authenticator, SECRET), True,
                      "the Message-Authenticator does not use the key of the request")
        return reply

    def test_pap_reply(self):
        d, stub = self.start({"carol": {"password": "carolpw"}},
                             "\tuser backend = mavis\n\tlogin backend = mavis\n\tpap backend = mavis\n")
        req = radius.Packet(radius.ACCESS_REQUEST, identifier=1)
        req.attributes = [(radius.USER_NAME, b"carol"),
                          (radius.USER_PASSWORD, radius.encrypt_password("carolpw", SECRET, req.authenticator))]
        self.assertEqual(self.wait_and_change_key(d, stub, "carol", req).code_name, "Access-Accept")

    @unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
    def test_pap_password_after_the_reverse_lookup(self):
        """Both requests wait for a DNS server that does not answer; the first one reads its User-Password after the second one came."""
        dns = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        dns.bind(("127.0.0.1", 0))
        self.addCleanup(dns.close)
        d = self.start_daemon('\tdns servers = "127.0.0.1:%d"\n\tdns reverse-lookup = yes\n\tdns timeout = 1\n'
                              % dns.getsockname()[1] + MessageAuthenticatorKeyChange.CONFIG, udp=True)
        c = self.radius(SECRET, daemon=d, source=NAS, tcp=True)
        sent = {}
        for identifier, secret in ((1, SECRET), (2, SECOND_SECRET)):
            req = radius.Packet(radius.ACCESS_REQUEST, identifier=identifier)
            req.attributes = [(radius.USER_NAME, b"alice"), (31, b"192.0.2.7"),     # Calling-Station-Id: a reverse lookup of the session
                              (radius.USER_PASSWORD, radius.encrypt_password("alicepw", secret, req.authenticator))]
            c.send_raw(req.encode(secret, message_authenticator=True))
            sent[identifier] = (req, secret)
        for _ in range(len(sent)):
            raw = c.recv_raw()
            reply = radius.Packet.decode(raw)
            req, secret = sent.pop(reply.identifier)
            self.assertEqual(reply.authenticator, hashlib.md5(raw[:4] + req.authenticator + raw[20:] + secret.encode()).digest(),
                             "the Response Authenticator does not use the key of request %d" % req.identifier)
            self.assertEqual(reply.code_name, "Access-Accept", (req.identifier, reply))

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschapv2_mppe_keys(self):
        from test_eap import mppe_decrypt   # test_eap imports test_radius (through test_report_escape)
        # the INFO answer gives the MS-CHAP password: the daemon checks the response itself
        d, stub = self.start({"dave": {"profile": "{ password ms-chap = clear davepw }"}}, "\tms-chap backend = mavis\n")
        req = mschapv2_request("dave", "davepw")
        req.identifier = 1
        reply = self.wait_and_change_key(d, stub, "dave", req)
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        for attribute in (MS_MPPE_SEND_KEY, MS_MPPE_RECV_KEY):
            (value,) = microsoft_values(reply, attribute)
            key, _ = mppe_decrypt(value, SECRET.encode(), req.authenticator)
            self.assertEqual(len(key), 16, attribute)


@needs_loopback_net
class KeyFallbackWithoutMessageAuthenticator(DaemonTestCase):
    """Bug compatibility 32: the User-Password of a request without Message-Authenticator selects its radius.key.

    rad_get_password() tried the next key, but the reply kept the first key.
    A signed request with the second key that came while the unsigned request
    waited for a reverse lookup stopped that fallback: the waiting request
    read its User-Password with the first key.
    """

    CONFIG = MessageAuthenticatorKeyChange.CONFIG.replace("\t\tradius.key = %s\n" % SECOND_SECRET,
                                                          "\t\tradius.key = %s\n\t\tbug compatibility = 32\n" % SECOND_SECRET)

    @staticmethod
    def unsigned_request(identifier, attributes=()):
        """An Access-Request for alice with SECOND_SECRET whose User-Password is not printable with SECRET (password_is_printable())."""
        for n in range(256):
            authenticator = bytes([n]) * 16
            password = radius.encrypt_password("alicepw", SECOND_SECRET, authenticator)
            plain = radius.encrypt_password(password, SECRET, authenticator).split(b"\0")[0]     # one block: XOR again decodes it
            if any(ch < 0x20 or ch > 0x7e for ch in plain):
                break
        req = radius.Packet(radius.ACCESS_REQUEST, identifier=identifier, authenticator=authenticator)
        req.attributes = [(radius.USER_NAME, b"alice"), *attributes, (radius.USER_PASSWORD, password)]
        return req

    def check_replies(self, c, sent):
        """Each reply is an Access-Accept signed with SECOND_SECRET."""
        for _ in range(len(sent)):
            raw = c.recv_raw()
            reply = radius.Packet.decode(raw)
            req = sent.pop(reply.identifier)
            self.assertEqual(reply.code_name, "Access-Accept", (req.identifier, reply))
            self.assertTrue(answers(reply, req, SECOND_SECRET.encode()),
                            "the Response Authenticator of request %d does not use the key of its User-Password" % req.identifier)
            self.assertIs(radius.reply_message_authenticator(raw, req.authenticator, SECOND_SECRET), True,
                          "the Message-Authenticator of request %d does not use the key of its User-Password" % req.identifier)

    def test_reply_uses_the_key_of_the_user_password(self):
        d = self.start_daemon(self.CONFIG, udp=True)
        c = self.radius(SECOND_SECRET, daemon=d, source=NAS, tcp=True)
        req = self.unsigned_request(1)
        c.send_raw(req.encode(SECOND_SECRET))
        self.check_replies(c, {1: req})

    @unittest.skipUnless("ares" in features(), "the reverse lookup needs a build with c-ares")
    def test_signed_request_while_the_unsigned_request_waits(self):
        """Both requests wait for a DNS server that does not answer; the signed one fixes the key of the connection."""
        dns = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        dns.bind(("127.0.0.1", 0))
        self.addCleanup(dns.close)
        d = self.start_daemon('\tdns servers = "127.0.0.1:%d"\n\tdns reverse-lookup = yes\n\tdns timeout = 1\n'
                              % dns.getsockname()[1] + self.CONFIG, udp=True)
        c = self.radius(SECOND_SECRET, daemon=d, source=NAS, tcp=True)
        calling_station = (31, b"192.0.2.7")     # Calling-Station-Id: a reverse lookup of the session
        unsigned = self.unsigned_request(1, [calling_station])
        c.send_raw(unsigned.encode(SECOND_SECRET))
        signed = radius.Packet(radius.ACCESS_REQUEST, identifier=2)
        signed.attributes = [(radius.USER_NAME, b"alice"), calling_station,
                             (radius.USER_PASSWORD, radius.encrypt_password("alicepw", SECOND_SECRET, signed.authenticator))]
        c.send_raw(signed.encode(SECOND_SECRET, message_authenticator=True))
        self.check_replies(c, {1: unsigned, 2: signed})


@unittest.skipUnless("openssl3" in features(), "the OpenSSL configuration that removes MD5 needs OpenSSL 3")
@needs_loopback_net
class MessageAuthenticatorWithoutMd5FromOpenssl(DaemonTestCase):
    """The Message-Authenticator does not use MD5 from OpenSSL.

    HMAC(EVP_md5(), ...) fails when the OpenSSL configuration asks for FIPS
    implementations and no FIPS provider is there. Its result was not
    checked: the daemon compared the request with a buffer that HMAC() did
    not write, so every request with a Message-Authenticator got no answer.
    """

    CONFIG = None
    OPENSSL_CNF = "openssl_conf = init\n[init]\nalg_section = evp\n[evp]\ndefault_properties = fips=yes\n"

    def test_reply_without_md5_from_openssl(self):
        cnf = self.scratch_file("openssl.cnf", self.OPENSSL_CNF)
        d = self.start_daemon(POLICY, udp=True, env={"OPENSSL_CONF": cnf})
        r = self.radius(SECRET, daemon=d, source=NAS, timeout=2.0).access_request("alice", "alicepw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertIs(r.message_authenticator, True)


# 18 ACEs of 200 bytes and one tail ACE sized for the page budget, which
# reserves 18 bytes for the Message-Authenticator. The 18 AV pairs take 3951
# bytes, and the tail AV pair (20 bytes and the ACE) is one byte too long for
# the rest of the page. With the old page budget (which omitted the 20-byte
# RADIUS header) the tail ACE would be added and the reply would exceed 4096
# bytes; with the fix the tail ACE is moved to the continuation page and the
# first reply stays within 4096 bytes.
_BIG_ACE = "permit ip any any" + "x" * (200 - len("permit ip any any"))
_BIG_TAIL = "permit ip any any" + "x" * (4096 - 20 - 18 - 3951 - 20 + 1 - len("permit ip any any"))
BIG_DACL = "\tdacl bigacl {\n\t\tdata = \"\n" + "\n".join(
    [_BIG_ACE] * 18 + [_BIG_TAIL]) + "\n\"\n\t}\n"


@needs_loopback_net
class DaclPageBudget(DaemonTestCase):
    """A DACL page must stay within 4096 bytes and continue with State."""

    CONFIG = POLICY + BIG_DACL
    UDP = True

    def download(self, state=None):
        marker = struct.pack("!IBB", CISCO_VENDOR, 1,
                             len(ACL_DOWNLOAD) + 2) + ACL_DOWNLOAD
        attrs = [(VENDOR_SPECIFIC, marker)]
        if state is not None:
            attrs.append((radius.STATE, state))
        return self.radius(SECRET, source=NAS).access_request(
            "#ACSACL#bigacl-00000000", "", message_authenticator=True,
            attributes=attrs)

    def test_page_budget_stays_within_4096_and_continues(self):
        r = self.download()
        self.assertEqual(r.code_name, "Access-Challenge", r)
        self.assertLessEqual(len(r.raw), 4096, "the DACL page exceeds the RADIUS limit")
        self.assertEqual(b"".join(r.get(VENDOR_SPECIFIC)).count(b"ip:inacl#"), 18,
                         "the 19th ACE was sent instead of a continuation State")
        state = (r.get(radius.STATE) or [None])[0]
        assert state is not None
        self.assertEqual(struct.unpack("!I", state)[0], 18)

        r2 = self.download(state=state)
        self.assertEqual(r2.code_name, "Access-Accept", r2)
        self.assertLessEqual(len(r2.raw), 4096)
        self.assertEqual(b"".join(r2.get(VENDOR_SPECIFIC)).count(b"ip:inacl#"), 1,
                         "the continuation page did not carry the last ACE")


# One Cisco AV pair "<prefix>#<n>=<ACE>" carries one ACE: 8 bytes of attribute headers, at most 247 bytes of value.
DACL_VALUE_MAX = 247


def dacl_ace(n, value_len, prefix="ip:inacl"):
    """ACE number n, sized so that its AV pair value "<prefix>#<n>=<ACE>" has value_len bytes."""
    head = "remark ace %d " % n
    return head + "x" * (value_len - len("%s#%d=" % (prefix, n)) - len(head))


def dacl_config(name, aces, prefix=None):
    head = "\t\tprefix = \"%s\"\n" % prefix if prefix else ""
    body = "".join("\t\t%s\n" % ace for ace in aces)
    return "\tdacl %s {\n%s\t\tdata = \"\n%s\"\n\t}\n" % (name, head, body)


def dacl_download(case, user, daemon=None):
    marker = struct.pack("!IBB", CISCO_VENDOR, 1, len(ACL_DOWNLOAD) + 2) + ACL_DOWNLOAD
    return case.radius(SECRET, daemon=daemon, source=NAS).access_request(
        user, "", message_authenticator=True, attributes=[(VENDOR_SPECIFIC, marker)])


def dacl_pairs(r):
    """The Cisco AV pair values of a reply."""
    out = []
    for vsa in r.get(VENDOR_SPECIFIC):
        vendor, vtype, vlen = struct.unpack("!IBB", vsa[:6])
        if vendor == CISCO_VENDOR and vtype == 1:
            out.append(vsa[6:4 + vlen].decode())
    return out


RESULT_LOG = """
	log result {
		destination = "$tmp/result.log"
		radius.access format = "$${user} $${result} $${hint}"
	}
	radius.access log = result
"""


@needs_loopback_net
class AccessLogResult(DaemonTestCase):
    """The access log gives the result and the hint of the reply that the client gets."""

    CONFIG = """
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = %s
	}
	user bob {
		password login = clear bobpw
		password pap = login
		password chap = clear bobpw
	}
	profile denied { script { deny } }
	ruleset { rule { script { profile = denied permit } } }
	dacl acl-voice { data = "permit ip any any" }
""" % (DICTIONARY, SECRET) + BIG_DACL + RESULT_LOG
    UDP = True

    def logged(self, offset, user):
        """The lines of user from offset on, after the time stamp."""
        log = self.daemon.wait_log("result", " %s " % user, offset=offset)
        return [line.split(" ", 3)[3] for line in log.splitlines()]

    def test_profile_deny(self):
        """A deny of the profile script is logged as "denied by ACL", not with the "succeeded" of the password check."""
        authorize_only = radius.Packet(radius.ACCESS_REQUEST)
        authorize_only.attributes = [(radius.USER_NAME, b"bob"), (SERVICE_TYPE, AUTHORIZE_ONLY)]
        for what, request in (("pap", lambda c: c.access_request("bob", "bobpw", message_authenticator=True)),
                              ("chap", lambda c: c.chap_request("bob", "bobpw", message_authenticator=True)),
                              ("authorize-only", lambda c: c.exchange(authorize_only, message_authenticator=True))):
            with self.subTest(what=what):
                offset = self.daemon.log_end("result")
                r = request(self.radius(SECRET, source=NAS))
                self.assertEqual(r.code_name, "Access-Reject", r)
                self.assertEqual(self.logged(offset, "bob"), ["bob deny denied by ACL"])

    def test_dacl(self):
        """A dACL page is logged as "permit": the reply is Access-Accept, or Access-Challenge for the next page."""
        for user, name, code in (("#ACSACL#acl-voice-00000000", "acl-voice", "Access-Accept"),
                                 ("#ACSACL#bigacl-00000000", "bigacl", "Access-Challenge")):
            with self.subTest(user=user):
                offset = self.daemon.log_end("result")
                r = dacl_download(self, user)
                self.assertEqual(r.code_name, code, r)
                self.assertEqual(self.logged(offset, name), [name + " permit succeeded"])

    def test_unknown_dacl(self):
        offset = self.daemon.log_end("result")
        r = dacl_download(self, "#ACSACL#missing-00000000")
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(self.logged(offset, "missing"), ["missing deny failed"])

    def test_dacl_state_after_the_last_entry(self):
        """A State past the last entry of the dACL gets an Access-Reject, not an empty Access-Challenge."""
        marker = struct.pack("!IBB", CISCO_VENDOR, 1, len(ACL_DOWNLOAD) + 2) + ACL_DOWNLOAD
        for state in (1, 99):
            with self.subTest(state=state):
                offset = self.daemon.log_end("result")
                r = self.radius(SECRET, source=NAS).access_request("#ACSACL#acl-voice-00000000", "", message_authenticator=True,
                                                                   attributes=[(VENDOR_SPECIFIC, marker),
                                                                               (radius.STATE, struct.pack("!I", state))])
                self.assertEqual(r.code_name, "Access-Reject", r)
                self.assertEqual(self.logged(offset, "acl-voice"), ["acl-voice deny failed"])


@needs_loopback_net
class AccessLogResultMalformedDacl(DaemonTestCase):
    """A malformed list in the MAVIS answer to a dACL request: the reply is Access-Reject, and the log says "deny"."""

    CONFIG = Stub.module(childs=(1, 1)) + AccessLogResult.CONFIG + "\tuser backend = mavis\n"
    UDP = True

    def test_static_dacl(self):
        Stub(self.daemon).set(users={"acl-voice": {"non_ack": {"member": '"ops",'}}}, result={"acl-voice:DACL": "NAK"})
        offset = self.daemon.log_end("result")
        r = dacl_download(self, "#ACSACL#acl-voice-00000000")
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual(AccessLogResult.logged(self, offset, "acl-voice"),
                         ["acl-voice deny failed [%s]" % PARSE_ERROR_FIRST_LINE])


# entry 1 and entry 10 ("#10=" is one byte longer) at the largest value that fits
FULL_ACES = [dacl_ace(1, DACL_VALUE_MAX)] + ["permit ip host 192.0.2.%d any" % n for n in range(2, 10)] \
    + [dacl_ace(10, DACL_VALUE_MAX)]
# 40 entries of the largest size need 3 pages of 4096 bytes
MANY_ACES = [dacl_ace(n, DACL_VALUE_MAX) for n in range(1, 41)]


@needs_loopback_net
class DaclEntryFull(DaemonTestCase):
    """An ACE whose AV pair has exactly 255 bytes is sent.

    rad_attr_add_dacl() kept 16 bytes for "#<n>=" and compared with "< 255",
    so an ACE of 223 bytes or more (with "ip:inacl") was left out of the
    reply without a log line, and the device got a shorter ACL.
    """

    CONFIG = POLICY + dacl_config("fullacl", FULL_ACES) + dacl_config("manyacl", MANY_ACES)
    UDP = True

    def test_entries_of_255_bytes_are_sent(self):
        r = dacl_download(self, "#ACSACL#fullacl-00000000")
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assertEqual(dacl_pairs(r), ["ip:inacl#%d=%s" % (n, ace) for n, ace in enumerate(FULL_ACES, 1)])
        self.assertEqual([len(v) for v in r.get(VENDOR_SPECIFIC)][::9], [255 - 2] * 2, "entries 1 and 10 fill an attribute")

    def test_pages_of_the_largest_entries(self):
        pairs, state, codes = [], None, []
        while len(codes) < 5:
            marker = struct.pack("!IBB", CISCO_VENDOR, 1, len(ACL_DOWNLOAD) + 2) + ACL_DOWNLOAD
            attrs = [(VENDOR_SPECIFIC, marker)] + ([(radius.STATE, state)] if state else [])
            r = self.radius(SECRET, source=NAS).access_request("#ACSACL#manyacl-00000000", "",
                                                               message_authenticator=True, attributes=attrs)
            codes.append(r.code_name)
            self.assertLessEqual(len(r.raw), 4096, r)
            pairs += dacl_pairs(r)
            if r.code_name != "Access-Challenge":
                break
            state = r.get(radius.STATE)[0]
        self.assertEqual(codes, ["Access-Challenge"] * 2 + ["Access-Accept"])
        self.assertEqual(pairs, ["ip:inacl#%d=%s" % (n, ace) for n, ace in enumerate(MANY_ACES, 1)])


class DaclEntryTooLong(unittest.TestCase):
    """An ACE whose AV pair does not fit in one Vendor-Specific attribute is a configuration error.

    The parser accepted it, and the reply left it out without a log line.
    """

    def parse(self, aces, prefix=None):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "dacl.cfg")
            with open(path, "w") as f:
                f.write("id = spawnd { listen = { port = 4949 } }\nid = tac_plus-ng {\n%s}\n"
                        % dacl_config("longacl", aces, prefix))
            return parse_only(path)

    def test_largest_entries_are_accepted(self):
        code, out = self.parse(FULL_ACES)
        self.assertEqual(code, 0, out)

    def test_one_byte_more_is_refused(self):
        for n in (1, 10):
            with self.subTest(entry=n):
                aces = list(FULL_ACES)
                aces[n - 1] = dacl_ace(n, DACL_VALUE_MAX + 1)
                code, out = self.parse(aces)
                self.assertGreater(code, 0, out)
                self.assertIn("DACL 'longacl': entry %d is too long: \"ip:inacl#%d=\" and the entry have 248 bytes, "
                              "the limit is 247" % (n, n), out)

    def test_the_prefix_counts(self):
        """An entry that fits with "ip:inacl" is refused with the longer prefix "ipv6:inacl"."""
        code, out = self.parse([dacl_ace(1, DACL_VALUE_MAX)], prefix="ipv6:inacl")
        self.assertGreater(code, 0, out)
        self.assertIn("entry 1 is too long: \"ipv6:inacl#1=\" and the entry have 249 bytes", out)


# the messages of a profile from the back-end go to stderr with a debug mask
DEBUG_MAVIS = 1 << 19


@needs_loopback_net
class DaclEntryTooLongBackend(DaemonTestCase):
    """A DACL from the back-end with an ACE that does not fit is refused, not sent without that ACE."""

    CONFIG = None

    def test_download_is_rejected(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + POLICY + "\tuser backend = mavis\n",
                              udp=True, debug=DEBUG_MAVIS)
        stub = Stub(d)
        aces = ["permit ip any any", dacl_ace(2, DACL_VALUE_MAX + 1)]
        stub.set(dacls={"longacl": '{ data = "%s" }' % "\n".join(aces)})
        r = dacl_download(self, "#ACSACL#longacl-00000000", daemon=d)
        self.assertEqual(r.code_name, "Access-Reject", r)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("DACL", "ACK")])
        with open(d.stderr_path) as f:
            self.assertIn("DACL 'longacl': entry 2 is too long", f.read())


@needs_loopback_net
@unittest.skipUnless(LINUX and "address" in sanitizers("tac_plus-ng"), "LeakSanitizer needs an AddressSanitizer build on Linux")
class DaclBackendAliasFreed(DaemonTestCase):
    """parse_dacl_fmt() kept the cursor of an alias that the back-end DACL did not read to its end."""

    CONFIG = None

    def leaked_cursors(self, aliases, profile, code):
        from test_mavis import worker_leaks  # test_mavis imports this module

        # the slow unwinder finds parse_dacl_fmt() in the stack of the calloc() in sym_get()
        with mock.patch.dict(os.environ, {"ASAN_OPTIONS": "detect_leaks=1:fast_unwind_on_malloc=0"}):
            d = self.start_daemon(Stub.module(childs=(1, 1)) + POLICY + aliases + "\tuser backend = mavis\n",
                                  udp=True, check=False)
        stub = Stub(d)
        stub.set(dacls={"aliasacl": profile})
        (worker,) = d.workers().items()
        for _ in range(3):
            self.assertEqual(dacl_download(self, "#ACSACL#aliasacl-00000000", daemon=d).code_name, code)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("DACL", "ACK")] * 3)
        return [b for b in worker_leaks(self, d, worker) if " in parse_dacl_fmt " in b]

    def test_refused_entry(self):
        """The alias holds a token after the "}" that the parser did not read before the error."""
        aces = "\n".join(["permit ip any any", dacl_ace(2, DACL_VALUE_MAX + 1)])
        self.assertEqual(self.leaked_cursors('\talias longacl { { data = "%s" } unread }\n' % aces,
                                             "longacl", "Access-Reject"), [])

    def test_accepted_dacl(self):
        """The alias holds two tokens after the "}"; the parser reads only the first one."""
        self.assertEqual(self.leaked_cursors('\talias shortacl { { data = "permit ip any any" } unread unread }\n',
                                             "shortacl", "Access-Accept"), [])


@needs_loopback_net
class DaclNameBackendNotFound(DaclName, DaemonTestCase):
    """The MAVIS backend doesn't know the dACL (NOTFOUND): the static one is used."""

    CONFIG = Stub.module(childs=(1, 1)) + POLICY + DACLS + "\tuser backend = mavis\n"

    def download(self, user, name):
        stub = Stub(self.daemon)
        before = stub.count()
        super().download(user, name)
        self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub.requests()[before:]],
                         [("DACL", name, "NOTFOUND")])


@needs_loopback_net
class DaclNameNoMavisModule(DaclName, DaemonTestCase):
    """No MAVIS module, but "user backend = mavis": the static dACL is used."""

    CONFIG = POLICY + DACLS + "\tuser backend = mavis\n"


if __name__ == "__main__":
    unittest.main()

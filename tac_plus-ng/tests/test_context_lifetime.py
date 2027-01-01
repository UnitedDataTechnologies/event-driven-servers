"""The end of a context.

A RADIUS client sends its requests in one UDP context. "single-connection may-close = yes" ends the context when it
is unused: not while a request of the context waits for MAVIS. A context that waits for its MAVIS device lookup has
a timer, so the connection timeout ends it when the back-end does not answer. A client that resets its connection
before the worker takes it does not stop the worker.
"""
import os
import socket
import struct
import time
import unittest

from tactest import LINUX, DaemonTestCase, Stub, config, needs_loopback_net, radius
from tactest.daemon import prefix
from test_radius import DICTIONARY, NAS, SECRET
from test_radius_udp_queue import SpawndHook, access_request, replies, udp_client


def wait_for(condition, timeout):
    """True once condition() holds, False after timeout seconds."""
    deadline = time.monotonic() + timeout
    while not condition():
        if time.monotonic() > deadline:
            return False
        time.sleep(0.02)
    return True


def pap_request(identifier, user, password):
    req = radius.Packet(radius.ACCESS_REQUEST, identifier=identifier)
    req.attributes = [(radius.USER_NAME, user.encode()),
                      (radius.USER_PASSWORD, radius.encrypt_password(password, SECRET.encode(), req.authenticator))]
    return req.encode(SECRET.encode(), message_authenticator=True)


@needs_loopback_net
class MayCloseWhileARequestWaitsForMavis(DaemonTestCase):
    """"single-connection may-close = yes" ended the UDP context after the reply to a later request.

    The earlier request still waited for MAVIS. Its session ended without a reply, and the client had to send it
    again.
    """

    CONFIG = None

    def test_request_that_waits_for_mavis_gets_its_reply(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + f"""
	include = "{DICTIONARY}"
	user backend = mavis
	login backend = mavis
	ruleset {{ rule {{ script {{ permit }} }} }}
	device radius-nas {{
		address = {NAS}
		key = tactest
		radius.key = {SECRET}
		single-connection may-close = yes
	}}
	user alice {{
		password login = clear alicepw
		password pap = login
	}}
""", udp=True)
        stub = Stub(d)
        stub.set(users={"bob": {"password": "bobpw"}}, hold=1)
        s = udp_client(self, d)
        s.send(pap_request(1, "bob", "bobpw"))
        self.assertTrue(wait_for(lambda: stub.count("AUTH", "bob") == 1, 5.0), stub.requests())
        s.send(access_request(2))       # alice, a local user: the reply comes at once
        self.assertEqual(replies(s, 1, 5.0), {2})
        stub.release(1)
        self.assertEqual(replies(s, 1, 5.0), {1}, d.stderr_tail())


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
@needs_loopback_net
class DeviceLookupWithoutAnswer(DaemonTestCase):
    """A new context that waits for its MAVIS device lookup had no timer: periodics_ctx() came after the answer.

    A lookup that the back-end never answered kept the context and its connection. The hook sets the clock of the
    daemon; a new connection wakes the worker, which then runs its timers.
    """

    CONFIG = None

    def start(self, device):
        self.hook = SpawndHook(self)
        # the module timeout (default 60 s) would end the lookup when after() moves the clock
        d = self.hook.start_daemon(Stub.module(childs=(1, 1), script="\t\ttimeout = 3600") + f"""
	ruleset {{ rule {{ script {{ permit }} }} }}
	device mavisnas {{
		address = {NAS}
		key = tactest
		mavis backend = yes
{device}	}}
""")
        at = self.hook.path("realtime-at")
        self.addCleanup(lambda: os.path.exists(at) and os.unlink(at))
        self.stub = Stub(d)
        self.stub.set(hosts={NAS: "{ }"}, hold=1)
        self.addCleanup(self.stub.release, 100)
        self.waiting = self.connection(d)
        self.assertTrue(wait_for(lambda: self.stub.count("HOST") == 1, 5.0), self.stub.requests())
        self.start_time = time.time()
        return d

    def connection(self, d):
        s = socket.create_connection((d.address, d.port), source_address=(NAS, 0))
        self.addCleanup(s.close)
        return s

    def after(self, d, seconds):
        """Set the clock of the daemon to seconds after the start of the lookup, and wake the worker."""
        at = self.hook.path("realtime-at")
        with open(at + ".new", "w") as f:
            f.write(str(int((self.start_time + seconds) * 1e6)))
        os.replace(at + ".new", at)
        self.connection(d)

    def closed(self, timeout):
        """True if the daemon closed the connection that waits for the lookup within timeout, False if it stays."""
        self.waiting.settimeout(timeout)
        try:
            return self.waiting.recv(1) == b""
        except ConnectionResetError:
            return True
        except TimeoutError:
            return False

    def test_connection_timeout_ends_the_context(self):
        d = self.start("\t\tconnection timeout = 10\n")
        self.after(d, 120)      # two periods of periodics_ctx() and more than the connection timeout
        self.assertTrue(self.closed(10), "the context that waits for its device lookup stays")

    def test_may_close_waits_for_the_lookup(self):
        """"single-connection may-close = yes" does not end a context while its device lookup waits."""
        d = self.start("\t\tsingle-connection may-close = yes\n")
        self.after(d, 65)       # one period of periodics_ctx(), less than the connection timeout (600 s)
        self.assertFalse(self.closed(2), "may-close ended the context during its device lookup")
        self.after(d, 700)
        self.assertTrue(self.closed(10), "the context that waits for its device lookup stays")


@unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
@needs_loopback_net
class ClientGoneBeforeTheWorker(DaemonTestCase):
    """The client resets the connection before the worker takes it: getpeername() fails in the worker.

    accept_control_common() gave the socket to io_close() before io_register(). The poll back end then found no
    entry for it and stopped the worker with abort().
    """

    CONFIG = None
    SCM_ACCEPT = 6      # enum scm_token in mavis/scm.h
    POLL = "8"          # IO_POLL_MECHANISM: poll(2)
    BODY = "\truleset { rule { script { permit } } }\n"

    def test_worker_stays(self):
        hook = SpawndHook(self)
        d = hook.start_daemon(self.BODY, env={"IO_POLL_MECHANISM": self.POLL})
        with d.connect() as c:          # the worker runs
            self.assertEqual(c.pap("alice", "x").status_name, "FAIL")
        workers = d.workers()
        hook.arm(f"pause-send-{self.SCM_ACCEPT}")
        gone = socket.create_connection((d.address, d.port))
        self.assertTrue(wait_for(lambda: os.path.exists(hook.path("paused")), 5.0), "spawnd does not pass the connection")
        gone.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
        gone.close()                    # RST: getpeername() of the worker fails with ENOTCONN
        hook.arm("go")
        self.assertTrue(wait_for(lambda: not os.path.exists(hook.path("paused")), 5.0))
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "x").status_name, "FAIL")
        self.assertEqual(d.workers(), workers, d.stderr_tail())
        with open(d.stderr_path) as f:
            self.assertNotIn("Ooops", f.read())


@unittest.skipUnless(os.access(os.path.join(prefix(), "sbin", "tac_plus"), os.X_OK), "no tac_plus in the installation under test")
class TacPlusClientGoneBeforeTheWorker(ClientGoneBeforeTheWorker):
    """tac_plus: accept_control() gave the socket to io_close() before io_register(), as tac_plus-ng did."""

    PROGRAM = "tac_plus"
    TEMPLATE = config.TAC_PLUS
    BODY = ""


if __name__ == "__main__":
    unittest.main()

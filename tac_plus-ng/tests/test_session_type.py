"""A packet with the session ID of an open session, but of another type.

RFC 8907 3.5: a session is one authentication sequence, one authorization
exchange or one accounting exchange. tac_read() found the session by its
ID only and then ran the packet by the type in its own header. An
authorization or accounting packet with the next sequence number then
ran on an open authentication session: it got a reply, its record went
to the log, and the login ended. Such a packet now closes the connection
without a reply, as a packet with a wrong sequence number does.
"""

from tactest import DaemonTestCase, needs_loopback_net, tacacs

SINGLE = "127.0.0.13"

CONFIG = """
	device single {
		address = %s
		key = tactest
		single-connection = yes
	}
	user alice {
		password login = clear alicepw
	}
	profile admin {
		script {
			if (service == shell) {
				set priv-lvl = 15
				permit
			}
		}
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
""" % SINGLE


@needs_loopback_net
class PacketOfAnotherType(DaemonTestCase):
    CONFIG = CONFIG

    def connect_single(self):
        c = self.connect(source=SINGLE, single_connect=True)
        self.addCleanup(c.close)
        return c

    def open_login(self, c):
        """An ASCII login that waits for the password (sequence number 2 sent)."""
        s = c.session()
        r = s.start(user="alice")
        self.assertEqual(r.status_name, "GETPASS", r)
        self.assertTrue(r.packet.flags & tacacs.FLAG_SINGLE_CONNECT, "reply without the single-connect flag")
        return s

    def check(self, pkt, log, request):
        offset = self.daemon.log_end(log)
        c = self.connect_single()
        s = self.open_login(c)
        s.send(pkt)
        self.assertTrue(c.closed(), "a reply to the packet of another type")
        self.assertEqual(self.connect().ascii_login("alice", "alicepw").statuses, ["GETPASS", "PASS"])
        # a record of alice in the same log comes after a record of the refused packet would
        request(self.connect())
        content = self.daemon.wait_log(log, "\talice\ttty9\t127.0.0.1\t", offset=offset)
        self.assertNotIn("mallory", content)
        self.assertNotIn(SINGLE, content)

    def test_authorization_packet(self):
        def request(c):
            self.assertEqual(c.author("alice", ["service=shell", "cmd="], port="tty9").status_name, "PASS_ADD")
        self.check(tacacs.Packet.author_request("mallory", ["service=shell", "cmd="]), "authorization", request)

    def test_accounting_packet(self):
        def request(c):
            self.assertEqual(c.acct("alice", ["service=shell", "task_id=1"], port="tty9").status_name, "SUCCESS")
        self.check(tacacs.Packet.acct_request("mallory", ["service=shell", "task_id=1"]), "accounting", request)

    def test_unknown_type_ends_only_its_session(self):
        """A type that is not authentication, authorization or accounting keeps its old handling."""
        c = self.connect_single()
        a, b = self.open_login(c), self.open_login(c)
        # the body of a CONTINUE with the right password: a run as authentication would answer PASS at once
        a.send(tacacs.Packet(4, tacacs.Packet.authen_continue("alicepw").body))
        self.assertTrue(c.silent(1.0), "a reply to the packet of the unknown type")
        self.assertEqual(b.cont("alicepw").status_name, "PASS")
        # the session of the packet ended: its ID starts a new session with sequence number 1
        self.assertEqual(c.session(session_id=a.session_id).start(user="alice").status_name, "GETPASS")

    def test_login_and_then_authorization_on_one_connection(self):
        """The control: a login with a CONTINUE, then the authorization in a new session."""
        c = self.connect_single()
        s = self.open_login(c)
        self.assertEqual(s.cont("alicepw").status_name, "PASS")
        r = c.author("alice", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]), r)
        self.assertEqual(c.acct("alice", ["service=shell", "task_id=1"]).status_name, "SUCCESS")

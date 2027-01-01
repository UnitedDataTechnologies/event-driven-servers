"""Log lines: control bytes in the attribute values of ${args}.

The RADIUS attribute dump copied string values without escapes. A NUL byte
in a value ended the copy of the formatted line early, but the log writer
used the full length: the log line had wrong bytes and lost the attributes
after the value. The TACACS+ arguments already had escapes; their test is
a control.
"""

import os
import unittest

from tactest import SOURCE, DaemonTestCase, needs_loopback_net

DICTIONARY = os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")
SECRET = "radsecret"
NAS = "127.0.0.6"

CALLING_STATION_ID = 31
NAS_IDENTIFIER = 32

POLICY = """
	include = "@DICTIONARY@"
	log radargs {
		destination = "$tmp/radargs.log"
		radius.access format = "ARGS $${args} END"
	}
	log tacargs {
		destination = "$tmp/tacargs.log"
		authorization format = "ARGS $${args} END"
	}
	radius.access log = radargs
	authorization log = tacargs
	device nas {
		address = @NAS@
		key = tactest
		radius.key = @SECRET@
	}
	user alice {
		password login = clear alicepw
		password pap = login
	}
	profile admin { script { permit } }
	ruleset {
		rule { script { profile = admin permit } }
	}
"""
for key, value in (("DICTIONARY", DICTIONARY), ("NAS", NAS), ("SECRET", SECRET)):
    POLICY = POLICY.replace("@" + key + "@", str(value))


class ArgsLogBytes(DaemonTestCase):
    CONFIG = POLICY
    UDP = True

    def log_line(self, name, offset, text=" END"):
        """The first new line of log name with text, as bytes; waits for it. The hang probe adds lines to tacargs."""
        self.daemon.wait_log(name, text, offset=offset)
        with open(os.path.join(self.daemon.tmp, name + ".log"), "rb") as f:
            f.seek(offset)
            return next(line for line in f.read().split(b"\n") if text.encode() in line)

    def assert_printable(self, line):
        self.assertRegex(line, rb"^[\x20-\x7e]* ARGS [\x20-\x7e]* END$", line)

    def radius_line(self, value):
        offset = self.daemon.log_end("radargs")
        c = self.radius(SECRET, source=NAS)
        r = c.access_request("alice", "alicepw", message_authenticator=True,
                             attributes=[(CALLING_STATION_ID, value), (NAS_IDENTIFIER, b"after")])
        self.assertEqual(r.code_name, "Access-Accept", r)
        return self.log_line("radargs", offset)

    @needs_loopback_net
    def test_radius_string_value_with_nul_is_escaped(self):
        line = self.radius_line(b"\0\0\0\x07ops")
        self.assert_printable(line)
        self.assertRegex(line, rb" ARGS User-Name=alice Calling-Station-Id=\\000\\000\\000\\007ops "
                               rb"NAS-Identifier=after Message-Authenticator=[0-9a-f ]+ END$")

    @needs_loopback_net
    def test_radius_backslash_in_value_is_doubled(self):
        line = self.radius_line(b"a\\b")
        self.assert_printable(line)
        self.assertIn(rb" Calling-Station-Id=a\\b NAS-Identifier=after ", line)

    @needs_loopback_net
    def test_radius_utf8_value_is_kept(self):
        """Control: printable UTF-8 has no escapes, as in the TACACS+ arguments."""
        line = self.radius_line("zürich".encode())
        self.assertIn(" Calling-Station-Id=zürich NAS-Identifier=after ".encode(), line)

    def test_tacacs_argument_with_nul_is_escaped(self):
        """Control: the TACACS+ arguments already had escapes."""
        offset = self.daemon.log_end("tacargs")
        r = self.connect().author("alice", [b"service=shell", b"cmd=show", b"cmd-arg=\0\x07ops", b"cmd-arg=after"])
        self.assertIn(r.status_name, ("PASS_ADD", "PASS_REPL"), r)
        line = self.log_line("tacargs", offset, " cmd-arg=after END")
        self.assert_printable(line)
        self.assertRegex(line, rb" ARGS cmd=show cmd-arg=\\000\\007ops cmd-arg=after END$")


if __name__ == "__main__":
    unittest.main()

"""Text from a MAVIS backend cannot name a local file.

The daemon parses the user and host profiles of a backend (TACPROFILE) with the
parser of the configuration. "include" and the "file =" forms read local files.
In text from a backend they are a parse error: the host is rejected or the login
fails, and the daemon does not open the file. The local configuration can use them.
"""

import os
import platform
import resource
import tempfile
import unittest
import urllib.parse

from tactest import DaemonTestCase, Stub, features, needs_loopback_net
from tactest.daemon import line_end, parse_only, sanitizers
from test_issue262 import PUBLIC_KEY

HOST = "127.0.0.6"
REFUSED = "is not available in text from a backend"
PROFILE_ERROR = "error occurred while parsing your user profile"
# with this debug mask, the parse errors of backend text also go to stderr
DEBUG_MAVIS = 1 << 19


@needs_loopback_net
class BackendFileForms(DaemonTestCase):
    CONFIG = None
    POLICY = Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	device mavis6 {
		address = %s
		mavis backend = yes
	}
	ruleset {
		rule { script { permit } }
	}
""" % HOST

    def setUp(self):
        super().setUp()
        self.daemon = self.start_daemon(self.POLICY, debug=DEBUG_MAVIS)
        self.stub = Stub(self.daemon)
        self.files = {}
        for name, text in (("peer.pem", PUBLIC_KEY), ("addresses.txt", HOST + "\n"), ("profile.cfg", "key = hostkey\n")):
            self.files[name] = os.path.join(self.daemon.tmp, name)
            with open(self.files[name], "w") as f:
                f.write(text)
        self.log_start = line_end(self.daemon.stderr_path)

    def log(self):
        """The daemon messages of this test."""
        with open(self.daemon.stderr_path) as f:
            f.seek(self.log_start)
            return f.read()

    def set_host(self, profile):
        self.stub.set(users={"alice": {"password": "pw"}}, hosts={HOST: profile})

    def assert_host_rejected(self, profile):
        self.set_host(profile)
        self.assertRejected(source=HOST, key="hostkey", msg="the daemon accepted the host")

    def host_login(self, profile):
        self.set_host(profile)
        return self.connect(source=HOST, key="hostkey").pap("alice", "pw").status_name

    def user_login(self, profile):
        self.stub.set(users={"alice": {"password": "pw", "profile": profile}})
        r = self.connect().pap("alice", "pw")
        return r.status_name, PROFILE_ERROR in r.server_msg

    @unittest.skipUnless("openssl" in features(), "tls.peer.cert.rpk needs a build with OpenSSL")
    def test_host_profile_rpk_file(self):
        """The host profile got its key from a local file."""
        self.assert_host_rejected('{ key = hostkey tls.peer.cert.rpk file = "%s" }' % self.files["peer.pem"])
        self.assertIn("'file' " + REFUSED, self.log())

    @unittest.skipUnless("openssl" in features(), "tls.peer.cert.rpk needs a build with OpenSSL")
    def test_host_profile_rpk_file_that_does_not_exist(self):
        """The parse error had the error of the open: it told the backend whether a local file exists."""
        missing = os.path.join(self.daemon.tmp, "missing.pem")
        self.assert_host_rejected('{ key = hostkey tls.peer.cert.rpk file = "%s" }' % missing)
        log = self.log()
        self.assertNotIn("No such file", log)
        self.assertIn("'file' " + REFUSED, log)

    @unittest.skipUnless("openssl" in features(), "tls.peer.cert.rpk needs a build with OpenSSL")
    def test_host_profile_rpk_in_the_profile(self):
        """The key itself in the profile stays available."""
        self.assertEqual(self.host_login('{ key = hostkey tls.peer.cert.rpk = "%s" }' % PUBLIC_KEY), "PASS")

    def test_host_profile_address_file(self):
        self.assert_host_rejected('{ key = hostkey address file = "%s" }' % self.files["addresses.txt"])

    def test_host_profile_include(self):
        self.assert_host_rejected('{ include = "%s" }' % self.files["profile.cfg"])
        self.assertIn("'include' " + REFUSED, self.log())

    def test_user_profile_net_address_file(self):
        self.assertEqual(self.user_login('{ net n { address file = "%s" } }' % self.files["addresses.txt"]), ("FAIL", True))
        self.assertIn("'file' " + REFUSED, self.log())

    def test_user_profile_include(self):
        self.assertEqual(self.user_login('{ include = "%s" }' % self.files["profile.cfg"]), ("FAIL", True))
        self.assertIn("'include' " + REFUSED, self.log())

    def test_user_profile_include_after_a_condition(self):
        """The parser reads the token after the ")" of a condition before it parses the condition."""
        profile = '{ profile { script { if (service == shell) include = "%s" permit } } }' % self.files["profile.cfg"]
        self.assertEqual(self.user_login(profile), ("FAIL", True))
        self.assertIn("'include' " + REFUSED, self.log())

    def form(self, kind):
        """A "file" form of upstream 650 for addresses.txt: a keyword, a file:// URL, another URL or a pattern."""
        path = self.files["addresses.txt"]
        return {"optional": 'file optional = "%s"' % path,
                "mandatory": 'file mandatory = "%s"' % path,
                "file-url": 'file = "file://%s"' % path,
                "http-url": 'file = "http://127.0.0.1:9/addresses.txt"',
                "pattern": 'file = "%s"' % os.path.join(self.daemon.tmp, "addr*.txt")}[kind]

    def assert_user_form_refused(self, kind):
        self.assertEqual(self.user_login("{ net n { address %s } }" % self.form(kind)), ("FAIL", True))
        self.assertIn("'file' " + REFUSED, self.log())

    def test_user_profile_net_address_file_optional(self):
        self.assert_user_form_refused("optional")

    def test_user_profile_net_address_file_mandatory(self):
        self.assert_user_form_refused("mandatory")

    def test_user_profile_net_address_file_url(self):
        self.assert_user_form_refused("file-url")

    def test_user_profile_net_address_http_url(self):
        self.assert_user_form_refused("http-url")

    def test_user_profile_net_address_file_pattern(self):
        self.assert_user_form_refused("pattern")

    def test_profiles_without_a_file_form(self):
        self.assertEqual(self.host_login("{ key = hostkey }"), "PASS")
        self.assertEqual(self.user_login("{ net n { address = %s } }" % HOST), ("PASS", False))


class LocalFileForms(unittest.TestCase):
    """The local configuration reads the files of its "file =" forms."""

    def parse(self, body, closed=(), address_space=None, **files):
        """tac_plus-ng -P on body; the files go into its directory, the parser runs there.

        @TMP@ in body is that directory, @TMPURL@ is that directory with URL escapes.
        closed: directories to make there with mode 000. address_space: RLIMIT_AS of the parser in bytes.
        """
        preexec = None
        if address_space:
            hard = resource.getrlimit(resource.RLIMIT_AS)[1]
            soft = address_space if hard == resource.RLIM_INFINITY else min(address_space, hard)

            def preexec():
                resource.setrlimit(resource.RLIMIT_AS, (soft, hard))
        with tempfile.TemporaryDirectory() as tmp:
            body = body.replace("@TMPURL@", urllib.parse.quote(tmp)).replace("@TMP@", tmp)
            for name, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(tmp, name)), exist_ok=True)
                with open(os.path.join(tmp, name), "w") as f:
                    f.write(text)
            for name in closed:
                os.makedirs(os.path.join(tmp, name), mode=0)
            path = os.path.join(tmp, "tac_plus-ng.cfg")
            with open(path, "w") as f:
                f.write("id = spawnd { listen { port = 4949 } }\nid = tac_plus-ng {\n%s}\n" % body)
            try:
                return parse_only(path, cwd=tmp, preexec_fn=preexec)
            finally:
                for name in closed:
                    os.chmod(os.path.join(tmp, name), 0o700)

    def test_net_address_file(self):
        body = "\tnet n { address file = addresses.txt }\n"
        self.assertEqual(self.parse(body, **{"addresses.txt": "10.0.0.0/8\n"}), (0, ""))
        code, out = self.parse(body, **{"addresses.txt": "10.0.0.0/8\nnonsense\n"})
        self.assertGreater(code, 0, out)
        self.assertIn("addresses.txt:2:", out)

    def test_endpoint_file(self):
        body = "\tgroup g { endpoint file = macs.txt }\n"
        self.assertEqual(self.parse(body, **{"macs.txt": "00:11:22:33:44:55\n"}), (0, ""))
        code, out = self.parse(body, **{"macs.txt": "00:11:22:33:44:55\nzz\n"})
        self.assertGreater(code, 0, out)
        self.assertIn("Expected a mac address but got 'zz'", out)

    def test_net_address_file_forms(self):
        """The forms of upstream 650 stay available in the local configuration."""
        bad = {"addresses.txt": "10.0.0.0/8\nnonsense\n"}
        for form in ("file optional = addresses.txt", "file mandatory = addresses.txt",
                     'file = "file://@TMP@/addresses.txt"', 'file = "addr*.txt"'):
            with self.subTest(form=form):
                code, out = self.parse("\tnet n { address %s }\n" % form, **bad)
                self.assertGreater(code, 0, out)
                self.assertIn("addresses.txt:2:", out)

    def test_net_address_file_missing(self):
        """A missing file: a parse error by default and with mandatory, a warning with optional."""
        for form, fails in (("file", True), ("file mandatory", True), ("file optional", False)):
            with self.subTest(form=form):
                code, out = self.parse("\tnet n { address %s = missing.txt }\n" % form)
                if fails:
                    self.assertGreater(code, 0, out)
                else:
                    self.assertEqual(code, 0, out)
                self.assertIn("missing.txt", out)

    @unittest.skipUnless("curl" in features(), "a URL needs a build with curl")
    def test_net_address_file_url_with_a_host(self):
        """file://localhost/<path> goes to curl, which reads <path>. It is not the relative path localhost/<path>."""
        body = '\tnet n { address file = "file://localhost@TMPURL@/addresses.txt" }\n'
        self.assertEqual(self.parse(body, **{"addresses.txt": "10.0.0.0/8\n"}), (0, ""))
        code, out = self.parse(body, **{"addresses.txt": "10.0.0.0/8\nnonsense\n"})
        self.assertGreater(code, 0, out)
        self.assertIn("addresses.txt:2:", out)

    @unittest.skipIf(os.geteuid() == 0, "root can read a directory with mode 000")
    def test_net_address_file_pattern_with_a_directory_glob_cannot_read(self):
        """optional: the directory gives a warning, and the files of the other directories are read."""
        files = {"lists/good/a.txt": "10.0.0.3\nnonsense\n"}
        code, out = self.parse('\tnet n { address file optional = "lists/*/*.txt" }\n', closed=("lists/bad",), **files)
        self.assertIn("lists/bad", out)
        self.assertGreater(code, 0, out)
        self.assertIn("a.txt:2:", out)
        # a good file: only the directory can stop the parse
        files = {"lists/good/a.txt": "10.0.0.3\n"}
        code, out = self.parse('\tnet n { address file mandatory = "lists/*/*.txt" }\n', closed=("lists/bad",), **files)
        self.assertGreater(code, 0, out)
        # musl can give the directory with a "/" at the end
        self.assertRegex(out, "lists/bad/?: Permission denied")

    @unittest.skipUnless(platform.libc_ver()[0] == "glibc", "needs the GLOB_BRACE of glibc")
    @unittest.skipIf("address" in sanitizers("tac_plus-ng"), "AddressSanitizer needs more address space than RLIMIT_AS allows")
    def test_net_address_file_pattern_glob_has_no_memory_for(self):
        """glob() returns GLOB_NOSPACE: a parse error with mandatory, a warning with optional, not a silent empty list."""
        name = "a" * 200 + ".txt"
        # each "{,}" doubles the matches of the one file: 2^22 names do not fit in 256 MB
        pattern = "{,}" * 22 + name
        for keyword, fails in (("mandatory", True), ("optional", False)):
            with self.subTest(keyword=keyword):
                code, out = self.parse('\tnet n { address file %s = "%s" }\n' % (keyword, pattern),
                                       address_space=256 << 20, **{name: "10.0.0.1\n"})
                if fails:
                    self.assertGreater(code, 0, out)
                else:
                    self.assertEqual(code, 0, out)
                self.assertIn("Cannot allocate memory", out)


if __name__ == "__main__":
    unittest.main()

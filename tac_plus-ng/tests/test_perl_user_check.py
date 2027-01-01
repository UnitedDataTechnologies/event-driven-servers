"""The Perl back-ends give a user name that fails their user name check to the next module.

They answer as for a user that they do not find: NFD and MAVIS_DOWN, so
the next module decides. (ERROR would tell the daemon that the back-end
failed, and start the fallback period for all users.) The check comes
before any connection to a server, so each test runs the installed
script with one request on stdin. mavis_tacplus_opie.pl gets a fake
Authen::OPIE (no distribution packages it), as the check comes before
the module does anything.

A request without a user name, or without the password that its type
needs, is a client error: the back-ends answer FAIL, not ERROR.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest

from tactest import SOURCE, prefix

LIB = os.path.join(prefix(), "lib", "mavis")
PERL = shutil.which("perl") or "/usr/bin/perl"
# the stderr of a script that cannot start for a missing Perl module
MISSING_MODULE = ("Can't locate ", "are available on your system")

# script, environment, a user name that fails the check of the script
BACKENDS = (
    ("mavis_tacplus-ng_ldap.pl", {}, "x,y"),
    ("mavis_tacplus_ldap.pl", {"LDAP_HOSTS": "ldap://127.0.0.1:1"}, "x,y"),
    ("mavis_ldap_authonly.pl", {}, "x&y"),
    ("mavis_tacplus_passwd.pl", {}, "@"),
    # Authen::Radius dies at start without a dictionary file (default /etc/raddb/dictionary)
    ("mavis_tacplus_radius.pl", {"RADIUS_DICTIONARY": os.devnull}, "@"),
    ("mavis_tacplus_opie.pl", {}, "@"),
)
# no code directory: mavis_tacplus_sms.pl refuses /dev/null and makes no /tmp/sms-otp at its end
SMS_ENV = {"SMS_OTP_DIR": os.devnull}


def answer(script, env, user, lib=LIB, tactype="AUTH", program=PERL):
    """The attributes and the result code of the answer of script to a request for user, after an earlier ACK."""
    request = f"0 TACPLUS\n4 {user}\n8 pw\n49 {tactype}\n6 ACK\n=\n".encode()
    p = subprocess.run([program, os.path.join(LIB, script)], input=request, capture_output=True, timeout=30, env=dict(os.environ, PERL5LIB=lib, **env), check=False)
    out, err = p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")
    if "\n=" not in "\n" + out and any(m in err for m in MISSING_MODULE):
        raise unittest.SkipTest(f"{script}: a Perl module is missing")
    lines = out.splitlines()
    av = dict(line.split(" ", 1) for line in lines if " " in line and not line.startswith("="))
    return av, next((line[1:] for line in lines if line.startswith("=")), None), err


@unittest.skipUnless(os.path.isfile(os.path.join(LIB, "Mavis.pm")), "the installation has no Perl back-ends")
class PerlUserCheck(unittest.TestCase):
    def test_invalid_user_name(self):
        with tempfile.TemporaryDirectory() as fake:
            os.makedirs(os.path.join(fake, "Authen"))
            with open(os.path.join(fake, "Authen", "OPIE.pm"), "w") as f:
                f.write("package Authen::OPIE;\nuse Exporter 'import';\nour @EXPORT_OK = qw(opie_challenge opie_verify);\n"
                        "sub opie_challenge { 'otp-md5 99 fake' }\nsub opie_verify { 1 }\n1;\n")
            for script, env, user in BACKENDS:
                with self.subTest(script=script, user=user):
                    av, result, err = answer(script, env, user, LIB + os.pathsep + fake)
                    self.assertEqual((av.get("6"), result), ("NFD", "16"), (av, err))
                    self.assertNotIn("32", av, "a user response for the next module")

    def test_sms_auth_fails(self):
        """mavis_tacplus_sms.pl: the password of AUTH still has the PIN, so no other module may check it."""
        for tactype, expected in (("AUTH", ("NAK", "0")), ("CHAL", ("NFD", "16"))):
            with self.subTest(tactype):
                av, result, err = answer("mavis_tacplus_sms.pl", SMS_ENV, "@", tactype=tactype)
                self.assertEqual((av.get("6"), result), expected, (av, err))

    def test_sms_info_keeps_the_result(self):
        """mavis_tacplus_sms.pl does not answer INFO: it gives it on with the earlier result, also for such a name."""
        av, result, err = answer("mavis_tacplus_sms.pl", SMS_ENV, "@", tactype="INFO")
        self.assertEqual((av.get("6"), result), ("ACK", "16"), (av, err))


# script, environment, the request types that it checks; a request without a user name, password (AUTH) or new
# password (CHPW) is a client error: FAIL, not ERROR (which starts the fallback period of the daemon)
MISSING = (
    ("mavis_tacplus-ng_ldap.pl", {}, ("AUTH", "CHPW")),
    ("mavis_tacplus_ldap.pl", {"LDAP_HOSTS": "ldap://127.0.0.1:1"}, ("AUTH", "CHPW")),
    ("mavis_ldap_authonly.pl", {}, ("AUTH",)),
    ("mavis_tacplus_passwd.pl", {}, ("AUTH", "CHPW")),
    ("mavis_tacplus_radius.pl", {"RADIUS_DICTIONARY": os.devnull}, ("AUTH",)),
    ("mavis_tacplus_opie.pl", {}, ("AUTH", "CHPW")),
    ("mavis_tacplus_sms.pl", SMS_ENV, ("AUTH",)),
    ("mavis_tacplus_shadow.pl", {"SHADOWFILE": os.devnull}, ("AUTH", "CHPW")),
    ("mavis_tacplus-ng-demo-database.pl", {}, ("AUTH", "CHPW")),
    ("mavis_tacplus-ng-demo-host.pl", {}, ()),
    ("mavis_tacplus-ng-demo-mfa.pl", {}, ()),
    ("mavis_tacplus-ng-demo-chap.pl", {}, ()),
    ("mavis_tacplus-ng_ntlmauth.pl", {}, ()),
)
# the LDAP scripts refuse an empty password before they connect: Net::LDAP refuses the bind
EMPTY_PASSWORD = ("mavis_tacplus-ng_ldap.pl", "mavis_tacplus_ldap.pl", "mavis_ldap_authonly.pl")
# these scripts remove a TACPROFILE of the request from a non-ACK answer: the test sends one
PROFILE_REMOVED = ("mavis_tacplus-ng-demo-database.pl", "mavis_tacplus-ng-demo-mfa.pl")


def script_answer(script, env, request, lib):
    """answer() for a request of key-value pairs; a script that the installation does not have runs from the source.

    -MMavis: the Mavis.pm of the source tree, not one in the directory of "use lib" in the script.
    """
    text = "".join(f"{k} {v}\n" for k, v in request.items()) + "=\n"
    if os.path.isfile(os.path.join(LIB, script)):
        argv, lib = [PERL, os.path.join(LIB, script)], LIB + os.pathsep + lib
    else:
        source = os.path.join(SOURCE, "mavis", "perl")
        argv = [PERL, "-I" + source, "-MMavis", os.path.join(source, script)]
    p = subprocess.run(argv, input=text.encode(), capture_output=True, timeout=30,
                       env=dict(os.environ, PERL5LIB=lib, **env), check=False)
    out, err = p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")
    if "\n=" not in "\n" + out and any(m in err for m in MISSING_MODULE):
        raise unittest.SkipTest(f"{script}: a Perl module is missing")
    lines = out.splitlines()
    av = dict(line.split(" ", 1) for line in lines if " " in line and not line.startswith("="))
    return av, next((line[1:] for line in lines if line.startswith("=")), None), err


class PerlMissingAttributes(unittest.TestCase):
    """The daemon always sends the user name, and the password with AUTH and CHPW; other MAVIS clients may not."""

    def test_missing_attributes_fail(self):
        with tempfile.TemporaryDirectory() as fake:
            os.makedirs(os.path.join(fake, "Authen"))
            with open(os.path.join(fake, "Authen", "OPIE.pm"), "w") as f:
                f.write("package Authen::OPIE;\nuse Exporter 'import';\nour @EXPORT_OK = qw(opie_challenge opie_verify);\n"
                        "sub opie_challenge { 'otp-md5 99 fake' }\nsub opie_verify { 1 }\n1;\n")
            for script, env, checks in MISSING:
                tactype = "MFA" if "mfa" in script else "AUTH"
                requests = [("user", {"0": "TACPLUS", "8": "pw", "49": tactype})]
                if "AUTH" in checks:
                    requests.append(("password", {"0": "TACPLUS", "4": "alice", "49": "AUTH"}))
                if "CHPW" in checks:  # "demo": the demo database checks the password before the new password
                    requests.append(("new password", {"0": "TACPLUS", "4": "alice", "8": "demo", "49": "CHPW"}))
                if script in EMPTY_PASSWORD:
                    requests.append(("empty password", {"0": "TACPLUS", "4": "alice", "8": "", "49": "AUTH"}))
                for missing, request in requests:
                    if script in PROFILE_REMOVED:
                        request["48"] = "{ }"
                    with self.subTest(script=script, missing=missing):
                        av, result, err = script_answer(script, env, request, fake)
                        # a non-ACK answer has no profile (mavis/doc/manual.xml)
                        self.assertEqual((av.get("6"), result, av.get("48")), ("NAK", "0", None), (av, err))

    def test_demo_database_fail_has_no_profile(self):
        """The demo database sets the profile before it checks the password: a FAIL answer does not keep it."""
        for name, request in (("wrong password", {"8": "wrong", "49": "AUTH"}),
                              ("password change", {"8": "demo", "50": "new", "49": "CHPW"})):
            with self.subTest(request=name):
                av, result, err = script_answer("mavis_tacplus-ng-demo-database.pl", {},
                                                dict({"0": "TACPLUS", "4": "alice"}, **request), "")
                self.assertEqual((av.get("6"), result, av.get("48")), ("NAK", "0", None), (av, err))


@unittest.skipUnless(os.path.isfile(os.path.join(LIB, "mavis.py")), "the installation has no Python back-ends")
class PythonUserCheck(unittest.TestCase):
    def test_invalid_user_name(self):
        """Mavis.valid() of the Python back-ends, here in mavis_tacplus_demo.py: NFD and MAVIS_DOWN."""
        # the demo user is the bad name, so without the check the demo would answer ACK
        av, result, err = answer("mavis_tacplus_demo.py", {"USERNAME": ",x", "PASSWORD": "pw"}, ",x",
                                 program=sys.executable)
        self.assertEqual((av.get("6"), result), ("NFD", "16"), (av, err))
        self.assertNotIn("32", av, "a user response for the next module")

    def test_missing_user_name(self):
        """Mavis.valid() answers FAIL to a request without a user name."""
        p = subprocess.run([sys.executable, os.path.join(LIB, "mavis_tacplus_demo.py")],
                           input=b"0 TACPLUS\n8 pw\n49 AUTH\n=\n", capture_output=True, timeout=30, check=False,
                           env=dict(os.environ, USERNAME="demo", PASSWORD="demo"))
        lines = p.stdout.decode("utf-8", "replace").splitlines()
        self.assertEqual(("6 NAK" in lines, lines[-1:]), (True, ["=0"]), (lines, p.stderr))

    def test_values_that_are_not_utf8(self):
        """The daemon gives the bytes of the client: a user name and a password that are not UTF-8 get an answer
        with the same user name bytes, so the daemon finds its request."""
        p = subprocess.run([sys.executable, os.path.join(LIB, "mavis_tacplus_demo.py")],
                           input=b"0 TACPLUS\n4 x\xff\xfe\n8 p\xff\n49 AUTH\n=\n", capture_output=True, timeout=30,
                           check=False, env=dict(os.environ, USERNAME="demo", PASSWORD="demo"))
        lines = p.stdout.split(b"\n")
        self.assertEqual((b"4 x\xff\xfe" in lines, lines[-2:]), (True, [b"=16", b""]), p)


if __name__ == "__main__":
    unittest.main()

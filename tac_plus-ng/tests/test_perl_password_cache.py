"""The daemon keeps no password of a user from the passwd, shadow, OPIE and SMS Perl back-ends.

With "mavis cache timeout = 120" the daemon keeps the user for 120 s, and
the logins of each test are in that period. A password that the back-end
no longer accepts must fail at once: the back-ends send PASSWORD_ONESHOT.

A Perl module, loaded with -M before the script compiles, gives getpwnam()
the users of a passwd file of the test. An Authen::OPIE module of the test
accepts the one-time password of OPIE_OTP once.
"""

import hashlib
import os
import shutil
import subprocess
import time
import unittest

import test_shadowmavis
from tactest import DaemonTestCase, prefix

PERL = shutil.which("perl") or "/usr/bin/perl"
LIB = os.path.join(prefix(), "lib", "mavis")
SALT = "$6$tactest$"
# a gid without a group: the scripts give no TACMEMBER
GID = 4242424

GETPWNAM = r"""package PasswdFixture;
BEGIN {
	*CORE::GLOBAL::getpwnam = sub ($) {
		local $/ = "\n";	# the scripts read requests with another separator
		open(my $f, '<', $ENV{PASSWD_FILE}) or die "$ENV{PASSWD_FILE}: $!";
		while (<$f>) {
			chomp;
			my @e = split(/:/, $_, -1);
			# name, passwd, uid, gid, gcos, dir, shell; getpwnam() gives quota and comment before gcos
			return wantarray ? (@e[0 .. 3], "", "", @e[4 .. 6]) : $e[2] if $e[0] eq $_[0];
		}
		return;
	};
}
1;
"""

ONE_TIME_OPIE = r"""package Authen::OPIE;
use Exporter 'import';
our @EXPORT_OK = qw(opie_challenge opie_verify);
sub opie_challenge { return "otp-md5 99 tactest" }
# 0 accepts: the password of OPIE_OTP, once (the file OPIE_USED records the use)
sub opie_verify {
	return 1 if $_[1] ne $ENV{OPIE_OTP} || -e $ENV{OPIE_USED};
	open(my $f, '>', $ENV{OPIE_USED}) or die "$ENV{OPIE_USED}: $!";
	close($f);
	return 0;
}
1;
"""

POLICY = """
	mavis cache timeout = 120
	mavis module = external {
%(env)s		exec = "%(perl)s" "perl" "-I%(lib)s" "-MPasswdFixture" "%(script)s"
	}
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	ruleset { rule { script { permit } } }
"""


def sha512(password):
    return test_shadowmavis.sha512(password, SALT)


def passwd_line(user, password):
    return f"{user}:{sha512(password)}:{GID}:{GID}:{user}:/:/bin/sh\n"


@unittest.skipUnless(sha512("x").startswith(SALT), "the crypt() of the C library has no SHA-512")
class PasswdFixtureCase(DaemonTestCase):
    CONFIG = None

    def start(self, script, passwd, extra="", **env):
        """The daemon with script and the realm settings extra; getpwnam() reads the file passwd, env: for the back-end."""
        lib = os.path.dirname(self.scratch_file("PasswdFixture.pm", GETPWNAM))
        os.makedirs(os.path.join(lib, "Authen"), exist_ok=True)
        self.scratch_file(os.path.join("Authen", "OPIE.pm"), ONE_TIME_OPIE)
        env = dict(PASSWD_FILE=passwd, **env)
        lines = "".join(f'\t\tsetenv {k} = "{v}"\n' for k, v in env.items())
        return self.start_daemon(extra + POLICY % dict(env=lines, perl=PERL, lib=lib, script=os.path.join(LIB, script)))

    def assert_logins(self, d, user, logins):
        for password, status in logins:
            with self.subTest(user=user, password=password), d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, status)


class Passwd(PasswdFixtureCase):
    """mavis_tacplus_passwd.pl."""

    def test_new_password_in_the_passwd_file(self):
        passwd = self.scratch_file("passwd", passwd_line("alice", "alicepw"))
        d = self.start("mavis_tacplus_passwd.pl", passwd)
        self.assert_logins(d, "alice", [("alicepw", "PASS")])
        with open(passwd, "w") as f:
            f.write(passwd_line("alice", "alicenew"))
        self.assert_logins(d, "alice", [("alicepw", "FAIL"), ("alicenew", "PASS")])

    def test_authcache_keeps_the_password(self):
        """With "mavis authcache" the daemon keeps the password for the cache period: the file is not read again."""
        passwd = self.scratch_file("passwd", passwd_line("alice", "alicepw"))
        d = self.start("mavis_tacplus_passwd.pl", passwd, "\tmavis authcache\n")
        self.assert_logins(d, "alice", [("alicepw", "PASS")])
        with open(passwd, "w") as f:
            f.write(passwd_line("alice", "alicenew"))
        self.assert_logins(d, "alice", [("alicepw", "PASS"), ("alicenew", "FAIL"), ("wrong", "FAIL")])


class Opie(PasswdFixtureCase):
    """mavis_tacplus_opie.pl: a one-time password logs in once."""

    def test_one_time_password_once(self):
        passwd = self.scratch_file("passwd", passwd_line("alice", "alicepw"))
        used = os.path.join(os.path.dirname(passwd), "opie-used")
        d = self.start("mavis_tacplus_opie.pl", passwd, OPIE_OTP="ROME WALL FIRE BOLT SOFT LOAD", OPIE_USED=used)
        self.assert_logins(d, "alice", [("ROME WALL FIRE BOLT SOFT LOAD", "PASS"),
                                        ("ROME WALL FIRE BOLT SOFT LOAD", "FAIL"), ("alicepw", "PASS")])


@unittest.skipUnless(test_shadowmavis.sha512("x").startswith(test_shadowmavis.SALT),
                     "the crypt() of the C library has no SHA-512")
class Shadow(DaemonTestCase):
    """mavis_tacplus_shadow.pl, with the crypt() and mkpasswd of test_shadowmavis."""

    CONFIG = None

    def start(self):
        lib = os.path.dirname(self.scratch_file("NoMd5.pm", test_shadowmavis.NO_MD5))
        mkpasswd = self.scratch_file("mkpasswd", test_shadowmavis.MKPASSWD % (PERL, test_shadowmavis.SALT), mode=0o755)
        self.shadow = self.scratch_file("shadow", self.line("oldpw"))
        policy = test_shadowmavis.POLICY % dict(shadow=self.shadow, extra=f'\t\tsetenv MKPASSWD = "{mkpasswd}"\n',
                                                perl=PERL, lib=lib, crypt_module="NoMd5",
                                                script=test_shadowmavis.SCRIPT)
        return self.start_daemon("\tmavis cache timeout = 120\n" + policy)

    @staticmethod
    def line(password):
        return f"alice:{test_shadowmavis.sha512(password)}:{int(time.time()) // 86400}:0:99999:7:::\n"

    def set_password(self, password):
        with open(self.shadow, "w") as f:
            f.write(self.line(password))

    def assert_logins(self, d, logins, ascii=False):
        """PAP logins of alice; ascii: ASCII logins (the password of the change dialog is the login password)."""
        for password, status in logins:
            with self.subTest(password=password), d.connect() as c:
                r = c.ascii_login("alice", password) if ascii else c.pap("alice", password)
                self.assertEqual(r.status_name, status)

    def test_new_password_in_the_shadow_file(self):
        d = self.start()
        self.assert_logins(d, [("oldpw", "PASS")])
        self.set_password("newpw")
        self.assert_logins(d, [("oldpw", "FAIL"), ("newpw", "PASS")])

    def test_new_password_in_the_shadow_file_after_a_password_change(self):
        """The password of the change dialog: the daemon keeps no hash of it."""
        d = self.start()
        with d.connect() as c:
            r = c.ascii_login("alice", "", data=["oldpw", "changedpw", "changedpw"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
        self.set_password("newpw")
        self.assert_logins(d, [("changedpw", "FAIL"), ("newpw", "PASS")], ascii=True)


def md5(text):
    return hashlib.md5(text.encode()).hexdigest()


class Sms(DaemonTestCase):
    """mavis_tacplus_sms.pl: after the one-time password expired, the password with it fails.

    The script reads its one-time passwords from SMS_OTP_DIR; the test writes
    one in a directory of its own.
    """

    CONFIG = None

    def test_expired_one_time_password(self):
        otp_dir = os.path.join(os.path.dirname(self.scratch_file("x", "")), "otp")
        os.mkdir(otp_dir, 0o700)
        user = "smstest"
        d = self.start_daemon(f"""
	mavis cache timeout = 120
	mavis module = external {{
		setenv SMS_OTP_DIR = "{otp_dir}"
		exec = "{PERL}" "perl" "{os.path.join(LIB, "mavis_tacplus_sms.pl")}"
	}}
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	ruleset {{ rule {{ script {{ permit }} }} }}
""")
        with d.connect() as c:
            address = c.sock.getsockname()[0]
        otp = os.path.join(otp_dir, md5(user) + md5(address))
        for expired, status in ((False, "PASS"), (True, "FAIL")):
            # write the code each time: a script that removes a used code has no file after the first login
            with open(otp, "w") as f:
                # 60 s: time(NULL) of glibc in Perl can lag some milliseconds behind time.time()
                f.write(f"serial=1\nhash={md5('123456')}\nexpires={int(time.time()) + (-60 if expired else 120)}\nwrong=0\n")
            with self.subTest(expired=expired), d.connect() as c:
                self.assertEqual(c.pap(user, "123456pin").status_name, status)


if __name__ == "__main__":
    unittest.main()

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


"""MAVIS: the external module with the stub backend (tactest/mavis_stub.py)."""

import base64
import functools
import contextlib
import ctypes
import errno
import fcntl
import glob
import grp
import hashlib
import json
import os
import pwd
import re
import resource
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

from tactest import (GROUP_DB, LINUX, PARSE_ERROR_FIRST_LINE, SOURCE, DaemonTestCase, Stub, Syslog, concurrently, config,
                     cpu_bound_connection, cpu_seconds, crypto, features, needs_loopback_net, needs_syslog, prefix,
                     run_in_namespace, run_in_pid_namespace, run_with_group_db, syslog_outside, tacacs)
from tactest.daemon import DaemonError, alive as daemon_alive, parse_only, sanitizer_env, sanitizers, scratch_dir
from test_radius import DICTIONARY, NAS, SECRET
from test_radius_callcheck import CACHE_PERIOD, MAB_USER, TUNNEL_PRIVATE_GROUP_ID, mab, wait_until_expired
from test_random import mschapv2_request

BACKEND = """
	user backend = mavis
	login backend = mavis
	pap backend = mavis
"""

# tee opens its files with the ids of the test: no id change, also for a test with a capability to change ids
TEE_IDS = f"userid = {os.geteuid()} groupid = {os.getegid()}"


def skip_without_hook_compiler(test):
    """Before syslog_outside(): a skip in its namespace fails the outer test."""
    from test_radius_udp_queue import c_compiler
    if not c_compiler():
        test.skipTest("no C compiler for the LD_PRELOAD hook")


# set in the user and mount namespace of the test with two paths to one cache directory
MOUNT_VIEWS = "TACTEST_MOUNT_VIEWS"


def cache_entries(cache):
    """The answer files of tacinfo_cache in cache, without its taint files (".t")."""
    return [f for f in glob.glob(os.path.join(cache, "*", "*")) if not f.endswith(".t") and os.path.isfile(f)]


PERMIT = """
	ruleset {
		rule { script { permit } }
	}
"""

CONNECTION_LOG = """
	log connection {
		destination = "$tmp/connection.log"
		connection format = "$${msgid} $${peer.port}\\n"
	}
	connection log = connection
"""


class Scenario(DaemonTestCase):
    """The stub changes its answers between requests, the daemon keeps running."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users={"alice": {"password": "first"}})

    def test_scenario_changes_without_restart(self):
        """The state file is read for every request; "mavis cache timeout = 0" keeps the daemon from caching."""
        before = self.stub.count()
        self.assertEqual(self.connect().pap("alice", "first").status_name, "PASS")
        self.stub.set(users={"alice": {"password": "second"}})
        self.assertEqual(self.connect().pap("alice", "first").status_name, "FAIL")
        self.assertEqual(self.connect().pap("alice", "second").status_name, "PASS")
        auth = [e for e in self.stub.requests()[before:] if (e["type"], e["user"]) == ("AUTH", "alice")]
        self.assertEqual([e["result"] for e in auth], ["ACK", "NAK", "ACK"])
        self.assertEqual(len({e["pid"] for e in auth}), 1, "one MAVIS child expected: %s" % auth)

    def test_forced_results(self):
        """ERROR from the backend is an ERROR for the client (without "authentication fallback = permit")."""
        for result, status in (("ACK", "PASS"), ("NAK", "FAIL"), ("NOTFOUND", "FAIL"), ("ERROR", "ERROR")):
            with self.subTest(result=result):
                self.stub.set(users={"alice": {"password": "first"}}, result={"alice:AUTH": result})
                self.assertEqual(self.connect().pap("alice", "wrong").status_name, status)

    def test_failure_with_a_multiline_message(self):
        """A FAIL with an LDAP error text from the backend must be answered at once.

        The client of #58 waited for a timeout. A line break in the text was
        the first suspect; it is fine (mavis.py sends it as CR). The cause
        was a NUL byte, see test_issue266.py.
        """
        self.stub.set(users={"alice": {"password": "first"}},
                      message="80090308: LdapErr: DSID-0C09044E\ncomment: AcceptSecurityContext error")
        for login in (self.connect().ascii_login, self.connect().pap):
            with self.subTest(login=login.__name__):
                self.assertEqual(login("alice", "wrong").status_name, "FAIL")

    def test_long_user_response_is_cut(self):
        """eval_log_format() has an 8000-byte buffer; a longer user response must be cut, not written past it."""
        self.stub.set(users={"alice": {"password": "first"}}, message="x" * 10000)
        r = self.connect().ascii_login("alice", "first")
        self.assertEqual(r.status_name, "PASS", r)
        self.assertLess(len(r.server_msg), 8000)
        self.assertEqual(set(r.server_msg), {"x"})
        self.assertGreater(len(r.server_msg), 7900)


class BackendFailed(DaemonTestCase):
    """An ASCII login with an ERROR from the backend gets ERROR and the BACKEND_FAILED message (doc: "User Messages")."""

    CONFIG = None

    def login(self, policy=""):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + PERMIT + policy)
        Stub(d).set(users={"alice": {"password": "pw"}}, result={"alice:AUTH": "ERROR"})
        r = self.connect(daemon=d).ascii_login("alice", "pw")
        return r.status_name, r.server_msg

    def test_default_message(self):
        self.assertEqual(self.login(), ("ERROR", "Authentication backend failure."))

    def test_configured_message(self):
        self.assertEqual(self.login('\tmessage BACKEND_FAILED = "Directory down."\n'), ("ERROR", "Directory down."))


@needs_loopback_net
class BackendFailedNotAscii(DaemonTestCase):
    """An ERROR from the backend is an ERROR for the client also for a password change, PAP and enable."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND.replace("login backend = mavis", "login backend = mavis chpass") + """
	device paplogin {
		address = 127.0.0.91
		key = tactest
		pap password mapping = login
	}
	device enablelogin {
		address = 127.0.0.92
		key = tactest
		enable 15 = login
		augmented-enable = permit
	}
	device enabledevice {
		address = 127.0.0.93
		key = tactest
		enable 15 = clear devicepw
	}
	device enabledevicefallback {
		address = 127.0.0.94
		key = tactest
		enable 15 = clear devicepw
		authentication fallback = permit
	}
	# the default enable user acl, and demo
	acl placeholder {
		if (user =~ "^[$$]enab..?[$$]$$") permit
		if (user =~ ^demo$$) permit
		deny
	}
	enable user acl = placeholder
""" + PERMIT
    BACKEND_FAILED = ("ERROR", "Authentication backend failure.")

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)

    def backend_error(self, tactype):
        self.stub.set(users={"alice": {"password": "old", "new_password": "new"}}, result={"alice:" + tactype: "ERROR"})

    def answer(self, r):
        return r.status_name, r.server_msg

    def test_password_change_dialog(self):
        self.backend_error("CHPW")
        before = self.stub.count(type="CHPW")
        r = self.connect().ascii_login("alice", "", data=["old", "new", "new"])
        self.assertEqual(self.answer(r), self.BACKEND_FAILED, r)
        self.assertEqual([e["result"] for e in self.stub.requests(type="CHPW")[before:]], ["ERROR"])
        self.wait_log("authentication", "\talice\ttty0\t127.0.0.1\tpassword change failed (backend error)")

    def test_change_password_request(self):
        """The TACACS+ CHPASS action of RFC 8907 5.4.4.3."""
        self.backend_error("CHPW")
        s = self.connect().session()
        r = s.dialog(s.start(user="alice", action=2), {"GETDATA": ["old"], "GETPASS": ["new", "new"]})
        self.assertEqual(self.answer(r), self.BACKEND_FAILED, r)

    def test_pap(self):
        self.backend_error("AUTH")
        self.assertEqual(self.answer(self.connect().pap("alice", "old")), self.BACKEND_FAILED)
        self.wait_log("authentication", "\talice\ttty0\t127.0.0.1\tpap login failed (backend error)")

    def test_pap_mapped_to_login(self):
        self.backend_error("AUTH")
        self.assertEqual(self.answer(self.connect(source="127.0.0.91").pap("alice", "old")), self.BACKEND_FAILED)

    def test_enable_with_the_login_password(self):
        self.backend_error("AUTH")
        r = self.connect(source="127.0.0.92").enable("old", user="alice")
        self.assertEqual((r.statuses, r.server_msg), (["GETPASS", "ERROR"], self.BACKEND_FAILED[1]), r)

    def test_augmented_enable(self):
        self.backend_error("AUTH")
        r = self.connect(source="127.0.0.92").enable("alice old", user="$enable$")
        self.assertEqual(self.answer(r), self.BACKEND_FAILED, r)

    def test_enable_with_the_device_password(self):
        """An ERROR to INFO is not "user not found": the enable password of the device applies only with the fallback."""
        self.backend_error("INFO")
        self.assertEqual(self.answer(self.connect(source="127.0.0.93").enable("devicepw", user="alice")), self.BACKEND_FAILED)
        self.assertEqual(self.connect(source="127.0.0.94").enable("devicepw", user="alice").status_name, "PASS")

    def test_enable_without_a_user_name(self):
        """An ERROR to the INFO for the empty or a placeholder user name: there is no user to find, the enable password of the device decides."""
        self.stub.set(result={"INFO": "ERROR"})
        before = self.stub.count(type="INFO")
        self.assertEqual(self.connect(source="127.0.0.93").enable("devicepw").status_name, "PASS")
        self.assertEqual(self.connect(source="127.0.0.93").enable("devicepw", user="demo").status_name, "PASS")
        self.assertEqual([(e["user"], e["result"]) for e in self.stub.requests(type="INFO")[before:]], [("", "ERROR"), ("demo", "ERROR")])


AUGMENTED_ENABLE = Stub.module(childs=(1, 1)) + BACKEND + """
	profile admins { enable 15 = login }
	profile others { enable 15 = deny }
	device augmented {
		address = 127.0.0.92
		key = tactest
		augmented-enable = permit
	}
	ruleset {
		rule { script { if (user == bob) { profile = admins permit } profile = others permit } }
	}
"""


@needs_loopback_net
class AugmentedEnableMavisUser(DaemonTestCase):
    """"augmented-enable" reads one "<user> <password>" line, also when MAVIS checks the password.

    The profile comes from the user name of the line: "bob" can enable, "alice" cannot.
    """

    CONFIG = AUGMENTED_ENABLE

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users={"alice": {"password": "alicepw"}, "bob": {"password": "bobpw"}})

    def enable(self, lines):
        return self.connect(source="127.0.0.92").enable(lines, user="$enable$")

    def test_one_line(self):
        for line, status in (("bob bobpw", "PASS"), ("bob wrong", "FAIL"), ("alice alicepw", "FAIL"), (" bobpw", "FAIL")):
            with self.subTest(line=line):
                self.assertEqual(self.enable(line).statuses, ["GETPASS", status])

    def test_no_second_line_after_the_backend_answer(self):
        """A second line must not change the user after MAVIS checked the password of the first one."""
        before = self.stub.count(type="AUTH")
        r = self.enable(["alice alicepw", "bob wrong"])
        self.assertEqual(r.statuses, ["GETPASS", "FAIL"], r)
        self.assertEqual([(e["user"], e["result"]) for e in self.stub.requests(type="AUTH")[before:]], [("alice", "ACK")])
        self.wait_log("authentication", "\talice\ttty0\t127.0.0.1\tenable login failed (denied)")


@needs_loopback_net
class AugmentedEnableEmptyRewrite(DaemonTestCase):
    """A "rewrite user" of the device script that leaves an empty user name fails the line without a MAVIS request."""

    CONFIG = "\trewrite names { rewrite /^ops-(.*)$$/ $$1 }\n" + AUGMENTED_ENABLE.replace(
        "augmented-enable = permit", "augmented-enable = permit\n\t\tscript { rewrite user = names }")

    def test_empty_user_name_after_the_rewrite(self):
        stub = Stub(self.daemon)
        stub.set(users={"bob": {"password": "bobpw"}})
        r = self.connect(source="127.0.0.92").enable("ops- bobpw", user="$enable$")
        self.assertEqual(r.statuses, ["GETPASS", "FAIL"], r)
        self.assertEqual(stub.requests(), [])
        self.assertEqual(self.connect(source="127.0.0.92").enable("ops-bob bobpw", user="$enable$").statuses, ["GETPASS", "PASS"])


@needs_loopback_net
class AugmentedEnableEmptyRewritePrefetch(AugmentedEnableEmptyRewrite):
    """Also no INFO request with "login backend = mavis prefetch"."""

    CONFIG = AugmentedEnableEmptyRewrite.CONFIG.replace("login backend = mavis", "login backend = mavis prefetch")


@needs_loopback_net
class AugmentedEnableMavisPrefetch(AugmentedEnableMavisUser):
    """With "login backend = mavis prefetch" the INFO request waits for the user name of the line."""

    CONFIG = AUGMENTED_ENABLE.replace("login backend = mavis", "login backend = mavis prefetch")

    def test_info_for_the_user_of_the_line(self):
        before = self.stub.count()
        self.assertEqual(self.enable("bob bobpw").statuses, ["GETPASS", "PASS"])
        self.assertEqual([(e["type"], e["user"]) for e in self.stub.requests()[before:]], [("INFO", "bob"), ("AUTH", "bob")])


@needs_loopback_net
class AugmentedEnableMavisPasswordAcl(DaemonTestCase):
    """The password ACL sees the label that the device script sets for the user of the line, before any MAVIS request."""

    CONFIG = AUGMENTED_ENABLE.replace("login backend = mavis", "login backend = mavis prefetch").replace(
        "augmented-enable = permit", "augmented-enable = permit\n\t\tscript { if (user == bob) label = strict }") + (
        '\tacl strictpw { if ("$${label}" == strict) permit deny }\n\tpassword acl = strictpw\n')

    def test_label_of_the_device_script(self):
        stub = Stub(self.daemon)
        stub.set(users={"alice": {"password": "alicepw"}, "bob": {"password": "bobpw"}})
        r = self.connect(source="127.0.0.92").enable("alice alicepw", user="$enable$")
        self.assertEqual((r.statuses, r.server_msg), (["GETPASS", "FAIL"], "Password doesn't meet minimum requirements.\n"), r)
        self.assertEqual(stub.requests(), [])
        r = self.connect(source="127.0.0.92").enable("bob bobpw", user="$enable$")
        self.assertEqual(r.statuses, ["GETPASS", "PASS"], r)
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("INFO", "bob"), ("AUTH", "bob")])


@needs_loopback_net
class UserFilterDenies(DaemonTestCase):
    """A login that "mavis user filter" refuses fails without a MAVIS query.

    mavis_lookup() calls the login function again before it returns. Its
    reply can end the session, and the worker must not read the session after that.
    """

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + f"""
	include = "{os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg")}"
	acl nobody {{ deny }}
	mavis user filter = nobody
	user bob {{
		password login = mavis
	}}
	device paplogin {{
		address = 127.0.0.91
		key = tactest
		pap password mapping = login
	}}
	device enablelogin {{
		address = 127.0.0.92
		key = tactest
		enable 15 = login
		augmented-enable = permit
	}}
	device enablegetuser {{
		address = 127.0.0.93
		key = tactest
		anonymous-enable = deny
	}}
	device radius-nas {{
		address = 127.0.0.6
		radius.key = radsecret
	}}
""" + PERMIT

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        self.stub.set(users={"alice": {"password": "pw"}, "bob": {"password": "pw"}})

    def tearDown(self):
        super().tearDown()
        self.assertEqual(self.stub.requests(), [])

    def test_ascii_login(self):
        self.assertEqual(self.connect().ascii_login("alice", "pw").status_name, "FAIL")

    def test_pap_mapped_to_login(self):
        self.assertEqual(self.connect(source="127.0.0.91").pap("alice", "pw").status_name, "FAIL")

    def test_enable_with_the_login_password(self):
        r = self.connect(source="127.0.0.92").enable("pw", user="bob")
        self.assertEqual(r.statuses, ["GETPASS", "FAIL"], r)

    def test_augmented_enable(self):
        r = self.connect(source="127.0.0.92").enable("alice pw", user="$enable$")
        self.assertEqual(r.statuses, ["GETPASS", "FAIL"], r)

    def test_enable_that_asks_for_the_user(self):
        s = self.connect(source="127.0.0.93").session()
        r = s.dialog(s.start(user="", service=tacacs.AUTHEN_SVC_ENABLE, priv_lvl=15), {"GETUSER": ["alice"], "GETPASS": ["pw"]})
        self.assertEqual(r.statuses, ["GETUSER", "GETPASS", "FAIL"], r)

    def test_radius_pap(self):
        r = self.radius("radsecret", source="127.0.0.6", tcp=True).access_request("alice", "pw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Reject", r)


class NoMavisQueryForTheLogin(DaemonTestCase):
    """A MAVIS login that mavis_lookup() answers without a query fails, as UserFilterDenies."""

    CONFIG = None

    def test_local_user_backend(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + "\tuser backend = local\n" + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "pw").status_name, "FAIL")
        self.assertEqual(stub.requests(), [])

    def test_no_mavis_module(self):
        d = self.start_daemon(BACKEND + PERMIT)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "pw").status_name, "FAIL")


class BackendFailedWithFallback(DaemonTestCase):
    """With "authentication fallback = permit" an ERROR from the backend stays a FAIL for the client."""

    CONFIG = None

    def test_password_change(self):
        policy = Stub.module(childs=(1, 1)) + BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon(policy + "\tauthentication fallback = permit\n" + PERMIT)
        Stub(d).set(users={"alice": {"password": "old", "new_password": "new"}}, result={"alice:CHPW": "ERROR"})
        with d.connect() as c:
            r = c.ascii_login("alice", "", data=["old", "new", "new"])
        self.assertEqual(r.status_name, "FAIL", r)


class NotFoundAction(DaemonTestCase):
    """mavis_tacplus_passwd.pl (an external module) gives a user that it does not find on with NFD; the stub knows it."""

    CONFIG = None

    def test_action(self):
        passwd = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_passwd.pl")
        for action, status, asked in (("continue", "PASS", 1), ("reject", "FAIL", 0)):
            with self.subTest(action=action):
                d = self.start_daemon(f'\tmavis module = external {{\n\t\taction not-found = {action}\n'
                                      f'\t\texec = "{shutil.which("perl")}" "perl" "{passwd}"\n\t}}\n'
                                      + Stub.module() + BACKEND + PERMIT)
                Stub(d).set(users={"nosuchuser": {"password": "stubpw"}})
                with d.connect() as c:
                    r = c.pap("nosuchuser", "stubpw")
                self.assertEqual((r.status_name, Stub(d).count("AUTH")), (status, asked), r)


class Fallback(DaemonTestCase):
    """#98: after an ERROR from the backend a fallback-only user logs in with the local password.

    #98 itself was ldapmavis-mt not passing the backend error on (ee6eeb7);
    these tests pin the daemon's side of it. The realm remembers the failure for "authentication fallback period"
    (60 s), so every test has a daemon of its own.
    """

    CONFIG = None
    POLICY = Stub.module(childs=(1, 1)) + BACKEND + """
	authentication fallback = permit
	user rescue {
		fallback-only
		password login = clear rescuepw
		password pap = clear rescuepw
	}
""" + PERMIT

    def daemon_and_stub(self, **state):
        d = self.start_daemon(self.POLICY)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}}, **state)
        return d, stub

    def test_issue98_backend_error_lets_the_fallback_user_in(self):
        d, stub = self.daemon_and_stub(result={"*": "ERROR"})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        self.assertEqual(stub.requests()[-1]["result"], "ERROR")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")
            self.assertEqual(c.ascii_login("rescue", "rescuepw").status_name, "PASS")
            self.assertEqual(c.pap("rescue", "wrong").status_name, "FAIL")

    def test_issue98_no_fallback_while_the_backend_works(self):
        d, stub = self.daemon_and_stub()
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")


DACL_NAS = "127.0.0.6"
DACL_SECRET = "radsecret"
DACL_ACE = "permit ip host 1.2.3.4 any"
CISCO_VENDOR = 9
VENDOR_SPECIFIC = 26


def download_dacl(case, d):
    """A Cisco DACL download of demoacl, which must give DACL_ACE."""
    event = b"aaa:event=acl-download"
    r = case.radius(DACL_SECRET, daemon=d, source=DACL_NAS).access_request(
        "#ACSACL#demoacl-00000000", "", message_authenticator=True,
        attributes=[(VENDOR_SPECIFIC, struct.pack("!IBB", CISCO_VENDOR, 1, len(event) + 2) + event)])
    case.assertEqual(r.code_name, "Access-Accept", r)
    case.assertIn(b"ip:inacl#1=" + DACL_ACE.encode(), b"".join(r.get(VENDOR_SPECIFIC)), r)


@needs_loopback_net
class DaclAnsweredAtOnce(DaemonTestCase):
    """A DACL from a MAVIS module that answers at once, without a back-end round trip (tacinfo_cache).

    mavis_dacl_lookup() gave such an answer to the user handler instead of
    the DACL handler, so the daemon did not apply the DACL and rejected
    the download.
    """

    CONFIG = None
    POLICY = """
	include = "%s"
	mavis module = tacinfo_cache { directory = "@CACHE@" }
""" % os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg") + Stub.module(childs=(1, 1)) + BACKEND + """
	device radius-nas {
		address = %s
		radius.key = %s
	}
""" % (DACL_NAS, DACL_SECRET) + PERMIT

    def test_dacl_from_the_cache_is_applied(self):
        cache = scratch_dir("tacinfo-cache")
        self.addCleanup(shutil.rmtree, cache)
        d = self.start_daemon(self.POLICY.replace("@CACHE@", cache), udp=True)
        stub = Stub(d)
        stub.set(dacls={"demoacl": '{ data = "%s" }' % DACL_ACE})
        for source in ("backend", "cache"):
            with self.subTest(source=source):
                download_dacl(self, d)
        # the second answer came from tacinfo_cache
        self.assertEqual([e["type"] for e in stub.requests()], ["DACL"])


def open_files_under(daemon, directory):
    """Paths under directory that the workers of daemon hold open (Linux)."""
    out = []
    for pid in daemon.workers():
        for fd in os.listdir("/proc/%d/fd" % pid):
            try:
                target = os.readlink("/proc/%d/fd/%s" % (pid, fd))
            except OSError:
                continue
            if target.startswith(directory + "/"):
                out.append(target)
    return out


@needs_loopback_net
class DaclCacheExpired(DaemonTestCase):
    """tacinfo_cache closes a cache file that is older than "dacl cache timeout".

    mavis_send_in() returned MAVIS_DOWN for such a file without closing it,
    so the worker kept one descriptor for every expired entry it found.
    """

    CONFIG = None
    POLICY = DaclAnsweredAtOnce.POLICY.replace('directory = "@CACHE@" }',
                                               'directory = "@CACHE@" dacl cache timeout = 1 }')
    ROUNDS = 4

    @unittest.skipUnless(LINUX, "open files are found through /proc")
    def test_expired_cache_file_is_closed(self):
        self.assertIn("dacl cache timeout = 1", self.POLICY)
        cache = scratch_dir("tacinfo-cache")
        self.addCleanup(shutil.rmtree, cache)
        d = self.start_daemon(self.POLICY.replace("@CACHE@", cache), udp=True)
        stub = Stub(d)
        stub.set(dacls={"demoacl": '{ data = "%s" }' % DACL_ACE})
        for i in range(self.ROUNDS):
            if i:
                time.sleep(2.1)     # mtime + 1 < now: the entry of the last round has expired
            download_dacl(self, d)
            self.assertTrue(d.workers(), "no worker found")
            with self.subTest(round=i):
                self.assertEqual(open_files_under(d, cache), [])
        # every round after the first found an expired entry and asked the backend again
        self.assertEqual([e["type"] for e in stub.requests()], ["DACL"] * self.ROUNDS)

    def test_refreshed_entry_is_kept(self):
        """The answer after an expired entry goes into the cache again; the file of the first answer is made old."""
        cache = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
        self.addCleanup(shutil.rmtree, cache)
        d = self.start_daemon(DaclAnsweredAtOnce.POLICY.replace("@CACHE@", cache), udp=True)
        stub = Stub(d)
        stub.set(dacls={"demoacl": '{ data = "%s" }' % DACL_ACE})
        event = b"aaa:event=acl-download"
        new_ace = "permit ip host 192.0.2.8 any"
        for i, ace in enumerate((DACL_ACE, new_ace, new_ace)):
            if i == 1:
                (path,) = cache_entries(cache)
                past = time.time() - 3600
                os.utime(path, (past, past))
                stub.set(dacls={"demoacl": '{ data = "%s" }' % new_ace})
            r = self.radius(DACL_SECRET, daemon=d, source=DACL_NAS).access_request(
                "#ACSACL#demoacl-00000000", "", message_authenticator=True,
                attributes=[(VENDOR_SPECIFIC, struct.pack("!IBB", CISCO_VENDOR, 1, len(event) + 2) + event)])
            self.assertEqual(r.code_name, "Access-Accept", r)
            self.assertIn(b"ip:inacl#1=" + ace.encode(), b"".join(r.get(VENDOR_SPECIFIC)), i)
        self.assertEqual([e["type"] for e in stub.requests()], ["DACL", "DACL"])
        self.assertGreater(os.stat(path).st_mtime, past + 60, "the refreshed answer is not in the file")


@needs_loopback_net
class TacinfoCache(DaemonTestCase):
    """tacinfo_cache gives an answer from its cache only as the backend gave it."""

    CONFIG = None
    POLICY = """
	include = "%s"
	mavis module = tacinfo_cache { directory = "@CACHE@" }
""" % os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg") + Stub.module(childs=(1, 1)) + BACKEND + """
	device radius-nas {
		address = %s
		radius.key = %s
	}
	profile admin {
		script { if (service == shell) { set priv-lvl = 15 permit } }
	}
	ruleset {
		rule staff { script { if (memberof == "cn=staff,dc=example") { profile = admin permit } } }
	}
""" % (DACL_NAS, DACL_SECRET)

    def start(self, **state):
        top = scratch_dir("tacinfo-cache")
        self.addCleanup(shutil.rmtree, top)
        cache = os.path.join(top, "a-directory-with-a-long-name")
        os.mkdir(cache, 0o700)
        d = self.start_daemon(self.POLICY.replace("@CACHE@", cache), udp=True)
        stub = Stub(d)
        stub.set(**state)
        return d, stub, cache

    def test_line_break_in_a_value(self):
        """A LF in a value is in the cache file as CR, so the cached answer has the whole value."""
        d, stub, _ = self.start(dacls={"demoacl": '{\n\tdata = "%s"\n}' % DACL_ACE})
        for source in ("backend", "cache"):
            with self.subTest(source=source):
                download_dacl(self, d)
        self.assertEqual([e["type"] for e in stub.requests()], ["DACL"])

    def test_long_directory(self):
        """The cache works in a directory with a path longer than 36 characters."""
        d, stub, cache = self.start(users={"bob": {"password": "pw", "memberof": ["cn=staff,dc=example"]}})
        self.assertGreater(len(cache), 36)
        for source in ("backend", "cache"):
            with self.subTest(source=source):
                self.assertEqual(self.connect(d).author("bob", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO"])
        self.assertEqual(len(cache_entries(cache)), 1)

    def test_auth_answer_serves_a_later_info(self):
        """The cached AUTH answer of a backend without INFO answers a later INFO request for the same user."""
        d, stub, _ = self.start(users={"bob": {"password": "pw", "memberof": ["cn=staff,dc=example"]}},
                                result={"bob:INFO": "NOTFOUND"})
        self.assertEqual(self.connect(d).pap("bob", "pw").status_name, "PASS")
        self.assertEqual(self.connect(d).author("bob", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"])

    def test_truncated_entry_is_a_miss(self):
        """A cache file cut after a complete line is not an answer: the request goes to the backend."""
        d, stub, cache = self.start(users={"bob": {"password": "pw", "member": ["admins"],
                                                   "memberof": ["cn=staff,dc=example"]}})
        def author():
            return self.connect(d).author("bob", ["service=shell", "cmd="]).status_name
        self.assertEqual(author(), "PASS_ADD")
        (path,) = cache_entries(cache)
        with open(path, "rb") as f:
            data = f.read()
        self.assertGreater(data.count(b"\n"), 1, data)
        with open(path, "r+b") as f:
            f.truncate(data.index(b"\n") + 1)
        self.assertEqual(author(), "PASS_ADD")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "INFO"])

    def test_unknown_attribute_is_a_miss(self):
        """A line with an attribute number the cache does not write makes the file a miss."""
        d, stub, cache = self.start(users={"bob": {"password": "pw", "memberof": ["cn=staff,dc=example"]}})
        def author():
            return self.connect(d).author("bob", ["service=shell", "cmd="]).status_name
        self.assertEqual(author(), "PASS_ADD")
        (path,) = cache_entries(cache)
        # 56 is AV_A_ARRAYSIZE; 0 (AV_A_TYPE) is in range but not a cached attribute
        for attr in (b"56", b"57", b"99999999999999999999", b"0"):
            with self.subTest(attr=attr):
                with open(path, "wb") as f:
                    f.write(attr + b" bogus\nend\n")
                before = stub.count()
                self.assertEqual(author(), "PASS_ADD")
                self.assertEqual([e["type"] for e in stub.requests()[before:]], ["INFO"])


class TacinfoCacheUserTimeout(DaemonTestCase):
    """ "user cache timeout" of tacinfo_cache: after it, an INFO request for the user goes to the backend.

    INFO answers had no timeout, so the module gave the old groups of a
    user that the backend no longer knows.
    """

    CONFIG = None

    def start(self, option, age, modules=1, **scenario):
        """alice gets admins from the backend; then her cache file is age seconds old, and the backend no longer knows her.

        modules: the number of tacinfo_cache modules, all with the same directory.
        scenario: the stub scenario after that, if it is not "the backend no longer knows her".
        """
        cache = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
        self.addCleanup(shutil.rmtree, cache)
        d = self.start_daemon(modules * ('\tmavis module = tacinfo_cache {\n\t\tdirectory = "%s"\n\t\t%s\n\t}\n' % (cache, option))
                              + Stub.module(childs=(1, 1)) + BACKEND + SHELL_BY_GROUP)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "member": ["admins"]}})
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=15"]))
        (path,) = glob.glob(os.path.join(cache, "*", "*"))
        then = time.time() - age
        os.utime(path, (then, then))
        stub.set(**(scenario or {"users": {}}))
        return d, stub

    def author(self, d):
        with d.connect() as c:
            r = c.author("alice", ["service=shell", "cmd="])
        return r.status_name, r.args

    def test_expired_answer_goes_to_the_backend(self):
        d, stub = self.start("user cache timeout = 60", 90)
        self.assertEqual(self.author(d)[0], "FAIL")
        self.assertEqual([e["result"] for e in stub.requests()], ["ACK", "NOTFOUND"])

    def test_answer_within_the_timeout(self):
        d, stub = self.start("user cache timeout = 60", 30)
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual([e["result"] for e in stub.requests()], ["ACK"])

    def test_default_timeout_sends_an_old_answer_to_the_backend(self):
        """Without the setting the timeout is 120 s (manual): a file of 150 s is not an answer."""
        d, stub = self.start("", 150)
        self.assertEqual(self.author(d)[0], "FAIL")
        self.assertEqual([e["result"] for e in stub.requests()], ["ACK", "NOTFOUND"])

    def test_default_timeout_uses_a_younger_answer(self):
        d, stub = self.start("", 90)
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual([e["result"] for e in stub.requests()], ["ACK"])

    def test_none_keeps_the_answer_without_a_limit(self):
        """ "user cache timeout = none" is for a backend that cannot answer INFO requests (RADIUS, manual)."""
        d, stub = self.start("user cache timeout = none", 365 * 86400)
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual([e["result"] for e in stub.requests()], ["ACK"])

    def test_negative_timeout_is_a_parse_error(self):
        """A negative value would mean "never" for the other timeouts of the module, so it is not a form of "none"."""
        for value, code in (("-1", 78), ("0", 0), ("none", 0)):
            with self.subTest(value=value):
                body = '\tmavis module = tacinfo_cache { directory = "/tmp" user cache timeout = %s }\n' % value
                path = self.scratch_file("user-cache-timeout.cfg", config.render(body=body + Stub.module() + BACKEND + PERMIT))
                rc, out = parse_only(path)
                self.assertEqual(rc, code, out[-2000:])
                if code:
                    self.assertIn("user cache timeout must be 0 or more seconds, or none", out)


def with_syslog(test):
    """Run test in the namespace of syslog_outside(), with the Syslog of the test as an argument."""
    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    @functools.wraps(test)
    def run(self):
        if not syslog_outside(self):
            test(self, Syslog(self))
    return run


class TacinfoCacheNoInfoAnswer(DaemonTestCase):
    """tacinfo_cache warns when no module answers an INFO request that the user cache timeout sent to the backend.

    A backend that cannot answer INFO requests (RADIUS) needs "user cache timeout = none" (manual). The stub
    result DOWN gives the INFO request to the next module, as radmavis does.
    """

    CONFIG = None
    WARNING = b"tacinfo_cache: no INFO answer after the user cache timeout"
    start = TacinfoCacheUserTimeout.start
    author = TacinfoCacheUserTimeout.author

    def warnings(self, log):
        # a datagram after the reply: when the reader has it, it has all the messages of the worker before it
        marker = b"tactest marker %d" % len(log.messages)
        with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as s:
            s.sendto(marker, "/dev/log")
        deadline = time.monotonic() + 5
        while marker not in log.messages and time.monotonic() < deadline:
            time.sleep(0.02)
        self.assertIn(marker, log.messages)
        return sum(self.WARNING in m for m in log.messages)

    @with_syslog
    def test_warning_once_an_hour(self, log):
        """The first INFO request warns, the next one does not. The tests do not move the clock by an hour."""
        d, stub = self.start("user cache timeout = 60", 90, users={}, result={"INFO": "DOWN"})
        for _ in range(2):
            self.assertEqual(self.author(d)[0], "FAIL")
            self.assertEqual(self.warnings(log), 1, log.messages)
        self.assertEqual([e["result"] for e in stub.requests()], ["ACK", "DOWN", "DOWN"])

    @with_syslog
    def test_one_warning_for_two_modules(self, log):
        d, stub = self.start("user cache timeout = 60", 90, modules=2, users={}, result={"INFO": "DOWN"})
        self.assertEqual(self.author(d)[0], "FAIL")
        self.assertEqual(self.warnings(log), 1, log.messages)

    @with_syslog
    def test_entry_of_an_earlier_request(self, log):
        """The NOTFOUND answer of the expired INFO request keeps its entry; a later AUTH request that skips the module
        and gets no answer has another identity, and there is no warning. The AUTH session has the app_ctx of the INFO
        session only if the allocator gives it the same address (glibc does; ASan does not, then the test checks less)."""
        d, stub = self.start("user cache timeout = 60\n\t\tscript in { if ($$TACTYPE == AUTH) skip }", 90,
                             users={}, result={"AUTH": "DOWN"})
        with d.connect() as c:
            c.single_connect = True
            self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "FAIL")
            self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()][1:], [("INFO", "NOTFOUND"), ("AUTH", "DOWN")])
        self.assertEqual(self.warnings(log), 0, log.messages)

    @with_syslog
    def test_answer_of_the_backend(self, log):
        """The user is gone from the backend: the answer is NOTFOUND or a FAIL, and there is no warning."""
        for scenario, result in (({"users": {}}, "NOTFOUND"), ({"users": {}, "result": {"INFO": "NAK"}}, "NAK")):
            with self.subTest(result=result):
                d, stub = self.start("user cache timeout = 60", 90, **scenario)
                self.assertEqual(self.author(d)[0], "FAIL")
                self.assertEqual([e["result"] for e in stub.requests()], ["ACK", result])
                self.assertEqual(self.warnings(log), 0, log.messages)

    @with_syslog
    def test_no_timeout(self, log):
        """The INFO request did not go to the backend because of the user cache timeout: no warning."""
        for option, age in (("user cache timeout = 60", 30), ("user cache timeout = none", 365 * 86400)):
            with self.subTest(option=option):
                d, stub = self.start(option, age, users={}, result={"INFO": "DOWN"})
                self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=15"]))
                self.assertEqual([e["result"] for e in stub.requests()], ["ACK"])
                self.assertEqual(self.warnings(log), 0, log.messages)
        with self.subTest(option="no file"):
            cache = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
            self.addCleanup(shutil.rmtree, cache)
            d = self.start_daemon('\tmavis module = tacinfo_cache {\n\t\tdirectory = "%s"\n\t}\n' % cache
                                  + Stub.module(childs=(1, 1)) + BACKEND + SHELL_BY_GROUP)
            stub = Stub(d)
            stub.set(users={}, result={"INFO": "DOWN"})
            self.assertEqual(self.author(d)[0], "FAIL")
            self.assertEqual([e["result"] for e in stub.requests()], ["DOWN"])
            self.assertEqual(self.warnings(log), 0, log.messages)


PERMIT_ADMIN = """
	profile admin {
		script { if (service == shell) { set priv-lvl = 15 permit } }
	}
	ruleset {
		rule { script { profile = admin permit } }
	}
"""


class Cache(DaemonTestCase):
    """#69: authorization after authentication takes the user from the MAVIS cache."""

    CONFIG = None
    POLICY = Stub.module(childs=(1, 1)) + BACKEND + PERMIT_ADMIN

    def login_then_authorize(self, template):
        d = self.start_daemon(self.POLICY, template=template)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
            before = stub.count()
            r = c.author("alice", ["service=shell", "cmd="])
        self.assertEqual(r.status_name, "PASS_ADD", r)
        return stub.requests()[before:]

    def test_issue69_authorization_uses_the_cache_by_default(self):
        """#69: the default cache period (120 s) was lost, every authorization asked the backend again."""
        template = config.BASE.replace("\tmavis cache timeout = 0\n", "")
        self.assertNotEqual(template, config.BASE)
        self.assertEqual(self.login_then_authorize(template), [])

    def test_authorization_asks_the_backend_without_cache(self):
        """The control: with "mavis cache timeout = 0" (the harness default) authorization sends INFO."""
        self.assertEqual([e["type"] for e in self.login_then_authorize(config.BASE)], ["INFO"])


# argv[1]: "plain" for the framing of external, "mt" for external-mt; writes "<pid> <TACTYPE> <USER>" to argv[2] for each
# request and answers ACK. A CHPW gets no answer while the file <argv[2]>.hold exists.
RESTART_BACKEND = r"""
import os, struct, sys, time

def answer(lines):
    av = dict(line.split(b" ", 1) for line in lines if b" " in line)
    with open(sys.argv[2], "a") as f:
        f.write("%d %s %s\n" % (os.getpid(), av.get(b"49", b"").decode(), av.get(b"4", b"").decode()))
    while av.get(b"49") == b"CHPW" and os.path.exists(sys.argv[2] + ".hold"):
        time.sleep(0.05)
    av = {k: v for k, v in av.items() if k not in (b"8", b"50")}
    av[b"6"] = b"ACK"
    return b"".join(b"%s %s\n" % kv for kv in av.items())

def exact(n):
    buf = b""
    while len(buf) < n:
        part = os.read(0, n - len(buf))
        if not part:
            sys.exit(0)
        buf += part
    return buf

if sys.argv[1] == "mt":
    while True:
        magic, length, _ = struct.unpack("!III", exact(12))
        out = answer(exact(length).split(b"\n"))
        os.write(1, struct.pack("!III", magic, len(out), 0) + out)
else:
    lines = []
    for line in sys.stdin.buffer:
        if line == b"=\n":
            sys.stdout.buffer.write(answer(lines) + b"=0\n")
            sys.stdout.buffer.flush()
            lines = []
        else:
            lines.append(line.rstrip(b"\n"))
"""


class Stub2(Stub):
    """The stub of a second module of the same daemon, with its own scenario and journal."""

    def __init__(self, daemon):
        self.state_path = os.path.join(daemon.tmp, "stub2.json")
        self.log_path = os.path.join(daemon.tmp, "stub2.log")

    @staticmethod
    def module(childs=None, script="", setenv=None):
        files = {"TACTEST_STUB_STATE": '"$tmp/stub2.json"', "TACTEST_STUB_LOG": '"$tmp/stub2.log"'}
        return Stub.module(childs, script, dict(files, **(setenv or {})))


SHELL_PROFILES = """
	profile shell1 {
		script { if (service == shell) { set priv-lvl = 1 permit } }
	}
	profile shell15 {
		script { if (service == shell) { set priv-lvl = 15 permit } }
	}
"""


class CachedUserRealm(DaemonTestCase):
    """Each session realm keeps its own cached MAVIS users."""

    CONFIG = None
    LISTEN = {"lab": "realm = lab"}

    def policy(self, extra=""):
        return ("\tmavis cache timeout = 120\n" + extra + Stub.module(childs=(1, 1)) + BACKEND + SHELL_PROFILES + """
	group staff { }
	ruleset {
		rule { script { if (member == staff) { profile = shell1 permit } deny } }
	}
	realm lab {
""" + Stub2.module(childs=(1, 1)) + BACKEND + """
		group admins { }
		ruleset {
			rule { script { if (member == admins) { profile = shell15 permit } deny } }
		}
	}
""")

    def start(self, body, listen=None):
        d = self.start_daemon(body, listen=listen or self.LISTEN)
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw", "member": ["staff"]}})
        stub2.set(users={"alice": {"password": "bpw", "member": ["admins"]}})
        return d, stub, stub2

    def shell(self, d, listener=None):
        with d.connect(listener=listener) as c:
            r = c.author("alice", ["service=shell", "cmd="])
        return r.status_name, r.args

    def assert_parent_cache_unchanged(self, d, stub):
        before = stub.count()
        self.assertEqual(self.shell(d), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual(stub.requests()[before:], [])

    def test_child_module_answers_for_its_realm(self):
        d, stub, stub2 = self.start(self.policy())
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect(listener="lab") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "FAIL", "the password of module A logs in to lab")
        with d.connect(listener="lab") as c:
            self.assertEqual(c.pap("alice", "bpw").status_name, "PASS")
        self.assertEqual(self.shell(d, "lab"), ("PASS_ADD", ["priv-lvl=15"]))
        # the answer of B is cached in lab
        self.assertEqual([e["type"] for e in stub2.requests()], ["AUTH", "AUTH"])
        self.assert_parent_cache_unchanged(d, stub)

    def test_group_of_the_child_realm_in_a_fresh_answer(self):
        """With "mavis noauthcache" B answers each login; the answer was parsed in the parent, without the group admins."""
        d, stub, stub2 = self.start(self.policy("\tmavis noauthcache\n"))
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect(listener="lab") as c:
            self.assertEqual(c.pap("alice", "bpw").status_name, "PASS")
        self.assertEqual(self.shell(d, "lab"), ("PASS_ADD", ["priv-lvl=15"]))
        self.assert_parent_cache_unchanged(d, stub)

    def test_static_user_of_the_parent_in_a_child_realm_with_a_module(self):
        body = self.policy().replace("{ profile = shell15 permit } deny", "{ profile = shell15 permit } if (user == admin) permit deny") + """
	user admin {
		password pap = clear adminpw
	}
"""
        self.assertIn("if (user == admin)", body)
        d, stub, stub2 = self.start(body)
        with d.connect(listener="lab") as c:
            self.assertEqual(c.pap("admin", "adminpw").status_name, "PASS")
        self.assertEqual(stub2.requests(type="AUTH"), [])

    def test_inherited_module_returns_a_group_for_each_realm(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + SHELL_PROFILES + """
	group staff { }
	group operators { }
	ruleset {
		rule { script {
			if (member == staff) { profile = shell1 permit }
			if (member == operators) { profile = shell15 permit }
			deny
		} }
	}
	realm dev { }
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(realm_users={
            "default": {"alice": {"password": "apw", "member": ["staff"]}},
            "dev": {"alice": {"password": "apw", "member": ["operators"]}},
        })
        for listener, level in ((None, 1), ("dev", 15), (None, 1), ("dev", 15)):
            with d.connect(listener=listener) as c:
                self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
            self.assertEqual(self.shell(d, listener), ("PASS_ADD", ["priv-lvl=%d" % level]))
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("AUTH", "default"), ("AUTH", "dev")])

    def test_inherited_module_returns_a_group_defined_in_the_child(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + SHELL_PROFILES + """
	realm dev {
		group operators { }
		ruleset {
			rule { script { if (member == operators) { profile = shell15 permit } deny } }
		}
	}
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "member": ["operators"]}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        self.assertEqual(self.shell(d, "dev"), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("AUTH", "dev")])

    def test_parent_and_child_cache_their_own_logins(self):
        for order in ((None, "dev"), ("dev", None)):
            with self.subTest(order=order):
                d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "")
                for listener in order * 2:
                    with d.connect(listener=listener) as c:
                        self.assertEqual(c.pap("alice", "apw").status_name, "PASS", listener)
                self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                                 [("AUTH", listener or "default") for listener in order])

    def dev(self, top, dev_settings, users=None):
        """The default realm with module A and the settings top; realm "dev" without a module, with dev_settings."""
        shell = SHELL_PROFILES + "\truleset {\n\t\trule { script { profile = shell1 permit } }\n\t}\n"
        d = self.start_daemon(top + Stub.module(childs=(1, 1)) + shell + "\trealm dev {\n" + dev_settings + "\t}\n",
                              listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users=users or {"alice": {"password": "apw"}})
        return d, stub

    def test_realm_without_a_module_takes_mavis_users_that_its_parent_does_not(self):
        """Only "dev" takes users from module A; the answer was parsed with the settings of the parent, and the worker crashed."""
        d, stub = self.dev("\tmavis cache timeout = 120\n", BACKEND)
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "FAIL", "the parent takes no MAVIS users")

    def test_realm_without_a_module_with_mavis_noauthcache(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "\t\tmavis noauthcache\n")
        for listener in (None, "dev", None, "dev"):
            with d.connect(listener=listener) as c:
                self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                         [("AUTH", "default"), ("AUTH", "dev"), ("AUTH", "dev")])

    def test_realm_without_a_module_without_a_cache(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "\t\tmavis cache timeout = 0\n")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
            before = stub.count()
            self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        self.assertEqual([e["type"] for e in stub.requests()[before:]], ["INFO"])
        # the parent caches its own answers
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
            before = stub.count()
            self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        self.assertEqual(stub.requests()[before:], [])

    def test_realm_without_a_module_with_its_own_pap_backend(self):
        """Only "dev" sends PAP to MAVIS; a user made with the settings of the parent has no MAVIS PAP password."""
        top = "\tmavis cache timeout = 120\n\tuser backend = mavis\n\tlogin backend = mavis\n"
        d, stub = self.dev(top, "\t\tpap backend = mavis\n")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")

    def test_inherited_module_ignores_the_parent_cached_fallback_user(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "",
                           users={"alice": {"password": "apw", "profile": "{ fallback-only }"}})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "apw").status_name, "FAIL")
        self.assertEqual(stub.count(type="AUTH"), 1)
        for result, status in (("ERROR", "ERROR"), ("ACK", "PASS")):
            with self.subTest(result=result):
                stub.set(users={"alice": {"password": "bpw"}}, result={"alice:AUTH": result})
                with d.connect(listener="dev") as c:
                    self.assertEqual(c.pap("alice", "bpw").status_name, status)
                answer = stub.requests()[-1]
                self.assertEqual((answer["type"], answer["realm"], answer["result"]), ("AUTH", "dev", result))

    def test_child_user_preserves_backend_error_with_a_parent_fallback_user(self):
        d, stub = self.dev(BACKEND + """
	user alice { fallback-only password pap = clear localpw }
""", """
		user alice { password pap = mavis }
""")
        stub.set(result={"AUTH": "ERROR"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "ERROR")
        self.assertEqual([(e["type"], e["realm"], e["result"]) for e in stub.requests()],
                         [("AUTH", "dev", "ERROR")])

    def test_child_cache_expires_before_parent_cache(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "\t\tmavis cache timeout = 11\n")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "new"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "new").status_name, "PASS")
        for listener, password in ((None, "apw"), ("dev", "new")):
            with d.connect(listener=listener) as c:
                self.assertEqual(c.pap("alice", password).status_name, "PASS")
        self.assertEqual(stub.count(), 2)
        time.sleep(12)
        stub.set(users={"alice": {"password": "newer"}})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "newer").status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                         [("AUTH", "default"), ("AUTH", "dev"), ("AUTH", "dev")])

    def test_challenge_response_is_not_cached_in_a_realm_without_a_module(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "\t\tlogin backend = mavis chalresp\n",
                           users={"alice": {"password": "apw", "challenge": "otp 1"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "new", "challenge": "otp 2"}})
        with d.connect(listener="dev") as c:
            s = c.session()
            prompt = s.start(user="alice", authen_type=tacacs.AUTHEN_TYPE_ASCII)
            self.assertEqual(prompt.status_name, "GETPASS")
            self.assertIn("otp 2", prompt.server_msg)
            self.assertEqual(s.cont("new").status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                         [("AUTH", "default"), ("CHAL", "dev"), ("AUTH", "dev"), ("CHAL", "dev"), ("AUTH", "dev")])

    def test_challenge_response_is_not_cached_after_a_retry(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n\tpassword max-attempts = 2\n" + BACKEND,
                           "\t\tlogin backend = mavis chalresp\n",
                           users={"alice": {"password": "apw", "challenge": "otp 1"}})
        with d.connect(listener="dev") as c:
            s = c.session()
            prompt = s.start(user="alice")
            self.assertEqual(prompt.status_name, "GETPASS")
            self.assertIn("otp 1", prompt.server_msg)
            self.assertEqual(s.cont("wrong").status_name, "GETPASS")
            self.assertEqual(s.cont("apw").status_name, "PASS")

        stub.set(users={"alice": {"password": "new", "challenge": "otp 2"}})
        with d.connect(listener="dev") as c:
            s = c.session()
            prompt = s.start(user="alice")
            self.assertEqual(prompt.status_name, "GETPASS")
            self.assertIn("otp 2", prompt.server_msg)
            self.assertEqual(s.cont("new").status_name, "PASS")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("CHAL", "ACK"), ("AUTH", "NAK"), ("AUTH", "ACK"), ("CHAL", "ACK"), ("AUTH", "ACK")])

    def test_mapped_pap_in_a_challenge_realm_does_not_cache_the_login_password(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, """
		login backend = mavis chalresp
		device mapped-pap {
			address = 127.0.0.1
			key = tactest
			pap password mapping = login
		}
""", users={"alice": {"password": "used"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "used").status_name, "PASS")

        stub.set(users={"alice": {"password": "fresh", "challenge": "next response"}})
        with d.connect(listener="dev") as c:
            s = c.session()
            prompt = s.start(user="alice")
            self.assertEqual(prompt.status_name, "GETPASS")
            self.assertIn("next response", prompt.server_msg)
            self.assertEqual(s.cont("used").status_name, "FAIL")
        self.assertEqual([(e["type"], e["realm"], e["result"]) for e in stub.requests()],
                         [("AUTH", "dev", "ACK"), ("CHAL", "dev", "ACK"), ("AUTH", "dev", "NAK")])

        stub.set(users={"bob": {"password": "reusable"}})
        for _ in range(2):
            with d.connect(listener="dev") as c:
                self.assertEqual(c.ascii_login("bob", "reusable").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests(user="bob")], ["CHAL", "AUTH"])

    @unittest.skipUnless("openssl" in features(), "type 6 needs a build with OpenSSL")
    def test_type6_key_of_a_realm_without_a_module(self):
        """The answer of the module is parsed with the type6-key of "dev", not with the key of the parent."""
        d, stub = self.dev("\tmavis cache timeout = 120\n\ttype6-key = other\n" + BACKEND, "\t\ttype6-key = demo\n",
                           users={"alice": {"password": "apw", "profile": "{ enable 15 = 6 '%s' }" % ENABLEPW_6}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.enable("enablepw", user="alice").status_name, "PASS")

    @unittest.skipUnless("openssl" in features(), "tacng-crypt needs a build with OpenSSL")
    def test_tacng_key_of_a_realm_without_a_module(self):
        # "enablepw", encrypted with the tacng-key "demo"
        enable = r"$tacng$2$ZlhmcuG7JjrFmmhKtykNtQ37K6NOnoxs25AKhJUQUfhpFD8zvaa0VmXdf8j4I7IRMWQw5g=="
        d, stub = self.dev("\tmavis cache timeout = 120\n\ttacng-key = other\n" + BACKEND, "\t\ttacng-key = demo\n",
                           users={"alice": {"password": "apw", "profile": "{ enable 15 = tacng '%s' }" % enable}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.enable("enablepw", user="alice").status_name, "PASS")

    def test_password_change_requirement_expires_the_child_cache(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "\t\tmavis cache timeout = 60\n")
        for listener in (None, "dev"):
            with d.connect(listener=listener) as c:
                self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "apw", "mustchange": True}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "FAIL")
        stub.set(users={"alice": {"password": "new"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        before = stub.count()
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        self.assertEqual(stub.count(), before + 1)

    def test_password_change_updates_the_child_cache_and_expires_the_parent(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d, stub = self.dev("\tmavis cache timeout = 120\n" + backend, "")
        stub.set(users={"alice": {"password": "apw", "new_password": "new"}})
        for listener in (None, "dev"):
            with d.connect(listener=listener) as c:
                self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "PASS")
        stub.set(users={"alice": {"password": "new"}})
        for listener, password, status in ((None, "apw", "FAIL"), (None, "new", "PASS"), ("dev", "new", "PASS")):
            with d.connect(listener=listener) as c:
                self.assertEqual(c.ascii_login("alice", password).status_name, status)
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                         [("AUTH", "default"), ("AUTH", "dev"), ("CHPW", "dev"), ("AUTH", "default"), ("AUTH", "default")])

    def test_password_change_requirement_for_a_static_user_of_the_child(self):
        """A password change requirement for a static user leaves the parent cache intact."""
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "\t\tuser alice {\n\t\t\tpassword pap = mavis\n\t\t}\n")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "apw", "mustchange": True}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "FAIL")
        before = stub.count(type="AUTH")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        self.assertEqual(stub.count(type="AUTH"), before)

    def test_pap_prefetch_in_a_realm_without_a_module(self):
        """Only "dev" has "pap backend = mavis prefetch"; its INFO answer must not give the parent a PAP password."""
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "\t\tpap backend = mavis prefetch\n",
                           users={"alice": {"password": "apw", "profile": "{ password pap = clear apw }"}})
        stub.set(users={"alice": {"password": "apw", "profile": "{ password pap = clear apw }"}}, result={"alice:AUTH": "NAK"})
        for _ in range(2):
            with d.connect(listener="dev") as c:
                self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "FAIL")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                         [("INFO", "dev"), ("AUTH", "default")])

    def test_prefetch_requires_password_change_again_after_abort(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n" + BACKEND, "\t\tlogin backend = mavis prefetch\n",
                           users={"alice": {"profile": "{ password login = clear old }", "mustchange": True}})
        for _ in range(2):
            with d.connect(listener="dev") as c:
                s = c.session()
                self.assertEqual(s.start(user="alice").status_name, "GETPASS")
                self.assertEqual(s.cont("old").status_name, "GETDATA")
                s.cont(abort=True)
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("INFO", "dev"), ("INFO", "dev")])

    def prefetched_password_after_cache_change(self, service, event):
        """The INFO user of a "dev" session leaves the cache while the session waits for the password."""
        cache = 11 if event == "expiry" else 120
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d, stub = self.dev("\tmavis cache timeout = 120\n" + backend,
                           "\t\tmavis cache timeout = %d\n\t\tlogin backend = mavis prefetch\n" % cache,
                           users={"alice": {"password": "apw", "new_password": "new", "profile": "{ enable = login }"}})
        with d.connect(listener="dev", timeout=30.0) as c:
            s = c.session()
            if service == "enable":
                first = s.start(user="alice", service=tacacs.AUTHEN_SVC_ENABLE, priv_lvl=15)
            else:
                first = s.start(user="alice")
            self.assertEqual(first.status_name, "GETPASS")
            if event == "chpw":
                # the change in the default realm fails: the password of alice stays valid
                with d.connect() as other:
                    self.assertEqual(other.ascii_login("alice", "", data=["wrong", "new", "new"]).status_name, "FAIL")
            else:
                time.sleep(cache + 1.5)
            self.assertEqual(s.cont("apw").status_name, "PASS")
        expected = [("INFO", "dev")] + ([("CHPW", "default")] if event == "chpw" else []) + [("INFO", "dev"), ("AUTH", "dev")]
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], expected)

    def test_prefetched_login_asks_for_info_again_after_a_change_in_another_realm(self):
        self.prefetched_password_after_cache_change("login", "chpw")

    def test_prefetched_enable_login_asks_for_info_again_after_a_change_in_another_realm(self):
        self.prefetched_password_after_cache_change("enable", "chpw")

    def test_prefetched_login_asks_for_info_again_after_the_cache_period_ends(self):
        self.prefetched_password_after_cache_change("login", "expiry")

    def test_prefetched_local_password_is_changed_by_the_backend(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == CHPW) {
				set $$TACPROFILE = "{ password login = clear new }"
				unset $$PASSWORD_MUSTCHANGE
			}
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT + """
	realm dev { login backend = mavis prefetch }
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "old", "new_password": "new", "mustchange": True,
                                  "profile": "{ password login = clear old }"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "old", data=["new", "new"]).status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "old").status_name, "FAIL")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()][:2], [("INFO", "dev"), ("CHPW", "dev")])
        self.assertTrue(stub.requests(type="CHPW")[0]["new_password"])

    def test_mandatory_password_change_requires_backend_confirmation(self):
        d, stub = self.dev(BACKEND, "\t\tlogin backend = mavis prefetch\n")
        stub.set(users={"alice": {"profile": "{ password login = clear old }", "mustchange": True}},
                 result={"CHPW": "NOTFOUND"})
        with d.connect(listener="dev") as c:
            reply = c.ascii_login("alice", "old", data=["old", "old"])
            self.assertEqual(reply.status_name, "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("INFO", "ACK"), ("CHPW", "NOTFOUND")])

    def test_delayed_login_preserves_the_changed_password_in_the_cache(self):
        body = Stub.module(childs=(2, 2)) + BACKEND + PERMIT + """
	mavis cache timeout = 120
	realm dev { login backend = mavis chpass }
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        users = {"alice": {"password": "old", "new_password": "new"}}
        stub.set(users=users, hold=1)
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            s.send(tacacs.Packet.authen_continue("old"))
            deadline = time.monotonic() + 5
            while not stub.count() and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK")])
            stub.set(users=users)
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "", data=["old", "new", "new"]).status_name, "PASS")
            stub.set(users={"alice": {"password": "new"}})
            stub.release(1)
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("AUTH", "dev"), ("CHPW", "dev")])

    def test_expired_fallback_profile_does_not_discard_auth_reply(self):
        body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	realm dev {
		login backend = mavis prefetch
		mavis cache timeout = 11
	}
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"}, top="cleanup interval = 120\n")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "old", "mustchange": True}})
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            stub.set(users={"alice": {"password": "old", "profile": "{ fallback-only }"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.pap("alice", "old").status_name, "FAIL")
            time.sleep(12)
            stub.set(users={"alice": {"password": "old"}})
            self.assertEqual(s.cont("old").status_name, "GETDATA")
            s.cont(abort=True)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("INFO", "ACK"), ("AUTH", "ACK"), ("AUTH", "ACK")])

    def test_mfa_reply_can_require_a_password_change(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE != MFA) {
				unset $$PASSWORD_MUSTCHANGE
			}
		}
""")
        body = module + BACKEND + PERMIT + """
	mavis mfa = yes
	realm dev { mavis noauthcache }
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        for mustchange, status in ((False, "PASS"), (True, "FAIL")):
            with self.subTest(mustchange=mustchange):
                stub.set(users={"alice": {"password": "apw", "mustchange": mustchange}}, result={"MFA": "ACK"})
                with d.connect(listener="dev") as c:
                    self.assertEqual(c.ascii_login("alice", "apw").status_name, status)
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("AUTH", "dev"), ("MFA", "dev")] * 2)

    def test_inherited_static_user_asks_for_challenge_in_each_realm(self):
        body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	login backend = mavis chalresp
	user alice { password login = mavis }
	realm dev { login backend = mavis chalresp }
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(realm_users={"default": {"alice": {"password": "apw"}},
                              "dev": {"alice": {"password": "bpw", "challenge": "next response"}}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        with d.connect(listener="dev") as c:
            s = c.session()
            prompt = s.start(user="alice")
            self.assertEqual(prompt.status_name, "GETPASS")
            self.assertIn("next response", prompt.server_msg)
            self.assertEqual(s.cont("bpw").status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                         [("CHAL", "default"), ("AUTH", "default"), ("CHAL", "dev"), ("AUTH", "dev")])

    def test_inherited_static_user_can_change_password_after_child_oneshot_login(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == AUTH && $$REALM == dev) {
				set $$PASSWORD_ONESHOT = 1
			}
		}
""")
        body = module + BACKEND + PERMIT + """
	login backend = mavis chpass
	user alice { password login = mavis }
	realm dev { }
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "old", "new_password": "new"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "", data=["old", "new", "new"]).status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("AUTH", "dev"), ("CHPW", "default")])

    def test_pap_reply_does_not_change_the_sibling_login_password_mapping(self):
        body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	mavis cache timeout = 120
	realm dev { }
	realm local {
		user alice { password login = clear localpw password pap = login }
	}
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev", "local": "realm = local"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ password login = mavis password pap = login }"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect(listener="local") as c:
            self.assertEqual(c.pap("alice", "localpw").status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("AUTH", "dev")])

    def test_aborted_challenge_without_prefetch_leaves_authorization_to_info(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == CHAL) {
				unset $$TACMEMBER
			}
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + SHELL_PROFILES + """
	realm dev {
		login backend = mavis chalresp
		group operators { }
		ruleset {
			rule { script { if (member == operators) { profile = shell15 permit } deny } }
		}
	}
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"member": ["operators"], "challenge": "next response"}})
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertIn("next response", s.start(user="alice").server_msg)
            s.cont(abort=True)
        self.assertEqual(self.shell(d, "dev"), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual([e["type"] for e in stub.requests()], ["CHAL", "INFO"])

    def test_mandatory_challenge_evicts_a_cache_filled_during_prefetch_login(self):
        body = Stub.module(childs=(2, 2)) + BACKEND + SHELL_PROFILES + """
	mavis cache timeout = 120
	realm dev {
		login backend = mavis prefetch chalresp
		ruleset { rule { script { profile = shell1 permit } } }
	}
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"mustchange": True, "challenge": "next response"}}, hold=2)
        with d.connect(listener="dev") as c:
            s = c.session()
            s.send(tacacs.Packet.authen_start(user="alice"))
            deadline = time.monotonic() + 5
            while not stub.count(type="CHAL") and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "CHAL"])
            stub.set(users={"alice": {"password": "apw"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.pap("alice", "apw").status_name, "PASS")
            stub.release(2)
            self.assertIn("next response", tacacs.AuthenReply(s.recv()).server_msg)
            s.cont(abort=True)
        self.assertEqual(self.shell(d, "dev"), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "CHAL", "AUTH", "INFO"])

    def test_mandatory_challenge_keeps_the_cached_info_user(self):
        """A must-change CHAL answer keeps the INFO user; the profile of the CHAL answer does not apply."""
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == INFO) {
				unset $$PASSWORD_MUSTCHANGE
			}
			if ($$TACTYPE == CHAL) {
				set $$TACPROFILE = "{ password login = deny }"
			}
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + SHELL_PROFILES + """
	realm dev {
		login backend = mavis prefetch chalresp
		ruleset { rule { script { profile = shell15 permit } } }
	}
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "mustchange": True, "challenge": "next response"}})
        with d.connect(listener="dev") as c:
            s = c.session()
            prompt = s.start(user="alice")
            self.assertEqual(prompt.status_name, "GETPASS")
            self.assertIn("next response", prompt.server_msg)
            self.assertEqual(s.cont("apw").status_name, "GETDATA")
            s.cont(abort=True)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "CHAL", "AUTH"])

    def test_aborted_challenge_does_not_cache_a_profile_without_groups(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == CHAL) {
				unset $$TACMEMBER
			}
			if ($$TACTYPE != INFO) {
				unset $$PASSWORD_MUSTCHANGE
			}
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + SHELL_PROFILES + """
	realm dev {
		login backend = mavis prefetch chalresp
		group operators { }
		ruleset {
			rule { script { if (member == operators) { profile = shell15 permit } deny } }
		}
	}
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "member": ["operators"], "mustchange": True,
                                  "challenge": "next response"}})
        with d.connect(listener="dev") as c:
            s = c.session()
            prompt = s.start(user="alice")
            self.assertEqual(prompt.status_name, "GETPASS")
            self.assertIn("next response", prompt.server_msg)
            s.cont(abort=True)

        self.assertEqual(self.shell(d, "dev"), ("PASS_ADD", ["priv-lvl=15"]))
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertIn("next response", s.start(user="alice").server_msg)
            self.assertEqual(s.cont("apw").status_name, "GETDATA")
            s.cont(abort=True)
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                         [("INFO", "dev"), ("CHAL", "dev"), ("INFO", "dev"),
                          ("INFO", "dev"), ("CHAL", "dev"), ("AUTH", "dev")])

    def test_challenge_profile_denies_the_login_without_caching(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == AUTH) {
				unset $$TACPROFILE
			}
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + SHELL_PROFILES + """
	realm dev {
		login backend = mavis chalresp
		ruleset { rule { script { profile = shell15 permit } } }
	}
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ password login = deny }",
                                  "challenge": "next response"}})
        for _ in range(2):
            with d.connect(listener="dev") as c:
                s = c.session()
                self.assertEqual(s.start(user="alice").status_name, "GETPASS")
                self.assertEqual(s.cont("apw").status_name, "FAIL")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("CHAL", "dev"), ("CHAL", "dev")])

    def test_inherited_chap_prefetch_requires_password_change_for_a_local_password(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n\tchap backend = mavis\n", "")
        profile = "{ password chap = clear apw }"
        stub.set(users={"alice": {"profile": profile, "mustchange": True}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.chap("alice", "apw").status_name, "FAIL")

        stub.set(users={"alice": {"profile": profile}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.chap("alice", "apw").status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("INFO", "dev"), ("INFO", "dev")])

    def test_inherited_chap_checks_child_rules_and_account_validity(self):
        top = "\tmavis cache timeout = 120\n\tchap backend = mavis\n"
        for child, profile in (("\t\truleset { rule { script { deny } } }\n", "{ }"),
                               ("", "{ valid until = 2001-01-01 }")):
            with self.subTest(child=child, profile=profile):
                d, stub = self.dev(top, child)
                stub.set(realm_users={"default": {"alice": {"password": "apw"}},
                                      "dev": {"alice": {"password": "apw", "profile": profile}}})
                with d.connect() as c:
                    self.assertEqual(c.chap("alice", "apw").status_name, "PASS")
                with d.connect(listener="dev") as c:
                    self.assertEqual(c.chap("alice", "apw").status_name, "FAIL")
                self.assertEqual([(e["type"], e["realm"], e["result"]) for e in stub.requests()],
                                 [("INFO", "default", "ACK"), ("CHAP", "default", "ACK"),
                                  ("INFO", "dev", "ACK"), ("CHAP", "dev", "ACK")])

    def test_inherited_chap_backend_errors_fail(self):
        """A CHAP or MS-CHAP backend error gives FAIL, also with "authentication fallback = permit"."""
        backends = [("chap", "chap", "CHAP")]
        if "crypto" in features():
            backends.append(("ms-chap", "mschap", "MSCH"))
        for backend, method, auth_request in backends:
            for request in ("INFO", auth_request):
                for fallback in ("", "\tauthentication fallback = permit\n"):
                    with self.subTest(backend=backend, request=request, fallback=bool(fallback)):
                        d, stub = self.dev(f"\t{backend} backend = mavis\n" + fallback, "")
                        stub.set(users={"alice": {"password": "apw"}}, result={request: "ERROR"})
                        with d.connect(listener="dev") as c:
                            self.assertEqual(getattr(c, method)("alice", "apw").status_name, "FAIL")
                        self.assertEqual([(e["realm"], e["result"]) for e in stub.requests(type=request)], [("dev", "ERROR")])

    @needs_loopback_net
    def test_radius_chap_backend_error_ignores_authentication_fallback(self):
        from tactest import radius
        import hashlib

        def chap():
            challenge = os.urandom(16)
            req = radius.Packet(radius.ACCESS_REQUEST)
            req.attributes = [(radius.USER_NAME, b"alice"), (3, b"\x01" + hashlib.md5(b"\x01apw" + challenge).digest()),
                              (60, challenge)]
            return req

        backends = [("chap", "CHAP", chap)]
        if "crypto" in features():
            backends.append(("ms-chap", "MSCH", lambda: mschapv2_request("alice", "apw")))
        for backend, auth_request, request_packet in backends:
            body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + f"""
\tinclude = "{DICTIONARY}"
\tauthentication fallback = permit
\t{backend} backend = mavis
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
\trealm dev {{ }}
"""
            d = self.start_daemon(body, listen={"radius": "realm = dev protocol = UDP"})
            stub = Stub(d)
            for request in ("INFO", auth_request):
                with self.subTest(backend=backend, request=request):
                    stub.set(users={"alice": {"password": "apw"}}, result={request: "ERROR"})
                    with d.radius(SECRET, listener="radius", source=NAS) as client:
                        reply = client.exchange(request_packet(), message_authenticator=True)
                    self.assertEqual(reply.code, 52, reply)
                    self.assertEqual(reply.get(101), [struct.pack("!I", 506)])
                    self.assertIs(reply.message_authenticator, True)

    def test_password_change_with_noauthcache_rejects_a_conflicting_profile(self):
        """A CHPW answer whose profile has another login password does not log in with that password."""
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == CHPW) {
				set $$TACPROFILE = "{ password login = clear other }"
			}
		}
""")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n\tmavis noauthcache\n" + module + backend + PERMIT + "\trealm dev { }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "new_password": "new"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
        self.assertEqual([e["result"] for e in stub.requests(type="CHPW")], ["ACK"])
        stub.set(users={"alice": {"password": "new"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "other").status_name, "FAIL")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["CHPW", "AUTH", "AUTH"])

    def test_chap_rejects_an_empty_challenge_for_a_local_password(self):
        d, _ = self.dev("\tuser alice { password chap = clear apw }\n", "")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.chap("alice", "apw", challenge=b"test challenge").status_name, "PASS")
            self.assertEqual(c.chap("alice", "apw", challenge=b"").status_name, "FAIL")

    def test_inherited_chap_prefetch_in_the_child_realm(self):
        d, stub = self.dev("\tmavis cache timeout = 120\n\tchap backend = mavis\n", "")
        for listener in (None, "dev", "dev", None):
            with d.connect(listener=listener) as c:
                self.assertEqual(c.chap("alice", "apw").status_name, "PASS", listener)
        with d.connect(listener="dev") as c:
            self.assertEqual(c.chap("alice", "wrong").status_name, "FAIL")
        self.assertEqual([(e["type"], e["realm"], e["result"]) for e in stub.requests()],
                         [("INFO", "default", "ACK"), ("CHAP", "default", "ACK"),
                          ("INFO", "dev", "ACK"), ("CHAP", "dev", "ACK"), ("CHAP", "dev", "ACK"),
                          ("CHAP", "default", "ACK"), ("CHAP", "dev", "NAK")])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_reply_profile_keeps_the_info_groups(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == MSCH) {
				set $$TACPROFILE = "{ }"
				unset $$TACMEMBER
			}
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + "\tms-chap backend = mavis prefetch\n"
        body += "\trealm dev { mavis cache timeout = 0 ms-chap backend = mavis prefetch }\n"
        body += "\tgroup blocked { }\n\truleset { rule { script { if (member == blocked) { deny } permit } } }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "member": ["blocked"]},
                        "carol": {"password": "cpw", "profile": "{ member = blocked }"},
                        "bob": {"password": "bpw"}}, result={"MSCH": "ACK"})
        for listener in ("dev", None):
            for user, status in (("bob", "PASS"), ("alice", "FAIL"), ("carol", "FAIL")):
                with self.subTest(listener=listener, user=user), d.connect(listener=listener) as c:
                    self.assertEqual(c.mschap(user, "pw").status_name, status)
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()],
                         [(t, u) for u in ("bob", "alice", "carol") for t in ("INFO", "MSCH")] * 2)

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_reply_profile_keeps_a_newer_cached_login(self):
        from concurrent.futures import ThreadPoolExecutor

        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + backend + PERMIT
        body += "\tms-chap backend = mavis prefetch\n"
        d = self.start_daemon(body)
        stub = Stub(d)
        user = {"password": "apw", "new_password": "new", "profile": "{ valid until = 2099-01-01 }"}
        stub.set(users={"alice": user}, result={"MSCH": "ACK"}, hold=1)
        with d.connect(timeout=30.0) as c, ThreadPoolExecutor(max_workers=1) as pool:
            pending = pool.submit(c.mschap, "alice", "apw")
            self.wait_for_requests(stub, 1)
            stub.set(users={"alice": user}, result={"MSCH": "ACK"})
            # the password change makes the pending INFO reply stale
            with d.connect() as other:
                self.assertEqual(other.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "PASS")
            stub.release(1)
            self.assertEqual(pending.result().status_name, "PASS")
        # the MSCH reply profile keeps the cache entry of the password change
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("INFO", "ACK"), ("CHPW", "ACK"), ("MSCH", "ACK")])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_uncached_mschap_checks_account_expiry_in_the_auth_reply(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == MSCH) {
				set $$TACPROFILE = "{ valid until = 2001-01-01 }"
			}
		}
""")
        body = module + BACKEND + PERMIT + "\tms-chap backend = mavis prefetch\n\trealm dev { mavis cache timeout = 0 ms-chap backend = mavis prefetch }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("INFO", "ACK"), ("MSCH", "ACK")])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_uncached_mschap_keeps_info_expiry_for_a_reply_without_profile(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == MSCH) {
				unset $$TACPROFILE
			}
		}
""")
        body = module + BACKEND + PERMIT + "\tms-chap backend = mavis prefetch\n\trealm dev { mavis cache timeout = 0 ms-chap backend = mavis prefetch }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ valid until = 2001-01-01 }"},
                        "bob": {"password": "bpw", "profile": "{ }"}}, result={"MSCH": "ACK"})
        for user, status in (("bob", "PASS"), ("alice", "FAIL")):
            with d.connect(listener="dev") as c:
                self.assertEqual(c.mschap(user, "pw").status_name, status, user)
        self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub.requests()],
                         [("INFO", "bob", "ACK"), ("MSCH", "bob", "ACK"), ("INFO", "alice", "ACK"), ("MSCH", "alice", "ACK")])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_keeps_info_expiry_for_a_reply_profile_without_dates(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == MSCH) {
				set $$TACPROFILE = "{ }"
			}
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT + "\tms-chap backend = mavis prefetch\n"
        body += "\trealm dev { mavis cache timeout = 0 ms-chap backend = mavis prefetch }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ valid until = 2001-01-01 }"},
                        "bob": {"password": "bpw", "profile": "{ valid until = 2099-01-01 }"}}, result={"MSCH": "ACK"})
        for listener in ("dev", None):
            for user, status in (("bob", "PASS"), ("alice", "FAIL")):
                with self.subTest(listener=listener, user=user), d.connect(listener=listener) as c:
                    self.assertEqual(c.mschap(user, "pw").status_name, status)
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()],
                         [("INFO", "bob"), ("MSCH", "bob"), ("INFO", "alice"), ("MSCH", "alice")] * 2)

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_cached_mschap_checks_account_expiry_in_the_auth_reply(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == MSCH) {
				set $$TACPROFILE = "{ valid until = 2001-01-01 }"
			}
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT
        body += "\tms-chap backend = mavis prefetch\n"
        body += "\trealm dev { mavis cache timeout = 60 ms-chap backend = mavis prefetch }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("INFO", "ACK"), ("MSCH", "ACK")])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_reply_profile_keeps_the_cached_login(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 ms-chap backend = mavis prefetch }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ valid until = 2099-01-01 }"}}, result={"MSCH": "ACK"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "apw", "profile": "{ valid until = not-a-date }"}}, result={"MSCH": "ACK"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("AUTH", "ACK"), ("MSCH", "ACK"), ("MSCH", "ACK")])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_cached_mschap_rejects_an_unknown_script_variable_without_worker_exit(self):
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n"
        d = self.start_daemon(body + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            workers = dict(d.workers())
            profile = "{ profile { script { set \"${unknown_variable}\" = value permit } } }"
            stub.set(users={"alice": {"password": "apw", "profile": profile}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
            profile = "{ profile { script { set \"${service}\" = value permit } } }"
            stub.set(users={"alice": {"password": "apw", "profile": profile}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            self.assertEqual(dict(d.workers()), workers)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "MSCH", "MSCH", "MSCH"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_cached_mschap_keeps_an_include_in_an_attribute_name_as_text(self):
        """The name is one string on the first parser: the include in it is text, and the file is not read."""
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n"
        d = self.start_daemon(body + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        included = os.path.join(d.tmp, "invalid.cfg")
        with open(included, "w") as f:
            f.write('"')
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            workers = dict(d.workers())
            name = json.dumps('role" include ' + included + ' #')
            profile = "{ profile { script { set " + name + " = value permit } } }"
            stub.set(users={"alice": {"password": "apw", "profile": profile}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            self.assertEqual(dict(d.workers()), workers)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "MSCH", "MSCH", "MSCH"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_cached_mschap_accepts_an_empty_script_block_before_an_action(self):
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n"
        d = self.start_daemon(body + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            workers = dict(d.workers())
            profile = "{ profile { script { { } permit } } }"
            stub.set(users={"alice": {"password": "apw", "profile": profile}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            self.assertEqual(dict(d.workers()), workers)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "MSCH", "MSCH", "MSCH"])

    def test_script_attribute_name_keeps_inline_escape_processing(self):
        body = r"""
        user alice { password login = clear apw }
        profile attrs { script { set "vendor\055role" = admin permit } }
        ruleset { rule { script { profile = attrs permit } } }
"""
        d = self.start_daemon(body)
        with d.connect() as c:
            reply = c.author("alice", ["service=shell", "cmd="])
        self.assertEqual(reply.status_name, "PASS_ADD")
        self.assertIn("vendor-role=admin", reply.args)

    def test_long_authorization_script_returns_all_attributes(self):
        actions = " ".join("set attr%d = value" % i for i in range(192))
        body = "user alice { password login = clear apw }\n"
        body += "profile attrs { script { " + actions + " permit } }\n"
        body += "ruleset { rule { script { profile = attrs permit } } }\n"
        stack = resource.getrlimit(resource.RLIMIT_STACK)
        limit = 8 * 1024 * 1024
        if stack[1] != resource.RLIM_INFINITY:
            limit = min(limit, stack[1])
        try:
            resource.setrlimit(resource.RLIMIT_STACK, (limit, stack[1]))
            d = self.start_daemon(body)
        finally:
            resource.setrlimit(resource.RLIMIT_STACK, stack)
        with d.connect() as c:
            reply = c.author("alice", ["service=shell", "cmd="])
        self.assertEqual(reply.status_name, "PASS_ADD")
        self.assertEqual(reply.args, ["attr%d=value" % i for i in range(192)])

    def test_password_change_cannot_replace_a_login_denial(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d, stub = self.dev("\tmavis cache timeout = 120\n" + backend, "\t\tmavis cache timeout = 60\n")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "apw", "new_password": "new",
                                  "profile": "{ password login = deny }"}})
        with d.connect(listener="dev") as c:
            change = c.ascii_login("alice", "", data=["apw", "new", "new"])
        stub.set(users={"alice": {"password": "new", "profile": "{ password login = deny }"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "FAIL")
        self.assertEqual(change.status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "CHPW", "AUTH"])

    def wait_for_requests(self, stub, count):
        deadline = time.monotonic() + 5
        while stub.count() < count and time.monotonic() < deadline:
            time.sleep(0.02)
        self.assertEqual(stub.count(), count, stub.requests())

    def end_connection(self, d, c):
        """Close c and wait until the worker ends the connection and its sessions (needs CONNECTION_LOG)."""
        port = c.sock.getsockname()[1]
        c.close()
        d.wait_log("connection", "CONN-STOP %d\n" % port, timeout=10)

    def test_delayed_auth_cannot_restore_a_mustchange_credential(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + BACKEND + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, hold=1)
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            s.send(tacacs.Packet.authen_continue("apw"))
            self.wait_for_requests(stub, 1)
            stub.set(users={"alice": {"password": "apw", "mustchange": True}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.pap("alice", "apw").status_name, "FAIL")
            stub.release(1)
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "PASS")
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("apw").status_name, "GETDATA")
            s.cont(abort=True)
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "AUTH", "AUTH"])

    def test_stale_mustchange_reply_expires_the_newer_cache_entry(self):
        """A PAP reply that a password change made stale, with the must-change flag, still expires the cached user."""
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "mustchange": True}}, hold=1)
        with d.connect(listener="dev") as c:
            s = c.session()
            s.send(tacacs.Packet.authen_start(user="alice", data="apw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                              version=tacacs.VERSION_ONE))
            self.wait_for_requests(stub, 1)
            stub.set(users={"alice": {"password": "apw"}})
            # the failed change makes the pending PAP request stale
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "", data=["wrong", "new", "new"]).status_name, "FAIL")
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "apw").status_name, "PASS")
            stub.release(1)
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        stub.set(users={"alice": {"password": "apw"}}, result={"alice:AUTH": "NAK"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "CHPW", "AUTH", "AUTH"])

    def test_stale_mustchange_ascii_reply_expires_the_newer_cache_entry(self):
        """An ASCII reply that a password change made stale, with the must-change flag, expires the cached user also
        when the session can start the change dialog."""
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "mustchange": True}}, hold=1)
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            s.send(tacacs.Packet.authen_continue("apw"))
            self.wait_for_requests(stub, 1)
            stub.set(users={"alice": {"password": "apw"}})
            # the failed change makes the pending AUTH request stale
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "", data=["wrong", "new", "new"]).status_name, "FAIL")
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "apw").status_name, "PASS")
            stub.release(1)
            # the client leaves the change dialog
            self.assertIn(tacacs.AuthenReply(s.recv()).status_name, ("GETPASS", "GETDATA"))
        stub.set(users={"alice": {"password": "apw"}}, result={"alice:AUTH": "NAK"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "CHPW", "AUTH", "AUTH"])

    def test_mustchange_ascii_reply_expires_the_newer_cache_entry(self):
        """A must-change reply that starts the change dialog expires the entry that a newer answer put into the cache,
        also when no change follows."""
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "mustchange": True}}, hold=1)
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            s.send(tacacs.Packet.authen_continue("apw"))
            self.wait_for_requests(stub, 1)
            stub.set(users={"alice": {"password": "apw"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "apw").status_name, "PASS")
            stub.release(1)
            # the client leaves the change dialog
            self.assertIn(tacacs.AuthenReply(s.recv()).status_name, ("GETPASS", "GETDATA"))
        stub.set(users={"alice": {"password": "apw"}}, result={"alice:AUTH": "NAK"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "AUTH", "AUTH"])

    def test_disconnected_password_change_expires_the_cached_credential(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "new_password": "new"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "apw", "new_password": "new"}}, hold=2)
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("").status_name, "GETDATA")
            self.assertIn(s.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(s.cont("new").status_name, ("GETPASS", "GETDATA"))
            s.send(tacacs.Packet.authen_continue("new"))
            self.wait_for_requests(stub, 2)
        stub.set(users={"alice": {"password": "new"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        stub.release(2)
        self.assertEqual([e["type"] for e in stub.requests(user="alice")], ["AUTH", "CHPW", "AUTH", "AUTH"])

    def test_pending_challenge_uses_backend_after_a_concurrent_cache_fill(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch chalresp")
        d, stub = self.dev("\tmavis cache timeout = 120\n" + backend, "\t\tmavis cache timeout = 60\n",
                           users={"alice": {"password": "otp", "challenge": "next response"}})
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertIn("next response", s.start(user="alice").server_msg)
            stub.set(users={"alice": {"password": "reusable"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "reusable").status_name, "PASS")
            stub.set(users={"alice": {"password": "otp", "challenge": "next response"}})
            self.assertEqual(s.cont("otp").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests() if e["type"] != "INFO"], ["CHAL", "CHAL", "AUTH", "AUTH"])

    def test_pending_challenge_rejects_notfound_after_a_cache_fill(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch chalresp")
        d, stub = self.dev("\tmavis cache timeout = 120\n" + backend, "\t\tmavis cache timeout = 60\n",
                           users={"alice": {"password": "otp", "challenge": "next response"}})
        with d.connect(listener="dev") as c:
            session = c.session()
            self.assertIn("next response", session.start(user="alice").server_msg)
            stub.set(users={"alice": {"password": "reusable"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "reusable").status_name, "PASS")
            stub.set(users={"alice": {"password": "reusable"}}, result={"AUTH": "NOTFOUND"})
            self.assertEqual(session.cont("reusable").status_name, "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests() if e["type"] != "INFO"],
                         [("CHAL", "ACK"), ("CHAL", "ACK"), ("AUTH", "ACK"), ("AUTH", "NOTFOUND")])

    def test_pending_challenge_rejects_notfound_during_authentication_fallback(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch chalresp")
        d, stub = self.dev("\tmavis cache timeout = 120\tauthentication fallback = permit\n" + backend,
                           "\t\tmavis cache timeout = 60\n",
                           users={"alice": {"password": "otp", "challenge": "next response"}})
        with d.connect(listener="dev") as c:
            session = c.session()
            self.assertIn("next response", session.start(user="alice").server_msg)
            user = {"password": "reusable", "profile": "{ password login fallback = clear reusable }"}
            stub.set(users={"alice": user})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "reusable").status_name, "PASS")
            stub.set(users={"alice": user}, result={"bob:AUTH": "ERROR"})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.pap("bob", "unavailable").status_name, "FAIL")
            stub.set(users={"alice": user}, result={"AUTH": "NOTFOUND"})
            self.assertEqual(session.cont("reusable").status_name, "FAIL")
        self.assertEqual([(e["user"], e["type"], e["result"]) for e in stub.requests() if e["type"] != "INFO"],
                         [("alice", "CHAL", "ACK"), ("alice", "CHAL", "ACK"), ("alice", "AUTH", "ACK"),
                          ("bob", "AUTH", "ERROR"), ("alice", "AUTH", "NOTFOUND")])

    def test_pending_challenge_sends_response_after_a_permit_cache_fill(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch chalresp")
        d, stub = self.dev("\tmavis cache timeout = 120\n" + backend, "\t\tmavis cache timeout = 60\n",
                           users={"alice": {"password": "otp", "challenge": "next response"}})
        with d.connect(listener="dev") as c:
            session = c.session()
            self.assertIn("next response", session.start(user="alice").server_msg)
            stub.set(users={"alice": {"password": "reusable", "profile": "{ password login = permit }"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.pap("alice", "reusable").status_name, "PASS")
            stub.set(users={"alice": {"password": "otp", "challenge": "next response"}})
            self.assertEqual(session.cont("otp").status_name, "PASS")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("INFO", "ACK"), ("CHAL", "ACK"), ("AUTH", "ACK"), ("AUTH", "ACK")])

    def test_pending_challenge_rejects_a_response_that_the_user_filter_keeps_from_the_backend(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch chalresp")
        top = "\tmavis cache timeout = 120\n" + backend + """
	acl no_static_password { if (password == "reusable") deny permit }
	mavis user filter = no_static_password
"""
        d, stub = self.dev(top, "\t\tmavis cache timeout = 60\n",
                           users={"alice": {"password": "otp", "challenge": "next response"}})
        with d.connect(listener="dev") as c:
            session = c.session()
            self.assertIn("next response", session.start(user="alice").server_msg)
            stub.set(users={"alice": {"password": "other", "profile": "{ password login = permit }"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.pap("alice", "other").status_name, "PASS")
            self.assertEqual(session.cont("reusable").status_name, "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()],
                         [("INFO", "ACK"), ("CHAL", "ACK"), ("AUTH", "ACK")])

    def repeat_a_bad_response(self, login_backend, user):
        """The backend accepts a repeated bad response; another session then caches a profile that denies the login."""
        backend = BACKEND.replace("login backend = mavis", login_backend)
        d, stub = self.dev("\tmavis cache timeout = 120\n\tpassword max-attempts = 3\n" + backend,
                           "\t\tmavis cache timeout = 60\n", users={"alice": user})
        with d.connect(listener="dev") as c:
            session = c.session()
            session.start(user="alice")
            self.assertEqual(session.cont("first").status_name, "GETPASS")
            stub.set(users={"alice": dict(user, password="first")})
            self.assertEqual(session.cont("first").status_name, "GETPASS")
            stub.set(users={"alice": {"password": "other", "profile": "{ password login = deny }"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.pap("alice", "other").status_name, "PASS")
            self.assertEqual(session.cont("wrong").status_name, "FAIL")
        return [(e["type"], e["result"]) for e in stub.requests()]

    def test_repeated_challenge_response_leaves_no_backend_answer_for_the_next_response(self):
        requests = self.repeat_a_bad_response("login backend = mavis prefetch chalresp",
                                              {"password": "otp", "challenge": "next response"})
        self.assertEqual(requests, [("INFO", "ACK"), ("CHAL", "ACK"), ("AUTH", "NAK"), ("AUTH", "ACK"), ("AUTH", "ACK")])

    def test_repeated_password_leaves_no_backend_answer_for_the_next_password(self):
        requests = self.repeat_a_bad_response("login backend = mavis prefetch", {"password": "apw"})
        self.assertEqual(requests, [("INFO", "ACK"), ("AUTH", "NAK"), ("AUTH", "ACK"), ("AUTH", "ACK")])

    def test_disconnected_password_change_does_not_cache_an_intervening_auth(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "new_password": "new"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "apw", "new_password": "new"}}, hold=2)
        with d.connect(listener="dev") as c:
            session = c.session()
            self.assertEqual(session.start(user="alice").status_name, "GETPASS")
            self.assertEqual(session.cont("").status_name, "GETDATA")
            self.assertIn(session.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(session.cont("new").status_name, ("GETPASS", "GETDATA"))
            session.send(tacacs.Packet.authen_continue("new"))
            self.wait_for_requests(stub, 2)
        stub.set(users={"alice": {"password": "apw"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        self.wait_for_requests(stub, 3)
        stub.set(users={"alice": {"password": "new"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        stub.release(2)
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "CHPW", "AUTH", "AUTH", "AUTH"])
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            before = stub.count()
            with d.connect(listener="dev") as c:
                self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
            if stub.count() == before:
                break
            time.sleep(0.02)
        else:
            self.fail("The cache did not resume after the password change completed")

    def test_queued_password_change_does_not_run_after_a_disconnect(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon("\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + backend + PERMIT + CONNECTION_LOG)
        stub = Stub(d)
        users = {"alice": {"password": "apw", "new_password": "new"}, "bob": {"password": "bpw"}, "carol": {"password": "cpw"}}
        # with alice connected, the same dialog sends the CHPW: so it is in the queue at the disconnect
        for holder, disconnect in (("carol", False), ("bob", True)):
            with self.subTest(disconnect=disconnect):
                before = stub.count()
                stub.set(users=users, hold=before + 1)
                with d.connect() as held:
                    login = held.session()
                    self.assertEqual(login.start(user=holder).status_name, "GETPASS")
                    login.send(tacacs.Packet.authen_continue(users[holder]["password"]))
                    # the only MAVIS child waits with this AUTH, so the CHPW of alice waits in the queue
                    self.wait_for_requests(stub, before + 1)
                    c = d.connect()
                    change = c.session()
                    self.assertEqual(change.start(user="alice").status_name, "GETPASS")
                    self.assertEqual(change.cont("").status_name, "GETDATA")
                    self.assertIn(change.cont("apw").status_name, ("GETPASS", "GETDATA"))
                    self.assertIn(change.cont("new").status_name, ("GETPASS", "GETDATA"))
                    change.send(tacacs.Packet.authen_continue("new"))
                    self.assertTrue(c.silent(0.5))
                    self.assertEqual(stub.count(), before + 1)
                    if disconnect:
                        self.end_connection(d, c)
                    stub.release(before + 1)
                    self.assertEqual(tacacs.AuthenReply(login.recv()).status_name, "PASS")
                    if not disconnect:
                        self.assertEqual(tacacs.AuthenReply(change.recv()).status_name, "PASS")
                        c.close()
                expected = [("AUTH", holder)] if disconnect else [("AUTH", holder), ("CHPW", "alice")]
                self.assertEqual([(e["type"], e["user"]) for e in stub.requests()[before:]], expected)
        # no CHPW record stays: the second login of alice comes from the cache; the one child gets no CHPW before this AUTH
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()[before:]], [("AUTH", "bob"), ("AUTH", "alice")])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_cached_mschap_preserves_info_expiry_in_a_partial_auth_reply(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { set $$TACPROFILE = "{ }" }
        }
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT
        body += "\tms-chap backend = mavis prefetch\n"
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ valid until = 2001-01-01 }"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "MSCH"])

    def test_unsent_password_change_does_not_suspend_the_cache(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + """
        mavis module = remote {
            server { address = 127.0.0.1 port = 0 }
            script in { if ($$TACTYPE != CHPW) { skip } }
        }
""" + Stub.module(childs=(1, 1)) + backend + PERMIT + CONNECTION_LOG
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            session = c.session()
            self.assertEqual(session.start(user="alice").status_name, "GETPASS")
            self.assertEqual(session.cont("").status_name, "GETDATA")
            self.assertIn(session.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(session.cont("new").status_name, ("GETPASS", "GETDATA"))
            session.send(tacacs.Packet.authen_continue("new"))
            # the worker reads the change before the end of the connection
            self.end_connection(d, c)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        before = stub.count()
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        self.assertEqual(stub.count(), before)
        # the change expired the cache entry: the first login after it asked the backend
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "AUTH"])

    def endpoint_and_password_change_daemon(self):
        """A login and an endpoint with the same name: MAB_USER is also the MAC of the endpoint."""
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + backend + PERMIT + f"""
\tinclude = "{DICTIONARY}"
\tendpoint backend = mavis
\tendpoint 00:00:00:00:00:09 {{ }}
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        users = {MAB_USER: {"password": "apw", "new_password": "new", "profile": "{ }"}}
        return d, stub, users

    def send_password_change(self, c):
        session = c.session()
        self.assertEqual(session.start(user=MAB_USER).status_name, "GETPASS")
        self.assertEqual(session.cont("").status_name, "GETDATA")
        self.assertIn(session.cont("apw").status_name, ("GETPASS", "GETDATA"))
        self.assertIn(session.cont("new").status_name, ("GETPASS", "GETDATA"))
        session.send(tacacs.Packet.authen_continue("new"))
        return session

    @needs_loopback_net
    def test_pending_password_change_does_not_suspend_the_endpoint_cache(self):
        d, stub, users = self.endpoint_and_password_change_daemon()
        stub.set(users=users, result={"MAB": "ACK"}, hold=1)
        with d.connect() as c:
            change = self.send_password_change(c)
            self.wait_for_requests(stub, 1)
            stub.set(users=users, result={"MAB": "ACK"})
            for _ in range(2):
                with d.radius(SECRET, tcp=True, source=NAS) as client:
                    self.assertEqual(mab(client).code_name, "Access-Accept")
            stub.release(1)
            self.assertEqual(tacacs.AuthenReply(change.recv()).status_name, "PASS")
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("CHPW", MAB_USER), ("MAB", MAB_USER)])

    @needs_loopback_net
    def test_finished_password_change_does_not_suspend_an_endpoint_answer(self):
        from concurrent.futures import ThreadPoolExecutor

        d, stub, users = self.endpoint_and_password_change_daemon()
        stub.set(users=users, result={"MAB": "ACK"}, hold=1)
        with d.radius(SECRET, tcp=True, source=NAS) as client, ThreadPoolExecutor(max_workers=1) as pool:
            held = pool.submit(mab, client)
            self.wait_for_requests(stub, 1)
            stub.set(users=users, result={"MAB": "ACK"})
            with d.connect() as c:
                change = self.send_password_change(c)
                self.assertEqual(tacacs.AuthenReply(change.recv()).status_name, "PASS")
            stub.release(1)
            self.assertEqual(held.result(timeout=10).code_name, "Access-Accept")
        with d.radius(SECRET, tcp=True, source=NAS) as client:
            self.assertEqual(mab(client).code_name, "Access-Accept")
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("MAB", MAB_USER), ("CHPW", MAB_USER)])

    def remote_peer(self, state, tries=1, timeout=1):
        """A UDP peer of the remote module. Answers of the types in state["hold"] wait in state["held"]."""
        import socket

        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        state["sock"] = sock
        sock.bind(("127.0.0.1", 0))
        sock.settimeout(0.1)
        stop = threading.Event()
        requests = []

        def serve():
            while not stop.is_set():
                try:
                    data, addr = sock.recvfrom(65536)
                except TimeoutError:
                    continue
                av = dict(line.split(b" ", 1) for line in data.split(b"\n") if b" " in line)
                request = av[b"49"].decode()
                requests.append(request)
                # MARK, SYNC and END come from the test, not from the module
                if request in state.get("drop", ()) or request in ("MARK", "SYNC", "END"):
                    continue
                # the test sets the event when the reply may go
                if request in state.get("release", {}):
                    state["release"][request].wait(10)
                password = av.pop(b"8", None)
                av[b"6"] = b"ACK" if request in ("INFO", "CHAL") or password == state["password"] else b"NAK"
                if request == "INFO" and state.get("info_profile"):
                    av[b"48"] = state["info_profile"]
                if request == "MSCH":
                    av[b"6"] = b"ACK"
                if request == "INFO" and state.get("info_memberof"):
                    av[b"1"] = state["info_memberof"]
                if request == "MSCH" and state.get("mschap_memberof"):
                    av[b"1"] = state["mschap_memberof"]
                if request == "CHAL" and state.get("challenge"):
                    av[b"51"] = state["challenge"]
                answer = b"".join(b"%s %s\n" % item for item in av.items())
                if request in state.get("hold", ()):
                    state.setdefault("held", []).append((request, answer, addr))
                    continue
                sock.sendto(answer, addr)

        thread = threading.Thread(target=serve, daemon=True)
        thread.start()
        self.addCleanup(sock.close)
        self.addCleanup(thread.join)
        self.addCleanup(stop.set)
        module = f"""
        mavis module = remote {{
            server {{ address = 127.0.0.1 port = {sock.getsockname()[1]} }}
            timeout = {timeout}
            tries = {tries}
        }}
"""
        return module, requests

    @staticmethod
    def release_held(state, request):
        for i, (r, answer, addr) in enumerate(state.get("held", [])):
            if r == request:
                state["sock"].sendto(answer, addr)
                del state["held"][i]
                return
        raise AssertionError("no held %s answer" % request)

    def test_password_change_makes_an_auth_of_another_realm_during_the_change_stale(self):
        """The AUTH starts while the change is pending and its answer comes after the change ended."""
        state = {"password": b"apw", "hold": ("CHPW", "AUTH")}
        # the waits below take up to 10 seconds: the change must not time out before its release
        module, requests = self.remote_peer(state, timeout=30)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + module + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})

        def wait_held(*types):
            deadline = time.monotonic() + 5
            while [h[0] for h in state.get("held", [])] != list(types) and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertEqual([h[0] for h in state.get("held", [])], list(types))

        with d.connect(listener="dev", timeout=15.0) as c, d.connect(timeout=15.0) as other:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("").status_name, "GETDATA")
            self.assertIn(s.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(s.cont("new").status_name, ("GETPASS", "GETDATA"))
            s.send(tacacs.Packet.authen_continue("new"))
            wait_held("CHPW")
            auth = other.session()
            self.assertEqual(auth.start(user="alice").status_name, "GETPASS")
            auth.send(tacacs.Packet.authen_continue("apw"))
            wait_held("CHPW", "AUTH")
            self.release_held(state, "CHPW")
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "PASS")
            state["password"] = b"new"
            # the backend checked the old password before the change
            self.release_held(state, "AUTH")
            self.assertEqual(tacacs.AuthenReply(auth.recv()).status_name, "PASS")
        state["hold"] = ()
        # the stale answer left no profile in the cache: the authorization asks for INFO
        self.shell(d)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        self.assertEqual(requests, ["CHPW", "AUTH", "INFO", "AUTH"])

    def test_pending_challenge_rejects_timeout_after_a_cache_fill(self):
        state = {"password": b"otp", "challenge": b"next response"}
        module, requests = self.remote_peer(state)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch chalresp")
        body = "\tmavis cache timeout = 120\n" + module + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        with d.connect(listener="dev") as c:
            workers = dict(d.workers())
            session = c.session()
            self.assertIn("next response", session.start(user="alice").server_msg)
            state.update(password=b"reusable", challenge=None)
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "reusable").status_name, "PASS")
            state["drop"] = ("AUTH",)
            self.assertEqual(session.cont("reusable").status_name, "FAIL")
            self.assertEqual(dict(d.workers()), workers)
        self.assertEqual([r for r in requests if r != "INFO"], ["CHAL", "CHAL", "AUTH", "AUTH"])

    def test_timed_out_password_change_does_not_cache_an_intervening_auth(self):
        state = {"password": b"apw", "drop": ("CHPW",)}
        module, requests = self.remote_peer(state)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + module + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        state["password"] = b"new"
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        self.assertEqual(requests, ["AUTH", "CHPW", "CHPW", "AUTH", "AUTH"])

    def wait_for_debug(self, d, text, count):
        """Wait until the debug output has text count times (needs DEBUG_MAVIS)."""
        deadline = time.monotonic() + 15
        while time.monotonic() < deadline:
            with open(d.stderr_path) as f:
                if f.read().count(text) >= count:
                    return
            time.sleep(0.1)
        self.fail("%r not %d times in the debug output" % (text, count))

    def wait_for_chpw_ends(self, d, count):
        """Wait for the debug message of the end of count CHPW requests (needs DEBUG_MAVIS)."""
        self.wait_for_debug(d, "CHPW records pending", count)

    def disconnect_after_change(self, d, module, requests, user):
        """Send a password change of user, end the session, send MARK to the peer; return the seconds since the change."""
        count = len(requests) + 1
        with d.connect() as c:
            change = c.session()
            self.assertEqual(change.start(user=user).status_name, "GETPASS")
            self.assertEqual(change.cont("").status_name, "GETDATA")
            self.assertIn(change.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(change.cont("new").status_name, ("GETPASS", "GETDATA"))
            start = time.monotonic()
            change.send(tacacs.Packet.authen_continue("new"))
            deadline = time.monotonic() + 10
            while len(requests) < count and time.monotonic() < deadline:
                time.sleep(0.05)
            self.assertGreaterEqual(len(requests), count)
            self.end_connection(d, c)
        self.send_marker(module, "MARK")
        return time.monotonic() - start

    def send_marker(self, module, name):
        """Send a datagram of type name to the peer of module."""
        import socket

        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as marker:
            marker.sendto(b"49 %s\n" % name.encode(), ("127.0.0.1", int(re.search(r"port = (\d+)", module).group(1))))

    def read_through(self, module, requests, marker="END"):
        """Send marker and wait until the peer reads it; return the requests before marker."""
        self.send_marker(module, marker)
        deadline = time.monotonic() + 10
        while marker not in requests and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertIn(marker, requests)
        # loopback keeps the order: the peer read each datagram that the module sent before the marker
        return requests[:requests.index(marker)]

    def sent_after_the_end(self, module, requests):
        """The requests between MARK and END: the module sent them after the session ended."""
        sent = self.read_through(module, requests)
        self.assertEqual(sent.count("MARK"), 1)
        return sent[sent.index("MARK") + 1:]

    def test_sent_password_change_is_not_sent_again_after_a_disconnect(self):
        state = {"password": b"apw", "drop": ("CHPW",)}
        module, requests = self.remote_peer(state, tries=3, timeout=2)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon("\tmavis cache timeout = 120\n" + module + backend + PERMIT + CONNECTION_LOG, debug=DEBUG_MAVIS)
        # a connected session: the module sends the change 3 times, then it times out after 6 seconds
        with d.connect(timeout=10) as c:
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
        self.wait_for_chpw_ends(d, 1)
        self.assertEqual(self.read_through(module, requests, "SYNC"), ["CHPW"] * 3)
        elapsed = self.disconnect_after_change(d, module, requests, "bob")
        # the module sends a new copy 2 seconds after the change at the earliest: then a copy before MARK is not possible
        self.assertLess(elapsed, 1.75, "the test stopped for longer than the retry timer: a copy before MARK can hide")
        self.wait_for_chpw_ends(d, 2)
        self.assertEqual(self.sent_after_the_end(module, requests), [])

    def test_sent_password_change_with_unlimited_tries_is_not_sent_again_after_a_disconnect(self):
        """tries = 0 (no try limit): after the session ends, the module sends no new copy."""
        state = {"password": b"apw", "drop": ("CHPW",)}
        module, requests = self.remote_peer(state, tries=0, timeout=2)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon("\tmavis cache timeout = 120\n" + module + backend + PERMIT + CONNECTION_LOG, debug=DEBUG_MAVIS)
        elapsed = self.disconnect_after_change(d, module, requests, "bob")
        self.assertLess(elapsed, 1.75, "the test stopped for longer than the retry timer: a copy before MARK can hide")
        # the change ends at the next timer tick, 2 seconds after the change
        self.wait_for_chpw_ends(d, 1)
        self.assertEqual(self.sent_after_the_end(module, requests), [])

    def test_password_change_reply_after_a_disconnect_ends_the_change(self):
        reply = threading.Event()
        state = {"password": b"apw", "release": {"CHPW": reply}}
        # the retry timer gives the reply 5 seconds after the session end
        module, requests = self.remote_peer(state, tries=3, timeout=5)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon("\tmavis cache timeout = 120\n" + module + backend + PERMIT + CONNECTION_LOG, debug=DEBUG_MAVIS)
        self.disconnect_after_change(d, module, requests, "carol")
        reply.set()
        self.wait_for_chpw_ends(d, 1)
        # the worker accepts the reply: after a timeout, the worker keeps a record of carol
        with open(d.stderr_path) as f:
            self.assertEqual(re.findall(r"CHPW records pending[^:]*: (\w+)", f.read()), ["no"])
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.ascii_login("carol", "apw").status_name, "PASS")
        self.assertEqual(self.sent_after_the_end(module, requests), ["AUTH"])

    def test_password_change_of_an_ended_session_with_the_lowest_try_count(self):
        """tries = -2147483648: the end of the session does not compute a try count below it."""
        state = {"password": b"apw", "drop": ("CHPW",)}
        module, requests = self.remote_peer(state, tries=-2147483648)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon("\tmavis cache timeout = 120\n" + module + backend + PERMIT + CONNECTION_LOG)
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("").status_name, "GETDATA")
            self.assertIn(s.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(s.cont("new").status_name, ("GETPASS", "GETDATA"))
            s.send(tacacs.Packet.authen_continue("new"))
            deadline = time.monotonic() + 10
            while "CHPW" not in requests and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertIn("CHPW", requests)
            self.end_connection(d, c)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("bob", "apw").status_name, "PASS")
        self.assertIn("AUTH", requests)

    def held_peer(self, drop=(), hold=()):
        """A remote MAVIS peer: no reply for the users in drop, the reply for a user in hold waits for release(user),
        ACK for the others. Return the port, the (type, user) requests and release."""
        import socket

        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.bind(("127.0.0.1", 0))
        sock.settimeout(0.1)
        stop = threading.Event()
        requests, held = [], {}

        def serve():
            while not stop.is_set():
                try:
                    data, addr = sock.recvfrom(65536)
                except TimeoutError:
                    continue
                av = dict(line.split(b" ", 1) for line in data.split(b"\n") if b" " in line)
                user = av[b"4"].decode()
                av.pop(b"8", None)
                av[b"6"] = b"ACK"
                reply = b"".join(b"%s %s\n" % item for item in av.items())
                if user in hold:
                    held[user] = (reply, addr)
                # the request is in the list before the daemon can answer its client
                requests.append((av[b"49"].decode(), user))
                if user not in hold and user not in drop:
                    sock.sendto(reply, addr)

        def release(user):
            sock.sendto(*held.pop(user))

        thread = threading.Thread(target=serve, daemon=True)
        thread.start()
        self.addCleanup(sock.close)
        self.addCleanup(thread.join)
        self.addCleanup(stop.set)
        return sock.getsockname()[1], requests, release

    def wait_for_peer(self, requests, request):
        deadline = time.monotonic() + 10
        while request not in requests and time.monotonic() < deadline:
            time.sleep(0.02)
        self.assertIn(request, requests)

    def test_timed_out_password_change_of_an_ended_session_leaves_the_other_requests_of_its_server(self):
        # the module sends a request to the server with the fewest pending requests, on a tie to the last one here
        idle_port, idle, release_idle = self.held_peer(hold=("carol",))
        busy_port, busy, release_busy = self.held_peer(drop=("alice",), hold=("bob",))
        module = f"""
        mavis module = remote {{
            server {{ address = 127.0.0.1 port = {idle_port} }}
            server {{ address = 127.0.0.1 port = {busy_port} }}
            timeout = 4
            tries = 2
        }}
"""
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon("\tmavis cache timeout = 120\n" + module + backend + PERMIT + CONNECTION_LOG, debug=DEBUG_MAVIS)
        with d.connect() as c:
            change = c.session()
            self.assertEqual(change.start(user="alice").status_name, "GETPASS")
            self.assertEqual(change.cont("").status_name, "GETDATA")
            self.assertIn(change.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(change.cont("new").status_name, ("GETPASS", "GETDATA"))
            change.send(tacacs.Packet.authen_continue("new"))
            self.wait_for_peer(busy, ("CHPW", "alice"))
            sent = time.monotonic()
            self.end_connection(d, c)
        with d.connect() as c1, d.connect() as c2:
            carol = c1.session()
            self.assertEqual(carol.start(user="carol").status_name, "GETPASS")
            carol.send(tacacs.Packet.authen_continue("cpw"))
            self.wait_for_peer(idle, ("AUTH", "carol"))
            # the change times out 4 seconds after it was sent, before the first timer of bob
            time.sleep(max(0.0, sent + 2 - time.monotonic()))
            bob = c2.session()
            self.assertEqual(bob.start(user="bob").status_name, "GETPASS")
            bob.send(tacacs.Packet.authen_continue("bpw"))
            self.wait_for_peer(busy, ("AUTH", "bob"))
            release_idle("carol")
            self.assertEqual(tacacs.AuthenReply(carol.recv()).status_name, "PASS")
            self.wait_for_chpw_ends(d, 1)
            # bob still waits on the busy server: the idle server gets dave
            with d.connect() as c:
                self.assertEqual(c.pap("dave", "dpw").status_name, "PASS")
            self.assertLess(time.monotonic() - sent, 5.75, "the timer of bob can have changed the pending requests")
            release_busy("bob")
            self.assertEqual(tacacs.AuthenReply(bob.recv()).status_name, "PASS")
        self.assertEqual([r for r in idle if r[1] == "dave"], [("AUTH", "dave")])
        self.assertEqual(busy, [("CHPW", "alice"), ("AUTH", "bob")])

    def test_reply_to_an_earlier_copy_leaves_the_other_requests_of_its_server(self):
        idle_port, idle, release_idle = self.held_peer(drop=("alice",), hold=("carol",))
        busy_port, busy, release_busy = self.held_peer(hold=("alice", "bob"))
        module = f"""
        mavis module = remote {{
            server {{ address = 127.0.0.1 port = {idle_port} }}
            server {{ address = 127.0.0.1 port = {busy_port} }}
            timeout = 4
            tries = 2
        }}
"""
        d = self.start_daemon("\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT)
        with d.connect(timeout=15.0) as c1, d.connect(timeout=15.0) as c2, d.connect(timeout=15.0) as c3:
            alice = c1.session()
            self.assertEqual(alice.start(user="alice").status_name, "GETPASS")
            alice.send(tacacs.Packet.authen_continue("apw"))
            self.wait_for_peer(busy, ("AUTH", "alice"))
            sent = time.monotonic()
            carol = c2.session()
            self.assertEqual(carol.start(user="carol").status_name, "GETPASS")
            carol.send(tacacs.Packet.authen_continue("cpw"))
            self.wait_for_peer(idle, ("AUTH", "carol"))
            # the second copy of alice goes out 4 seconds after the first, before the first timer of bob
            time.sleep(max(0.0, sent + 2 - time.monotonic()))
            bob = c3.session()
            self.assertEqual(bob.start(user="bob").status_name, "GETPASS")
            bob.send(tacacs.Packet.authen_continue("bpw"))
            self.wait_for_peer(busy, ("AUTH", "bob"))
            release_idle("carol")
            self.assertEqual(tacacs.AuthenReply(carol.recv()).status_name, "PASS")
            # the busy server has bob: the second copy of alice goes to the idle server
            self.wait_for_peer(idle, ("AUTH", "alice"))
            # the busy server replies to the first copy
            release_busy("alice")
            self.assertEqual(tacacs.AuthenReply(alice.recv()).status_name, "PASS")
            # bob still waits on the busy server: the idle server gets dave
            with d.connect() as c:
                self.assertEqual(c.pap("dave", "dpw").status_name, "PASS")
            self.assertLess(time.monotonic() - sent, 5.75, "the timer of bob can have changed the pending requests")
            release_busy("bob")
            self.assertEqual(tacacs.AuthenReply(bob.recv()).status_name, "PASS")
        self.assertEqual([r for r in idle if r[1] == "dave"], [("AUTH", "dave")])
        self.assertEqual(busy, [("AUTH", "alice"), ("AUTH", "bob")])

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_reply_after_a_failed_copy_leaves_the_requests_of_the_failed_server(self):
        from test_radius_udp_queue import SpawndHook

        # on a tie, the module sends to the first server here (the last one in the configuration)
        first_port, first, release_first = self.held_peer(hold=("alice", "carol", "frank"))
        other_port, other, release_other = self.held_peer(hold=("bob", "erin"))
        module = f"""
        mavis module = remote {{
            server {{ address = 127.0.0.1 port = {other_port} }}
            server {{ address = 127.0.0.1 port = {first_port} }}
            timeout = 4
            tries = 2
        }}
"""
        hook = SpawndHook(self)
        d = hook.start_daemon("\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT)
        with contextlib.ExitStack() as stack:
            sessions = {}

            def login(user, peer):
                c = stack.enter_context(d.connect(timeout=15.0))
                sessions[user] = c.session()
                self.assertEqual(sessions[user].start(user=user).status_name, "GETPASS")
                sessions[user].send(tacacs.Packet.authen_continue("pw"))
                self.wait_for_peer(peer, ("AUTH", user))

            def passes(user, release):
                release(user)
                self.assertEqual(tacacs.AuthenReply(sessions[user].recv()).status_name, "PASS")

            login("alice", first)
            sent = time.monotonic()
            # the other requests start their timers 2 seconds later, after the second copy of alice
            time.sleep(2)
            login("bob", other)
            login("carol", first)
            login("erin", other)
            login("frank", first)
            passes("erin", release_other)
            # the first server has 3 requests and the other one has bob: the second copy of alice goes to the other one
            hook.arm("fail-sendto-%d" % other_port)
            deadline = time.monotonic() + 10
            while not os.path.exists(hook.path("sendto-failed")) and time.monotonic() < deadline:
                time.sleep(0.02)
            os.unlink(hook.path("fail-sendto-%d" % other_port))
            self.assertTrue(os.path.exists(hook.path("sendto-failed")))
            passes("carol", release_first)
            # the first server replies to the first copy of alice: bob is still a request of the other server
            passes("alice", release_first)
            with d.connect() as c:
                self.assertEqual(c.pap("dave", "dpw").status_name, "PASS")
            self.assertLess(time.monotonic() - sent, 5.75, "the timer of bob can have changed the pending requests")
            passes("bob", release_other)
            passes("frank", release_first)
        self.assertEqual([r for r in first if r[1] == "dave"], [("AUTH", "dave")])
        self.assertEqual(other, [("AUTH", "bob"), ("AUTH", "erin")])

    def test_password_change_in_a_later_module_is_not_sent_again_after_a_disconnect(self):
        state = {"password": b"apw", "drop": ("CHPW",)}
        module, requests = self.remote_peer(state, tries=3)
        module = module.replace("tries = 3", "tries = 3\n            script in { if ($$TACTYPE != CHPW) { skip } }")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + module + backend + PERMIT + CONNECTION_LOG
        d = self.start_daemon(body, debug=DEBUG_MAVIS)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"CHPW": "NOTFOUND"}, hold=1)
        with d.connect() as c:
            change = c.session()
            self.assertEqual(change.start(user="alice").status_name, "GETPASS")
            self.assertEqual(change.cont("").status_name, "GETDATA")
            self.assertIn(change.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(change.cont("new").status_name, ("GETPASS", "GETDATA"))
            change.send(tacacs.Packet.authen_continue("new"))
            self.wait_for_requests(stub, 1)
            self.end_connection(d, c)
        # the NOTFOUND answer of the external module gives the change to the remote module, after the session ended
        stub.release(1)
        self.wait_for_chpw_ends(d, 1)
        self.assertEqual(self.read_through(module, requests), ["CHPW"])

    def test_password_change_in_a_later_module_queue_does_not_run_after_a_disconnect(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + Stub2.module(childs=(1, 1)) + backend + PERMIT + CONNECTION_LOG
        d = self.start_daemon(body)
        stub, stub2 = Stub(d), Stub2(d)
        users = {name: {"password": name[0] + "pw", "new_password": "new"} for name in ("alice", "bob", "carol", "dave")}
        notfound = {"bob:AUTH": "NOTFOUND", "dave:AUTH": "NOTFOUND", "CHPW": "NOTFOUND"}
        stub.set(users=users, result=notfound, hold=2)
        stub2.set(users=users, hold=1)
        with d.connect() as held:
            login = held.session()
            self.assertEqual(login.start(user="bob").status_name, "GETPASS")
            login.send(tacacs.Packet.authen_continue("bpw"))
            # the only child of the second module waits with this AUTH
            self.wait_for_requests(stub2, 1)
            with d.connect() as c:
                change = c.session()
                self.assertEqual(change.start(user="alice").status_name, "GETPASS")
                self.assertEqual(change.cont("").status_name, "GETDATA")
                self.assertIn(change.cont("apw").status_name, ("GETPASS", "GETDATA"))
                self.assertIn(change.cont("new").status_name, ("GETPASS", "GETDATA"))
                change.send(tacacs.Packet.authen_continue("new"))
                self.wait_for_requests(stub, 2)
                self.end_connection(d, c)
            # the NOTFOUND answer gives the change to the second module, where it waits in the queue
            stub.release(2)
            # the first module answers carol after the change: the daemon read the NOTFOUND answer before
            with d.connect() as c:
                self.assertEqual(c.pap("carol", "cpw").status_name, "PASS")
            stub2.release(1)
            self.assertEqual(tacacs.AuthenReply(login.recv()).status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.pap("dave", "dpw").status_name, "PASS")
        self.assertEqual([(e["type"], e["user"]) for e in stub2.requests()], [("AUTH", "bob"), ("AUTH", "dave")])
        # no CHPW record stays: the second login of alice comes from the cache
        stub.set(users=users)
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        self.assertEqual(stub.count(user="alice"), 2)

    def change_leaves_a_later_module_queue(self, listener=None):
        """An AUTH through listener starts while a change waits in the queue of a later module. After one more
        login through listener, return the requests of alice that the first module got."""
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + Stub2.module(childs=(1, 1)) + backend + PERMIT + CONNECTION_LOG
        if listener:
            d = self.start_daemon(body + "\trealm %s { mavis cache timeout = 60 }\n" % listener,
                                  listen={listener: "realm = %s" % listener}, debug=DEBUG_MAVIS)
        else:
            d = self.start_daemon(body, debug=DEBUG_MAVIS)
        stub, stub2 = Stub(d), Stub2(d)
        users = {name: {"password": name[0] + "pw"} for name in ("alice", "bob", "carol")}
        # the first module makes the change and gives it to the second module, where it waits in the queue
        stub.set(users=users, result={"bob:AUTH": "NOTFOUND", "carol:AUTH": "NOTFOUND", "CHPW": "ACK_DOWN"}, hold=2)
        stub2.set(users=users, hold=1)
        with d.connect() as held:
            login = held.session()
            self.assertEqual(login.start(user="bob").status_name, "GETPASS")
            login.send(tacacs.Packet.authen_continue("bpw"))
            # the only child of the second module waits with this AUTH
            self.wait_for_requests(stub2, 1)
            with d.connect() as c:
                change = c.session()
                self.assertEqual(change.start(user="alice").status_name, "GETPASS")
                self.assertEqual(change.cont("").status_name, "GETDATA")
                self.assertIn(change.cont("apw").status_name, ("GETPASS", "GETDATA"))
                self.assertIn(change.cont("new").status_name, ("GETPASS", "GETDATA"))
                change.send(tacacs.Packet.authen_continue("new"))
                self.wait_for_requests(stub, 2)
                self.end_connection(d, c)
            # this AUTH starts while the change is pending, and its answer comes after the change ends
            with d.connect(listener=listener) as c:
                older = c.session()
                self.assertEqual(older.start(user="alice").status_name, "GETPASS")
                with open(d.stderr_path) as f:
                    lookups = f.read().count("looking for user alice in MAVIS backend")
                older.send(tacacs.Packet.authen_continue("apw"))
                # the worker started this AUTH before the change ends
                self.wait_for_debug(d, "looking for user alice in MAVIS backend", lookups + 1)
                stub.release(2)
                self.assertEqual(tacacs.AuthenReply(older.recv()).status_name, "PASS")
            stub2.release(1)
            self.assertEqual(tacacs.AuthenReply(login.recv()).status_name, "PASS")
        # the only child of the second module answers carol after each request that waited in its queue
        with d.connect() as c:
            self.assertEqual(c.pap("carol", "cpw").status_name, "PASS")
        self.assertEqual([(e["type"], e["user"]) for e in stub2.requests()], [("AUTH", "bob"), ("AUTH", "carol")])
        # the older answer left no profile in the cache: the authorization asks for INFO
        self.shell(d, listener)
        # no record of the change stays: the second login comes from the cache
        for _ in range(2):
            with d.connect(listener=listener) as c:
                self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        return [(e["type"], e["result"], e["realm"]) for e in stub.requests(user="alice")]

    def test_password_change_that_leaves_a_later_module_queue_keeps_an_older_answer_out_of_the_cache(self):
        # the answer to the older AUTH did not go into the cache: the next login asks the backend
        self.assertEqual(self.change_leaves_a_later_module_queue(),
                         [("CHPW", "ACK_DOWN", "default"), ("AUTH", "ACK", "default"), ("INFO", "ACK", "default"),
                          ("AUTH", "ACK", "default")])

    def test_password_change_that_leaves_a_later_module_queue_keeps_an_older_answer_out_of_the_cache_of_another_realm(self):
        # the change is in the default realm, the older AUTH in the realm dev
        self.assertEqual(self.change_leaves_a_later_module_queue("dev"),
                         [("CHPW", "ACK_DOWN", "default"), ("AUTH", "ACK", "dev"), ("INFO", "ACK", "dev"), ("AUTH", "ACK", "dev")])

    def restarted_child_gets_no_password_change_of_an_ended_session(self, module, framing, options=""):
        backend = self.scratch_file("restart.py", RESTART_BACKEND)
        journal = self.scratch_file("journal", "")
        open(journal + ".hold", "w").close()
        body = "\tmavis cache timeout = 120\n" + f"""
\tmavis module = {module} {{
\t\texec = "{sys.executable}" "{sys.executable}" "-u" "{backend}" "{framing}" "{journal}"{options}
\t}}
""" + BACKEND.replace("login backend = mavis", "login backend = mavis chpass") + PERMIT + CONNECTION_LOG
        d = self.start_daemon(body, debug=DEBUG_MAVIS)

        def entries():
            with open(journal) as f:
                return [line.split() for line in f]

        with d.connect() as c:
            change = c.session()
            self.assertEqual(change.start(user="alice").status_name, "GETPASS")
            self.assertEqual(change.cont("").status_name, "GETDATA")
            self.assertIn(change.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(change.cont("new").status_name, ("GETPASS", "GETDATA"))
            change.send(tacacs.Packet.authen_continue("new"))
            deadline = time.monotonic() + 10
            while not entries() and time.monotonic() < deadline:
                time.sleep(0.05)
            self.assertEqual([e[1:] for e in entries()], [["CHPW", "alice"]])
            self.end_connection(d, c)
        with d.connect() as c:
            login = c.session()
            self.assertEqual(login.start(user="carol").status_name, "GETPASS")
            login.send(tacacs.Packet.authen_continue("cpw"))
            # the module has this AUTH before the child ends; the child still has the change, so the AUTH waits
            self.wait_for_debug(d, "looking for user carol in MAVIS backend", 1)
            self.assertTrue(c.silent(0.2))
            # the child ends before it can answer the change
            d.baseline.forget(int(entries()[0][0]))
            os.kill(int(entries()[0][0]), signal.SIGKILL)
            os.unlink(journal + ".hold")
            self.assertEqual(tacacs.AuthenReply(login.recv()).status_name, "PASS")
        first = entries()[0][0]
        self.assertEqual([e[1:] for e in entries() if e[0] != first], [["AUTH", "carol"]])
        # no CHPW record stays: the second login of alice comes from the cache
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        self.assertEqual([e[1:] for e in entries() if e[0] != first], [["AUTH", "carol"], ["AUTH", "alice"]])

    def test_restarted_external_child_gets_no_password_change_of_an_ended_session(self):
        self.restarted_child_gets_no_password_change_of_an_ended_session(
            "external", "plain", "\n\t\tchilds min = 1\n\t\tchilds max = 1")

    @unittest.skipUnless(os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so")),
                         "configure builds external-mt only if it finds pthread")
    def test_restarted_external_mt_child_gets_no_password_change_of_an_ended_session(self):
        self.restarted_child_gets_no_password_change_of_an_ended_session("external-mt", "mt")

    def test_uncached_password_change_timeouts_leave_no_pending_records(self):
        state = {"password": b"apw", "drop": ("CHPW",)}
        module, requests = self.remote_peer(state)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 0\n" + module + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 0 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"}, debug=DEBUG_MAVIS)
        with d.connect(listener="dev") as c:
            workers = dict(d.workers())
            for user in ("alice", "bob"):
                self.assertEqual(c.ascii_login(user, "", data=["apw", "new", "new"]).status_name, "FAIL")
                self.assertEqual(dict(d.workers()), workers)
            self.assertEqual(c.ascii_login("carol", "apw").status_name, "PASS")
        self.assertEqual(requests, ["CHPW", "CHPW", "AUTH"])
        with open(d.stderr_path) as f:
            pending = re.findall(r"CHPW records pending: (yes|no)", f.read())
        self.assertEqual(pending, ["no", "no"])

    def test_timed_out_password_change_expires_the_user_in_all_realms(self):
        state = {"password": b"apw", "drop": ("CHPW",)}
        # a loaded host can delay an answer of the peer: only the dropped change must time out
        module, requests = self.remote_peer(state, timeout=3)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + module + backend + PERMIT + """
	realm dev {
		mavis cache timeout = 60
		realm sub { }
	}
	realm lab { }
"""
        listen = {name: "realm = %s" % name for name in ("dev", "sub", "lab")}
        d = self.start_daemon(body, listen=listen)
        others = (None, "sub", "lab")
        # the second login in each realm comes from its cache
        for listener in others + others:
            with d.connect(listener=listener) as c:
                self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        # the change times out after 3 seconds, and the FAIL answer waits one more second
        with d.connect(listener="dev", timeout=15.0) as c:
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
        # the backend did the change, but its answer got lost
        state["password"] = b"new"
        results = {}
        for listener in others:
            with d.connect(listener=listener) as c:
                results[listener or "default"] = c.ascii_login("alice", "apw").status_name
        self.assertEqual(results, {"default": "FAIL", "sub": "FAIL", "lab": "FAIL"})
        self.assertEqual(requests, ["AUTH"] * 3 + ["CHPW"] + ["AUTH"] * 3)

    def test_timed_out_password_change_does_not_cache_an_auth_in_another_realm(self):
        state = {"password": b"apw", "drop": ("CHPW",)}
        module, requests = self.remote_peer(state, timeout=3)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + module + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        # the change times out after 3 seconds, and the FAIL answer waits one more second
        with d.connect(listener="dev", timeout=15.0) as c:
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        # no profile of alice is in the cache, and the INFO answer stays out of it: each authorization asks for INFO
        for _ in range(2):
            self.shell(d)
        state["password"] = b"new"
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        self.assertEqual(requests, ["CHPW", "AUTH", "INFO", "INFO", "AUTH"])

    def test_timeout_in_a_realm_without_a_cache_keeps_the_user_out_of_other_caches(self):
        """Only the sibling realm "lab" has a cache period."""
        state = {"password": b"apw", "drop": ("CHPW",)}
        module, requests = self.remote_peer(state, timeout=3)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 0\n" + module + backend + PERMIT
        body += "\trealm dev { }\n\trealm lab { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev", "lab": "realm = lab"})
        # the change times out after 3 seconds, and the FAIL answer waits one more second
        with d.connect(listener="dev", timeout=15.0) as c:
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
        with d.connect(listener="lab") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        # no profile of alice is in the cache, and the INFO answer stays out of it: each authorization asks for INFO
        for _ in range(2):
            self.shell(d, "lab")
        state["password"] = b"new"
        with d.connect(listener="lab") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        # lab caches another user: the second login of bob comes from the cache
        for _ in range(2):
            with d.connect(listener="lab") as c:
                self.assertEqual(c.ascii_login("bob", "new").status_name, "PASS")
        self.assertEqual(requests, ["CHPW", "AUTH", "INFO", "INFO", "AUTH", "AUTH"])

    def test_pending_password_change_expires_the_user_in_another_realm(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "apw", "new_password": "new"}}, hold=2)
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("").status_name, "GETDATA")
            self.assertIn(s.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(s.cont("new").status_name, ("GETPASS", "GETDATA"))
            s.send(tacacs.Packet.authen_continue("new"))
            self.wait_for_requests(stub, 2)
            # the backend can do the change before it answers: the old password must not come from the cache
            stub.set(users={"alice": {"password": "new"}}, hold=2)
            with d.connect() as other:
                self.assertEqual(other.ascii_login("alice", "apw").status_name, "FAIL")
            stub.release(2)
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                         [("AUTH", "default"), ("CHPW", "dev"), ("AUTH", "default")])

    def test_pending_password_change_keeps_an_answer_of_another_realm_out_of_the_cache(self):
        state = {"password": b"apw", "hold": ("CHPW",)}
        module, requests = self.remote_peer(state, timeout=30)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + module + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        with d.connect(listener="dev", timeout=15.0) as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("").status_name, "GETDATA")
            self.assertIn(s.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(s.cont("new").status_name, ("GETPASS", "GETDATA"))
            s.send(tacacs.Packet.authen_continue("new"))
            deadline = time.monotonic() + 10
            while not state.get("held") and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertEqual([h[0] for h in state.get("held", [])], ["CHPW"])
            # the backend has not made the change yet
            with d.connect() as other:
                self.assertEqual(other.ascii_login("alice", "apw").status_name, "PASS")
            # no profile of alice is in the cache, and the INFO answer stays out of it: each authorization asks for INFO
            for _ in range(2):
                self.shell(d)
            # the backend makes the change before it answers: the old password must not come from the cache
            state["password"] = b"new"
            with d.connect() as other:
                self.assertEqual(other.ascii_login("alice", "apw").status_name, "FAIL")
            self.release_held(state, "CHPW")
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "PASS")
        self.assertEqual(requests, ["CHPW", "AUTH", "INFO", "INFO", "AUTH"])

    def test_password_change_makes_an_older_auth_of_another_realm_stale(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(2, 2)) + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, hold=1)
        with d.connect() as c:
            session = c.session()
            self.assertEqual(session.start(user="alice").status_name, "GETPASS")
            session.send(tacacs.Packet.authen_continue("apw"))
            self.wait_for_requests(stub, 1)
            stub.set(users={"alice": {"password": "apw", "new_password": "new"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "PASS")
            stub.set(users={"alice": {"password": "new"}})
            stub.release(1)
            self.assertEqual(tacacs.AuthenReply(session.recv()).status_name, "PASS")
        # the stale answer left no profile in the cache: the authorization asks for INFO
        self.shell(d)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()],
                         [("AUTH", "default"), ("CHPW", "dev"), ("INFO", "default"), ("AUTH", "default")])

    def test_malformed_password_change_reply_keeps_older_auth_out_of_the_cache(self):
        module = Stub.module(childs=(2, 2), script="""
        script out {
            if ($$TACTYPE == CHPW) { set $$MEMBEROF = broken }
        }
""")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + module + backend + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, hold=1)
        with d.connect(listener="dev") as c:
            session = c.session()
            self.assertEqual(session.start(user="alice").status_name, "GETPASS")
            session.send(tacacs.Packet.authen_continue("apw"))
            self.wait_for_requests(stub, 1)
            stub.set(users={"alice": {"password": "apw", "new_password": "new"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
            stub.set(users={"alice": {"password": "new"}})
            stub.release(1)
            self.assertEqual(tacacs.AuthenReply(session.recv()).status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "CHPW", "AUTH"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_partial_mschap_reply_keeps_info_groups(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { set $$TACPROFILE = "{ }" unset $$TACMEMBER }
        }
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + """
        ms-chap backend = mavis prefetch
        group blocked { }
        ruleset { rule { script { if (member == blocked) { deny } permit } } }
"""
        for entry in ({"member": ["blocked"]}, {"profile": "{ member = blocked }"}):
            with self.subTest(entry=entry):
                d = self.start_daemon(body)
                stub = Stub(d)
                stub.set(users={"alice": {"password": "apw", **entry}}, result={"MSCH": "ACK"})
                with d.connect() as c:
                    self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")

    def prefetched_reply_after_cache_change(self, method, event, info_profile="{ valid until = 2001-01-01 }",
                                            reply_profile=None, status="FAIL", chpw_listener=None):
        """The CHAP or MS-CHAP reply arrives after the cached INFO user of the session left the cache.

        Without reply_profile the reply has no profile, so only the INFO user has the account dates.
        """
        from concurrent.futures import ThreadPoolExecutor

        tactype = {"chap": "CHAP", "mschap": "MSCH"}[method]
        cache = 11 if event == "expiry" else 120
        action = 'set $$TACPROFILE = "%s"' % reply_profile if reply_profile else "unset $$TACPROFILE"
        module = Stub.module(childs=(2, 2), script="""
        script out {
            if ($$TACTYPE == %s) { %s }
        }
""" % (tactype, action))
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        backend += "\t%s backend = mavis prefetch\n" % {"chap": "chap", "mschap": "ms-chap"}[method]
        d = self.start_daemon("\tmavis cache timeout = %d\n" % cache + module + backend + PERMIT + "\trealm dev { }\n",
                              listen={"dev": "realm = dev"})
        stub = Stub(d)
        user = {"password": "apw", "new_password": "new", "profile": info_profile}
        stub.set(users={"alice": user}, result={"MSCH": "ACK"}, hold=2)
        with d.connect(timeout=30.0) as c, ThreadPoolExecutor(max_workers=1) as pool:
            pending = pool.submit(getattr(c, method), "alice", "apw")
            self.wait_for_requests(stub, 2)
            if chpw_listener:
                # the INFO answer is in the cache of the session realm: the authorization sends no request
                self.shell(d)
                self.assertEqual([e["type"] for e in stub.requests()], ["INFO", tactype])
            if event == "chpw":
                with d.connect(listener=chpw_listener) as other:
                    other.ascii_login("alice", "", data=["apw", "new", "new"])
            else:
                time.sleep(cache + 1.5)
            stub.release(2)
            self.assertEqual(pending.result().status_name, status)
            if chpw_listener:
                # the change in another realm removed the INFO answer from the cache of this realm
                self.assertEqual(getattr(c, method)("alice", "apw").status_name, status)
        expected = [("INFO", "ACK"), (tactype, "ACK")] + ([("CHPW", "ACK")] if event == "chpw" else [])
        if chpw_listener:
            expected += [("INFO", "ACK"), (tactype, "ACK")]
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], expected)

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_keeps_info_expiry_after_a_password_change_in_the_session_realm(self):
        self.prefetched_reply_after_cache_change("mschap", "chpw")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_keeps_info_expiry_after_the_cache_period_ends(self):
        self.prefetched_reply_after_cache_change("mschap", "expiry")

    def test_chap_keeps_info_expiry_after_a_password_change_in_the_session_realm(self):
        self.prefetched_reply_after_cache_change("chap", "chpw")

    def test_chap_keeps_info_expiry_after_the_cache_period_ends(self):
        self.prefetched_reply_after_cache_change("chap", "expiry")

    def test_chap_active_account_passes_after_the_cache_period_ends(self):
        self.prefetched_reply_after_cache_change("chap", "expiry", info_profile="{ }", status="PASS")

    def test_chap_reply_expiry_applies_after_a_password_change_in_the_session_realm(self):
        self.prefetched_reply_after_cache_change("chap", "chpw", info_profile="{ }", reply_profile="{ valid until = 2001-01-01 }")

    def test_chap_active_account_passes_after_a_password_change_in_the_session_realm(self):
        self.prefetched_reply_after_cache_change("chap", "chpw", info_profile="{ }", status="PASS")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_active_account_passes_after_a_password_change_in_the_session_realm(self):
        self.prefetched_reply_after_cache_change("mschap", "chpw", info_profile="{ }", status="PASS")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_keeps_info_expiry_after_a_password_change_in_another_realm(self):
        self.prefetched_reply_after_cache_change("mschap", "chpw", chpw_listener="dev")

    def test_chap_keeps_info_expiry_after_a_password_change_in_another_realm(self):
        self.prefetched_reply_after_cache_change("chap", "chpw", chpw_listener="dev")

    def test_mfa_reply_keeps_the_groups_of_the_cached_user(self):
        """A group from INFO selects the users who need MFA; the CHAP and MFA replies have no groups."""
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == CHAP) { unset $$MEMBEROF }
            if ($$TACTYPE == MFA) { unset $$MEMBEROF }
        }
""")
        body = "\tmavis cache timeout = 120\n\tchap backend = mavis prefetch\n" + module + BACKEND + PERMIT + """
	acl needs-mfa { if (memberof == "cn=mfa,dc=example") permit }
	mavis mfa acl = needs-mfa
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "memberof": ["cn=mfa,dc=example"]}}, result={"MFA": "NAK"})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.chap("alice", "apw").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "CHAP", "MFA", "CHAP", "MFA"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_keeps_info_expiry_after_a_password_change_timeout(self):
        state = {"password": b"apw", "drop": ("CHPW",), "info_profile": b"{ valid until = 2001-01-01 }"}
        module, requests = self.remote_peer(state)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + backend + PERMIT
        d = self.start_daemon(body)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
        # the timeout record stops the cache, not the login: an active account passes with a new INFO
        state["info_profile"] = b"{ valid until = 2099-01-01 }"
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
        self.assertEqual(requests, ["CHPW", "INFO", "MSCH", "INFO", "MSCH"])

    def test_unsent_password_change_in_a_later_module_does_not_suspend_the_cache(self):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + """
        mavis module = remote {
            server { address = 127.0.0.1 port = 0 }
            script in { if ($$TACTYPE != CHPW) { skip } }
        }
""" + backend + PERMIT
        d = self.start_daemon(body, debug=DEBUG_MAVIS)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"CHPW": "NOTFOUND"})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            session = c.session()
            self.assertEqual(session.start(user="alice").status_name, "GETPASS")
            self.assertEqual(session.cont("").status_name, "GETDATA")
            self.assertIn(session.cont("apw").status_name, ("GETPASS", "GETDATA"))
            self.assertIn(session.cont("new").status_name, ("GETPASS", "GETDATA"))
            session.send(tacacs.Packet.authen_continue("new"))
            self.wait_for_requests(stub, 2)
        # the journal entry comes before the answer: an AUTH before the end of the change does not fill the cache
        self.wait_for_chpw_ends(d, 1)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        before = stub.count()
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        self.assertEqual(stub.count(), before)

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_keeps_info_directory_groups(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { unset $$MEMBEROF unset $$TACPROFILE }
        }
""")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + """
        ruleset { rule { script { if (memberof == "cn=blocked,dc=example") { deny } permit } } }
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "memberof": ["cn=blocked,dc=example"]}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_without_caching_in_the_child_realm_keeps_the_info_groups(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { unset $$MEMBEROF unset $$TACMEMBER }
        }
""")
        # a child realm takes a cache timeout from 0 to 10 as no caching
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + """
        group blocked { }
        realm dev { mavis cache timeout = 5 }
        ruleset { rule { script { if (memberof == "cn=blocked,dc=example" || member == blocked) { deny } permit } } }
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        # the reply keeps the INFO user with its groups and its attributes: MEMBEROF comes from the INFO reply
        for info, profile, status in (({"memberof": ["cn=blocked,dc=example"]}, {"profile": "{ }"}, "FAIL"),
                                      ({"member": ["blocked"]}, {"profile": "{ }"}, "FAIL"),
                                      ({"member": ["blocked"]}, {}, "FAIL"),
                                      ({"memberof": ["cn=blocked,dc=example"]}, {}, "FAIL"),
                                      ({"memberof": ["cn=other,dc=example"]}, {}, "PASS")):
            stub.set(users={"alice": dict(password="apw", **info, **profile)}, result={"MSCH": "ACK"})
            before = stub.count()
            with d.connect(listener="dev") as c:
                self.assertEqual(c.mschap("alice", "apw").status_name, status, (info, profile))
            self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()[before:]], [("INFO", "dev"), ("MSCH", "dev")])
        # with caching, the default realm keeps the INFO user and its groups
        stub.set(users={"alice": {"password": "apw", "member": ["blocked"], "profile": "{ }"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_does_not_repeat_an_unknown_info_group(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { unset $$TACMEMBER unset $$TACPROFILE }
        }
""")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + """
        ruleset { rule { script { if (member =~ /^newgrp/) { permit } deny } } }
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "member": ["newgrp"]}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_keeps_a_cached_login_password(self):
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
        stub.set(users={"alice": {"password": "apw"}}, result={"AUTH": "ERROR"})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "MSCH"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_denied_mschap_reply_keeps_the_password_change_dialog_of_the_cached_user(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { set $$TACPROFILE = "{ valid until = 2001-01-01 }" set $$PASSWORD_ONESHOT = 1 }
        }
""")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + backend + PERMIT
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
        with d.connect() as c:
            change = c.session()
            self.assertEqual(change.start(user="alice").status_name, "GETPASS")
            self.assertEqual(change.cont("").status_name, "GETDATA")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "MSCH"])

    def test_chap_reply_keeps_the_password_change_dialog_of_the_cached_user(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == CHAP) { set $$PASSWORD_ONESHOT = 1 }
        }
""")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n\tchap backend = mavis prefetch\n" + module + backend + PERMIT
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
            self.assertEqual(c.chap("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            change = c.session()
            self.assertEqual(change.start(user="alice").status_name, "GETPASS")
            self.assertEqual(change.cont("").status_name, "GETDATA")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "CHAP"])

    def test_mfa_reply_keeps_the_password_change_dialog_of_the_cached_user(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MFA) { set $$PASSWORD_ONESHOT = 1 }
        }
""")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n\tmavis mfa = yes\n" + module + backend + PERMIT
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MFA": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        with d.connect() as c:
            change = c.session()
            self.assertEqual(change.start(user="alice").status_name, "GETPASS")
            self.assertEqual(change.cont("").status_name, "GETDATA")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "MFA"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_delayed_mschap_keeps_the_newer_cached_user(self):
        from concurrent.futures import ThreadPoolExecutor

        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + Stub.module(childs=(2, 2)) + BACKEND + """
        group operators { }
        group readers { }
        ruleset { rule { script { if (member == operators) { permit } deny } } }
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "member": ["operators"]}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
            stub.set(users={"alice": {"password": "apw", "member": ["operators"]}}, result={"MSCH": "ACK"}, hold=2)
            with ThreadPoolExecutor(max_workers=1) as pool:
                pending = pool.submit(c.mschap, "alice", "apw")
                self.wait_for_requests(stub, 2)
                stub.set(users={"alice": {"password": "apw", "member": ["readers"]}})
                with d.connect() as other:
                    self.assertEqual(other.pap("alice", "apw").status_name, "FAIL")
                stub.release(2)
                pending.result()
        # the cache keeps the newer user: authorization needs no INFO request
        before = stub.count()
        with d.connect() as c:
            self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "FAIL")
        self.assertEqual(stub.requests()[before:], [])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_keeps_info_directory_groups_after_a_password_change_timeout(self):
        state = {"password": b"apw", "drop": ("CHPW",), "info_memberof": b'"cn=blocked,dc=example"',
                 "mschap_memberof": b'"cn=other,dc=example"'}
        module, requests = self.remote_peer(state)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + backend + """
        ruleset { rule { script { if (memberof == "cn=blocked,dc=example") { deny } permit } } }
"""
        d = self.start_daemon(body)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "", data=["apw", "new", "new"]).status_name, "FAIL")
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
        # the timeout record stops the cache, not the login: a permitted group passes with a new INFO
        state["info_memberof"] = b'"cn=allowed,dc=example"'
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
        self.assertEqual(requests, ["CHPW", "INFO", "MSCH", "INFO", "MSCH"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_check_does_not_create_a_realm_group(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH && $$USER == alice) { set $$TACPROFILE = "{ member = newgrp }" }
        }
""")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + """
        ruleset { rule { script { if (member =~ /^newgrp/) { permit } deny } } }
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}, "bob": {"password": "bpw", "member": ["newgrp"]}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
            self.assertEqual(c.mschap("bob", "bpw").status_name, "FAIL")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_cleanup_keeps_worker_for_user_networks(self):
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n"
        d = self.start_daemon(body + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            workers = dict(d.workers())
            profile = "{ net localnet { address = 198.18.0.0/15 } }"
            stub.set(users={"alice": {"password": "apw", "profile": profile}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            self.assertEqual(dict(d.workers()), workers)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "MSCH", "MSCH", "MSCH"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_check_ignores_time_specifications(self):
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n"
        d = self.start_daemon(body + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            workers = dict(d.workers())
            profile = '{ time morning { "* * * * *" } time evening { "* * * * *" } }'
            stub.set(users={"alice": {"password": "apw", "profile": profile}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            self.assertEqual(dict(d.workers()), workers)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "MSCH", "MSCH", "MSCH"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_check_ignores_group_conditions_and_tags(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) {
                set $$TACPROFILE = "{ tag = discarded member = newgrp profile { script { if (member == newgrp) { permit } deny } } }"
            }
        }
""")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + PERMIT
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_cleanup_keeps_worker_for_groups_and_tags(self):
        for profile in ("{ member = newgrp }", "{ tag = discarded }"):
            with self.subTest(profile=profile):
                body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n"
                d = self.start_daemon(body + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
                stub = Stub(d)
                stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
                with d.connect() as c:
                    self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
                    workers = dict(d.workers())
                    stub.set(users={"alice": {"password": "apw", "profile": profile}}, result={"MSCH": "ACK"})
                    self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
                    stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
                    self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
                    self.assertEqual(dict(d.workers()), workers)
                self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "MSCH", "MSCH", "MSCH"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_check_resolves_groups_from_the_same_reply(self):
        module = Stub.module(childs=(1, 1), script=r"""
        script out {
            if ($$TACTYPE == MSCH) {
                set $$TACMEMBER = "\"newgrp\""
                set $$TACPROFILE = "{ profile { script { if (member == newgrp) { permit } permit } } }"
            }
        }
""")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + PERMIT
        body += "\trealm dev { mavis cache timeout = 60 ms-chap backend = mavis prefetch }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        Stub(d).set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
        self.assertEqual([entry["type"] for entry in Stub(d).requests()], ["INFO", "MSCH"])

    @unittest.skipUnless(LINUX and "address" in sanitizers("tac_plus-ng") and "crypto" in features(),
                         "MS-CHAP leak checks need AddressSanitizer and WITH_CRYPTO on Linux")
    def test_mschap_validity_check_frees_profile_scripts(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) {
                set $$TACPROFILE = "{ profile { script { set priv-lvl = 15 permit } } }"
            }
        }
""")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + PERMIT
        previous = os.environ.get("ASAN_OPTIONS")
        os.environ["ASAN_OPTIONS"] = "detect_leaks=1:fast_unwind_on_malloc=0"
        try:
            d = self.start_daemon(body, check=False)
        finally:
            if previous is None:
                del os.environ["ASAN_OPTIONS"]
            else:
                os.environ["ASAN_OPTIONS"] = previous
        Stub(d).set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        (worker,) = d.workers().items()
        for _ in range(3):
            with d.connect() as c:
                self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
        self.assertEqual(dict(d.workers()), dict([worker]))
        leaks = worker_leaks(self, d, worker)
        self.assertEqual([leak for leak in leaks if " in parse_user_profile_validity " in leak], [])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_check_keeps_regex_case_for_other_users(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { set $$TACPROFILE = "{ regex-match-case = no }" }
        }
""")
        body = "\tregex-match-case = yes\n\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n"
        body += module + BACKEND + PERMIT
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}, "bob": {"password": "bpw",
                  "profile": "{ profile { script { if (cmd =~ /^DENY/) { deny } permit } } }"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
            self.assertEqual(c.pap("bob", "bpw").status_name, "PASS")
            self.assertEqual(c.author("bob", ["service=shell", "cmd=deny"]).status_name, "PASS_ADD")
            self.assertEqual(c.author("bob", ["service=shell", "cmd=DENY"]).status_name, "FAIL")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_check_keeps_the_regex_budget(self):
        # each regex has the size 1000: four fill the budget of one answer
        for count, status in ((4, "PASS"), (5, "FAIL")):
            with self.subTest(count=count):
                profile = "{ profile { %s } }" % regex_script(["(a{0,250}){0,4}"] * count)
                module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { set $$TACPROFILE = "%s" }
        }
""" % profile.replace("\\", "\\\\").replace('"', '\\"'))
                body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + PERMIT
                d = self.start_daemon(body)
                stub = Stub(d)
                stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
                with d.connect() as c:
                    self.assertEqual(c.mschap("alice", "apw").status_name, status)
                self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "MSCH"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_check_ignores_dates_inside_values_and_scripts(self):
        profiles = ("{ password login = clear valid }", '{ message = "valid until = 2001-01-01" }',
                    "{ profile { script { if (cmd =~ /valid until = 2001-01-01{1,2}/) { deny } permit } } valid until = 2099-01-01 }")
        for profile in profiles:
            with self.subTest(profile=profile):
                quoted = profile.replace("\\", "\\\\").replace('"', '\\"')
                module = Stub.module(childs=(1, 1), script='''
        script out {
            if ($$TACTYPE == MSCH) { set $$TACPROFILE = "%s" }
        }
''' % quoted)
                body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + PERMIT
                d = self.start_daemon(body)
                stub = Stub(d)
                stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
                with d.connect() as c:
                    self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_reads_account_dates_from_aliases_and_after_password_values(self):
        # a parse error also gives FAIL: each syntax also has a valid date that gives PASS
        profiles = (("{ date_limit }", "2001-01-01", "2099-01-01"), ("{ valid from = DATE }", "2099-01-01", "2001-01-01"),
                    ("{ valid = DATE }", "2099-01-01", "2001-01-01"),
                    ("{ password login = clear valid valid until = DATE }", "2001-01-01", "2099-01-01"))
        for profile, expired, active in profiles:
            for date, status in ((expired, "FAIL"), (active, "PASS")):
                with self.subTest(profile=profile, date=date):
                    module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { set $$TACPROFILE = "%s" }
        }
""" % profile.replace("DATE", date))
                    body = "\talias date_limit { valid until = %s }\n\tmavis cache timeout = 120\n" % date
                    body += module + BACKEND + PERMIT + "\tms-chap backend = mavis prefetch\n"
                    body += "\trealm dev { mavis cache timeout = 60 ms-chap backend = mavis prefetch }\n"
                    d = self.start_daemon(body, listen={"dev": "realm = dev"})
                    stub = Stub(d)
                    stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
                    with d.connect(listener="dev") as c:
                        self.assertEqual(c.mschap("alice", "apw").status_name, status)

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_check_consumes_regex_directives_without_changing_case(self):
        cases = (("{ valid regex-match-case = no until = 2001-01-01 }", "FAIL"),
                 ("{ valid regex-match-case = no until = 2099-01-01 }", "PASS"),
                 ("regex-match-case = yes { valid until = 2099-01-01 }", "PASS"),
                 ("{ valid until = 2099-01-01 } regex-match-case = yes", "PASS"))
        for profile, status in cases:
            with self.subTest(profile=profile):
                module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { set $$TACPROFILE = "%s" }
        }
""" % profile)
                body = "\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT
                body += "\tms-chap backend = mavis prefetch\n"
                body += "\trealm dev { mavis cache timeout = 60 ms-chap backend = mavis prefetch }\n"
                # the regexes ignore the case from the start
                d = self.start_daemon(body, listen={"dev": "realm = dev"}, top="regex-match-case = no\n")
                stub = Stub(d)
                stub.set(users={"alice": {"password": "apw"}, "bob": {"password": "bpw",
                          "profile": "{ profile { script { if (cmd =~ /^DENY/) { deny } permit } } }"}}, result={"MSCH": "ACK"})
                with d.connect(listener="dev") as c:
                    self.assertEqual(c.mschap("alice", "apw").status_name, status)
                    # the regex in the profile of bob still ignores the case
                    self.assertEqual(c.pap("bob", "bpw").status_name, "PASS")
                    for cmd, result in (("cmd=show", "PASS_ADD"), ("cmd=deny", "FAIL"), ("cmd=DENY", "FAIL")):
                        self.assertEqual(c.author("bob", ["service=shell", cmd]).status_name, result)

    @unittest.skipUnless("crypto" in features() and "openssl" in features(), "MS-CHAP and type 6 need WITH_CRYPTO and OpenSSL")
    def test_mschap_validity_check_reads_a_type6_value_ending_in_a_backslash(self):
        body = "\ttype6-key = demo\n\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n"
        d = self.start_daemon(body + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
        profile = "{ enable 15 = 6 '%s' }" % TYPE6_ALICEPW_BACKSLASH
        stub.set(users={"alice": {"password": "apw", "profile": profile}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_validity_check_reads_a_brace_as_a_message_value(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MSCH) { set $$TACPROFILE = "{ message = } }" }
        }
""")
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + module + BACKEND + PERMIT
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_profile_parse_error_keeps_the_cached_user(self):
        body = "\tmavis cache timeout = 120\n\tms-chap backend = mavis prefetch\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
        profile = "{ profile { script { if (member == missing) { permit } deny } } }"
        stub.set(users={"alice": {"password": "apw", "profile": profile}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "FAIL")
        stub.set(users={"alice": {"password": "apw", "profile": "{ }"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.mschap("alice", "apw").status_name, "PASS")
        # no second INFO: the cached user stayed
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "MSCH", "MSCH", "MSCH"])

    @needs_loopback_net
    def test_radius_chap_keeps_backend_error_for_an_expired_account(self):
        from tactest import radius
        import hashlib

        body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + f"""
\tinclude = "{DICTIONARY}"
\tchap backend = mavis prefetch
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
\trealm dev {{ chap backend = mavis prefetch }}
"""
        d = self.start_daemon(body, listen={"radius": "realm = dev protocol = UDP"})
        stub = Stub(d)
        challenge = b"test challenge"
        response = b"\x01" + hashlib.md5(b"\x01apw" + challenge).digest()
        for result, code in (("ERROR", 52), ("ACK", 3)):
            with self.subTest(result=result):
                stub.set(users={"alice": {"password": "apw", "profile": "{ valid until = 2001-01-01 }"}},
                         result={"CHAP": result})
                req = radius.Packet(radius.ACCESS_REQUEST)
                req.attributes = [(radius.USER_NAME, b"alice"), (3, response), (60, challenge)]
                with d.radius(SECRET, listener="radius", source=NAS) as client:
                    reply = client.exchange(req, message_authenticator=True)
                self.assertEqual(reply.code, code, reply)
                if result == "ERROR":
                    self.assertEqual(reply.get(101), [struct.pack("!I", 506)])

    @needs_loopback_net
    def test_radius_pap_keeps_backend_error_for_an_expired_account(self):
        body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + f"""
\tinclude = "{DICTIONARY}"
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
\trealm dev {{
\t\tmavis cache timeout = 120
\t\tlogin backend = mavis prefetch
\t\tuser bob {{ password login = clear bpw valid until = 2001-01-01 }}
\t\tuser carol {{ password login = clear cpw }}
\t}}
"""
        d = self.start_daemon(body, listen={"radius": "realm = dev protocol = UDP"})
        stub = Stub(d)
        # alice and bob have expired, dave and carol have not; the third alice login uses the cached password
        for user, result, code in (("alice", "ERROR", 52), ("alice", "ACK", 3), ("alice", "ACK", 3),
                                   ("dave", "ACK", 2), ("bob", "ACK", 3), ("carol", "ACK", 2)):
            with self.subTest(user=user, result=result):
                stub.set(users={"alice": {"password": "apw", "profile": "{ valid until = 2001-01-01 }"},
                                "dave": {"password": "dpw"}}, result={"AUTH": result})
                with d.radius(SECRET, listener="radius", source=NAS) as client:
                    reply = client.access_request(user, user[0] + "pw", message_authenticator=True)
                self.assertEqual(reply.code, code, reply)
                if result == "ERROR":
                    self.assertEqual(reply.get(101), [struct.pack("!I", 506)])
        self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub.requests()],
                         [("INFO", "alice", "ACK"), ("AUTH", "alice", "ERROR"), ("AUTH", "alice", "ACK"),
                          ("INFO", "dave", "ACK"), ("AUTH", "dave", "ACK")])

    def test_challenge_without_text_keeps_oneshot_for_the_dialog(self):
        module = Stub.module(childs=(1, 1), script="""
\t\tscript out {
\t\t\tif ($$TACTYPE == CHAL) { set $$PASSWORD_ONESHOT = 1 }
\t\t}
""")
        body = module + BACKEND + PERMIT + """
\tlogin backend = mavis chalresp chpass
\tuser alice { password login = mavis }
\trealm dev { }
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, result={"AUTH": "NAK"})
        with d.connect(listener="dev") as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["CHAL", "AUTH"])

    def test_textless_oneshot_challenge_uses_backend_after_a_cache_fill(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == CHAL) { set $$PASSWORD_ONESHOT = 1 }
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT
        body += "\trealm dev { login backend = mavis prefetch chalresp }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "otp"}})
        with d.connect(listener="dev") as c:
            session = c.session()
            self.assertEqual(session.start(user="alice").status_name, "GETPASS")
            stub.set(users={"alice": {"password": "reusable", "profile": "{ password login = clear reusable }"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.pap("alice", "reusable").status_name, "PASS")
            stub.set(users={"alice": {"password": "otp"}})
            self.assertEqual(session.cont("otp").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "CHAL", "AUTH", "AUTH"])

    def test_challenge_mustchange_without_text_keeps_the_prefetched_user(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE != CHAL) { unset $$PASSWORD_MUSTCHANGE }
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT
        body += "\trealm dev { login backend = mavis prefetch chalresp }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "mustchange": True}})
        with d.connect(listener="dev") as c:
            session = c.session()
            self.assertEqual(session.start(user="alice").status_name, "GETPASS")
            self.assertEqual(session.cont("apw").status_name, "GETDATA")
            session.cont(abort=True)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "CHAL", "AUTH"])

    def test_password_change_does_not_cache_an_unchanged_clear_password(self):
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == CHPW) {
				set $$TACPROFILE = "{ password login = clear apw }"
				unset $$PASSWORD_MUSTCHANGE
			}
		}
""")
        body = "\tmavis cache timeout = 120\n" + module + BACKEND + PERMIT
        body += "\trealm dev { login backend = mavis prefetch }\n"
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "new_password": "new", "mustchange": True,
                                  "profile": "{ password login = clear apw }"}})
        with d.connect(listener="dev") as c:
            c.ascii_login("alice", "apw", data=["new", "new"])
        # the backend changed the password; the login result is not checked, the daemon can refuse the profile
        self.assertEqual([(e["result"], e["new_password"]) for e in stub.requests(type="CHPW")], [("ACK", True)])
        stub.set(users={"alice": {"password": "new"}})
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "FAIL")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        self.assertGreaterEqual(stub.count(type="INFO"), 2)

    @needs_loopback_net
    def test_inherited_mschap_uses_the_ntlm_backend(self):
        perl = shutil.which("perl")
        if not perl or not {"crypto", "openssl"} <= features():
            self.skipTest("The MS-CHAP backend needs Perl and a build with WITH_CRYPTO and OpenSSL")
        harness = os.path.dirname(tacacs.__file__)
        helper = self.scratch_file("ntlm_auth", f"#!{sys.executable}\n" + """
import sys

sys.path.insert(0, %r)
import crypto   # not the tactest package: its import enters a port space (mavis gives only the setenv variables)

fields = dict(line.rstrip().split(": ", 1) for line in sys.stdin if ": " in line)
challenge = bytes.fromhex(fields["LANMAN-Challenge"])
response = bytes.fromhex(fields["NT-Response"])
password = {"alice": "apw"}.get(fields["Username"])
ok = password and len(challenge) == 8 and response == crypto.challenge_response(challenge, crypto.nt_hash(password))
print("Authenticated: Yes" if ok else "Authenticated: No")
if ok and fields.get("Request-User-Session-Key") == "Yes":
    print("User-Session-Key:", crypto.md4(crypto.nt_hash(password)).hex())
print(".")
""" % harness)
        os.chmod(helper, 0o755)
        lib = os.path.join(prefix(), "lib", "mavis")
        backend = os.path.join(lib, "mavis_tacplus-ng_ntlmauth.pl")
        body = Stub.module(childs=(1, 1)) + f"""
	include = "{DICTIONARY}"
	device radius-nas {{
		address = {NAS}
		radius.key = {SECRET}
	}}
	mavis module ntlm = external {{
		exec = "{perl}" "{perl}" "-I{lib}" "{backend}"
		setenv NTLM_AUTH = "{helper}"
		childs min = 1
		childs max = 1
	}}
	mavis cache timeout = 120
	ms-chap backend = mavis
	realm dev {{ }}
""" + PERMIT
        d = self.start_daemon(body, listen={"dev": "realm = dev", "radius": "realm = dev protocol = UDP"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        for listener, version in ((None, 2), ("dev", 2), ("dev", 1), (None, 1)):
            with self.subTest(listener=listener, version=version), d.connect(listener=listener) as c:
                self.assertEqual(c.mschap("alice", "apw", version=version).status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.mschap("alice", "wrong").status_name, "FAIL")
        request = mschapv2_request("alice", "apw")
        with d.radius(SECRET, listener="radius", source=NAS) as client:
            r = client.exchange(request, message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", r)
        self.assert_mschapv2_reply_keys(request, r, "apw")
        self.assertEqual([e["realm"] for e in stub.requests(type="INFO")], ["default", "dev"])

    def assert_mschapv2_reply_keys(self, request, reply, password):
        from tactest import crypto
        from test_random import microsoft_attributes
        import hashlib

        auth_challenge = microsoft_attributes(request, 11)[0]
        response = microsoft_attributes(request, 25)[0]
        peer_challenge, nt_response = response[2:18], response[26:50]
        challenge = crypto.mschapv2_challenge_hash(peer_challenge, auth_challenge, b"alice")
        password_hashhash = crypto.md4(crypto.nt_hash(password))
        digest = hashlib.sha1(password_hashhash + nt_response + b"Magic server to client signing constant").digest()
        authenticator = hashlib.sha1(digest + challenge + b"Pad to make it do more than one iteration").hexdigest().upper()
        self.assertEqual(microsoft_attributes(reply, 26), [response[:1] + b"S=" + authenticator.encode()])
        master = hashlib.sha1(password_hashhash + nt_response + b"This is the MPPE Master Key").digest()[:16]
        for attribute, magic in ((16, b"On the client side, this is the receive key; on the server side, it is the send key."),
                                 (17, b"On the client side, this is the send key; on the server side, it is the receive key.")):
            with self.subTest(attribute=attribute):
                values = microsoft_attributes(reply, attribute)
                self.assertEqual(len(values), 1)
                salt, encrypted = values[0][:2], values[0][2:]
                previous = request.authenticator + salt
                plain = b""
                for offset in range(0, len(encrypted), 16):
                    block = encrypted[offset:offset + 16]
                    mask = hashlib.md5(SECRET.encode() + previous).digest()
                    plain += bytes(a ^ b for a, b in zip(block, mask))
                    previous = block
                expected = hashlib.sha1(master + bytes(40) + magic + bytes([0xf2]) * 40).digest()[:16]
                self.assertEqual(plain, b"\x10" + expected + bytes(15))
    @needs_loopback_net
    @unittest.skipUnless({"crypto", "openssl"} <= features(), "RADIUS MS-CHAP needs a build with WITH_CRYPTO and OpenSSL")
    def test_mschap_backend_with_an_nt_hash_returns_the_radius_keys(self):
        from tactest import crypto

        nt_hash = crypto.nt_hash("apw").hex()
        module = Stub.module(childs=(1, 1), script=f"""
		script out {{
			if ($$TACTYPE == MSCH) {{ set $$PASSWORD = "{nt_hash}" }}
		}}
""")
        body = module + BACKEND + PERMIT + f"""
	include = "{DICTIONARY}"
	device radius-nas {{ address = {NAS} radius.key = {SECRET} }}
	ms-chap backend = mavis
	realm dev {{ }}
"""
        d = self.start_daemon(body, listen={"radius": "realm = dev protocol = UDP"})
        Stub(d).set(users={"alice": {"password": "apw"}}, result={"MSCH": "ACK"})
        request = mschapv2_request("alice", "apw")
        with d.radius(SECRET, listener="radius", source=NAS) as client:
            reply = client.exchange(request, message_authenticator=True)
        self.assertEqual(reply.code_name, "Access-Accept", reply)
        self.assert_mschapv2_reply_keys(request, reply, "apw")

    def test_inherited_user_filter_checks_the_session_realm(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	realm dev { }
	acl filter_user { if (realm == dev) deny permit }
	mavis user filter = filter_user
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("AUTH", "default")])

    def test_expired_cached_fallback_user_does_not_hide_backend_error(self):
        body = Stub.module(childs=(2, 2)) + BACKEND + PERMIT + """
	realm dev {
		mavis cache timeout = 11
	}
"""
        d = self.start_daemon(body, listen={"dev": "realm = dev"}, top="cleanup interval = 120\n")
        stub = Stub(d)
        stub.set(result={"alice:AUTH": "ERROR"}, hold=1)
        with d.connect(listener="dev") as c:
            s = c.session()
            s.send(tacacs.Packet.authen_start(user="alice", data="apw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                             version=tacacs.VERSION_ONE))
            deadline = time.monotonic() + 5
            while not stub.count() and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertEqual([e["result"] for e in stub.requests()], ["ERROR"])
            stub.set(users={"alice": {"password": "apw", "profile": "{ fallback-only }"}})
            with d.connect(listener="dev") as other:
                self.assertEqual(other.pap("alice", "apw").status_name, "FAIL")
            self.assertEqual([e["result"] for e in stub.requests()], ["ERROR", "ACK"])
            time.sleep(12)
            stub.release(1)
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "ERROR")

    def test_realm_without_a_module_under_a_child_with_a_module(self):
        """Lab supplies the module to leaf. Each realm caches its own answer."""
        body = self.policy().replace("\t\truleset {\n\t\t\trule", "\t\trealm leaf {\n\t\t}\n\t\truleset {\n\t\t\trule", 1)
        self.assertIn("realm leaf", body)
        d, stub, stub2 = self.start(body, {"lab": "realm = lab", "leaf": "realm = leaf"})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        with d.connect(listener="leaf") as c:
            self.assertEqual(c.pap("alice", "bpw").status_name, "PASS")
        self.assertEqual(self.shell(d, "leaf"), ("PASS_ADD", ["priv-lvl=15"]))
        with d.connect(listener="lab") as c:
            self.assertEqual(c.pap("alice", "bpw").status_name, "PASS")
        self.assertEqual(self.shell(d, "lab"), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual([(e["type"], e["realm"]) for e in stub2.requests()], [("AUTH", "leaf"), ("AUTH", "lab")])
        self.assert_parent_cache_unchanged(d, stub)


RADIUS_NAS = """
	include = "%s"
	device radius-nas {
		address = %s
		radius.key = %s
	}
""" % (os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg"), DACL_NAS, DACL_SECRET)


def download_dacl_at(test, listener, source=DACL_NAS, daemon=None):
    """A dACL download of demoacl from source; the code and the Cisco AV pairs of the answer."""
    event = b"aaa:event=acl-download"
    r = test.radius(DACL_SECRET, daemon=daemon, listener=listener, source=source).access_request(
        "#ACSACL#demoacl-00000000", "", message_authenticator=True,
        attributes=[(VENDOR_SPECIFIC, struct.pack("!IBB", CISCO_VENDOR, 1, len(event) + 2) + event)])
    return r.code_name, b"".join(r.get(VENDOR_SPECIFIC) or [])


@needs_loopback_net
class RealmAttributeOfTheSession(DaemonTestCase):
    """The REALM attribute names the session realm, also when a parent realm has the module."""

    UDP = True
    LISTEN = {"lab": "realm = lab", "labudp": "protocol = UDP realm = lab"}
    CONFIG = RADIUS_NAS + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	realm lab { }
"""

    def test_user_query(self):
        stub = Stub(self.daemon)
        stub.set(users={"alice": {"password": "pw"}})
        self.assertEqual(self.connect(listener="lab").ascii_login("alice", "pw").status_name, "PASS")
        self.assertEqual([e["realm"] for e in stub.requests("AUTH")], ["lab"])

    def test_dacl_query(self):
        stub = Stub(self.daemon)
        stub.set(dacls={"demoacl": '{ data = "%s" }' % DACL_ACE})
        self.assertEqual(download_dacl_at(self, "labudp")[0], "Access-Accept")
        self.assertEqual([e["realm"] for e in stub.requests("DACL")], ["lab"])


class UserFilterOfTheSessionRealm(DaemonTestCase):
    """A child realm without a module uses its own "mavis user filter"."""

    LISTEN = {"lab": "realm = lab"}
    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	acl nobob { if (user == bob) deny permit }
	realm lab {
		mavis user filter = nobob
	}
"""

    def test_child_filter_stops_the_query(self):
        stub = Stub(self.daemon)
        stub.set(users={"bob": {"password": "pw"}})
        self.assertEqual(self.connect(listener="lab").ascii_login("bob", "pw").status_name, "FAIL")
        self.assertEqual(stub.requests("AUTH"), [])
        self.assertEqual(self.connect().ascii_login("bob", "pw").status_name, "PASS")
        self.assertEqual([e["realm"] for e in stub.requests("AUTH")], ["default"])



class UserBackendOfTheSessionRealm(DaemonTestCase):
    """The "user backend" setting of the session realm decides if an unknown user goes to the backend."""

    CONFIG = None
    LISTEN = {"lab": "realm = lab"}

    def test_child_with_mavis_under_a_local_parent(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + PERMIT + """
	user backend = local
	realm lab {
		user backend = mavis
		login backend = mavis
	}
""", listen=self.LISTEN)
        stub = Stub(d)
        stub.set(users={"bob": {"password": "pw"}})
        with d.connect(listener="lab") as c:
            self.assertEqual(c.ascii_login("bob", "pw").status_name, "PASS")
        self.assertEqual([(e["type"], e["realm"]) for e in stub.requests()], [("AUTH", "lab")])

    def test_no_user_backend_setting_sends_no_query(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + PERMIT)
        stub = Stub(d)
        stub.set(users={"bob": {"password": "pw"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("bob", "pw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("bob", "pw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.author("bob", ["service=shell", "cmd="]).status_name, "FAIL")
        self.assertEqual(stub.requests(), [])


@needs_loopback_net
class HostLookupWithoutBackendAcl(DaemonTestCase):
    """A MAVIS host lookup uses the module of the realm; "mavis backend acl" does not apply to it."""

    CONFIG = Stub.module(childs=(1, 1)) + PERMIT + """
	device mavis6 {
		address = 127.0.0.6
		mavis backend = yes
	}
	user alice {
		password pap = clear alicepw
	}
	acl byuser { if (user == alice) permit deny }
	mavis backend acl = byuser
"""

    def test_host_lookup_with_a_user_acl(self):
        stub = Stub(self.daemon)
        stub.set(hosts={"127.0.0.6": "{ key = hostkey }"})
        with self.daemon.connect(source="127.0.0.6", key="hostkey") as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        self.assertEqual([e["result"] for e in stub.requests(type="HOST")], ["ACK"])


@needs_loopback_net
class HostAnswerOfAnotherType(DaemonTestCase):
    """An OK answer to a HOST request with another TACTYPE does not permit the device."""

    CONFIG = Stub.module(childs=(1, 1), script='\t\tscript out { if ($$TACTYPE == "HOST") set $$TACTYPE = "INFO" }') + PERMIT + """
	device mavis6 {
		address = 127.0.0.6
		mavis backend = yes
	}
	user alice {
		password pap = clear alicepw
	}
"""

    def test_answer_of_another_type_refuses_the_device(self):
        stub = Stub(self.daemon)
        stub.set(hosts={"127.0.0.6": "{ key = hostkey }"})
        with self.assertRaises((tacacs.Closed, ConnectionError)):
            with self.daemon.connect(source="127.0.0.6", key="hostkey") as c:
                c.pap("alice", "alicepw")
        self.assertEqual([e["result"] for e in stub.requests(type="HOST")], ["ACK"])


OTHER = "127.0.0.77"


@needs_loopback_net
class CachedUserOfTheSelectedModule(DaemonTestCase):
    """A cached MAVIS user answers only for the module that "mavis backend acl" selects for the session."""

    CONFIG = None
    OTHER_DEVICE = "\tdevice other {\n\t\taddress = %s\n\t\tkey = $key\n\t}\n" % OTHER

    def pap(self, d, password, source="127.0.0.1", listener=None):
        with d.connect(source=source, listener=listener) as c:
            return c.pap("alice", password).status_name

    def denied_device_daemon(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + f"""
\tprofile any {{
\t\tscript {{ if (service == shell) {{ set priv-lvl = 1 }} permit }}
\t}}
\truleset {{
\t\trule {{ script {{ profile = any permit }} }}
\t}}
\tinclude = "{DICTIONARY}"
\tdevice radius-nas {{
\t\taddress = {NAS}
\t\tkey = $key
\t\tradius.key = {SECRET}
\t}}
\tdevice other {{
\t\taddress = {OTHER}
\t\tkey = $key
\t\tradius.key = {SECRET}
\t}}
\tacl not-other {{ if (device == other) deny permit }}
\tmavis backend acl = not-other
\tuser bob {{
\t\tpassword login = clear bpw
\t\tpassword pap = login
\t}}
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        # the profile of the answer has the CHAP password
        stub.set(users={"alice": {"password": "apw", "profile": "{ password chap = clear apw }"}})
        return d, stub

    def test_denied_device_gets_no_user_without_a_cache_entry(self):
        d, stub = self.denied_device_daemon()
        self.assertEqual(self.pap(d, "apw", OTHER), "FAIL")
        self.assertEqual(stub.requests(), [])

    def test_denied_device_does_not_get_the_cached_user(self):
        d, stub = self.denied_device_daemon()
        self.assertEqual(self.pap(d, "apw"), "PASS")
        attempts = {
            "pap": lambda c: c.pap("alice", "apw"),
            "chap": lambda c: c.chap("alice", "apw"),
            "author": lambda c: c.author("alice", ["service=shell", "cmd="]),
        }
        for name, attempt in attempts.items():
            with self.subTest(request=name), d.connect(source=OTHER) as c:
                self.assertEqual(attempt(c).status_name, "FAIL", "the ACL denies the module, the cache answers")
        # the permitted device still uses the cache entry
        expected = {"pap": "PASS", "chap": "PASS", "author": "PASS_ADD"}
        for name, attempt in attempts.items():
            with self.subTest(request=name), d.connect() as c:
                self.assertEqual(attempt(c).status_name, expected[name])
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"])

    def test_configured_user_logs_in_from_the_denied_device(self):
        d, stub = self.denied_device_daemon()
        for source in (OTHER, "127.0.0.1"):
            with self.subTest(source=source), d.connect(source=source) as c:
                self.assertEqual(c.pap("bob", "bpw").status_name, "PASS")
            with self.subTest(source=source), d.connect(source=source) as c:
                self.assertEqual(c.author("bob", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        self.assertEqual(stub.requests(), [])

    def test_denied_nas_does_not_get_the_cached_radius_user(self):
        d, stub = self.denied_device_daemon()
        for source, code in ((NAS, "Access-Accept"), (OTHER, "Access-Reject"), (NAS, "Access-Accept")):
            with d.radius(SECRET, tcp=True, source=source) as client:
                self.assertEqual(client.access_request("alice", "apw", message_authenticator=True).code_name, code, source)
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"])

    def child_module_daemon(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + self.OTHER_DEVICE + """
	realm lab {
		acl only-other { if (device == other) permit }
		mavis backend acl = only-other
""" + Stub2.module(childs=(1, 1)) + BACKEND + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw"}})
        stub2.set(users={"alice": {"password": "bpw"}})
        return d, stub, stub2

    def test_child_module_answers_after_a_cache_entry_of_the_parent_module(self):
        d, stub, stub2 = self.child_module_daemon()
        self.assertEqual(self.pap(d, "apw", listener="lab"), "PASS")
        self.assertEqual(self.pap(d, "apw", OTHER, "lab"), "FAIL", "the password of the parent module logs in from other")
        self.assertEqual(self.pap(d, "bpw", OTHER, "lab"), "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"])
        self.assertEqual([e["type"] for e in stub2.requests()], ["AUTH", "AUTH"])

    def test_fallback_user_of_the_other_module_does_not_stop_the_answer(self):
        d, stub, stub2 = self.child_module_daemon()
        stub.set(users={"alice": {"password": "apw", "profile": "{ fallback-only }"}})
        for _ in range(2):
            self.assertEqual(self.pap(d, "apw", listener="lab"), "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"], "the parent module answer is not in the cache")
        self.assertEqual(self.pap(d, "bpw", OTHER, "lab"), "PASS")
        self.assertEqual([e["type"] for e in stub2.requests()], ["AUTH"])

    def test_each_module_answers_from_the_cache_for_its_devices(self):
        d, stub, stub2 = self.child_module_daemon()
        for _ in range(2):
            self.assertEqual(self.pap(d, "apw", listener="lab"), "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"])
        for _ in range(2):
            self.assertEqual(self.pap(d, "bpw", OTHER, "lab"), "PASS")
        self.assertEqual([e["type"] for e in stub2.requests()], ["AUTH"])
        # one cache entry for each module in the realm: the answer of the child module did not replace the entry of the parent module
        for password, source in (("apw", "127.0.0.1"), ("bpw", OTHER)):
            self.assertEqual(self.pap(d, password, source, "lab"), "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"])
        self.assertEqual([e["type"] for e in stub2.requests()], ["AUTH"])

    def test_timed_out_password_change_keeps_the_user_of_the_other_module_out_of_the_session(self):
        state = {"password": b"old"}
        child, requests = TimedOutPasswordChange.remote_peer(self, state)
        chpass = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        parent = Stub.module(childs=(1, 1), script="\t\tscript out { set $$DN = \"cn=parent\" }\n")
        # no cleanup run during the change: the expired entry stays until mavis_uncache_user() finds it
        body = "\tcleanup interval = 600\n\tmavis cache timeout = 120\n" + parent + chpass + PERMIT + self.OTHER_DEVICE + """
	log dn {
		destination = "$tmp/dn.log"
		prefix = ""
		authentication format = "DN $${user} [$${dn}]"
	}
	authentication log = dn
	realm lab {
		acl only-other { if (device == other) permit }
		mavis backend acl = only-other
""" + child + chpass + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        for _ in range(2):
            with d.connect(listener="lab") as c:
                self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        self.assertEqual(d.wait_log("dn", "DN alice [cn=parent]\nDN alice [cn=parent]\n"), "DN alice [cn=parent]\n" * 2)
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"], "no cache entry of the parent module")
        with d.connect(source=OTHER, listener="lab") as c:
            self.assertEqual(c.ascii_login("alice", "", data=["old", "new", "new"]).status_name, "FAIL")
        self.assertEqual(requests, ["CHPW"])
        self.assertEqual(d.wait_log("dn", "DN alice []"), "DN alice [cn=parent]\n" * 2 + "DN alice []\n")
        # the change of the child module also expires the cache entry of the parent module
        with d.connect(listener="lab") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "AUTH"])

    def test_password_change_of_one_module_expires_the_entry_of_the_other_module(self):
        chpass = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + chpass + PERMIT + self.OTHER_DEVICE + """
	realm lab {
		acl only-other { if (device == other) permit }
		mavis backend acl = only-other
""" + Stub2.module(childs=(1, 1)) + chpass + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw"}})
        stub2.set(users={"alice": {"password": "bpw", "new_password": "new"}})
        for _ in range(2):
            for password, source in (("apw", "127.0.0.1"), ("bpw", OTHER)):
                with d.connect(source=source, listener="lab") as c:
                    self.assertEqual(c.ascii_login("alice", password).status_name, "PASS")
        self.assertEqual(([e["type"] for e in stub.requests()], [e["type"] for e in stub2.requests()]), (["AUTH"], ["AUTH"]))
        with d.connect(source=OTHER, listener="lab") as c:
            self.assertEqual(c.ascii_login("alice", "", data=["bpw", "new", "new"]).status_name, "PASS")
        # the change through the child module also expires the cache entry of the parent module
        with d.connect(listener="lab") as c:
            self.assertEqual(c.ascii_login("alice", "apw").status_name, "PASS")
        self.assertEqual(([e["type"] for e in stub.requests()], [e["type"] for e in stub2.requests()]), (["AUTH", "AUTH"], ["AUTH", "CHPW"]))

    def test_group_acl_selects_the_module_once_for_each_session(self):
        """The ACL sees no session user before the lookup: a cached user does not change the module of the session."""
        body = "\tmavis cache timeout = 120\n\tchap backend = mavis\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	group staff { }
	realm lab {
		acl staff-only { if (member == staff) permit }
		mavis backend acl = staff-only
""" + Stub2.module(childs=(1, 1)) + BACKEND + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw", "member": ["staff"]}})
        stub2.set(users={"alice": {"password": "bpw"}})
        self.assertEqual(self.pap(d, "apw", listener="lab"), "PASS")
        with d.connect(listener="lab") as c:
            self.assertEqual(c.chap("alice", "bpw").status_name, "FAIL", "the child module answers for the cached user of the parent")
        with d.connect(listener="lab") as c:
            self.assertEqual(c.chap("alice", "apw").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "CHAP", "CHAP"])
        self.assertEqual(stub2.requests(), [])

    def test_user_acl_selects_the_module_after_the_user_name_of_an_augmented_enable(self):
        """No INFO query without a user name: the ACL selects the module for alice."""
        prefetch = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch")
        body = Stub.module(childs=(1, 1)) + prefetch + PERMIT + """
	user alice {
		password login = mavis
	}
	device enablelogin {
		address = 127.0.0.92
		key = $key
		enable 15 = login
		augmented-enable = permit
	}
	acl only-alice { if (user == alice) permit deny }
	mavis backend acl = only-alice
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        with d.connect(source="127.0.0.92") as c:
            r = c.enable("alice apw", user="$enable$")
        self.assertEqual(r.statuses, ["GETPASS", "PASS"], r)
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("AUTH", "alice")])

    def test_no_query_without_a_user_name_selects_the_module_of_the_user(self):
        """No INFO query without a user name goes to the module of the parent realm; the user filter does not change that."""
        for name_filter in ("", "\t\tmavis user filter = named\n"):
            with self.subTest(user_filter=bool(name_filter)):
                self.augmented_enable_in_the_child_realm(name_filter)

    def augmented_enable_in_the_child_realm(self, name_filter):
        prefetch = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch")
        body = Stub.module(childs=(1, 1)) + prefetch + PERMIT + """
	device enablelogin {
		address = 127.0.0.92
		key = $key
		enable 15 = login
		augmented-enable = permit
	}
	realm lab {
		user alice {
			password login = mavis
		}
		acl only-alice { if (user == alice) permit }
		mavis backend acl = only-alice
		acl named { if (user =~ "^$$") deny permit }
""" + name_filter + Stub2.module(childs=(1, 1)) + prefetch + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw"}})
        stub2.set(users={"alice": {"password": "bpw"}})
        with d.connect(source="127.0.0.92", listener="lab") as c:
            r = c.enable("alice bpw", user="$enable$")
        self.assertEqual(r.statuses, ["GETPASS", "PASS"], r)
        self.assertEqual(stub.requests(), [])
        self.assertEqual([(e["type"], e["user"]) for e in stub2.requests()], [("AUTH", "alice")])

    def test_answer_without_a_user_name_does_not_give_the_groups_of_the_user(self):
        """Without a cache period, an INFO answer for no user name would stay in the session: no such query goes out."""
        prefetch = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch")
        body = "\tmavis cache timeout = 0\n" + Stub.module(childs=(1, 1)) + prefetch + PERMIT + """
	device enablelogin {
		address = 127.0.0.92
		key = $key
		enable 15 = login
		augmented-enable = permit
	}
	group staff { }
	realm lab {
		user alice {
			password login = mavis
		}
		acl staff-only { if (member == staff) permit }
		mavis backend acl = staff-only
""" + Stub2.module(childs=(1, 1)) + prefetch + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"": {"member": ["staff"]}, "alice": {"password": "apw"}})
        stub2.set(users={"alice": {"password": "bpw"}})
        with d.connect(source="127.0.0.92", listener="lab") as c:
            r = c.enable("alice apw", user="$enable$")
        self.assertEqual((r.statuses, [(e["type"], e["user"]) for e in stub.requests()], stub2.requests()),
                         (["GETPASS", "PASS"], [("AUTH", "alice")], []), r)

    def test_augmented_enable_after_a_login_selects_the_module_of_its_user(self):
        """A login as alice, then an augmented enable as bob on the connection: each session selects its own module."""
        body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	device enablelogin {
		address = 127.0.0.92
		key = $key
		enable 15 = login
		augmented-enable = permit
	}
	realm lab {
		user bob {
			password login = mavis
		}
		acl only-bob { if (user == bob) permit }
		mavis backend acl = only-bob
""" + Stub2.module(childs=(1, 1)) + BACKEND + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw"}, "bob": {"password": "ppw"}})
        stub2.set(users={"bob": {"password": "bpw"}})
        for same_id in (False, True):
            with self.subTest(same_session_id=same_id), d.connect(source="127.0.0.92", listener="lab") as c:
                login = c.session()
                self.assertEqual(login.ascii_login("alice", "apw", user_in_start=False).statuses, ["GETUSER", "GETPASS", "PASS"])
                enable = c.session(login.session_id if same_id else None)
                r = enable.enable("bob bpw", user="$enable$")
                self.assertEqual(r.statuses, ["GETPASS", "PASS"], r)
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("AUTH", "alice")] * 2)
        self.assertEqual([(e["type"], e["user"]) for e in stub2.requests()], [("AUTH", "bob")] * 2)

    def test_augmented_enable_keeps_the_user_of_the_answer(self):
        """No cache period: the line keeps the user of the AUTH answer and its enable password."""
        body = "\tmavis cache timeout = 0\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	device enablelogin {
		address = 127.0.0.92
		key = $key
		augmented-enable = permit
	}
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ enable 15 = login }"}})
        with d.connect(source="127.0.0.92") as c:
            r = c.enable("alice apw", user="$enable$")
        self.assertEqual(r.statuses, ["GETPASS", "PASS"], r)
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("AUTH", "alice")])

    def test_augmented_enable_after_an_enforced_login_selects_the_module_of_its_user(self):
        """anonymous-enable = deny: the login of alice, then the line of bob, whose cache entry is of another module."""
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	device enforced {
		address = 127.0.0.93
		key = $key
		anonymous-enable = deny
		augmented-enable = permit
	}
	realm lab {
		acl only-bob { if (user == bob) permit }
		mavis backend acl = only-bob
		acl alice-acl { if (user == alice) permit deny }
		enable user acl = alice-acl
""" + Stub2.module(childs=(1, 1)) + BACKEND + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw"}})
        stub2.set(users={"bob": {"password": "bpw", "profile": "{ enable 15 = login }"}})
        for user, password in (("alice", "apw"), ("bob", "bpw")):
            with d.connect(listener="lab") as c:
                self.assertEqual(c.pap(user, password).status_name, "PASS")
        with d.connect(source="127.0.0.93", listener="lab") as c:
            s = c.session()
            r = s.dialog(s.start(user="", service=tacacs.AUTHEN_SVC_ENABLE, priv_lvl=15),
                         {"GETUSER": ["alice"], "GETPASS": ["apw", "bob bpw"]})
        self.assertEqual(r.statuses, ["GETUSER", "GETPASS", "GETPASS", "PASS"], r)
        # the login of alice asks the parent module again; the line of bob asks the module of bob
        self.assertEqual(([(e["type"], e["user"]) for e in stub.requests()], [(e["type"], e["user"]) for e in stub2.requests()]),
                         ([("AUTH", "alice"), ("AUTH", "alice")], [("AUTH", "bob"), ("AUTH", "bob")]))

    def test_enforced_login_after_an_info_answer_selects_the_module_of_its_user(self):
        """The INFO answer for alice permits the enforced login; the login names bob of another module."""
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	device enforced {
		address = 127.0.0.93
		key = $key
		anonymous-enable = deny
	}
	realm lab {
		group staff { }
		acl only-bob { if (user == bob) permit }
		mavis backend acl = only-bob
		acl staff-acl { if (member == staff) permit deny }
		enable user acl = staff-acl
""" + Stub2.module(childs=(1, 1)) + BACKEND + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw", "member": ["staff"]}})
        stub2.set(users={"bob": {"password": "bpw", "profile": "{ enable 15 = login }"}})
        with d.connect(listener="lab") as c:
            self.assertEqual(c.pap("bob", "bpw").status_name, "PASS")
        with d.connect(source="127.0.0.93", listener="lab") as c:
            s = c.session()
            r = s.dialog(s.start(user="alice", service=tacacs.AUTHEN_SVC_ENABLE, priv_lvl=15), {"GETUSER": ["bob"], "GETPASS": ["bpw"]})
        self.assertEqual(r.statuses, ["GETUSER", "GETPASS", "PASS"], r)
        self.assertEqual(([(e["type"], e["user"]) for e in stub.requests()], [(e["type"], e["user"]) for e in stub2.requests()]),
                         ([("INFO", "alice")], [("AUTH", "bob"), ("AUTH", "bob")]))

    def test_ascii_login_selects_the_module_after_the_user_name(self):
        """GETUSER: no lookup and no ACL evaluation before the user name arrives."""
        prefetch = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch")
        body = Stub.module(childs=(1, 1)) + prefetch + PERMIT + """
	realm lab {
		acl only-alice { if (user == alice) permit }
		mavis backend acl = only-alice
""" + Stub2.module(childs=(1, 1)) + prefetch + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw"}})
        stub2.set(users={"alice": {"password": "bpw"}})
        with d.connect(listener="lab") as c:
            r = c.ascii_login("alice", "bpw", user_in_start=False)
        self.assertEqual(r.statuses, ["GETUSER", "GETPASS", "PASS"], r)
        self.assertEqual(stub.requests(), [])
        self.assertEqual([(e["type"], e["user"]) for e in stub2.requests()], [("INFO", "alice"), ("AUTH", "alice")])

    def test_user_name_rewrite_of_the_acl_does_not_give_the_entry_of_the_old_name(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + self.OTHER_DEVICE + """
	rewrite lower {
		rewrite /^Alice$$/ alice
	}
	acl lower-on-other { if (device == other) { rewrite user = lower } permit }
	mavis backend acl = lower-on-other
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"Alice": {"password": "upper"}, "alice": {"password": "lower"}})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("Alice", "upper").status_name, "PASS")
        self.assertEqual(stub.count(), 1, "the answer for Alice is not in the cache")
        # a NAK is not cached; the answer for the rewritten name is, the third login takes it from the cache
        for password, status, queries in (("upper", "FAIL", 1), ("lower", "PASS", 1), ("lower", "PASS", 0)):
            with self.subTest(password=password, queries=queries), d.connect(source=OTHER) as c:
                before = stub.count()
                self.assertEqual(c.pap("Alice", password).status_name, status)
                self.assertEqual(stub.count() - before, queries)
        self.assertEqual([e["user"] for e in stub.requests()], ["Alice", "alice", "alice"])

    def test_rewrite_of_the_acl_is_a_rewrite_before_the_lookup(self):
        """The ACL rewrites Shared to the configured rewritten-only user shared: login and authorization accept it."""
        body = Stub.module(childs=(1, 1)) + BACKEND + """
	profile any {
		script { if (service == shell) { set priv-lvl = 1 } permit }
	}
	ruleset {
		rule { script { profile = any permit } }
	}
	rewrite lower {
		rewrite /^Shared$$/ shared
	}
	user shared {
		password login = clear sharedpw
		password pap = login
		rewritten-only
	}
	acl lower { rewrite user = lower permit }
	mavis backend acl = lower
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={})
        attempts = {
            "pap": (lambda c, user: c.pap(user, "sharedpw"), "PASS"),
            "author": (lambda c, user: c.author(user, ["service=shell", "cmd="]), "PASS_ADD"),
        }
        for name, (attempt, status) in attempts.items():
            with self.subTest(request=name):
                with d.connect() as c:
                    self.assertEqual(attempt(c, "Shared").status_name, status)
                with d.connect() as c:
                    self.assertEqual(attempt(c, "shared").status_name, "FAIL", "no rewrite")
        self.assertEqual(stub.requests(), [])

    def member_after_rewrite(self, parent, child):
        """A login as Alice in lab; the ACLs rewrite Alice to the configured alice of group staff."""
        body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + "\tgroup staff { }\n" + parent + """
	rewrite lower {
		rewrite /^Alice$$/ alice
	}
	realm lab {
		user alice {
			password login = mavis
			password pap = mavis
			member = staff
		}
""" + child + Stub2.module(childs=(1, 1)) + BACKEND + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw"}})
        stub2.set(users={"alice": {"password": "bpw"}})
        return d, stub, stub2

    def test_augmented_enable_with_prefetch_asks_the_module_of_each_user(self):
        """Prefetch: the line of each user gets the INFO and AUTH queries of the module of that user."""
        prefetch = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch")
        body = Stub.module(childs=(1, 1)) + prefetch + PERMIT + """
	device enablelogin {
		address = 127.0.0.92
		key = $key
		augmented-enable = permit
	}
	realm lab {
		acl only-bob { if (user == bob) permit }
		mavis backend acl = only-bob
""" + Stub2.module(childs=(1, 1)) + prefetch + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        enable = "{ enable 15 = login }"
        stub.set(users={"alice": {"password": "apw", "profile": enable}, "bob": {"password": "ppw", "profile": enable}})
        stub2.set(users={"alice": {"password": "xpw", "profile": enable}, "bob": {"password": "bpw", "profile": enable}})
        for line in ("alice apw", "bob bpw"):
            with self.subTest(line=line), d.connect(source="127.0.0.92", listener="lab") as c:
                self.assertEqual(c.enable(line, user="$enable$").statuses, ["GETPASS", "PASS"])
        self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub.requests()], [("INFO", "alice", "ACK"), ("AUTH", "alice", "ACK")])
        self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub2.requests()], [("INFO", "bob", "ACK"), ("AUTH", "bob", "ACK")])

    def test_member_of_an_alias_in_the_acl(self):
        """The ACL sees the configured user of an alias."""
        body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	group staff { }
	realm lab {
		user alice {
			alias = al
			password login = mavis
			password pap = mavis
			member = staff
		}
		acl staff-only { if (member == staff) permit }
		mavis backend acl = staff-only
""" + Stub2.module(childs=(1, 1)) + BACKEND + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"al": {"password": "apw"}, "alice": {"password": "apw"}})
        stub2.set(users={"al": {"password": "bpw"}, "alice": {"password": "bpw"}})
        self.assertEqual(self.pap_as(d, "al", "bpw", "lab"), "PASS", "the ACL did not see the user of the alias")
        self.assertEqual((stub.requests(), [e["type"] for e in stub2.requests()]), ([], ["AUTH"]))

    def test_mab_acl_sees_the_endpoint_not_the_user_of_the_same_name(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + PERMIT + f"""
\tinclude = "{DICTIONARY}"
\tendpoint backend = mavis
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
\tgroup users {{ }}
\tuser "{MAB_USER}" {{ member = users }}
\tacl no-users {{ if (member == users) deny permit }}
\tmavis backend acl = no-users
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={MAB_USER: {"password": "apw", "profile": "{ }"}}, result={"MAB": "ACK"})
        with d.radius(SECRET, tcp=True, source=NAS) as client:
            self.assertEqual(mab(client).code_name, "Access-Accept", "the ACL saw the configured user")
        self.assertEqual([e["type"] for e in stub.requests()], ["MAB"])

    def test_module_choice_holds_when_the_password_arrives(self):
        """Standard ASCII login: the ACL runs at the lookup after the user name; the password later does not change the choice."""
        cases = (("if (password == bpw) deny permit", "PASS", [("AUTH", "alice")]),
                 ("if (password == bpw) permit deny", "FAIL", []))
        for acl, status, journal in cases:
            with self.subTest(acl=acl):
                body = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	realm lab {
		acl sel { %s }
		mavis backend acl = sel
""" % acl + Stub2.module(childs=(1, 1)) + BACKEND + PERMIT + """
	}
"""
                d = self.start_daemon(body, listen={"lab": "realm = lab"})
                stub, stub2 = Stub(d), Stub2(d)
                stub.set(users={"alice": {"password": "bpw"}})
                stub2.set(users={"alice": {"password": "bpw"}})
                with d.connect(listener="lab") as c:
                    self.assertEqual(c.ascii_login("alice", "bpw").status_name, status)
                self.assertEqual((stub.requests(), [(e["type"], e["user"]) for e in stub2.requests()]), ([], journal))

    def test_authorization_uses_the_cache_entry_of_each_module(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + self.OTHER_DEVICE + """
	profile shell1 {
		script { if (service == shell) { if (cmd == "") { set priv-lvl = 1 permit } if (cmd =~ /^show /) permit deny } }
	}
	profile shell15 {
		script { if (service == shell) { if (cmd == "") { set priv-lvl = 15 permit } permit } }
	}
	group staff { }
	group admins { }
	realm lab {
		acl only-other { if (device == other) permit }
		mavis backend acl = only-other
""" + Stub2.module(childs=(1, 1)) + BACKEND + """
		ruleset {
			rule { script {
				if (member == staff) { profile = shell1 permit }
				if (member == admins) { profile = shell15 permit }
				deny
			} }
		}
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw", "member": ["staff"]}})
        stub2.set(users={"alice": {"password": "bpw", "member": ["admins"]}})
        self.assertEqual(self.pap(d, "apw", listener="lab"), "PASS")
        self.assertEqual(self.pap(d, "bpw", OTHER, "lab"), "PASS")
        for _ in range(2):
            for source, args, reload in (("127.0.0.1", ["priv-lvl=1"], "FAIL"), (OTHER, ["priv-lvl=15"], "PASS_ADD")):
                with self.subTest(source=source), d.connect(source=source, listener="lab") as c:
                    r = c.author("alice", ["service=shell", "cmd="])
                    self.assertEqual((r.status_name, r.args), ("PASS_ADD", args))
                    self.assertEqual(c.author("alice", ["service=shell", "cmd=show", "cmd-arg=version"]).status_name, "PASS_ADD")
                    self.assertEqual(c.author("alice", ["service=shell", "cmd=reload", "cmd-arg=<cr>"]).status_name, reload)
        self.assertEqual(([e["type"] for e in stub.requests()], [e["type"] for e in stub2.requests()]), (["AUTH"], ["AUTH"]))

    def test_augmented_enable_after_an_enforced_login_does_not_keep_its_result(self):
        """The line of bob does not keep the result, hint, action, message ID, label, rule, MAVIS latency, custom attribute or MFA setting of the login of alice."""
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	device enforced {
		address = 127.0.0.93
		key = $key
		anonymous-enable = deny
		augmented-enable = permit
	}
	realm lab {
		acl fresh-bob {
			if (user == alice) { custom_0 = "of-alice" label = "of-alice" }
			if (user == bob) { if ("$${result}$${hint}$${action}$${msgid}$${label}$${rule}" =~ /./) deny if ("$${mavis.latency}" =~ /^0$$/) permit deny }
		}
		mavis backend acl = fresh-bob
		acl alice-acl { if (user == alice) permit deny }
		enable user acl = alice-acl
""" + Stub2.module(childs=(1, 1)) + BACKEND + PERMIT + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ mfa = yes }"}}, result={"MFA": "ACK"}, hold=1)
        stub2.set(users={"bob": {"password": "bpw", "profile": "{ enable 15 = login }"}}, result={"MFA": "ACK"})
        with d.connect(source="127.0.0.93", listener="lab") as c:
            s = c.session()
            statuses = [s.start(user="", service=tacacs.AUTHEN_SVC_ENABLE, priv_lvl=15).status_name, s.cont("alice").status_name]
            s.send(tacacs.Packet.authen_continue("apw"))
            deadline = time.monotonic() + 5
            while stub.count() < 1 and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertEqual([e["type"] for e in stub.requests()], ["AUTH"])
            # the AUTH answer for alice comes late: its latency is not 0
            time.sleep(0.05)
            stub.release(1)
            statuses.append(tacacs.AuthenReply(s.recv()).status_name)
            statuses.append(s.cont("bob bpw").status_name)
        self.assertEqual(statuses, ["GETUSER", "GETPASS", "GETPASS", "PASS"])
        self.assertEqual(([(e["type"], e["user"], e["custom"][0]) for e in stub.requests()],
                          [(e["type"], e["user"], e["custom"][0]) for e in stub2.requests()]),
                         ([("AUTH", "alice", "of-alice")], [("AUTH", "bob", None)]))

    def test_enable_line_gives_the_configured_user_to_the_password_acl(self):
        """The password ACL of the line sees the configured user."""
        body = Stub.module(childs=(1, 1)) + BACKEND + """
	group staff { }
	acl staff-label { if (member == staff) { label = staff } permit }
	password acl = staff-label
	ruleset {
		rule { script { if ("$${label}" == staff) permit } }
	}
	device enablelogin {
		address = 127.0.0.92
		key = $key
		augmented-enable = permit
	}
	user alice {
		password login = mavis
		enable 15 = login
		member = staff
	}
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        with d.connect(source="127.0.0.92") as c:
            r = c.enable("alice apw", user="$enable$")
        self.assertEqual(r.statuses, ["GETPASS", "PASS"], r)
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("AUTH", "alice")])

    def test_mab_acl_sees_the_configured_endpoint(self):
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + f"""
\tinclude = "{DICTIONARY}"
\tendpoint backend = mavis
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
\tgroup users {{ }}
\tgroup endpoints {{ }}
\tuser "{MAB_USER}" {{ member = users }}
\tendpoint "{MAB_USER}" {{ member = endpoints }}
\tacl sel {{ if (member == endpoints) {{ label = endpoint }} if (member == users) deny permit }}
\tmavis backend acl = sel
\truleset {{
\t\trule {{ script {{ if ("$${{label}}" == endpoint) permit }} }}
\t}}
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        with d.radius(SECRET, tcp=True, source=NAS) as client:
            self.assertEqual(mab(client).code_name, "Access-Accept", "the ACL did not see the configured endpoint")
        self.assertEqual(stub.requests(), [])

    def test_mab_without_a_module_gets_the_configured_endpoint(self):
        """The ACL denies the module; the configured endpoint applies."""
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + f"""
\tinclude = "{DICTIONARY}"
\tendpoint backend = mavis
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
\tgroup endpoints {{ }}
\tendpoint "{MAB_USER}" {{ member = endpoints }}
\tacl sel {{ if (member == endpoints) {{ label = endpoint }} deny }}
\tmavis backend acl = sel
\truleset {{
\t\trule {{ script {{ if ("$${{label}}" == endpoint) permit }} }}
\t}}
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={MAB_USER: {}}, result={"MAB": "ACK"})
        with d.radius(SECRET, tcp=True, source=NAS) as client:
            self.assertEqual(mab(client).code_name, "Access-Accept", "the ACL did not run, or the configured endpoint did not apply")
        self.assertEqual(stub.requests(), [])

    def test_mab_acl_sees_the_configured_endpoint_after_a_rewrite(self):
        """A rewrite in the ACL gives the configured endpoint of the new name, not the configured user of that name."""
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + f"""
\tinclude = "{DICTIONARY}"
\tendpoint backend = mavis
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
\tgroup users {{ }}
\tgroup endpoints {{ }}
\trewrite to-other {{ rewrite /^{MAB_USER}$$/ aabbccddeeff }}
\tuser aabbccddeeff {{ member = users }}
\tendpoint aabbccddeeff {{ member = endpoints }}
\tacl sel {{ rewrite user = to-other if (member == endpoints) {{ label = endpoint }} if (member == users) deny permit }}
\tmavis backend acl = sel
\truleset {{
\t\trule {{ script {{ if ("$${{label}}" == endpoint) permit }} }}
\t}}
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        with d.radius(SECRET, tcp=True, source=NAS) as client:
            self.assertEqual(mab(client).code_name, "Access-Accept", "the ACL did not see the configured endpoint of the new name")
        self.assertEqual(stub.requests(), [])

    def test_each_module_answers_mab_from_the_cache_for_its_nas(self):
        other_nas = "127.0.0.78"
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + PERMIT + f"""
\tinclude = "{DICTIONARY}"
\tendpoint backend = mavis
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
\tdevice other-nas {{ address = {other_nas} radius.key = {SECRET} }}
\trealm lab {{
\t\tendpoint backend = mavis
\t\tacl only-other {{ if (device == other-nas) permit }}
\t\tmavis backend acl = only-other
""" + Stub2.module(childs=(1, 1)) + """
\t}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        vlan = '{ profile { script { set radius[Tunnel-Private-Group-ID] = "%s" permit } } }'
        stub.set(users={MAB_USER: {"profile": vlan % 10}}, result={"MAB": "ACK"})
        stub2.set(users={MAB_USER: {"profile": vlan % 20}}, result={"MAB": "ACK"})
        for _ in range(2):
            for source, group in ((NAS, b"10"), (other_nas, b"20")):
                with self.subTest(source=source), d.radius(SECRET, tcp=True, source=source, listener="lab") as client:
                    r = mab(client)
                    self.assertEqual((r.code_name, r.get(TUNNEL_PRIVATE_GROUP_ID)), ("Access-Accept", [group]))
        self.assertEqual(([e["type"] for e in stub.requests()], [e["type"] for e in stub2.requests()]), (["MAB"], ["MAB"]))

    def test_member_after_a_rewrite_in_the_same_acl(self):
        d, stub, stub2 = self.member_after_rewrite("", """
		acl sel { rewrite user = lower if (member == staff) permit }
		mavis backend acl = sel
""")
        self.assertEqual(self.pap_as(d, "Alice", "bpw", "lab"), "PASS", "the ACL tested the group without the user")
        self.assertEqual((stub.requests(), [(e["type"], e["user"]) for e in stub2.requests()]), ([], [("AUTH", "alice")]))

    def test_member_after_a_rewrite_in_a_nested_acl(self):
        d, stub, stub2 = self.member_after_rewrite("", """
		acl inner { rewrite user = lower }
		acl sel { if (acl == inner) deny if (member == staff) permit }
		mavis backend acl = sel
""")
        self.assertEqual(self.pap_as(d, "Alice", "bpw", "lab"), "PASS", "the ACL tested the group without the user")
        self.assertEqual((stub.requests(), [(e["type"], e["user"]) for e in stub2.requests()]), ([], [("AUTH", "alice")]))

    def test_member_in_the_parent_acl_after_a_rewrite_in_the_child_acl(self):
        d, stub, stub2 = self.member_after_rewrite("""
	acl staff-only { if (member == staff) permit deny }
	mavis backend acl = staff-only
""", """
		acl sel { rewrite user = lower }
		mavis backend acl = sel
""")
        self.assertEqual(self.pap_as(d, "Alice", "apw", "lab"), "PASS", "the parent ACL tested the group without the user")
        self.assertEqual(([(e["type"], e["user"]) for e in stub.requests()], stub2.requests()), ([("AUTH", "alice")], []))

    def pap_as(self, d, user, password, listener=None):
        with d.connect(listener=listener) as c:
            return c.pap(user, password).status_name

    def test_enable_line_keeps_the_rewritten_user(self):
        """The ACL rewrites Shared to shared, a user with another enable policy: the line keeps shared and its AUTH answer."""
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	device enablelogin {
		address = 127.0.0.92
		key = $key
		augmented-enable = permit
	}
	rewrite lower {
		rewrite /^Shared$$/ shared
	}
	user Shared {
		password login = mavis
		enable 15 = deny
	}
	user shared {
		password login = mavis
		enable 15 = login
		rewritten-only
	}
	acl lower { rewrite user = lower permit }
	mavis backend acl = lower
	log original {
		destination = "$tmp/original.log"
		prefix = ""
		authentication format = "ORIGINAL $${user} $${user.original}"
	}
	authentication log = original
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={"Shared": {"password": "spw"}, "shared": {"password": "spw"}})
        with d.connect(source="127.0.0.92") as c:
            r = c.enable("Shared spw", user="$enable$")
        self.assertEqual(r.statuses, ["GETPASS", "PASS"], r)
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("AUTH", "shared")])
        d.wait_log("authentication", "127.0.0.92\tshared\ttty0\t127.0.0.1\tenable login succeeded")
        self.assertEqual(d.wait_log("original", "ORIGINAL"), "ORIGINAL shared Shared\n")

    def test_second_factor_uses_the_cache_entry_of_its_module(self):
        """The MFA answer for the module of the session: the cache entry of the other module stays, and so does its own."""
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + SHELL_PROFILES + self.OTHER_DEVICE + """
	group staff { }
	group admins { }
	acl mfa-local { if (device == localhost) permit }
	mavis mfa acl = mfa-local
	realm lab {
		acl only-other { if (device == other) permit }
		mavis backend acl = only-other
""" + Stub2.module(childs=(1, 1)) + BACKEND + """
		ruleset {
			rule { script {
				if (member == staff) { profile = shell1 permit }
				if (member == admins && device == other) { profile = shell15 permit }
				deny
			} }
		}
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw", "member": ["staff"]}}, result={"MFA": "ACK"}, hold=2)
        stub2.set(users={"alice": {"password": "bpw", "member": ["admins"]}})
        with d.connect(listener="lab") as c:
            login = c.session()
            self.assertEqual(login.start(user="alice").status_name, "GETPASS")
            login.send(tacacs.Packet.authen_continue("apw"))
            deadline = time.monotonic() + 5
            while stub.count() < 2 and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "MFA"])
            # the child module answers for other while the second factor waits: its answer is the cache entry now
            self.assertEqual(self.pap(d, "bpw", OTHER, "lab"), "PASS")
            stub.release(2)
            self.assertEqual(tacacs.AuthenReply(login.recv()).status_name, "PASS")
        self.assertEqual(self.pap(d, "bpw", OTHER, "lab"), "PASS")
        self.assertEqual([e["type"] for e in stub2.requests()], ["AUTH"], "the cache entry of the child module is gone")
        # the cached answer of the parent module, with its groups
        with d.connect(listener="lab") as c:
            r = c.author("alice", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "MFA"])

    def test_denied_nas_does_not_get_the_cached_endpoint(self):
        other_nas = "127.0.0.78"
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + PERMIT + f"""
\tinclude = "{DICTIONARY}"
\tendpoint backend = mavis
\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}
\tdevice other-nas {{ address = {other_nas} radius.key = {SECRET} }}
\tacl not-other {{ if (device == other-nas) deny permit }}
\tmavis backend acl = not-other
"""
        d = self.start_daemon(body)
        stub = Stub(d)
        stub.set(users={MAB_USER: {"password": "apw", "profile": "{ }"}}, result={"MAB": "ACK"})
        for source, code in ((NAS, "Access-Accept"), (other_nas, "Access-Reject"), (NAS, "Access-Accept")):
            with d.radius(SECRET, tcp=True, source=source) as client:
                self.assertEqual(mab(client).code_name, code, source)
        self.assertEqual([e["type"] for e in stub.requests()], ["MAB"])


@needs_loopback_net
class CachedDaclOfTheSelectedModule(DaemonTestCase):
    """A cached MAVIS dACL answers only for the module that "mavis backend acl" selects for the download."""

    UDP = True
    CONFIG = RADIUS_NAS + Stub.module(childs=(1, 1)) + """
	mavis cache timeout = 120
	user backend = mavis
	device other-nas {
		address = 127.0.0.78
		radius.key = %s
	}
	acl not-other { if (device == other-nas) deny permit }
	mavis backend acl = not-other
""" % DACL_SECRET

    def test_acl_of_the_download_sees_no_user(self):
        """A configured user with the name of the dACL: the ACL of the download does not see it."""
        d = self.start_daemon(RADIUS_NAS + Stub.module(childs=(1, 1)) + """
	mavis cache timeout = 120
	user backend = mavis
	group users { }
	user demoacl { member = users }
	acl no-users { if (member == users) deny permit }
	mavis backend acl = no-users
""", udp=True)
        stub = Stub(d)
        stub.set(dacls={"demoacl": '{ data = "deny ip any any" }'})
        code, vsa = download_dacl_at(self, None, daemon=d)
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), "the ACL saw the configured user")
        self.assertEqual([e["result"] for e in stub.requests(type="DACL")], ["ACK"])

    def test_denied_nas_does_not_get_the_cached_dacl(self):
        stub = Stub(self.daemon)
        stub.set(dacls={"demoacl": '{ data = "deny ip any any" }'})
        code, vsa = download_dacl_at(self, None)
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"deny ip any any", vsa)
        self.assertEqual(download_dacl_at(self, None, "127.0.0.78"), ("Access-Reject", b""), "the ACL denies the module, the cache answers")
        # a NOTFOUND answer: the permitted NAS still gets the cached answer
        stub.set(dacls={})
        code, vsa = download_dacl_at(self, None)
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"deny ip any any", vsa)
        self.assertEqual([e["result"] for e in stub.requests(type="DACL")], ["ACK", "NOTFOUND"])


@needs_loopback_net
class CachedDaclOfTheOtherModule(DaemonTestCase):
    """Two modules for one realm: a download for the child module does not get the cached dACL of the parent module."""

    UDP = True
    LISTEN = {"lab": "protocol = UDP realm = lab"}
    CONFIG = RADIUS_NAS + Stub.module(childs=(1, 1)) + """
	mavis cache timeout = 120
	user backend = mavis
	device other-nas {
		address = 127.0.0.78
		radius.key = %s
	}
	realm lab {
		user backend = mavis
		acl only-other { if (device == other-nas) permit }
		mavis backend acl = only-other
""" % DACL_SECRET + Stub2.module(childs=(1, 1)) + """
	}
"""

    def test_child_module_does_not_get_the_cached_dacl_of_the_parent_module(self):
        stub, stub2 = Stub(self.daemon), Stub2(self.daemon)
        stub.set(dacls={"demoacl": '{ data = "deny ip any any" }'})
        stub2.set(dacls={})
        code, vsa = download_dacl_at(self, "lab")
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"deny ip any any", vsa)
        self.assertEqual(download_dacl_at(self, "lab", "127.0.0.78"), ("Access-Reject", b""), "the cached dACL of the parent module")
        # the parent module answers NOTFOUND now: the first NAS still gets the cached dACL
        stub.set(dacls={})
        code, vsa = download_dacl_at(self, "lab")
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), vsa)
        self.assertEqual([(e["realm"], e["result"]) for e in stub.requests(type="DACL")], [("lab", "ACK"), ("lab", "NOTFOUND")])
        self.assertEqual([(e["realm"], e["result"]) for e in stub2.requests(type="DACL")], [("lab", "NOTFOUND")])


@needs_loopback_net
class CachedDaclAckWithoutADacl(DaemonTestCase):
    """An ACK without a dACL removes only the cached dACL of its module: that download gets the configured dACL of the parent realm."""

    UDP = True
    LISTEN = {"lab": "protocol = UDP realm = lab"}
    CONFIG = RADIUS_NAS + Stub.module(childs=(1, 1)) + """
	mavis cache timeout = 120
	user backend = mavis
	dacl demoacl { data = "permit ip any any" }
	device other-nas {
		address = 127.0.0.78
		radius.key = %s
	}
	realm lab {
		user backend = mavis
		acl only-other { if (device == other-nas) permit }
		mavis backend acl = only-other
""" % DACL_SECRET + Stub2.module(childs=(1, 1)) + """
	}
"""

    def test_ack_without_a_dacl_removes_only_the_entry_of_its_module(self):
        stub, stub2 = Stub(self.daemon), Stub2(self.daemon)
        stub.set(dacls={"demoacl": '{ data = "deny ip any any" }'})
        stub2.set(dacls={"demoacl": '{ data = "permit tcp any any" }'})
        self.assertIn(b"deny ip any any", download_dacl_at(self, "lab")[1])
        self.assertIn(b"permit tcp any any", download_dacl_at(self, "lab", "127.0.0.78")[1])
        # both answers are in the cache of the realm
        stub2.set(dacls={})
        code, vsa = download_dacl_at(self, "lab", "127.0.0.78")
        self.assertEqual((code, b"permit tcp any any" in vsa), ("Access-Accept", True), vsa)
        stub2.set(dacls={}, result={"DACL": "ACK"})
        code, vsa = download_dacl_at(self, "lab", "127.0.0.78")
        self.assertEqual((code, b"permit ip any any" in vsa, b"permit tcp any any" in vsa), ("Access-Accept", True, False), vsa)
        stub2.set(dacls={}, result={})
        code, vsa = download_dacl_at(self, "lab", "127.0.0.78")
        self.assertEqual((code, b"permit ip any any" in vsa, b"permit tcp any any" in vsa), ("Access-Accept", True, False), vsa)
        # the cached dACL of the parent module stays
        stub.set(dacls={})
        code, vsa = download_dacl_at(self, "lab")
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), vsa)
        self.assertEqual([e["result"] for e in stub.requests(type="DACL")], ["ACK", "NOTFOUND"])
        self.assertEqual([e["result"] for e in stub2.requests(type="DACL")], ["ACK", "NOTFOUND", "ACK", "NOTFOUND"])


@needs_loopback_net
class ConfiguredDaclOfTheSessionRealm(DaemonTestCase):
    """A configured dACL of the session realm wins over the MAVIS answer: the answer is not parsed."""

    UDP = True
    LISTEN = {"child": "protocol = UDP realm = child"}
    CONFIG = RADIUS_NAS + """
	mavis cache timeout = 120
	realm child {
		user backend = mavis
		dacl demoacl { data = "permit ip any any" }
""" + Stub.module(childs=(1, 1)) + """
	}
"""

    def test_answer_does_not_replace_the_configured_dacl(self):
        stub = Stub(self.daemon)
        for profile in ('{ data = "deny ip any any" }', '{ data = "deny ip any any"'):
            with self.subTest(profile=profile):
                stub.set(dacls={"demoacl": profile})
                code, vsa = download_dacl_at(self, "child")
                self.assertEqual((code, b"permit ip any any" in vsa, b"deny ip any any" in vsa), ("Access-Accept", True, False), vsa)
        self.assertEqual([e["result"] for e in stub.requests(type="DACL")], ["ACK", "ACK"])


@needs_loopback_net
class CachedDaclExpires(DaemonTestCase):
    """An expired cached dACL leaves the tree: the download then gets the configured dACL of the parent realm."""

    UDP = True
    LISTEN = {"child": "protocol = UDP realm = child"}
    CONFIG = RADIUS_NAS + """
	cleanup interval = 600
	dacl demoacl { data = "permit ip any any" }
	realm child {
		user backend = mavis
		mavis cache timeout = %d
""" % CACHE_PERIOD + Stub.module(childs=(1, 1)) + """
	}
"""

    def test_parent_dacl_after_the_expiry(self):
        stub = Stub(self.daemon)
        stub.set(dacls={"demoacl": '{ data = "deny ip any any" }'})
        code, vsa = download_dacl_at(self, "child")
        answered = time.time()
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), vsa)
        stub.set(dacls={})
        code, vsa = download_dacl_at(self, "child")
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), "the cached dACL")
        wait_until_expired(answered)
        code, vsa = download_dacl_at(self, "child")
        self.assertEqual((code, b"permit ip any any" in vsa, b"deny ip any any" in vsa), ("Access-Accept", True, False), vsa)
        self.assertEqual([e["result"] for e in stub.requests(type="DACL")], ["ACK", "NOTFOUND", "NOTFOUND"])


@needs_loopback_net
class CachedDaclAndAMalformedList(DaemonTestCase):
    """A malformed list in a dACL answer: an ACK rejects the download, an ERR answer stays a backend error; the cached dACL stays."""

    UDP = True
    CONFIG = RADIUS_NAS + Stub.module(childs=(1, 1)) + """
	mavis cache timeout = 120
	user backend = mavis
"""

    def test_cached_dacl_stays(self):
        stub = Stub(self.daemon)
        stub.set(dacls={"demoacl": '{ data = "deny ip any any" }'})
        code, vsa = download_dacl_at(self, None)
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), vsa)
        stub.set(users={"demoacl": {"member": '"ops" "admins"'}}, dacls={"demoacl": '{ data = "permit tcp any any" }'})
        self.assertEqual(download_dacl_at(self, None), ("Access-Reject", b""))
        stub.set(users={"demoacl": {"non_ack": {"member": '"ops" "admins"'}}}, result={"DACL": "ERROR"})
        code, vsa = download_dacl_at(self, None)
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), vsa)
        stub.set(dacls={}, result={})
        code, vsa = download_dacl_at(self, None)
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), vsa)
        self.assertEqual([e["result"] for e in stub.requests(type="DACL")], ["ACK", "ACK", "ERROR", "NOTFOUND"])


@needs_loopback_net
class CachedDaclInAProfileScript(DaemonTestCase):
    """${dacl:...} in a profile script of a static user: the version of the cached dACL of the module of the session."""

    UDP = True
    CONFIG = None
    POLICY = RADIUS_NAS + Stub.module(childs=(1, 1)) + """
	mavis cache timeout = 120
	user backend = mavis
	user bob {
		password login = clear bpw
		password pap = login
	}
	profile p {
		script {
			set radius[Cisco:Cisco-AVPair] = "ACS:CiscoSecure-Defined-ACL=$${dacl:demoacl}"
			if ("$${label}" == staff) permit
			deny
		}
	}
	ruleset {
		rule { script { label = staff profile = p permit } }
	}
"""

    def static_user_after_a_cached_dacl(self, extra=""):
        d = self.start_daemon(self.POLICY + extra, udp=True)
        stub = Stub(d)
        self.d, self.stub = d, stub
        stub.set(dacls={"demoacl": '{ version = 42 data = "deny ip any any" }'})
        self.assertEqual(download_dacl_at(self, None, daemon=d)[0], "Access-Accept")
        r = self.radius(DACL_SECRET, daemon=d, source=DACL_NAS).access_request("bob", "bpw", message_authenticator=True)
        self.assertEqual([e["type"] for e in stub.requests()], ["DACL"], "the login of bob asks MAVIS")
        return r.code_name, b"".join(r.get(VENDOR_SPECIFIC) or [])

    def test_version_of_the_cached_dacl(self):
        code, vsa = self.static_user_after_a_cached_dacl()
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"ACS:CiscoSecure-Defined-ACL=#ACSACL#demoacl-0000002a", vsa)

    def test_no_acl_evaluation_in_the_script(self):
        """The lookup of bob selects the module: the ACL does not run again in the script."""
        code, vsa = self.static_user_after_a_cached_dacl("\tacl backend { label = backend permit }\n\tmavis backend acl = backend\n")
        self.assertEqual(code, "Access-Accept", "the ACL changed the label of the profile script")
        self.assertIn(b"ACS:CiscoSecure-Defined-ACL=#ACSACL#demoacl-0000002a", vsa)

    def test_session_without_a_module_does_not_get_the_version_of_the_cached_dacl(self):
        code, vsa = self.static_user_after_a_cached_dacl("\tacl backend { if (user == bob) deny permit }\n\tmavis backend acl = backend\n")
        self.assertEqual(code, "Access-Accept")
        versions = re.findall(rb"ACS:CiscoSecure-Defined-ACL=#ACSACL#demoacl-([0-9a-f]{8})", vsa)
        self.assertEqual(len(versions), 1, vsa)
        self.assertAlmostEqual(int(versions[0], 16), time.time(), delta=60, msg="not the current time")
        # the dACL is in the cache: after a NOTFOUND answer the download gets it
        self.stub.set(dacls={})
        code, vsa = download_dacl_at(self, None, daemon=self.d)
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), vsa)
        self.assertEqual([e["result"] for e in self.stub.requests(type="DACL")], ["ACK", "NOTFOUND"])


@needs_loopback_net
class CachedDaclOfTheChildRealmInAProfileScript(DaemonTestCase):
    """A child realm with a backend ACL, a cached MAVIS dACL there and a configured dACL of the same name in the parent realm."""

    UDP = True
    CONFIG = None

    def static_user_after_a_cached_child_dacl(self, acl):
        d = self.start_daemon(RADIUS_NAS + """
	mavis cache timeout = 120
	dacl demoacl { version = 7 data = "permit ip any any" }
	realm child {
		acl sel { %s }
		mavis backend acl = sel
""" % acl + Stub.module(childs=(1, 1)) + BACKEND + """
		user bob {
			password login = clear bpw
			password pap = login
		}
		profile p {
			script {
				set radius[Cisco:Cisco-AVPair] = "ACS:CiscoSecure-Defined-ACL=$${dacl:demoacl}"
				permit
			}
		}
		ruleset {
			rule { script { profile = p permit } }
		}
	}
""", udp=True, listen={"child": "protocol = UDP realm = child"})
        self.d, self.stub = d, Stub(d)
        self.stub.set(users={"alice": {"password": "apw"}}, dacls={"demoacl": '{ version = 42 data = "deny ip any any" }'})
        code, vsa = download_dacl_at(self, "child", daemon=d)
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"deny ip any any", vsa)
        r = self.radius(DACL_SECRET, daemon=d, listener="child", source=DACL_NAS).access_request("bob", "bpw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept")
        return re.findall(rb"ACS:CiscoSecure-Defined-ACL=#ACSACL#demoacl-([0-9a-f]{8})", b"".join(r.get(VENDOR_SPECIFIC) or []))

    def test_static_user_gets_the_version_of_the_cached_dacl_of_its_module(self):
        self.assertEqual(self.static_user_after_a_cached_child_dacl("permit"), [b"0000002a"], "not the version of the child module")
        # the child dACL is still in the cache: a NOTFOUND answer does not remove it
        self.stub.set(dacls={})
        code, vsa = download_dacl_at(self, "child", daemon=self.d)
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), vsa)
        self.assertEqual([e["result"] for e in self.stub.requests(type="DACL")], ["ACK", "NOTFOUND"])

    def test_static_user_without_a_module_gets_the_version_of_the_parent(self):
        self.assertEqual(self.static_user_after_a_cached_child_dacl("if (user == bob) deny permit"), [b"00000007"],
                         "the version of the cached dACL of the module that the ACL denies")

    def test_backend_acl_gets_the_version_of_the_parent(self):
        """${dacl:...} in the backend ACL: the module is not known yet, so no cached dACL; the configured dACL of the parent."""
        acl = 'if (user == alice) { if ("$${dacl:demoacl}" =~ /-00000007$$/) permit deny } permit'
        self.assertEqual(self.static_user_after_a_cached_child_dacl(acl), [b"0000002a"])
        r = self.radius(DACL_SECRET, daemon=self.d, listener="child", source=DACL_NAS).access_request("alice", "apw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", "the ACL got the version of the cached dACL")
        self.assertEqual([(e["type"], e["user"]) for e in self.stub.requests()], [("DACL", "demoacl"), ("AUTH", "alice")])

    def test_backend_acl_of_a_middle_realm_gets_the_version_of_the_configuration(self):
        """${dacl:...} in the ACL of a middle realm, the module in the top realm: no cached dACL before the module choice."""
        d = self.start_daemon(RADIUS_NAS + """
	mavis cache timeout = 120
	dacl demoacl { version = 7 data = "permit ip any any" }
""" + Stub.module(childs=(1, 1)) + BACKEND + """
	ruleset {
		rule { script { if ("$${label}" == configured) permit } }
	}
	realm middle {
		acl sel { if (user == alice) { if ("$${dacl:demoacl}" =~ /-00000007$$/) { label = configured permit } deny } permit }
		mavis backend acl = sel
		realm child {
			user backend = mavis
			mavis cache timeout = 120
		}
	}
""", udp=True, listen={"child": "protocol = UDP realm = child"})
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}}, dacls={"demoacl": '{ version = 42 data = "deny ip any any" }'})
        code, vsa = download_dacl_at(self, "child", daemon=d)
        self.assertEqual((code, b"deny ip any any" in vsa), ("Access-Accept", True), vsa)
        r = self.radius(DACL_SECRET, daemon=d, listener="child", source=DACL_NAS).access_request("alice", "apw", message_authenticator=True)
        self.assertEqual(r.code_name, "Access-Accept", "the ACL got the version of the cached dACL")
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("DACL", "demoacl"), ("AUTH", "alice")])


@needs_loopback_net
class CachedDaclOfTheParentRealm(DaemonTestCase):
    """A child realm with the module of its parent does not use a MAVIS dACL that the parent realm cached."""

    UDP = True
    LISTEN = {"child": "protocol = UDP realm = child"}
    CONFIG = RADIUS_NAS + Stub.module(childs=(1, 1)) + """
	mavis cache timeout = 120
	user backend = mavis
	realm child { }
"""

    def test_child_does_not_get_the_cached_dacl_of_the_parent(self):
        stub = Stub(self.daemon)
        stub.set(dacls={"demoacl": '{ data = "deny ip any any" }'})
        code, vsa = download_dacl_at(self, None)
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"deny ip any any", vsa)
        # the module has no dACL for the child realm
        stub.set(dacls={})
        self.assertEqual(download_dacl_at(self, "child"), ("Access-Reject", b""), "the child gets the cached dACL of the parent")
        # the parent still uses its cached answer
        code, vsa = download_dacl_at(self, None)
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"deny ip any any", vsa)
        self.assertEqual([(e["realm"], e["result"]) for e in stub.requests(type="DACL")],
                         [("default", "ACK"), ("child", "NOTFOUND"), ("default", "NOTFOUND")])


@needs_loopback_net
class MavisDaclInTheSessionRealm(DaemonTestCase):
    """A MAVIS dACL goes to the session realm and leaves a static dACL of a parent realm alone."""

    UDP = True
    LISTEN = {"child": "protocol = UDP realm = child"}
    CONFIG = RADIUS_NAS + Stub.module(childs=(1, 1)) + """
	mavis cache timeout = 120
	dacl demoacl { data = "permit ip any any" }
	realm child {
		user backend = mavis
		dacl childacl { data = "permit tcp any any" }
	}
"""

    def test_parent_keeps_its_static_dacl(self):
        stub = Stub(self.daemon)
        stub.set(dacls={"demoacl": '{ data = "deny ip any any" }'})
        code, vsa = download_dacl_at(self, "child")
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"deny ip any any", vsa)
        code, vsa = download_dacl_at(self, None)
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"permit ip any any", vsa)
        self.assertNotIn(b"deny ip any any", vsa)
        # a NOTFOUND answer: the child uses its cached answer, not the static dACL of the parent
        stub.set(dacls={})
        code, vsa = download_dacl_at(self, "child")
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"deny ip any any", vsa)
        self.assertEqual([(e["realm"], e["result"]) for e in stub.requests(type="DACL")],
                         [("child", "ACK"), ("child", "NOTFOUND")])
        # a new ACK answer replaces the cached answer, also for the next NOTFOUND answer
        for dacls in ({"demoacl": '{ data = "permit udp any any" }'}, {}):
            stub.set(dacls=dacls)
            code, vsa = download_dacl_at(self, "child")
            self.assertEqual(code, "Access-Accept")
            self.assertIn(b"permit udp any any", vsa)
            self.assertNotIn(b"deny ip any any", vsa)
        # an ACK answer without a dACL removes the cached answer: the child gets the static dACL of the parent
        stub.set(dacls={}, result={"DACL": "ACK"})
        code, vsa = download_dacl_at(self, "child")
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"permit ip any any", vsa)
        self.assertNotIn(b"permit udp any any", vsa)


@needs_loopback_net
class MavisDaclWithoutCache(DaemonTestCase):
    """Without caching in the session realm, a MAVIS dACL applies only to its own download."""

    UDP = True
    LISTEN = {"child": "protocol = UDP realm = child"}
    CONFIG = RADIUS_NAS + Stub.module(childs=(1, 1)) + """
	mavis cache timeout = 120
	dacl demoacl { data = "permit ip any any" }
	realm child {
		user backend = mavis
		mavis cache timeout = 5
	}
"""

    def test_notfound_gets_the_static_dacl_of_the_parent(self):
        stub = Stub(self.daemon)
        stub.set(dacls={"demoacl": '{ data = "deny ip any any" }'})
        code, vsa = download_dacl_at(self, "child")
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"deny ip any any", vsa)
        stub.set(dacls={})
        code, vsa = download_dacl_at(self, "child")
        self.assertEqual(code, "Access-Accept")
        self.assertIn(b"permit ip any any", vsa)
        self.assertNotIn(b"deny ip any any", vsa)
        self.assertEqual([e["result"] for e in stub.requests(type="DACL")], ["ACK", "NOTFOUND"])


class EnableAfterCacheExpiry(DaemonTestCase):
    """The cached user expires between GETPASS and the enable password, and lookup_user() frees it.

    The session still pointed to its enable password and its profile; the
    AddressSanitizer build reported the use of the freed memory.
    """

    CONFIG = None

    def test_enable_password_after_the_user_expired(self):
        # 11 s is the shortest cache period
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + PERMIT + "\tmavis cache timeout = 11\n")
        stub = Stub(d)
        users = {"alice": "{ enable 15 = clear enablepw }", "bob": "{ profile { enable 15 = clear enablepw } }",
                 "carol": "{ profile { enable 15 = clear enablepw } }"}
        stub.set(users={name: {"password": "pw", "profile": profile} for name, profile in users.items()})
        # alice and bob: the waiting session made the user from a MAVIS answer; carol: two waiting sessions took the
        # user from the cache, the first one ends before the second one goes on
        waiting = {}
        for name in users:
            if name == "carol":
                self.assertEqual(self.connect(daemon=d).enable("enablepw", user=name).status_name, "PASS")
            before = stub.count(type="INFO", user=name)
            sessions = [self.connect(daemon=d).session() for _ in range(2 if name == "carol" else 1)]
            for s in sessions:
                first = s.start(user=name, authen_type=tacacs.AUTHEN_TYPE_ASCII, service=tacacs.AUTHEN_SVC_ENABLE,
                                priv_lvl=15)
                self.assertEqual(first.status_name, "GETPASS", name)
            self.assertEqual(stub.count(type="INFO", user=name), before + (name != "carol"), name)
            waiting[name] = sessions, stub.count(type="INFO", user=name)
        # one pause for all users: each cache entry is older than the pause
        time.sleep(12)
        for name, (sessions, before) in waiting.items():
            with self.subTest(user=name):
                for s in sessions:
                    self.assertEqual(s.cont("enablepw").status_name, "PASS")
                # the session went on with its user, without a new request
                self.assertEqual(stub.count(type="INFO", user=name), before)
                # the cache period has ended: the next request asks the backend again
                self.assertEqual(self.connect(daemon=d).enable("enablepw", user=name).status_name, "PASS")
                self.assertEqual(stub.count(type="INFO", user=name), before + 1)

class ProfileOfAReplacedUser(DaemonTestCase):
    """The profile cache of the connection keeps the inline profile of a user that an AUTH answer replaced."""

    CONFIG = None

    def test_enable_after_the_session_of_the_replaced_user(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + PERMIT + "\tmavis cache timeout = 60\n")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "profile": "{ profile { enable 15 = login "
                                  "script { if (service == shell) { set priv-lvl = 7 permit } } } }"}})
        with d.connect() as c:
            s = c.session()
            first = s.start(user="alice", authen_type=tacacs.AUTHEN_TYPE_ASCII, service=tacacs.AUTHEN_SVC_ENABLE,
                            priv_lvl=15)
            self.assertEqual(first.status_name, "GETPASS")
            # the AUTH answer replaces the user of the INFO answer
            stub.set(users={"alice": {"password": "pw"}})
            self.assertEqual(s.cont("pw").status_name, "PASS")
            # a new session on the connection with the same request: the cache entry still has the profile of the
            # first user, and its "enable 15 = login" lets the user in
            s = c.session()
            first = s.start(user="alice", authen_type=tacacs.AUTHEN_TYPE_ASCII, service=tacacs.AUTHEN_SVC_ENABLE,
                            priv_lvl=15)
            self.assertEqual(first.status_name, "GETPASS")
            self.assertEqual(s.cont("pw").status_name, "PASS")
        # the control: the cached user (of the AUTH answer) has no such profile, only the cache entry has it
        with d.connect() as c:
            self.assertEqual(c.enable("pw", user="alice").status_name, "FAIL")


class SessionUserWithTimeRanges(DaemonTestCase):
    """A user of a MAVIS answer whose profile has two "time" entries, a net and regular expressions.

    Without a cache period, the user is freed when its session ends. Each "time"
    entry registered the free of the one time table again, so the table was
    freed twice and the worker stopped.
    """

    CONFIG = None

    def test_logins_after_the_user_was_freed(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + PERMIT + "\tmavis cache timeout = 0\n")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "profile": """{
            time always { "* * * * *" }
            time every-day { "Any" }
            net local { address = 127.0.0.1 }
            profile { script {
                if (service == shell) {
                    if (cmd =~ /^reload/) deny
                    if (cmd =~ "^configure") deny
                    if (time == always) set tactest-always = yes
                    if (time == every-day) set tactest-every-day = yes
                    if (nas == local) set tactest-local = yes
                    permit
                }
            } }
        }"""}})
        self.assertEqual(self.connect(daemon=d).pap("nobody", "pw").status_name, "FAIL")
        workers = d.workers()
        self.assertEqual(self.connect(daemon=d).pap("alice", "pw").status_name, "PASS")
        r = self.connect(daemon=d).author("alice", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, sorted(r.args)),
                         ("PASS_ADD", ["tactest-always=yes", "tactest-every-day=yes", "tactest-local=yes"]))
        for cmd, status in (("show", "PASS_ADD"), ("reload", "FAIL"), ("configure", "FAIL")):
            with self.subTest(cmd=cmd):
                r = self.connect(daemon=d).author("alice", ["service=shell", "cmd=" + cmd, "cmd-arg=<cr>"])
                self.assertEqual(r.status_name, status)
        self.assertEqual(self.connect(daemon=d).pap("alice", "pw").status_name, "PASS")
        self.assertEqual((stub.count(type="AUTH", user="alice"), stub.count(type="INFO", user="alice")), (2, 4))
        self.assertEqual(d.workers(), workers)


class CachedPasswordChange(DaemonTestCase):
    """With a MAVIS cache period, a password change goes to the backend, and the old password is not cached.

    After a login the daemon caches a hash of the password as the login
    password of the user. do_chpass() then compared the new password with
    that hash and did not send CHPW to the backend.
    """

    CONFIG = None

    def setUp(self):
        super().setUp()
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        self.assertNotEqual(template, config.BASE)
        policy = Stub.module(childs=(1, 1)) + BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        self.d = self.start_daemon(policy + PERMIT, template=template)
        self.stub = Stub(self.d)

    def login(self, password):
        with self.d.connect() as c:
            return c.ascii_login("alice", password).status_name

    def change(self, old, new):
        """The password change dialog: an empty password, then the old one and the new one twice."""
        with self.d.connect() as c:
            r = c.ascii_login("alice", "", data=[old, new, new])
        return r.status_name, r.server_msg

    def requests(self):
        return [(e["type"], e["result"]) for e in self.stub.requests()]

    def test_change_after_a_cached_login(self):
        self.stub.set(users={"alice": {"password": "old", "new_password": "new"}})
        self.assertEqual(self.login("old"), "PASS")
        self.assertEqual(self.change("old", "new"), ("PASS", "Password change succeeded."))
        self.assertEqual(self.requests(), [("AUTH", "ACK"), ("CHPW", "ACK")])
        self.stub.set(users={"alice": {"password": "new"}})
        self.assertEqual(self.login("old"), "FAIL")
        self.assertEqual(self.login("new"), "PASS")

    def test_change_that_the_backend_does_not_know(self):
        """A CHPW request without an answer of the backend (NOTFOUND) does not confirm a change to the cached password."""
        self.stub.set(users={"alice": {"password": "old"}})
        self.assertEqual(self.login("old"), "PASS")
        self.stub.set(users={"alice": {"password": "old"}}, result={"CHPW": "NOTFOUND"})
        self.assertEqual(self.change("old", "old")[0], "FAIL")
        self.assertEqual(self.requests(), [("AUTH", "ACK"), ("CHPW", "NOTFOUND")])

    def test_second_change(self):
        self.stub.set(users={"alice": {"password": "old", "new_password": "new"}})
        self.assertEqual(self.change("old", "new"), ("PASS", "Password change succeeded."))
        self.stub.set(users={"alice": {"password": "new", "new_password": "newer"}})
        self.assertEqual(self.change("new", "newer"), ("PASS", "Password change succeeded."))
        self.assertEqual(self.requests(), [("CHPW", "ACK"), ("CHPW", "ACK")])
        self.stub.set(users={"alice": {"password": "newer"}})
        self.assertEqual(self.login("new"), "FAIL")
        self.assertEqual(self.login("newer"), "PASS")


def ssh_ed25519_key(size=32):
    """An OpenSSH public key line ("ssh-ed25519 <base64> comment"), the key itself made up."""
    def string(b):
        return struct.pack("!I", len(b)) + b
    blob = string(b"ssh-ed25519") + string(bytes(range(size)))
    return "ssh-ed25519 %s alice@example" % base64.b64encode(blob).decode()


GROUPS = ["group-with-a-rather-long-name-%03d" % i for i in range(200)]

# the "script out" of #189: append a group to whatever the backend returned
APPEND_GROUP = r"""
		script out {
			eval $$TACMEMBER =~ /^(.*)$$/
			set $$TACMEMBER = "$$1,\"no-login-profile\""
		}"""

GROUP_POLICY = BACKEND + "".join("\tgroup %s { }\n" % g for g in GROUPS) + """
	group no-login-profile { }
	profile admin {
		script { if (service == shell) { set priv-lvl = 15 permit } }
	}
	ruleset {
		rule last-group {
			script { if (member == %s && member == no-login-profile) { profile = admin permit } }
		}
	}
""" % GROUPS[-1]


class ManyGroups(DaemonTestCase):
    CONFIG = Stub.module(childs=(1, 1), script=APPEND_GROUP) + GROUP_POLICY

    def test_issue189_many_groups_through_script_out(self):
        """#189: "script out" copied TACMEMBER into a 4 kB buffer; with many groups only the appended one was left."""
        Stub(self.daemon).set(users={"alice": {"password": "pw", "member": GROUPS}})
        self.assertGreater(len(",".join('"%s"' % g for g in GROUPS)), 4096)
        self.assertEqual(self.connect().pap("alice", "pw").status_name, "PASS")
        r = self.connect().author("alice", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]))


MEMBEROF = ["CN=group-with-a-rather-long-name-%03d,OU=groups,DC=example" % i for i in range(200)] + ["CN=last,OU=groups,DC=example"]


class LongMemberofString(DaemonTestCase):
    """A "${memberof}" string in a script condition has the whole MEMBEROF list, not the first 8000 bytes."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + """
	ruleset {
		rule last-dn {
			script { if ("$${memberof}" =~ /CN=last,OU=groups,DC=example/) { motd banner = "last dn\\n" permit } }
		}
		rule tail {
			script { if ("$${memberof}tail" =~ /002.tail$$/) { motd banner = "tail\\n" permit } }
		}
	}
"""

    def test_match_at_the_end_of_a_long_memberof(self):
        Stub(self.daemon).set(users={"alice": {"password": "pw", "memberof": MEMBEROF}})
        self.assertGreater(len(",".join('"%s"' % m for m in MEMBEROF)), 8000)
        r = self.connect().ascii_login("alice", "pw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "last dn\n"))

    def test_item_after_a_value_that_fills_the_buffer(self):
        """The escaped value fills the first 8000 bytes nearly to the end; the item after it is still there."""
        # MEMBEROF takes only quoted values; the escaped string is 7982 bytes and ends with \002"
        memberof = '"' + "\x01" * 1994 + '\x02"'
        self.assertEqual(4 * len(memberof) + 11, 7999)     # the space it reserves: the buffer does not grow
        Stub(self.daemon).set(users={"bob": {"password": "pw", "memberof": memberof}})
        r = self.connect().ascii_login("bob", "pw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "tail\n"))


@unittest.skipUnless("openssl" in features(), "SSH keys need a build with OpenSSL")
class SshKeys(DaemonTestCase):
    """#194: SSH keys in OpenSSH format ("type base64 comment") from the backend.

    The fix (beba55f, after dc7a4a8 was reverted) is that backends send
    each key in double quotes, as mavis_tacplus-ng_ldap.pl,
    mavis_tacplus_ldap.py and ldapmavis-mt do; unquoted, the blanks
    break the profile parser and the whole request fails.
    """

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT

    def test_issue194_openssh_key_from_the_backend(self):
        stub = Stub(self.daemon)
        key = ssh_ed25519_key()
        for keys in (['"%s"' % key], ['"%s"' % key, '"%s"' % key.replace("alice@", "laptop@")]):
            with self.subTest(keys=len(keys)):
                stub.set(users={"bob": {"password": "pw", "sshkey": ",".join(keys)}})
                self.assertEqual(self.connect().pap("bob", "pw").status_name, "PASS")


@unittest.skipUnless("openssl" in features(), "SSH keys need a build with OpenSSL")
class SshKeyLength(DaemonTestCase):
    """An SSH key that decodes to fewer bytes than its fingerprint text has.

    The parser sized the stored fingerprint by the key length, so a key
    of 40 to 43 bytes (40 is the shortest it accepts) wrote past the
    allocation. Both a user in the configuration and one from the
    backend must log in.
    """

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT
    SHORT = ssh_ed25519_key(21)     # 40 bytes decoded
    NORMAL = ssh_ed25519_key()      # 51 bytes, a real ed25519 key

    def test_short_ssh_key_from_the_backend(self):
        self.assertEqual(len(base64.b64decode(self.SHORT.split()[1])), 40)
        stub = Stub(self.daemon)
        for key in (self.SHORT, self.NORMAL):
            with self.subTest(key=key.split()[1]):
                stub.set(users={"bob": {"password": "pw", "sshkey": '"%s"' % key}})
                self.assertEqual(self.connect().pap("bob", "pw").status_name, "PASS")

    def test_short_ssh_key_in_the_configuration(self):
        for key in (self.SHORT, self.NORMAL):
            with self.subTest(key=key.split()[1]):
                d = self.start_daemon("""
	user carol {
		password pap = clear carolpw
		ssh-key = "%s"
	}
""" % key + PERMIT)
                self.assertEqual(self.connect(d).pap("carol", "carolpw").status_name, "PASS")


@unittest.skipUnless("openssl" in features(), "SSH keys need a build with OpenSSL")
class SshKeyRfc4716(DaemonTestCase):
    """#340: SSH keys in the RFC 4716 format ("---- BEGIN SSH2 PUBLIC KEY ----").

    The parser looked for the end of the header line and searched from
    there without a check, so a key that was only the begin marker (or
    whose header had no end) crashed the worker. A backend reaches that
    with any RFC 4716 key: its SSHKEY value is one key per line, so the
    daemon sees the marker line alone. Such a key is a parse error now,
    like any other key that does not decode.

    The buffer with the BASE64 text of the key was used after the end
    of its block; depending on the compiler a complete key in the
    configuration then failed to decode.
    """

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT
    BEGIN = "---- BEGIN SSH2 PUBLIC KEY ----"
    END = "---- END SSH2 PUBLIC KEY ----"
    BLOB = ssh_ed25519_key().split()[1]
    COMPLETE = (
        "%s\n%s\n%s\n" % (BEGIN, BLOB, END),
        "%s\nComment: alice\n%s\n%s\n" % (BEGIN, BLOB, END),
        "%s\n%s\n%s\n%s" % (BEGIN, BLOB[:40], BLOB[40:], END),
    )
    BROKEN = (
        BEGIN,                              # no end of the header line
        BEGIN + "\n",                       # nothing after it
        BEGIN + "\nComment: a\\b",          # a continuation without a next line
        BEGIN + "\nComment: alice",         # a header line without an end
        BEGIN + "\n" + BLOB,                # no end of the key line
    )

    def parse(self, key):
        path = self.scratch_file("tac_plus-ng.cfg", '''\
id = spawnd { listen { port = 4949 } }
id = tac_plus-ng {
	user carol {
		password pap = clear carolpw
		ssh-key = "%s"
	}
}
''' % key)
        return parse_only(path)

    def test_complete_key_in_the_configuration(self):
        for key in self.COMPLETE:
            with self.subTest(key=key):
                code, out = self.parse(key)
                self.assertEqual(code, 0, out)

    def test_broken_key_in_the_configuration(self):
        """The parser refuses the configuration; it is not killed by a signal."""
        for key in self.BROKEN:
            with self.subTest(key=key):
                code, out = self.parse(key)
                self.assertGreater(code, 0, out)
                self.assertIn("BASE64 decode of SSH key failed", out)

    def test_key_from_the_backend(self):
        """The login fails, the worker stays (the crash detectors run after the test)."""
        stub = Stub(self.daemon)
        for key in self.BROKEN + self.COMPLETE[:1]:
            with self.subTest(key=key):
                stub.set(users={"bob": {"password": "pw", "sshkey": '"%s"' % key}})
                self.assertEqual(self.connect().pap("bob", "pw").status_name, "FAIL")
        stub.set(users={"bob": {"password": "pw"}})
        self.assertEqual(self.connect().pap("bob", "pw").status_name, "PASS")


@needs_loopback_net
class ProfileWithTrailingText(DaemonTestCase):
    """A MAVIS profile ends after its blocks: text after them is an error, not ignored."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + """
	device mavis6 {
		address = 127.0.0.6
		mavis backend = yes
	}
""" + PERMIT

    def test_user_profile(self):
        stub = Stub(self.daemon)
        for profile, status in (("{ } { }", "PASS"), ("{ } unexpected { enable 15 = clear x }", "FAIL"), ("{ } x", "FAIL")):
            stub.set(users={"alice": {"password": "pw", "profile": profile}})
            with self.subTest(profile=profile):
                self.assertEqual(self.connect().pap("alice", "pw").status_name, status)

    def test_host_profile(self):
        stub = Stub(self.daemon)
        stub.set(users={"alice": {"password": "pw"}}, hosts={"127.0.0.6": "{ key = hostkey }"})
        self.assertEqual(self.connect(source="127.0.0.6", key="hostkey").pap("alice", "pw").status_name, "PASS")
        for profile in ("{ key = hostkey } { key = other }", "{ key = hostkey } x"):
            stub.set(users={"alice": {"password": "pw"}}, hosts={"127.0.0.6": profile})
            with self.subTest(profile=profile):
                self.assertRejected(source="127.0.0.6", key="hostkey", msg="the daemon accepted the host")


class ProfileMemberListAfterUnknownGroup(DaemonTestCase):
    """An unknown group in a member list of a MAVIS profile is reported and the parse goes on.

    A parse error after it, in the same list, must still make the profile invalid. Backend
    text cannot include a file, so the include after an unknown group is a parse error too.
    """

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT

    def test_parse_error_after_an_unknown_group(self):
        workers = self.daemon.workers()
        stub = Stub(self.daemon)
        # each case has its own group: the parser adds an unknown group to the realm
        for attributes, parse_error in (({"member": '"nosuchgroup1"'}, False),
                                        ({"profile": "{ member = nosuchgroup2 }"}, False),
                                        ({"profile": "{ member = nosuchgroup3, regex-match-case = bogus }"}, True),
                                        ({"profile": '{ member = nosuchgroup4 include = "/dev/null" }'}, True)):
            with self.subTest(attributes=attributes):
                stub.set(users={"alice": dict(password="pw", **attributes), "bob": {"password": "pw"}})
                with self.connect() as other:
                    r = self.connect().pap("alice", "pw")
                    self.assertEqual((r.status_name, "error occurred while parsing your user profile" in r.server_msg),
                                     ("FAIL" if parse_error else "PASS", parse_error), r)
                    self.assertEqual(other.pap("bob", "pw").status_name, "PASS")
        self.assertEqual(self.daemon.workers(), workers)


class RefusedAnswerAddsNoGroup(DaemonTestCase):
    """A MAVIS answer that the daemon refuses adds no group to the realm.

    The parser adds an unknown group of a member list to the realm, and a later answer with that group makes
    its user a member of it. Before, a group stayed also after an answer with a parse error after the group.
    Then bob, whose answer names the group, was a member and the rule permitted him. The profile of an MS-CHAP
    reply, of which only the account dates apply, has its own group table and adds no group either.
    """

    CONFIG = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == MSCH) {
				if ($$USER == carol) set $$TACPROFILE = "{ member = netadmin4 }"
				if ($$USER == dave) set $$TACPROFILE = "{ member = netadmin5 } bogus"
			}
		}
""") + BACKEND + """
	mavis cache timeout = 0
	ms-chap backend = mavis prefetch
	group netadmin0 { }
	ruleset {
		rule { script { if (member =~ /^netadmin/) permit deny } }
	}
"""

    def bob(self, group):
        self.stub.set(users={"bob": {"password": "pw", "member": '"%s"' % group}})
        return self.connect().pap("bob", "pw").status_name

    def test_refused_answer(self):
        self.stub = Stub(self.daemon)
        self.assertEqual(self.bob("netadmin0"), "PASS", "a group of the configuration")
        # each case has its own group: an answer that the daemon takes adds the unknown group to the realm
        for group, alice in (("netadmin1", {"profile": "{ member = netadmin1 } bogus"}),
                             ("netadmin2", {"profile": "{ member = netadmin2, regex-match-case = bogus }"}),
                             ("netadmin3", {"member": '"netadmin3"', "profile": "{ bogus }"}),
                             # the profile parses, but its password conflicts with the MAVIS authentication
                             ("netadmin6", {"member": '"netadmin6"', "profile": "{ password pap = clear other }"})):
            with self.subTest(alice=alice):
                self.stub.set(users={"alice": dict(password="pw", **alice)})
                self.assertEqual(self.connect().pap("alice", "pw").status_name, "FAIL")
                self.assertEqual(self.bob(group), "FAIL")

    def test_accepted_answer_keeps_the_group(self):
        """As before, the second answer with an unknown group finds the group that the first one added."""
        self.stub = Stub(self.daemon)
        self.assertEqual([self.bob("netadmin7") for _ in range(2)], ["FAIL", "PASS"])

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_reply_profile(self):
        self.stub = Stub(self.daemon)
        # the reply profile of carol parses, and she keeps the group of her INFO answer
        for user, group, status in (("carol", "netadmin4", "PASS"), ("dave", "netadmin5", "FAIL")):
            with self.subTest(user=user):
                self.stub.set(users={user: {"password": "pw", "member": '"netadmin0"'}}, result={"MSCH": "ACK"})
                self.assertEqual(self.connect().mschap(user, "pw").status_name, status)
                self.assertEqual([e["type"] for e in self.stub.requests()[-2:]], ["INFO", "MSCH"])
                self.assertEqual(self.bob(group), "FAIL")


@needs_loopback_net
class ProfileRegexCase(DaemonTestCase):
    """"regex-match-case" in a MAVIS profile applies to that profile only, also when the profile has a parse error.

    Before, a profile with a parse error left the regex flags changed for the next profiles on the worker. So
    did the setting after the last block of a profile. The configuration matches case-sensitively; after such a
    profile, the rule "^BOB$" of the profile of bob matched "bob".
    """

    UDP = True
    TOP = "regex-match-case = yes"
    CONFIG = RADIUS_NAS + Stub.module(childs=(1, 1)) + BACKEND + """
	device mavis7 {
		address = 127.0.0.7
		mavis backend = yes
	}
""" + PERMIT
    # Each probe user has a rule that sees one part of the state: the first regex of a profile is compiled before
    # any "}" and reads the flags; after "{ }", a regex reads the flags that the "}" took from regex_match_case.
    RULE = '{ profile { script { if (user =~ %s) { set priv-lvl = 15 permit } permit } } }'
    PROBES = {"bob": RULE % '"^BOB$"', "ebob": "{ } " + RULE % '"^EBOB$"'}
    if "pcre2" in features():
        PROBES["pbob"] = RULE % "/^PBOB$/"
    USERS = {name: {"password": "pw", "profile": profile} for user, profile in PROBES.items() for name in (user, user.upper())}

    def author(self, user, **kw):
        r = self.connect(**kw).author(user, ["service=shell", "cmd="])
        return r.status_name, r.args

    def assert_case_sensitive(self, after):
        """After each call of after(), the next profile matches case-sensitively."""
        for user in self.PROBES:
            with self.subTest(probe=user):
                after()
                self.assertEqual(self.author(user), ("PASS_ADD", []))
                self.assertEqual(self.author(user.upper()), ("PASS_ADD", ["priv-lvl=15"]))

    def test_user_profile(self):
        workers = self.daemon.workers()
        in_profile = '{ regex-match-case = no profile { script { if (user =~ "^EVE$") { set priv-lvl = 15 permit } permit } } }'
        for profile, expected in ((in_profile, ("PASS_ADD", ["priv-lvl=15"])),
                                  ("{ regex-match-case = no profile { script { nonsense } } }", ("FAIL", [])),
                                  ("{ profile { regex-match-case = no script { nonsense } } }", ("FAIL", [])),
                                  ("{ profile { script { permit } } } regex-match-case = no", ("PASS_ADD", []))):
            with self.subTest(profile=profile):
                Stub(self.daemon).set(users=dict(self.USERS, eve={"password": "pw", "profile": profile}))
                self.assert_case_sensitive(lambda: self.assertEqual(self.author("eve"), expected))
        self.assertEqual(self.daemon.workers(), workers)

    def test_host_profile(self):
        workers = self.daemon.workers()
        for profile, accepted in (("{ regex-match-case = no key = hostkey nonsense }", False),
                                  ("{ key = hostkey } regex-match-case = no", True)):
            with self.subTest(profile=profile):
                Stub(self.daemon).set(users=self.USERS, hosts={"127.0.0.7": profile})

                def host():
                    if accepted:
                        # a user without a MAVIS profile: no profile parse between the host profile and the probe
                        r = self.connect(source="127.0.0.7", key="hostkey").pap("tactest-generation-%d" % self.daemon.generation,
                                                                               "tactest")
                        self.assertEqual(r.status_name, "PASS")
                    else:
                        self.assertRejected(source="127.0.0.7", key="hostkey", msg="the daemon accepted the host")
                self.assert_case_sensitive(host)
        self.assertEqual(self.daemon.workers(), workers)

    def test_dacl(self):
        workers = self.daemon.workers()
        for dacl, code in (('{ regex-match-case = no data = "permit ip any any" nonsense }', "Access-Reject"),
                           ('{ data = "permit ip any any" } regex-match-case = no', "Access-Accept")):
            with self.subTest(dacl=dacl):
                Stub(self.daemon).set(users=self.USERS, dacls={"demoacl": dacl})
                self.assert_case_sensitive(lambda: self.assertEqual(download_dacl_at(self, None)[0], code))
        self.assertEqual(self.daemon.workers(), workers)


class ProfileTokenSeries(DaemonTestCase):
    """A MAVIS profile with a long series of empty alias names or "regex-match-case" settings parses.

    The tokenizer called itself once for each item of the series, and the stack of the worker ran out (from
    about 10000 items with ASan, 45000 without).
    """

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + "\talias nothing { }\n"
    ITEMS = 100000
    RULE = 'profile { script { if (user =~ "%s") { set priv-lvl = 15 permit } permit } }'

    def test_series(self):
        workers = self.daemon.workers()
        stub = Stub(self.daemon)
        # the regex after "regex-match-case = no" matches without case; the first setting of a series applies
        for first, item, regex, args in (("", "nothing ", "^alice$", ["priv-lvl=15"]),
                                         ("", "regex-match-case = no ", "^ALICE$", ["priv-lvl=15"]),
                                         ("regex-match-case = no ", "regex-match-case = yes ", "^ALICE$", ["priv-lvl=15"]),
                                         ("regex-match-case = yes ", "regex-match-case = no ", "^ALICE$", [])):
            with self.subTest(first=first, item=item):
                profile = "{ %s%s%s }" % (first, item * self.ITEMS, self.RULE % regex)
                stub.set(users={"alice": {"password": "pw", "profile": profile}})
                r = self.connect().author("alice", ["service=shell", "cmd="])
                self.assertEqual((r.status_name, r.args), ("PASS_ADD", args))
        # the "=" and the value follow "regex-match-case" directly
        for profile in ("{ %s= yes }" % ("regex-match-case " * self.ITEMS), "{ regex-match-case regex-match-case = yes = no }"):
            with self.subTest(profile=profile[-40:]):
                stub.set(users={"alice": {"password": "pw", "profile": profile}})
                self.assertEqual(self.connect().pap("alice", "pw").status_name, "FAIL")
        self.assertEqual(self.daemon.workers(), workers)


# "naskey" and "enablepw", encrypted with the type6-key "demo"
NASKEY_6 = r"KIXTPG^HRJ]FIdaO\IN]fRbFKaTAAB"
ENABLEPW_6 = r"JGRZhS_TGAab^`ZXC]XKadGG]ihdiNAAB"


@unittest.skipUnless("openssl" in features(), "type 6 needs a build with OpenSSL")
@needs_loopback_net
class Type6HostProfile(DaemonTestCase):
    """The type6-key of a MAVIS host profile decrypts the type 6 values of that profile, also the earlier ones."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	device mavis6 {
		address = 127.0.0.6
		mavis backend = yes
	}
	device mavis7 {
		address = 127.0.0.7
		mavis backend = yes
	}
	user alice {
		password pap = clear alicepw
	}
	type6-key = wrong
""" + PERMIT

    def setUp(self):
        super().setUp()
        Stub(self.daemon).set(hosts={
            "127.0.0.6": "{ key = 6 '%s' type6-key = demo }" % NASKEY_6,
            "127.0.0.7": "{ key = 6 '%s' type6-key = other }" % NASKEY_6,
        })

    def test_type6_key_after_the_value(self):
        self.assertEqual(self.connect(source="127.0.0.6", key="naskey").pap("alice", "alicepw").status_name, "PASS")

    def test_type6_value_the_profile_key_cannot_decrypt_rejects_the_host(self):
        self.assertRejected(source="127.0.0.7", msg="the daemon accepted the host")


@unittest.skipUnless("openssl" in features(), "type 6 needs a build with OpenSSL")
class Type6UserProfile(DaemonTestCase):
    """The type6-key of the realm decrypts a type 6 value of a MAVIS user profile."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + "\ttype6-key = demo\n"

    def setUp(self):
        super().setUp()
        Stub(self.daemon).set(users={"alice": {"password": "alicepw", "profile": "{ enable 15 = 6 '%s' }" % ENABLEPW_6}})

    def test_type6_enable(self):
        self.assertEqual(self.connect().enable("enablepw", user="alice").status_name, "PASS")

    def test_type6_enable_with_the_encrypted_text_fails(self):
        self.assertEqual(self.connect().enable(ENABLEPW_6, user="alice").status_name, "FAIL")


DAY = 86400


@needs_loopback_net
class PasswordExpiry(DaemonTestCase):
    """The PASSWORD_EXPIRY of the backend selects the PASSWORD_EXPIRED or PASSWORD_EXPIRES message."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	device msgdev {
		address = 127.0.0.36
		key = tactest
		password expiry warning = 7d
		message PASSWORD_EXPIRED = "Your password is too old."
		message PASSWORD_EXPIRES = "Your password expires on %Y-%m-%d."
	}
"""

    def setUp(self):
        super().setUp()
        self.soon = int(time.time()) + 3 * DAY
        Stub(self.daemon).set(users={"old": {"password": "pw", "expiry": int(time.time()) - DAY},
                                     "soon": {"password": "pw", "expiry": self.soon}})

    def login(self, user, source=None):
        r = self.connect(source=source).ascii_login(user, "pw")
        return r.status_name, r.server_msg

    def test_password_expired(self):
        self.assertEqual(self.login("old", source="127.0.0.36"), ("PASS", "Your password is too old.\n"))

    def test_password_expires(self):
        expected = time.strftime("Your password expires on %Y-%m-%d.\n", time.localtime(self.soon))
        self.assertEqual(self.login("soon", source="127.0.0.36"), ("PASS", expected))

    def test_default_password_expired(self):
        self.assertEqual(self.login("old"), ("PASS", "Password has expired.\n"))


LIST_POLICY = BACKEND + r"""
	alias admins_alias { admins }
	group ops { }
	group admins { }
	group "a\"b" { }
	group "x\"y,z" { }
	ruleset {
		rule blocked { script { if (memberof == "cn=blocked\\,x,dc=example") { deny } } }
		rule blocked_quote { script { if (memberof == "cn=d\"e,f,dc=example") { deny } } }
		rule admins { script { if (member == admins) { motd banner = "admins\n" permit } } }
		rule quote { script { if (member == "a\"b") { motd banner = "quote\n" permit } } }
		rule quote_comma { script { if (member == "x\"y,z") { motd banner = "quote and comma\n" permit } } }
		rule comma { script { if (memberof == "cn=a\\,b,dc=example") { motd banner = "comma\n" permit } } }
		rule dn { script { if (memberof == "cn=q\\\"r,dc=example") { motd banner = "dn\n" permit } } }
		rule staff { script { if (memberof == "cn=staff,dc=example") { motd banner = "staff\n" permit } } }
		rule ops { script { if (member == ops) { motd banner = "ops\n" permit } } }
		rule everyone { script { permit } }
	}
"""


class ListValues(DaemonTestCase):
    """The list attributes of a backend: TACMEMBER, SSHKEY, SSHKEYHASH, SSHKEYID and MEMBEROF.

    A value is a comma separated list of the entries of its attribute.
    Inside double quotes a backslash escapes a double quote or a backslash.
    """

    CONFIG = Stub.module(childs=(1, 1)) + LIST_POLICY

    @classmethod
    def setUpClass(cls):
        # the daemon gets the environment of the tests
        os.environ["TACTEST_LIST_GROUP"] = "admins"
        cls.addClassCleanup(os.environ.pop, "TACTEST_LIST_GROUP")
        super().setUpClass()

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)

    def login(self, **attributes):
        self.stub.set(users={"bob": dict(password="pw", **attributes)})
        r = self.connect().ascii_login("bob", "pw")
        return r.status_name, r.server_msg

    def test_list_entries(self):
        for member, motd in (('"ops"', "ops\n"), ("ops", "ops\n"), ('"ops","admins"', "admins\n"),
                             ('"ops", admins', "admins\n"), ("ops,admins", "admins\n"), (r'"a\"b",ops', "quote\n"),
                             (r'"a\"b"', "quote\n"), ("'a\"b'", "quote\n"), (r'"op\\s"', ""),
                             (r'"x\"y,z"', "quote and comma\n"), (r'ops,"x\"y,z"', "quote and comma\n")):
            with self.subTest(member=member):
                self.assertEqual(self.login(member=member), ("PASS", motd))

    def test_value_is_literal(self):
        """A value of a backend is not a configuration text: no ${VAR}, no alias and no other escapes in it."""
        for member in ('"${TACTEST_LIST_GROUP}"', '"admins_alias"', r'"\141dmins"'):
            with self.subTest(member=member):
                self.assertEqual(self.login(member=member), ("PASS", ""))

    def test_value_has_only_entries_of_its_attribute(self):
        """Text after the list, a closing brace or an empty value is a parse error: the user does not log in."""
        for member in ('"ops" } { member = "admins"', '"ops" member = "admins"', '"ops" }', '"ops",', '"ops",,admins',
                       ',"ops"'):
            with self.subTest(member=member):
                self.assertEqual(self.login(member=member)[0], "FAIL")

    @unittest.skipUnless("openssl" in features(), "SSH keys need a build with OpenSSL")
    def test_ssh_key_value_has_only_ssh_keys(self):
        key = ssh_ed25519_key()
        self.assertEqual(self.login(member="ops", sshkey='"%s"' % key), ("PASS", "ops\n"))
        self.assertEqual(self.login(member="ops", sshkey='"%s" } { member = "admins"' % key)[0], "FAIL")

    def test_memberof_deny_rule(self):
        """A memberof deny rule matches a DN with an escaped comma, and a DN with a quote and a comma."""
        for memberof in (r'"cn=blocked\,x,dc=example"', r'"cn=staff,dc=example","cn=blocked\,x,dc=example"',
                         r'"cn=d\"e,f,dc=example"', r'"cn=staff,dc=example","cn=d\"e,f,dc=example"'):
            with self.subTest(memberof=memberof):
                self.assertEqual(self.login(memberof=memberof)[0], "FAIL")

    def test_malformed_memberof_is_refused(self):
        """A MEMBEROF that is not a list of quoted values is a parse error, not a list that ends early."""
        for memberof in (r'"cn=staff,dc=example" "cn=blocked\,x,dc=example"', '"cn=staff,dc=example',
                         'cn=staff,dc=example', '"cn=staff,dc=example"x'):
            with self.subTest(memberof=memberof):
                self.assertEqual(self.login(memberof=memberof)[0], "FAIL")
        self.assertEqual(self.login(memberof='"cn=staff,dc=example"'), ("PASS", "staff\n"))

    def test_memberof_escapes(self):
        """A quote in a DN, escaped, is part of that DN and does not end the list.

        Only a backslash before the quote is an escape: a DN with an
        escaped comma or backslash keeps its bytes.
        """
        for memberof, motd in ((r'"cn=a\,b,dc=example"', "comma\n"), (r'"cn=q\\"r,dc=example","cn=staff,dc=example"', "dn\n"),
                               (r'"cn=a\"b,dc=example","cn=staff,dc=example"', "staff\n"),
                               (r'"cn=a\\b,dc=example","cn=staff,dc=example"', "staff\n")):
            with self.subTest(memberof=memberof):
                self.assertEqual(self.login(memberof=memberof), ("PASS", motd))


class ListValuesGroupsFilter(DaemonTestCase):
    """The groups module reads and writes the list attributes with the same escapes as the daemon."""

    CONFIG = """
	mavis module = groups {
		groups filter = /^(ops|a.b|x.y,z|root)$$/
		memberof filter = /staff|,b,|d.e,f/
		resolve gids = yes
		resolve gids attribute = TACMEMBER
	}
""" + Stub.module(childs=(1, 1)) + LIST_POLICY

    def test_malformed_list(self):
        """The groups module fails an answer with a malformed list, also with "resolve gids"; tac_plus-ng refuses it too."""
        stub = Stub(self.daemon)
        for attributes in ({"member": '"ops" "admins"'}, {"member": '"ops","admins'},
                           {"memberof": '"cn=staff,dc=example" "cn=x,dc=example"'}, {"memberof": 'cn=staff,dc=example'},
                           {"member": '"ops" "admins"', "gids": "0"}):
            with self.subTest(attributes=attributes):
                stub.set(users={"bob": dict(password="pw", **attributes)})
                r = self.connect().ascii_login("bob", "pw")
                self.assertEqual(r.status_name, "FAIL", r)

    def test_escaped_values_pass_the_filter(self):
        stub = Stub(self.daemon)
        for attributes, motd in (({"member": r'"a\"b","admins"'}, "quote\n"),
                                 ({"memberof": r'"cn=a\"b,dc=example","cn=staff,dc=example"'}, "staff\n"),
                                 ({"memberof": r'"cn=a\,b,dc=example"'}, "comma\n"),
                                 ({"member": r'"x\"y,z","admins"'}, "quote and comma\n")):
            with self.subTest(attributes=attributes):
                stub.set(users={"bob": dict(password="pw", **attributes)})
                r = self.connect().ascii_login("bob", "pw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", motd))

    def test_deny_rule_after_the_filter(self):
        """The groups module writes a DN with a quote and a comma back as one value, and the deny rule matches it."""
        stub = Stub(self.daemon)
        for user, memberof in (("deny1", r'"cn=d\"e,f,dc=example"'),
                               ("deny2", r'"cn=staff,dc=example","cn=d\"e,f,dc=example"')):
            with self.subTest(memberof=memberof):
                stub.set(users={user: dict(password="pw", memberof=memberof)})
                self.assertEqual(self.connect().ascii_login(user, "pw").status_name, "FAIL")
                # the rule denies it, not a parse error
                self.wait_log("authentication", "\t%s\ttty0\t127.0.0.1\tshell login denied by ACL" % user)


class ScriptOnMalformedList(DaemonTestCase):
    """A "script out" of a module does not run on a malformed list: the answer fails, and the daemon refuses it too."""

    CONFIG = Stub.module(childs=(1, 1), script=r"""
		script out {
			if ($$TACMEMBER =~ /blocked/) {
				set $$RESULT = NAK
				return
			}
			eval $$MEMBEROF =~ /^(.*)$$/
			set $$MEMBEROF = $$1
		}""") + LIST_POLICY

    def test_script_out(self):
        stub = Stub(self.daemon)
        stub.set(users={"bob": {"password": "pw", "memberof": '"cn=staff,dc=example"'}})
        self.assertEqual(self.connect().ascii_login("bob", "pw").server_msg, "staff\n")
        stub.set(users={"bob": {"password": "pw", "memberof": '"cn=staff,dc=example"\n"cn=blocked\\,x,dc=example"'}})
        self.assertEqual(self.connect().ascii_login("bob", "pw").status_name, "FAIL")
        stub.set(users={"bob": {"password": "pw", "member": '"ops",\n"blocked"'}})
        self.assertEqual(self.connect().ascii_login("bob", "pw").status_name, "FAIL")


FAIL_CLOSED_POLICY = BACKEND + r"""
	device trusting {
		address = 127.0.10.1
		key = tactest
		permit if-authenticated = yes
	}
	group ops { }
	ruleset {
		rule format { script { if ("$${memberof}" =~ /staff/) { motd banner = "format\n" permit } } }
		rule new { script { if (member =~ /^newgrp/) { motd banner = "newgrp\n" permit } } }
		rule everyone { script { permit } }
	}
"""


class MalformedListValues(DaemonTestCase):
    """A reply with a malformed list is a FAIL in each place that reads the reply."""

    CONFIG = Stub.module(childs=(1, 1)) + FAIL_CLOSED_POLICY
    MALFORMED = ({"member": '"ops",'}, {"memberof": '"cn=staff,dc=example" "cn=x,dc=example"'},
                 {"member": '"ops"\n"newgrp"'}, {"memberof": '"cn=staff,dc=example"\n"cn=x,dc=example"'})

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)

    def set_user(self, name, **attributes):
        self.stub.set(users={name: dict(password="pw", **attributes)})

    def test_login(self):
        for attributes in self.MALFORMED:
            with self.subTest(attributes=attributes):
                self.set_user("bob", **attributes)
                self.assertEqual(self.connect().ascii_login("bob", "pw").status_name, "FAIL")

    @needs_loopback_net
    def test_authorization_of_a_user_authenticated_on_the_device(self):
        """"permit if-authenticated" applies to a user the backend does not know, not to one with a malformed reply."""
        self.set_user("bob", member='"ops"')
        r = self.connect(source="127.0.10.1").author("nobody", ["service=shell", "cmd="], authen_method=5)
        self.assertEqual(r.status_name, "PASS_ADD")
        for attributes in self.MALFORMED:
            with self.subTest(attributes=attributes):
                self.set_user("bob", **attributes)
                r = self.connect(source="127.0.10.1").author("bob", ["service=shell", "cmd="], authen_method=5)
                self.assertEqual(r.status_name, "FAIL")

    def test_log_format_of_a_malformed_memberof(self):
        """The rule with "${memberof}" never sees a malformed list."""
        self.set_user("bob", memberof='"cn=staff,dc=example"')
        self.assertEqual(self.connect().ascii_login("bob", "pw").server_msg, "format\n")
        self.set_user("bob", memberof='"cn=staff,dc=example" x')
        self.assertEqual(self.connect().ascii_login("bob", "pw").status_name, "FAIL")

    def test_no_group_from_a_malformed_list(self):
        """The values of a malformed list do not reach the groups of the realm."""
        for group, rest in (("newgrp1", '"x'), ("newgrp2", '"%s"' % ("x" * 0x10000))):
            with self.subTest(group=group):
                self.set_user("carol", member='"%s",%s' % (group, rest))
                self.assertEqual(self.connect().ascii_login("carol", "pw").status_name, "FAIL")
                self.set_user("dan", member=group)
                self.assertEqual(self.connect().ascii_login("dan", "pw").server_msg, "")

    @unittest.skipUnless("openssl" in features(), "SSH keys need a build with OpenSSL")
    def test_no_group_from_an_answer_that_fails_later(self):
        """An answer with a valid TACMEMBER and an SSHKEY that fails adds no group to the realm."""
        for group, sshkey in (("newgrp3", '"%s"' % ("A" * 0x10000)), ("newgrp4", '"not a key"')):
            with self.subTest(group=group):
                self.set_user("carol", member='"%s"' % group, sshkey=sshkey)
                self.assertEqual(self.connect().ascii_login("carol", "pw").status_name, "FAIL")
                self.set_user("dan", member=group)
                self.assertEqual(self.connect().ascii_login("dan", "pw").server_msg, "")

    @unittest.skipUnless("openssl" in features(), "SSH keys need a build with OpenSSL")
    def test_empty_ssh_key(self):
        self.set_user("bob", sshkey='""')
        self.assertEqual(self.connect().ascii_login("bob", "pw").status_name, "FAIL")
        code, out = parse_only(self.scratch_file("tac_plus-ng.cfg", """\
id = spawnd { listen { port = 4949 } }
id = tac_plus-ng {
	user carol {
		password pap = clear carolpw
		ssh-key = ""
	}
}
"""))
        self.assertGreater(code, 0, out)
        self.assertIn("Empty SSH key", out)


class MalformedListOfANonAckAnswer(DaemonTestCase):
    """An ERR answer with a malformed list stays a backend error; the session does not keep its attributes."""

    CONFIG = None
    MALFORMED = ({"sshkey": '"%s"' % ("A" * 0xffff)}, {"member": '"ops",'},
                 {"memberof": '"cn=staff,dc=example" "cn=x,dc=example"'})

    def test_backend_error_stays_an_error(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        for attributes in self.MALFORMED:
            with self.subTest(attributes=attributes):
                stub.set(users={"alice": {"password": "pw", "non_ack": attributes}}, result={"alice": "ERROR"},
                         message="from the answer")
                with d.connect() as c:
                    self.assertEqual(c.ascii_login("alice", "pw").status_name, "ERROR")
                # only the result of the answer applies: an authorization reply starts with the user response
                with d.connect() as c:
                    r = c.author("alice", ["service=shell", "cmd="])
                self.assertEqual(r.status_name, "ERROR", r)
                self.assertNotIn("from the answer", r.server_msg)

    def test_backend_error_lets_the_fallback_user_in(self):
        # the realm keeps the backend failure for 60 s: a daemon for each answer
        for attributes in self.MALFORMED:
            with self.subTest(attributes=attributes):
                d = self.start_daemon(Fallback.POLICY)
                stub = Stub(d)
                stub.set(users={"alice": {"password": "pw", "non_ack": attributes}}, result={"*": "ERROR"})
                with d.connect() as c:
                    self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
                    self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")
                self.assertEqual([(e["user"], e["result"]) for e in stub.requests()], [("alice", "ERROR")])

    @needs_loopback_net
    def test_error_answer_to_another_request_fails(self):
        """An ERR answer without the TIMESTAMP of the request, with a long SSHKEY, fails "permit if-authenticated".

        The SSHKEY only: the script does not run on an answer with a malformed TACMEMBER or MEMBEROF.
        """
        module = Stub.module(childs=(1, 1), script="\t\tscript out { unset $$TIMESTAMP }")
        d = self.start_daemon(module + FAIL_CLOSED_POLICY)
        stub = Stub(d)
        stub.set(users={"bob": {"password": "pw", "non_ack": self.MALFORMED[0]}}, result={"bob": "ERROR"})
        with d.connect(source="127.0.10.1") as c:
            r = c.author("bob", ["service=shell", "cmd="], authen_method=5)
        self.assertEqual(r.status_name, "FAIL")
        self.assertEqual([e["result"] for e in stub.requests()], ["ERROR"])

    def test_session_user_does_not_get_the_list(self):
        """The ERR answer with a malformed MEMBEROF does not replace the INFO answer of the session-specific user."""
        log = 'log memberof { destination = "$tmp/memberof.log" authentication format = "$${user} memberof=[$${memberof}]" }\n'
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch")
        d = self.start_daemon(Stub.module(childs=(1, 1)) + backend + log + "\tauthentication log = memberof\n" + PERMIT)
        Stub(d).set(users={"alice": {"password": "pw", "profile": "{ password login = mavis }",
                                     "memberof": '"cn=staff,dc=example"',
                                     "non_ack": {"memberof": '"cn=staff,dc=example" "cn=x,dc=example"'}}},
                    result={"alice:AUTH": "ERROR"})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "pw").status_name, "ERROR")
        line = d.wait_log("memberof", "alice memberof=").splitlines()[-1]
        self.assertTrue(line.endswith(' alice memberof=["cn=staff,dc=example"]'), line)


class LibmavisRefusesAMalformedList(DaemonTestCase):
    """libmavis refuses an answer with a malformed list for the groups module and a script: an ERR answer stays ERR."""

    CONFIG = None
    GROUPS = """
	mavis module = groups {
		groups filter = /^ops$$/
		memberof filter = /staff/
	}
"""
    # a NAK shows that the script ran: each ERR answer of these tests has a malformed list
    SCRIPT = r"""
		script out {
			if ($$MEMBEROF =~ /staff/ || $$TACMEMBER =~ /ops/ || $$RESULT == ERR) { set $$RESULT = NAK }
		}"""
    CHAINS = {"groups": GROUPS + Stub.module(childs=(1, 1)), "script": Stub.module(childs=(1, 1), script=SCRIPT)}
    MALFORMED = ({"member": '"ops",'}, {"memberof": '"cn=staff,dc=example" "cn=x,dc=example"'})
    # an ACK shows that the script ran: tacinfo_cache keeps the answer
    ACK_CHAINS = {"groups": CHAINS["groups"], "script": Stub.module(childs=(1, 1), script=r"""
		script out {
			if ($$MEMBEROF =~ /./ || $$TACMEMBER =~ /./) { set $$RESULT = ACK }
		}""")}

    def test_backend_error_lets_the_fallback_user_in(self):
        # the realm keeps the backend failure for 60 s: a daemon for each answer
        for chain, module in self.CHAINS.items():
            for attributes in self.MALFORMED:
                with self.subTest(chain=chain, attributes=attributes):
                    d = self.start_daemon(Fallback.POLICY.replace(Stub.module(childs=(1, 1)), module, 1))
                    stub = Stub(d)
                    stub.set(users={"alice": {"password": "pw", "non_ack": attributes}}, result={"*": "ERROR"})
                    with d.connect() as c:
                        self.assertEqual(c.ascii_login("alice", "pw").status_name, "FAIL")
                        self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")
                    self.assertEqual([(e["user"], e["result"]) for e in stub.requests()], [("alice", "ERROR")])

    def test_only_the_result(self):
        """tac_plus-ng finds the list malformed: it does not use the user response of the answer."""
        for chain, module in self.CHAINS.items():
            with self.subTest(chain=chain):
                d = self.start_daemon(module + BACKEND + PERMIT)
                Stub(d).set(users={"alice": {"password": "pw", "non_ack": self.MALFORMED[0]}}, result={"alice": "ERROR"},
                            message="from the answer")
                with d.connect() as c:
                    self.assertEqual(c.ascii_login("alice", "pw").status_name, "ERROR")
                # an authorization reply starts with the user response
                with d.connect() as c:
                    r = c.author("alice", ["service=shell", "cmd="])
                self.assertEqual(r.status_name, "ERROR", r)
                self.assertNotIn("from the answer", r.server_msg)

    def test_error_module_counts_it(self):
        """A script of the error module does not run on the refused ERR answer, but the module counts the answer."""
        module = """
	mavis module = error {
		file = "$tmp/errors"
		threshold = 2
		script interim { skip }
	}
""" + Stub.module(childs=(1, 1))
        d = self.start_daemon(Fallback.POLICY.replace(Stub.module(childs=(1, 1)), module, 1))
        Stub(d).set(users={"alice": {"password": "pw", "non_ack": self.MALFORMED[0]}}, result={"*": "ERROR"})
        # the first backend error is a FAIL, the second one is not
        for rescue in ("FAIL", "PASS"):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
                self.assertEqual(c.pap("rescue", "rescuepw").status_name, rescue)

    @needs_loopback_net
    def test_ack_answer_is_refused(self):
        """An ACK answer with a malformed list is a NAK: the tacinfo_cache module does not keep it, and
        "permit if-authenticated" does not apply to it."""
        for chain, module in self.ACK_CHAINS.items():
            with self.subTest(chain=chain):
                cache = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
                self.addCleanup(shutil.rmtree, cache)
                d = self.start_daemon('\tmavis module = tacinfo_cache { directory = "%s" }\n' % cache + module
                                      + FAIL_CLOSED_POLICY)
                stub = Stub(d)
                # it applies to a user that the backend does not know
                with d.connect(source="127.0.10.1") as c:
                    r = c.author("nobody", ["service=shell", "cmd="], authen_method=5)
                self.assertEqual(r.status_name, "PASS_ADD")
                for attributes in self.MALFORMED:
                    stub.set(users={"bob": dict(password="pw", **attributes)})
                    with d.connect() as c:
                        self.assertEqual(c.ascii_login("bob", "pw").status_name, "FAIL")
                    with d.connect(source="127.0.10.1") as c:
                        r = c.author("bob", ["service=shell", "cmd="], authen_method=5)
                    self.assertEqual(r.status_name, "FAIL", attributes)
                self.assertEqual([f for _, _, files in os.walk(cache) for f in files], [])

    @needs_syslog
    @unittest.skipIf(os.environ.get("TACTEST_DEBUG"), "with a debug mask, the worker logs to stderr")
    def test_logged_once(self):
        """The groups module and a script both refuse the ERR answer: libmavis logs each malformed list once, also a
        list that is a LF (the backend sends it as a CR)."""
        if syslog_outside(self):
            return
        log = Syslog(self)
        d = self.start_daemon(self.GROUPS + Stub.module(childs=(1, 1), script=self.SCRIPT) + BACKEND + PERMIT)
        users = {"alice": dict(**self.MALFORMED[0], **self.MALFORMED[1]), "bob": {"member": "\n", "memberof": "\n"}}
        Stub(d).set(users={u: {"password": "pw", "non_ack": lists} for u, lists in users.items()},
                    result={"*": "ERROR"})
        for user in users:
            with self.subTest(user=user):
                with d.connect() as c:
                    self.assertEqual(c.ascii_login(user, "pw").status_name, "ERROR")
                # the worker logs the result after each line of libmavis
                result = b"result for user %s is ERR" % user.encode()
                deadline = time.monotonic() + 5
                while not any(result in m for m in log.messages) and time.monotonic() < deadline:
                    time.sleep(0.05)
                self.assertTrue(any(result in m for m in log.messages), log.messages)
                for attribute in (b"TACMEMBER", b"MEMBEROF"):
                    text = b"%s of user %s is malformed, the answer stays a backend error" % (attribute, user.encode())
                    self.assertEqual(sum(text in m for m in log.messages), 1, log.messages)


class MalformedMemberofMfa(DaemonTestCase):
    """The "mavis mfa acl" on a malformed MEMBEROF: the login fails, it does not go on without MFA."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + """
	acl mfa-staff { if (memberof == "cn=staff,dc=example") permit }
	mavis mfa acl = mfa-staff
""" + PERMIT

    def test_mfa_acl(self):
        stub = Stub(self.daemon)
        stub.set(users={"bob": {"password": "pw", "memberof": '"cn=staff,dc=example" "cn=x,dc=example"'}})
        self.assertEqual(self.connect().ascii_login("bob", "pw").status_name, "FAIL")
        self.assertEqual(stub.requests(type="MFA"), [])


def system_group():
    """A group of the system database other than gid 0, with a name that a configuration takes as it is."""
    for g in sorted(grp.getgrall(), key=lambda g: g.gr_gid):
        if g.gr_gid and re.fullmatch(r"[a-z_][a-z0-9_-]*", g.gr_name) and grp.getgrgid(g.gr_gid).gr_name == g.gr_name:
            return g
    return None


GROUP = system_group()


@unittest.skipUnless(GROUP, "no group other than gid 0 in the group database")
class GroupsResolveGids(DaemonTestCase):
    """"resolve gids attribute = TACMEMBER" with more names than the old 8 kB buffer took.

    The last gid is a group of the system database (gid 1 is "daemon" on Debian, "bin" on Alpine).
    """

    CONFIG = """
	mavis module = groups {
		resolve gids = yes
		resolve gids attribute = TACMEMBER
	}
""" + Stub.module(childs=(1, 1)) + BACKEND + """
	group %(name)s { }
	ruleset {
		rule last { script { if (member == %(name)s) { motd banner = "last\\n" permit } } }
		rule everyone { script { permit } }
	}
""" % {"name": GROUP.gr_name if GROUP else "none"}

    def test_all_names(self):
        Stub(self.daemon).set(users={"bob": {"password": "pw", "gids": "0," * 2100 + str(GROUP.gr_gid)}})
        r = self.connect().ascii_login("bob", "pw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "last\n"))


GROUP_GID = 4242


@unittest.skipUnless(LINUX and shutil.which("unshare"), "a user and mount namespace (Linux, unshare)")
@unittest.skipIf(os.environ.get(GROUP_DB), "runs only outside the namespace")
class GroupNameTheListCannotCarry(unittest.TestCase):
    """A name from "resolve gids" that MEMBEROF cannot carry (a backslash at the end) makes tac_plus-ng refuse the answer.

    The test runs GroupNameInNamespace in a user and mount namespace with a group database that has such a name.
    """

    def test_refused(self):
        run_with_group_db(self, "bs\\:x:%d:\n" % GROUP_GID, "test_mavis.GroupNameInNamespace")


@unittest.skipUnless(os.environ.get(GROUP_DB), "runs in the namespace of GroupNameTheListCannotCarry")
class GroupNameInNamespace(DaemonTestCase):
    CONFIG = """
	mavis module = groups {
		resolve gids = yes
		resolve gids attribute = MEMBEROF
	}
""" + Stub.module(childs=(1, 1)) + BACKEND + PERMIT

    def test_login(self):
        self.assertEqual(grp.getgrgid(GROUP_GID).gr_name, "bs\\")
        stub = Stub(self.daemon)
        stub.set(users={"bob": {"password": "pw", "gids": "0"}})
        self.assertEqual(self.connect().ascii_login("bob", "pw").status_name, "PASS")
        stub.set(users={"bob": {"password": "pw", "gids": "0,%d" % GROUP_GID}})
        self.assertEqual(self.connect().ascii_login("bob", "pw").status_name, "FAIL")


class PasswordChange(DaemonTestCase):
    """#30: a user who must change the password and cancels is asked again next time.

    The password was cached after the first login, so the second one was
    answered from the cache without asking the backend, and without the
    change. Hence a cache period here.
    """

    CONFIG = None

    def test_issue30_password_change_asked_again_after_abort(self):
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        self.assertNotEqual(template, config.BASE)
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + PERMIT, template=template)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "old", "mustchange": True}})
        with d.connect() as c:
            s = c.session()
            r = s.start(user="alice")
            self.assertEqual(r.status_name, "GETPASS", r)
            r = s.cont("old")
            self.assertEqual(r.status_name, "GETDATA", r)
            s.cont(abort=True)
            self.assertTrue(c.silent(1.0))
        with d.connect() as c:
            r = c.ascii_login("alice", "old", data=["new", "new"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "PASS"], r)
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "AUTH", "CHPW"])

    def test_new_passwords_do_not_match(self):
        """Two different new passwords end the dialog with FAIL; the message ends with a newline."""
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        Stub(d).set(users={"alice": {"password": "old", "mustchange": True}})
        r = self.connect(daemon=d).ascii_login("alice", "old", data=["new", "other"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "FAIL"], r)
        self.assertEqual(r.server_msg, "Passwords do not match.\n", r)

    def test_no_query_after_a_malformed_answer(self):
        """After a malformed answer, the backend does not change the password in a login that fails.

        The condition of the default "mavis user filter" denies in such a session. A filter without a
        condition let the next attempt send AUTH, and the change dialog send CHPW.
        """
        user = {"password": "old", "new_password": "new", "non_ack": {"member": '"ops",'}}
        for chpass in (False, True):
            for user_filter in ("", "\tacl all { permit }\n\tmavis user filter = all\n"):
                with self.subTest(chpass=chpass, user_filter=user_filter):
                    backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass") if chpass else BACKEND
                    d = self.start_daemon(Stub.module(childs=(1, 1)) + backend + user_filter
                                          + "\tpassword max-attempts = 3\n" + PERMIT)
                    stub = Stub(d)
                    stub.set(users={"alice": dict(user, mustchange=not chpass)})
                    with d.connect() as c:
                        if chpass:
                            # the empty password starts the change dialog
                            r = c.ascii_login("alice", ["wrong", ""], data=["old", "new", "new"])
                        else:
                            r = c.ascii_login("alice", ["wrong", "old", "old"], data=["new", "new"])
                    self.assertEqual(r.status_name, "FAIL", r)
                    self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "NAK")])

    def test_queries_after_a_malformed_error_answer(self):
        """An ERROR answer with malformed data stays a backend error: the session sends more queries.

        A NAK answer with the same list stops the queries of the session.
        """
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chalresp")
        user = {"password": "pw", "challenge": "otp 1", "non_ack": {"member": '"ops",'}}
        for result, status, requests in (("ERROR", "PASS", [("CHAL", "ERROR"), ("AUTH", "ACK")]), ("NAK", "FAIL", [("CHAL", "NAK")])):
            with self.subTest(result=result):
                d = self.start_daemon(Stub.module(childs=(1, 1)) + backend + PERMIT)
                stub = Stub(d)
                stub.set(users={"alice": user}, result={"alice:CHAL": result})
                with d.connect() as c:
                    r = c.ascii_login("alice", "pw")
                self.assertEqual(r.status_name, status, r)
                self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], requests)


class MustChangeNotCached(DaemonTestCase):
    """An INFO answer that tells that the password must change does not go into the MAVIS cache.

    With "login backend = mavis prefetch" the INFO answer gives the login
    password of the profile. The cached user then logged in with that
    password and without the change during the cache period.
    """

    CONFIG = None

    def start(self, module=Stub.module(childs=(1, 1)), user=None, extra=""):
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        self.assertNotEqual(template, config.BASE)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch")
        d = self.start_daemon(module + backend + extra + PERMIT_ADMIN, template=template)
        stub = Stub(d)
        stub.set(users={"alice": user or {"profile": "{ password login = clear old }", "mustchange": True}})
        return d, stub

    def login_then_abort(self, d):
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("old").status_name, "GETDATA", "no password change dialog")
            s.cont(abort=True)

    def test_prefetched_user_without_a_password_change_is_cached(self):
        """The control: without "must change" the second login takes the user from the cache."""
        d, stub = self.start(user={"profile": "{ password login = clear old }"})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO"])

    def test_prefetch_asks_for_the_password_change_again_after_abort(self):
        d, stub = self.start()
        self.login_then_abort(d)
        self.login_then_abort(d)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "INFO"])

    def test_authorization_answer_does_not_skip_the_password_change(self):
        """The INFO answer of an authorization request has no password change dialog, but a later login has."""
        d, stub = self.start()
        with d.connect() as c:
            self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        self.login_then_abort(d)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "INFO"])

    def test_password_change_after_the_info_answer_is_cached(self):
        """The AUTH and CHPW answers of the session replace its INFO answer and go into the cache."""
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == CHPW) { unset $$PASSWORD_MUSTCHANGE }
		}
""")
        d, stub = self.start(module, {"password": "old", "new_password": "new", "mustchange": True,
                                      "profile": "{ password login = mavis }"})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "old", data=["new", "new"]).status_name, "PASS")
        stub.set(users={})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "old").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH", "CHPW"])

    MFA_USER = {"mustchange": True, "profile": "{ password pap = clear old mfa = yes profile { script { permit } } }"}
    MFA_SCRIPT = """
		script out {
			if ($$TACTYPE == MFA) { unset $$PASSWORD_MUSTCHANGE }
		}
"""

    def test_second_factor_keeps_the_profile_of_the_info_answer(self):
        """A PAP session cannot change the password: the login fails before the second factor, and the INFO answer
        does not go into the cache."""
        module = Stub.module(childs=(1, 1), script=self.MFA_SCRIPT)
        user = self.MFA_USER
        d, stub = self.start(module, user, extra="\tpap backend = mavis prefetch\n")
        stub.set(users={"alice": user}, result={"MFA": "ACK"})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "old").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "INFO"])

    def test_second_factor_in_a_child_realm_without_a_cache(self):
        """The INFO answer of realm dev (no cache) with the must-change flag does not change a user that the parent realm
        cached during the request."""
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        d = self.start_daemon(Stub.module(childs=(2, 2), script=self.MFA_SCRIPT) + BACKEND + PERMIT_ADMIN + """
	realm dev {
		mavis cache timeout = 0
		pap backend = mavis prefetch
	}
""", template=template, listen={"dev": "realm = dev"})
        stub = Stub(d)
        stub.set(users={"alice": self.MFA_USER}, result={"MFA": "ACK"}, hold=1)
        with d.connect(listener="dev") as c:
            s = c.session()
            s.send(tacacs.Packet.authen_start(user="alice", data="old", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                              version=tacacs.VERSION_ONE))
            deadline = time.monotonic() + 10
            while stub.count() < 1 and time.monotonic() < deadline:
                time.sleep(0.02)
            stub.set(users={"alice": {"password": "old"}})
            with d.connect() as other:
                self.assertEqual(other.pap("alice", "old").status_name, "PASS")
            stub.set(users={"alice": self.MFA_USER}, result={"MFA": "ACK"})
            stub.release(1)
            # a PAP session cannot change the password
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        # the user that the parent realm cached stays
        with d.connect() as other:
            self.assertEqual(other.pap("alice", "old").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH"])


class TacinfoCacheMustChange(DaemonTestCase):
    """tacinfo_cache does not keep an answer that tells that the password must change.

    tacinfo_cache answers INFO from its files. It wrote the answer without
    AV_A_PASSWORD_MUSTCHANGE, so the next prefetch got the local login
    password of the profile without the requirement.
    """

    CONFIG = None

    def start(self, user, cache=None):
        if not cache:
            cache = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
            self.addCleanup(shutil.rmtree, cache)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis prefetch")
        d = self.start_daemon('\tmavis module = tacinfo_cache { directory = "%s" }\n' % cache
                              + Stub.module(childs=(1, 1)) + backend + PERMIT_ADMIN)
        stub = Stub(d)
        stub.set(users={"alice": user})
        return d, stub

    def test_must_change_answer_is_not_kept(self):
        d, stub = self.start({"profile": "{ password login = clear old }", "mustchange": True})
        for _ in range(2):
            with d.connect() as c:
                s = c.session()
                self.assertEqual(s.start(user="alice").status_name, "GETPASS")
                self.assertEqual(s.cont("old").status_name, "GETDATA", "no password change dialog")
                s.cont(abort=True)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "INFO"])

    def test_must_change_answer_removes_the_kept_answer(self):
        """An AUTH answer that tells that the password must change removes the answer that INFO got before."""
        d, stub = self.start({"password": "old", "profile": "{ password login = mavis }"})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        stub.set(users={"alice": {"password": "old", "mustchange": True, "profile": "{ password login = mavis }"}})
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("old").status_name, "GETDATA", "no password change dialog")
            s.cont(abort=True)
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH", "AUTH", "INFO"])

    def test_long_directory_name(self):
        """A must-change answer removes only its file in the cache directory, not a file next to the directory."""
        top = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
        self.addCleanup(shutil.rmtree, top)
        cache = os.path.join(top, "a-directory-with-a-long-name")
        os.mkdir(cache, 0o700)
        other = (cache + "/")[:36]
        self.assertEqual(os.path.dirname(other), top)
        with open(other, "w") as f:
            f.write("other file\n")
        d, stub = self.start({"profile": "{ password login = clear old }", "mustchange": True}, cache)
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("old").status_name, "GETDATA")
            s.cont(abort=True)
        stub.set(users={"alice": {"profile": "{ password login = clear old }"}})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        with open(other) as f:
            self.assertEqual(f.read(), "other file\n")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "INFO"])
        self.assertTrue(cache_entries(cache), "no file in the cache directory")

    def test_answer_without_must_change_is_kept(self):
        """The control: the second prefetch gets the INFO answer from the file."""
        d, stub = self.start({"profile": "{ password login = clear old }"})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO"])


class TacinfoCacheUserTaint(DaemonTestCase):
    """A must-change answer makes all kept answers of the user old, also for answers that come later and other processes.

    The removal of the file of a must-change answer did not stop an older
    answer of the same user: the answer of a request that started before
    the removal, but came after it, wrote the old profile again. Kept
    answers of the user for other client addresses also stayed in use.
    """

    CONFIG = None
    OLD = {"alice": {"password": "pw", "member": ["admins"]}}
    NEW = {"alice": {"password": "pw", "member": ["staff"]}}

    def cache_dir(self):
        cache = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
        self.addCleanup(shutil.rmtree, cache)
        return cache

    def start(self, cache, childs=(1, 1), hook=None, options=""):
        return (hook or self).start_daemon('\tmavis module = tacinfo_cache { directory = "%s" %s }\n' % (cache, options)
                                           + Stub.module(childs=childs) + BACKEND + SHELL_BY_GROUP)

    def hook(self):
        """tactest/spawnd_hook.c in the daemon: "fail-rename-taint" fails each taint file write, "fail-entropy" each random value."""
        from test_radius_udp_queue import SpawndHook
        return SpawndHook(self)

    FAULT_MARK = {"fail-rename-taint": "rename-failed", "fail-entropy": "entropy-failed"}

    def failed(self, hook, fault, cache, generation):
        """The hook made a taint file write fail, and the taint file of alice still has generation."""
        self.assertTrue(os.path.exists(hook.path(self.FAULT_MARK[fault])), "the fault did not happen")
        with open(self.taint_file(cache), "rb") as f:
            self.assertEqual(f.read(), generation, "a new generation")

    def author(self, d, rem_addr="127.0.0.1"):
        with d.connect() as c:
            r = c.author("alice", ["service=shell", "cmd="], rem_addr=rem_addr)
        return r.status_name, r.args

    def must_change(self, d, stub, rem_addr="127.0.0.1", listener=None):
        stub.set(users={"alice": {"password": "pw", "member": ["admins"], "mustchange": True}})
        with d.connect(listener=listener) as c:
            self.assertEqual(c.pap("alice", "pw", rem_addr=rem_addr).status_name, "FAIL")

    def held_login(self, d, stub):
        """Send a login of alice and wait until the backend holds it; give the session and the number of the request."""
        n = stub.count()
        stub.set(users=self.OLD, hold=list(range(1, 10)))
        c = self.connect(d)
        s = c.session()
        s.send(tacacs.Packet.authen_start(user="alice", data="pw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                          version=tacacs.VERSION_ONE))
        deadline = time.monotonic() + 10
        while stub.count() < n + 1 and time.monotonic() < deadline:
            time.sleep(0.02)
        self.assertEqual(stub.count(), n + 1)
        return s, stub.requests()[-1]["n"]

    @staticmethod
    def taint_file(cache):
        (path,) = glob.glob(os.path.join(cache, "*", "*.t"))
        return path

    def test_older_answer_in_one_process(self):
        """The answer of the held login comes after the must-change answer of another backend child."""
        cache = self.cache_dir()
        d = self.start(cache, childs=(2, 2))
        stub = Stub(d)
        stub.set(users=self.OLD)
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=15"]))
        s, n = self.held_login(d, stub)
        self.must_change(d, stub)
        stub.release(n)
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "PASS")
        stub.set(users=self.NEW)
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=1"]), "the older answer was kept")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH", "AUTH", "INFO"])

    def test_older_answer_in_another_process(self):
        """Two daemons share the cache directory: the must-change answer of one stops the older answer of the other."""
        cache = self.cache_dir()
        d, other = self.start(cache), self.start(cache)
        stub, other_stub = Stub(d), Stub(other)
        stub.set(users=self.OLD)
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=15"]))
        s, n = self.held_login(d, stub)
        self.must_change(other, other_stub)
        stub.release(n)
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "PASS")
        stub.set(users=self.NEW)
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=1"]), "the older answer was kept")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH", "INFO"])

    def test_answer_for_another_client_address(self):
        """The must-change login comes from one client address; the kept answer for another one is old too."""
        cache = self.cache_dir()
        d = self.start(cache)
        stub = Stub(d)
        stub.set(users=self.OLD)
        for addr in ("10.1.1.1", "10.2.2.2"):
            self.assertEqual(self.author(d, addr), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual(len(cache_entries(cache)), 2)
        self.must_change(d, stub, "10.1.1.1")
        stub.set(users=self.NEW)
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "INFO", "AUTH", "INFO"])

    def test_clock_set_back(self):
        """The module compares no times: a taint file with an older time still makes the kept answers old."""
        cache = self.cache_dir()
        d = self.start(cache, childs=(2, 2))
        stub = Stub(d)
        stub.set(users=self.OLD)
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=15"]))
        self.must_change(d, stub)
        s, n = self.held_login(d, stub)
        # a removal at a time when the clock was one hour behind
        self.must_change(d, stub, "10.1.1.1")
        os.utime(self.taint_file(cache), (time.time() - 3600,) * 2)
        stub.release(n)
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "PASS")
        stub.set(users=self.NEW)
        for addr in ("127.0.0.1", "10.2.2.2"):
            self.assertEqual(self.author(d, addr), ("PASS_ADD", ["priv-lvl=1"]), addr)

    def test_taint_file_that_the_module_cannot_read(self):
        """A taint file that is not a regular file of the module: the module does not use the cache for the user."""
        cache = self.cache_dir()
        d = self.start(cache)
        stub = Stub(d)
        self.must_change(d, stub)
        stub.set(users=self.OLD)
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=15"]))
        taint = self.taint_file(cache)
        os.unlink(taint)
        os.mkdir(taint, 0o700)
        stub.set(users=self.NEW)
        files = self.snapshot(cache)
        for _ in range(2):
            self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "INFO", "INFO", "INFO"])
        self.assertEqual(self.snapshot(cache), files, "no cache write")

    @staticmethod
    def snapshot(cache):
        result = {}
        for path in cache_entries(cache):
            with open(path, "rb") as f:
                result[path] = f.read()
        return result

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_taint_file_that_the_module_cannot_write(self):
        """No cache for the user while the module cannot write the taint file; a later write ends this."""
        self.no_taint_write("fail-rename-taint")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_no_random_value_for_the_taint_file(self):
        """No random bytes for a new generation: the worker gives the answer, and the user gets no cache, as for a failed write.

        On a C library without arc4random() (musl, glibc before 2.36), the fallback in misc/sysconf.h stopped the
        process when getentropy() and /dev/urandom gave no bytes.
        """
        self.no_taint_write("fail-entropy")

    def no_taint_write(self, fault):
        cache = self.cache_dir()
        hook = self.hook()
        d = self.start(cache, hook=hook)
        stub = Stub(d)
        self.must_change(d, stub)
        stub.set(users=self.OLD)
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=15"]))
        taint = self.taint_file(cache)
        with open(taint, "rb") as f:
            generation = f.read()
        hook.arm(fault)
        self.must_change(d, stub, "10.1.1.1")
        self.failed(hook, fault, cache, generation)
        stub.set(users=self.NEW)
        files = self.snapshot(cache)
        for _ in range(2):
            self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=1"]), "the module used the old answer")
        self.assertEqual(self.snapshot(cache), files, "no cache write")
        with open(taint, "rb") as f:
            self.assertEqual(f.read(), generation)
        self.assertEqual(glob.glob(taint + "-*"), [], "a temporary file stays")
        os.unlink(hook.path(fault))
        for _ in range(2):
            self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=1"]))
        with open(taint, "rb") as f:
            self.assertNotEqual(f.read(), generation)
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "INFO", "AUTH", "INFO", "INFO", "INFO"])
        return hook

    @unittest.skipUnless(LINUX, "/proc")
    def test_temporary_file_of_another_process(self):
        """Another process has its temporary file at the old temporary name of this process: the taint file write keeps it.

        The temporary name of a taint file write ended in the process ID. A process with the same ID in another PID
        namespace and the same cache directory removed the temporary file of the other one.
        """
        cache = self.cache_dir()
        d = self.start(cache)
        stub = Stub(d)
        self.must_change(d, stub)
        taint = self.taint_file(cache)
        with open(taint, "rb") as f:
            generation = f.read()
        pids = {d.pid}
        for child in {e["pid"] for e in stub.requests()}:
            with open("/proc/%d/stat" % child) as f:
                pids.add(int(f.read().rsplit(")", 1)[1].split()[1]))
        others = [os.path.join(os.path.dirname(taint), "%s-%s" % (os.path.basename(taint)[:-2], struct.pack("=i", pid).hex()))
                  for pid in pids]
        for path in others:
            with open(path, "w") as f:
                f.write("other\n")
        self.must_change(d, stub, "10.1.1.1")
        with open(taint, "rb") as f:
            self.assertNotEqual(f.read(), generation, "no new generation")
        for path in others:
            with open(path) as f:
                self.assertEqual(f.read(), "other\n", path)

    @needs_syslog
    def test_short_taint_file_write_is_logged(self):
        """A short write of a taint file: the message of the module has no error text, as a short write sets no errno.

        The message showed the error of an earlier call.
        """
        skip_without_hook_compiler(self)
        if syslog_outside(self):
            return
        log = Syslog(self)
        cache = self.cache_dir()
        hook = self.hook()
        d = self.start(cache, hook=hook)
        stub = Stub(d)
        hook.arm("fail-write-cache")
        self.must_change(d, stub)
        taint = re.escape(cache) + "/[0-9a-f]{2}/[0-9a-f]{32}\\.t"
        text = "module tacinfo_cache: can't write %s, no cache for its user in this process" % taint
        pattern = re.compile((text + "[\\s\\x00]*\\Z").encode())
        deadline = time.monotonic() + 5
        while not any(pattern.search(m) for m in log.messages) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertTrue(any(pattern.search(m) for m in log.messages), (pattern, log.messages))
        self.assertEqual(glob.glob(os.path.join(cache, "*", "*.t*")), [], "a taint file or a temporary file")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_failed_taint_write_stays_in_its_process(self):
        """Another daemon with the same cache directory does not see a taint file write that failed: it uses its kept answer."""
        cache = self.cache_dir()
        hook = self.hook()
        d, other = self.start(cache, hook=hook), self.start(cache)
        stub, other_stub = Stub(d), Stub(other)
        self.must_change(d, stub)
        for daemon, s in ((d, stub), (other, other_stub)):
            s.set(users=self.OLD)
            self.assertEqual(self.author(daemon, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=15"]))
        hook.arm("fail-rename-taint")
        self.must_change(d, stub, "10.1.1.1")
        for s in (stub, other_stub):
            s.set(users=self.NEW)
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual(self.author(other, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=15"]), "the manual tells this limit")

    def test_unsafe_taint_subdirectory_without_the_taint_file(self):
        """Group members can write to the subdirectory of the taint file, and its taint file is gone: no cache for the user.

        The module took a missing taint file as "no removal" also when the subdirectory failed the checks. Then
        the names of the user before the first removal were in use again, with the old answers in their files.
        """
        cache = self.cache_dir()
        d = self.start(cache)
        stub = Stub(d)
        stub.set(users=self.OLD)
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=15"]))
        (kept,) = cache_entries(cache)
        self.must_change(d, stub)
        taint = self.taint_file(cache)
        self.assertNotEqual(os.path.dirname(taint), os.path.dirname(kept), "the test needs two subdirectories")
        os.chmod(os.path.dirname(taint), 0o770)
        os.unlink(taint)
        stub.set(users=self.NEW)
        files = self.snapshot(cache)
        for _ in range(2):
            self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=1"]), "the answer before the removal")
        self.assertEqual(self.snapshot(cache), files, "no cache write")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH", "INFO", "INFO"])

    def start_realms(self, cache, lab_cache, hook=None):
        module = '\tmavis module = tacinfo_cache { directory = "%s" }\n' + Stub.module(childs=(1, 1))
        return (hook or self).start_daemon(module % cache + BACKEND + SHELL_BY_GROUP
                                           + "\trealm lab {\n" + module % lab_cache + BACKEND + "\t}\n",
                                           listen={"lab": "realm = lab"})

    @staticmethod
    def shell(d, listener=None):
        with d.connect(listener=listener) as c:
            return c.author("alice", ["service=shell", "cmd="]).args

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_first_request_of_a_realm_after_a_failed_taint_write(self):
        """The first request of the module of a realm tries the taint file write that the module of another realm could not do."""
        cache = self.cache_dir()
        hook = self.hook()
        d = self.start_realms(cache, cache, hook)
        stub = Stub(d)
        self.must_change(d, stub)
        with open(self.taint_file(cache), "rb") as f:
            generation = f.read()
        hook.arm("fail-rename-taint")
        self.must_change(d, stub)
        self.failed(hook, "fail-rename-taint", cache, generation)
        os.unlink(hook.path("fail-rename-taint"))
        stub.set(users=self.NEW)
        before = stub.count("INFO")
        self.assertEqual(self.shell(d, "lab"), ["priv-lvl=1"])
        with open(self.taint_file(cache), "rb") as f:
            self.assertNotEqual(f.read(), generation, "no new generation")
        self.assertEqual(self.shell(d, "lab"), ["priv-lvl=1"])
        self.assertEqual(stub.count("INFO") - before, 1, "the second request of lab is a cache hit")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_taint_file_write_fails_in_one_of_two_directories(self):
        """A taint file write for the user in the directory of another realm does not end the failure in this one."""
        cache, lab_cache = self.cache_dir(), self.cache_dir()
        hook = self.hook()
        d = self.start_realms(cache, lab_cache, hook)
        stub = Stub(d)
        self.must_change(d, stub)
        stub.set(users=self.OLD)
        self.assertEqual(self.shell(d), ["priv-lvl=15"])
        (kept,) = cache_entries(cache)
        with open(self.taint_file(cache), "rb") as f:
            generation = f.read()
        with open(hook.path("fail-rename-taint"), "w") as f:
            f.write(os.path.realpath(cache))
        self.must_change(d, stub, "10.1.1.1")
        self.failed(hook, "fail-rename-taint", cache, generation)
        self.assertEqual(cache_entries(cache), [kept])
        with d.connect(listener="lab") as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        self.assertTrue(glob.glob(os.path.join(lab_cache, "*", "*.t")))
        stub.set(users=self.NEW)
        self.assertEqual(self.shell(d), ["priv-lvl=1"], "the old answer after the taint file write in lab")
        self.failed(hook, "fail-rename-taint", cache, generation)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_taint_file_that_another_realm_cannot_write(self):
        """Two realms with their own module in one process: a taint file write that failed in one stops the cache of the other."""
        cache = self.cache_dir()
        hook = self.hook()
        d = self.start_realms(cache, cache, hook)
        stub = Stub(d)
        self.must_change(d, stub)
        stub.set(users=self.OLD)
        self.assertEqual(self.shell(d, "lab"), ["priv-lvl=15"])
        with open(self.taint_file(cache), "rb") as f:
            generation = f.read()
        hook.arm("fail-rename-taint")
        self.must_change(d, stub)
        self.failed(hook, "fail-rename-taint", cache, generation)
        stub.set(users=self.NEW)
        self.assertEqual(self.shell(d, "lab"), ["priv-lvl=1"], "the old answer in lab")
        self.failed(hook, "fail-rename-taint", cache, generation)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_taint_file_that_no_realm_can_remove(self):
        """Two realms with their own module share a directory: after a temporary taint file that the module of one realm
        cannot remove, the module of the other realm makes no new temporary file in that subdirectory."""
        cache = self.cache_dir()
        hook = self.hook()
        d = self.start_realms(cache, cache, hook)
        stub = Stub(d)
        self.must_change(d, stub)
        hook.arm("fail-rename-taint")
        hook.arm("fail-unlink-cache-tmp")
        self.must_change(d, stub)
        left = glob.glob(os.path.join(cache, "*", "*.t-*"))
        self.assertEqual(len(left), 1, left)
        # the module of lab writes the taint file that the module of the default realm could not write
        stub.set(users=self.NEW)
        self.assertEqual(self.shell(d, "lab"), ["priv-lvl=1"])
        self.assertEqual(glob.glob(os.path.join(cache, "*", "*.t-*")), left)

    def in_mount_namespace(self):
        """Outside the namespace: run the test again in a user and mount namespace, and give True."""
        if os.environ.get(MOUNT_VIEWS):
            return False
        skip_without_hook_compiler(self)
        for tool in ("unshare", "mount", "umount"):
            if not shutil.which(tool):
                self.skipTest("no " + tool)
        run_in_namespace(self, self.id(), {MOUNT_VIEWS: "1"}, None)
        return True

    @staticmethod
    def taint_subdir(user):
        """The subdirectory of the taint file of user (libmavis_tacinfo_cache.c taint_name())."""
        return hashlib.md5(b"tacinfo_cache taint\0" + user.encode()).hexdigest()[:2]

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build, mount namespace")
    def test_taint_file_that_one_mount_view_cannot_remove(self):
        """Two realms see the directory through two paths, with another directory mounted at the taint subdirectory of
        one path: a write of the other realm does not end the stop of the writes in the subdirectory of the first realm.

        The module found a kept temporary file by the directory and the name of the subdirectory. Through the other path
        the file was missing (ENOENT), the module forgot it, and the first realm made a new temporary file again.
        """
        if self.in_mount_namespace():
            return
        # the hook compares the resolved path of the directory descriptor
        cache, view, other = (os.path.realpath(self.cache_dir()) for _ in range(3))
        subprocess.run(["mount", "--bind", cache, view], check=True)
        self.addCleanup(subprocess.run, ["umount", view], check=True)
        hook = self.hook()
        d = self.start_realms(cache, view, hook)
        stub = Stub(d)
        self.must_change(d, stub)
        subdir = os.path.basename(os.path.dirname(self.taint_file(cache)))
        # the lab realm sees another, empty directory at the taint subdirectory
        subprocess.run(["mount", "--bind", other, os.path.join(view, subdir)], check=True)
        self.addCleanup(subprocess.run, ["umount", os.path.join(view, subdir)], check=True)
        for fault in ("fail-rename-taint", "fail-unlink-cache-tmp"):
            with open(hook.path(fault), "w") as f:
                f.write(cache)
        self.must_change(d, stub)
        left = glob.glob(os.path.join(cache, "*", "*.t-*"))
        self.assertEqual(len(left), 1, left)
        self.must_change(d, stub, listener="lab")
        self.assertEqual(len(glob.glob(os.path.join(other, "*.t"))), 1, "the lab realm did not write its taint file")
        self.must_change(d, stub)
        self.assertEqual(glob.glob(os.path.join(cache, "*", "*.t-*")), left)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build, mount namespace")
    def test_taint_subdirectory_with_two_names(self):
        """The lab realm sees the taint subdirectory of alice under the name of the taint subdirectory of another user:
        a write of the lab realm removes the temporary file that the default realm could not remove.

        The module kept the name with the subdirectory of the failed write. Under the other name, that path was
        missing (ENOENT): the module forgot the file, and the default realm made a second temporary file.
        """
        if self.in_mount_namespace():
            return
        user = next(u for u in ("bob", "carol", "dave") if self.taint_subdir(u) != self.taint_subdir("alice"))
        cache, view = os.path.realpath(self.cache_dir()), os.path.realpath(self.cache_dir())
        hook = self.hook()
        d = self.start_realms(cache, view, hook)
        stub = Stub(d)
        self.must_change(d, stub)
        subdir = os.path.join(cache, self.taint_subdir("alice"))
        self.assertEqual(os.path.dirname(self.taint_file(cache)), subdir)
        mount = os.path.join(view, self.taint_subdir(user))
        os.mkdir(mount, 0o700)
        subprocess.run(["mount", "--bind", subdir, mount], check=True)
        self.addCleanup(subprocess.run, ["umount", mount], check=True)
        # only the default realm cannot rename or remove its temporary taint files
        for fault in ("fail-rename-taint", "fail-unlink-cache-tmp"):
            with open(hook.path(fault), "w") as f:
                f.write(cache)
        self.must_change(d, stub)
        (left,) = glob.glob(os.path.join(subdir, "*.t-*"))
        stub.set(users={user: {"password": "pw", "member": ["admins"], "mustchange": True}})
        with d.connect(listener="lab") as c:
            self.assertEqual(c.pap(user, "pw").status_name, "FAIL")
        self.assertFalse(os.path.exists(left), "the lab realm did not remove the temporary file")
        self.must_change(d, stub)
        self.assertEqual(len(glob.glob(os.path.join(subdir, "*.t-*"))), 1)

    def test_answer_after_the_mark_is_kept(self):
        """A request that starts after the removal gets its answer kept."""
        cache = self.cache_dir()
        d = self.start(cache)
        stub = Stub(d)
        stub.set(users=self.OLD)
        self.must_change(d, stub)
        stub.set(users=self.NEW)
        for _ in range(2):
            self.assertEqual(self.author(d), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "INFO"])

    def other_ids(self):
        """Module ids with a group that the daemon cannot change to: without the hook, the module keeps the ids of the daemon."""
        from test_exec_ids import skip_with_permission
        skip_with_permission(self)
        # mavis_ids_switch() calls setegid() only for another group
        gid = 54321 if os.getegid() != 54321 else 54322
        return "userid = %d groupid = %d" % (gid, gid)

    def failed_id_change(self, hook, skip):
        """The hook fails the id change after skip changes, once."""
        with open(hook.path("fail-setegid"), "w") as f:
            f.write("%d 1\n" % skip)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_failed_id_change_for_the_taint_read(self):
        """The id change for the taint file read fails: the module does not use the answer from before the first removal,
        and keeps no answer for the request."""
        cache = self.cache_dir()
        hook = self.hook()
        d = self.start(cache, hook=hook, options=self.other_ids())
        stub = Stub(d)
        stub.set(users=self.OLD)
        # a name without a generation: the user has no taint file yet
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=15"]))
        self.must_change(d, stub, "10.1.1.1")
        self.taint_file(cache)
        stub.set(users=self.NEW)
        files = self.snapshot(cache)
        self.assertEqual(len(files), 1, "no kept answer from before the removal")
        # the first id change of the request is the one for the taint file read
        self.failed_id_change(hook, 0)
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=1"]), "the module used the old answer")
        self.assertTrue(os.path.exists(hook.path("setegid-failed")), "the fault did not happen")
        self.assertEqual(self.snapshot(cache), files, "the module kept the answer")
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual(len(cache_entries(cache)), len(files) + 1)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH", "INFO", "INFO"])

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_failed_id_change_for_the_taint_write(self):
        """The id change for the taint file write of a removal fails: as for a failed write, the module does not use the
        old answer, and the next request writes the taint file."""
        cache = self.cache_dir()
        hook = self.hook()
        d = self.start(cache, hook=hook, options=self.other_ids())
        stub = Stub(d)
        self.must_change(d, stub, "10.1.1.1")
        stub.set(users=self.OLD)
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=15"]))
        self.assertEqual(len(cache_entries(cache)), 1, "no kept answer")
        with open(self.taint_file(cache), "rb") as f:
            generation = f.read()
        # the login: the id change for the taint file read passes, the one for the taint file write fails
        self.failed_id_change(hook, 1)
        self.must_change(d, stub, "10.1.1.1")
        self.assertTrue(os.path.exists(hook.path("setegid-failed")), "the fault did not happen")
        with open(self.taint_file(cache), "rb") as f:
            self.assertEqual(f.read(), generation, "a new generation")
        stub.set(users=self.NEW)
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=1"]), "the module used the old answer")
        with open(self.taint_file(cache), "rb") as f:
            new = f.read()
        self.assertNotEqual(new, generation, "the next request did not write the taint file")
        self.assertRegex(new, rb"\A[0-9a-f]{32}\Z")
        # the cache works again: the answer of the new generation is kept
        self.assertEqual(self.author(d, "10.2.2.2"), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "INFO", "AUTH", "INFO"])


class TacinfoCacheInterimSkip(DaemonTestCase):
    """tacinfo_cache writes the next answer after a cache hit that "script interim" skipped.

    A cache hit set a module flag that only mavis_recv_out() cleared. With
    "skip" in "script interim" the hit did not reach mavis_recv_out(), so
    the module did not write the next answer of the backend.
    """

    CONFIG = None

    def test_answer_after_a_skipped_cache_hit_is_kept(self):
        cache = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
        self.addCleanup(shutil.rmtree, cache)
        d = self.start_daemon('''
	mavis module = tacinfo_cache {
		directory = "%s"
		script interim { if ($$TACTYPE == INFO) skip }
	}
''' % cache + Stub.module(childs=(1, 1)) + BACKEND + SHELL_BY_GROUP)
        stub = Stub(d)
        for group, level in (("staff", "1"), ("admins", "15")):
            stub.set(users={"alice": {"password": "pw", "member": [group]}})
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
            with d.connect() as c:
                r = c.author("alice", ["service=shell", "cmd="])
            self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=" + level]), group)
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "AUTH"])


class TacauthLimitInterimSkip(DaemonTestCase):
    """tacauth_limit counts the next failed login after a refusal that "script interim" skipped.

    A refusal from the blacklist set a module flag that only
    mavis_recv_out() cleared. With "skip" in "script interim" the refusal
    did not reach mavis_recv_out(), so the module did not count the next
    failed login.
    """

    CONFIG = None

    def test_failure_after_a_skipped_refusal_is_counted(self):
        directory = tempfile.mkdtemp(prefix="tacauth-", dir="/tmp")
        self.addCleanup(shutil.rmtree, directory)
        d = self.start_daemon('''
	mavis module = tacauth_limit {
		directory = "%s"
		blacklist count = 1
		script interim { if ($$USER_RESPONSE =~ /banned/) skip }
	}
''' % directory + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"bob": {"password": "pw"}, "carol": {"password": "pw"}})
        for user in ("bob", "bob", "carol", "carol"):
            with d.connect() as c:
                self.assertEqual(c.pap(user, "wrong").status_name, "FAIL", user)
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests()], [("bob", "NAK"), ("carol", "NAK")])

    def test_long_directory_name(self):
        """The file name took only the first 36 characters of the directory; here that is a file next to it."""
        top = tempfile.mkdtemp(prefix="tacauth-", dir="/tmp")
        self.addCleanup(shutil.rmtree, top)
        directory = os.path.join(top, "a-directory-with-a-long-name")
        os.mkdir(directory, 0o700)
        other = (directory + "/")[:36]
        self.assertEqual(os.path.dirname(other), top)
        with open(other, "w") as f:
            f.write("other file\n")
        d = self.start_daemon('''
	mavis module = tacauth_limit {
		directory = "%s"
		blacklist count = 1
	}
''' % directory + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"bob": {"password": "pw"}})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("bob", "wrong").status_name, "FAIL")
        with open(other) as f:
            self.assertEqual(f.read(), "other file\n")
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests()], [("bob", "NAK")])
        self.assertTrue(glob.glob(os.path.join(directory, "*", "*")), "no file in the directory")

    def test_pending_failure_is_counted_after_a_refusal(self):
        """The answer for carol arrives after the refusal of bob; only the refusal is not counted."""
        directory = tempfile.mkdtemp(prefix="tacauth-", dir="/tmp")
        self.addCleanup(shutil.rmtree, directory)
        d = self.start_daemon('''
	mavis module = tacauth_limit {
		directory = "%s"
		blacklist count = 1
		script interim { if ($$USER_RESPONSE =~ /banned/) skip }
	}
''' % directory + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        users = {"bob": {"password": "pw"}, "carol": {"password": "pw"}}
        stub.set(users=users)
        with d.connect() as c:
            self.assertEqual(c.pap("bob", "wrong").status_name, "FAIL")
        stub.set(users=users, hold=2)
        with d.connect() as c:
            s = c.session()
            s.send(tacacs.Packet.authen_start(user="carol", data="wrong", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                              version=tacacs.VERSION_ONE))
            deadline = time.monotonic() + 10
            while stub.count() < 2 and time.monotonic() < deadline:
                time.sleep(0.02)
            with d.connect() as other:
                self.assertEqual(other.pap("bob", "wrong").status_name, "FAIL")
            stub.release(2)
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("carol", "wrong").status_name, "FAIL")
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests()], [("bob", "NAK"), ("carol", "NAK")])

    def test_failure_after_a_skipped_refusal_and_a_skipped_check_is_counted(self):
        """The refusal of bob that "script interim" skipped does not hide the next failed login of carol.

        "script in" skips the check for carol, so mavis_send_in() does not run before her answer. A refusal mark that
        only mavis_send_in() or mavis_recv_out() cleared was still set for her answer.
        """
        directory = tempfile.mkdtemp(prefix="tacauth-", dir="/tmp")
        self.addCleanup(shutil.rmtree, directory)
        d = self.start_daemon('''
	mavis module = tacauth_limit {
		directory = "%s"
		blacklist count = 1
		script in { if ($$USER == carol) skip }
		script interim { if ($$USER_RESPONSE =~ /banned/) skip }
	}
''' % directory + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"bob": {"password": "pw"}, "carol": {"password": "pw"}})
        for user in ("bob", "bob", "carol"):
            with d.connect() as c:
                self.assertEqual(c.pap(user, "wrong").status_name, "FAIL", user)
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests()], [("bob", "NAK"), ("carol", "NAK")])
        self.assertEqual(len(glob.glob(os.path.join(glob.escape(directory), "*", "*"))), 2, "carol was not counted")

    def test_refusal_without_a_serial_is_not_counted(self):
        """A "script in" or "script interim" removes SERIAL: the refusal of the module does not count as a failed login.

        The module kept the SERIAL of its refusal to find the refusal in mavis_recv_out(). Without SERIAL it did not
        find it, so it counted its own refusal: each refused login made the count higher and started the blacklist
        period again.
        """
        for script in ("in", "interim"):
            with self.subTest(script=script):
                directory = tempfile.mkdtemp(prefix="tacauth-", dir="/tmp")
                self.addCleanup(shutil.rmtree, directory)
                cfg = self.scratch_file("mavistest-%s.cfg" % script, '''id = test {
	mavis module = tacauth_limit { directory = "%s" blacklist count = 1 script %s { unset $SERIAL } }
	mavis module = null { script in = { set $RESULT = NAK return } }
}
''' % (directory, script))
                for response in (rb"\nRESULT +NAK\n", rb"\nUSER_RESPONSE +Authentication failure \(banned for another "):
                    # mavistest writes the answer to stderr
                    p = subprocess.run([os.path.join(prefix(), "bin", "mavistest"), cfg, "test", "TACPLUS", "alice", "wrong"],
                                       stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                       timeout=60, env=sanitizer_env(), check=False)
                    self.assertEqual(p.returncode, 0, p.stdout)
                    self.assertRegex(p.stdout, response)
                (path,) = glob.glob(os.path.join(glob.escape(directory), "*", "*"))
                with open(path) as f:
                    self.assertTrue(f.read().startswith("count = 1\n"), "the module counted its refusal")

    def mavistest(self, cfg, response):
        """mavistest gives an AUTH request of alice with a wrong password to the modules of cfg; its answer has response."""
        # mavistest writes the answer to stderr
        p = subprocess.run([os.path.join(prefix(), "bin", "mavistest"), cfg, "test", "TACPLUS", "alice", "wrong"],
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
                           env=sanitizer_env(), check=False)
        self.assertEqual(p.returncode, 0, p.stdout)
        self.assertRegex(p.stdout, response)
        return p.stdout

    def test_count_after_the_blacklist_period_without_an_event_loop(self):
        """mavistest has no event loop: the module compares the file time with the current time.

        The module compared the file time with io_now, which only the event loop sets. Without it, io_now was 0, and
        each count stayed valid for ever.
        """
        directory = tempfile.mkdtemp(prefix="tacauth-", dir="/tmp")
        self.addCleanup(shutil.rmtree, directory)
        cfg = self.scratch_file("mavistest.cfg", '''id = test {
	mavis module = tacauth_limit { directory = "%s" blacklist count = 1 }
	mavis module = null { script in = { set $RESULT = NAK return } }
}
''' % directory)
        self.mavistest(cfg, rb"\nRESULT +NAK\n")
        (path,) = glob.glob(os.path.join(glob.escape(directory), "*", "*"))
        old = time.time() - 1000
        # after the blacklist period (900 s)
        os.utime(path, (old, old))
        out = self.mavistest(cfg, rb"\nRESULT +NAK\n")
        self.assertNotIn(b"banned", out)
        with open(path) as f:
            self.assertTrue(f.read().startswith("count = 1\n"), "the module did not start a new count")
        self.assertGreater(os.stat(path).st_mtime, old + 900)


class TacauthLimitScope(DaemonTestCase):
    """The tacauth_limit paragraph of "password max-attempts" in manual.xml: which logins the module counts."""

    CONFIG = None

    def limited(self, top="", **kw):
        directory = tempfile.mkdtemp(prefix="tacauth-", dir="/tmp")
        self.addCleanup(shutil.rmtree, directory)
        d = self.start_daemon('''
	mavis module = tacauth_limit {
		directory = "%s"
		blacklist count = 1
	}
''' % directory + Stub.module(childs=(1, 1)) + BACKEND + top + PERMIT, **kw)
        return d, Stub(d)

    def test_chap_and_mschap_are_not_counted_or_refused(self):
        d, stub = self.limited("\tchap backend = mavis\n\tms-chap backend = mavis\n")
        stub.set(users={"bob": {"password": "pw"}}, result={"bob:MSCH": "NAK"})
        logins = [("CHAP", lambda c: c.chap("bob", "wrong"))]
        if "crypto" in features():
            logins.append(("MSCH", lambda c: c.mschap("bob", "pw", version=1)))
        for _, login in logins * 2:
            with d.connect() as c:
                self.assertEqual(login(c).status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("bob", "pw").status_name, "PASS", "a CHAP or MS-CHAP failure was counted")
        for password, status in (("wrong", "FAIL"), ("pw", "FAIL")):
            with d.connect() as c:
                self.assertEqual(c.pap("bob", password).status_name, status)
        with d.connect() as c:
            self.assertEqual(c.chap("bob", "pw").status_name, "PASS", "the limit refused a CHAP login")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests() if e["type"] != "INFO"],
                         [(tactype, "NAK") for tactype, _ in logins] * 2
                         + [("AUTH", "ACK"), ("AUTH", "NAK"), ("CHAP", "ACK")])

    def test_the_address_separates_counters_only_if_it_is_an_ip_address(self):
        d, stub = self.limited()
        stub.set(users={"bob": {"password": "pw"}})
        for first, second, status in (("192.0.2.1", "192.0.2.2", "PASS"),
                                      ("00:11:22:33:44:01", "00:11:22:33:44:02", "FAIL")):
            with d.connect() as c:
                self.assertEqual(c.pap("bob", "wrong", rem_addr=first).status_name, "FAIL")
            with d.connect() as c:
                self.assertEqual(c.pap("bob", "pw", rem_addr=second).status_name, status, second)

    @needs_loopback_net
    @unittest.skipUnless("openssl" in features(), "the Message-Authenticator needs a build with OpenSSL")
    def test_radius_calling_station_id_with_a_mac_address_shares_the_counter(self):
        device = f'\tinclude = "{DICTIONARY}"\n\tdevice radius-nas {{ address = {NAS} radius.key = {SECRET} }}\n'
        d, stub = self.limited(device, listen={"radius": "protocol = UDP"})
        stub.set(users={"bob": {"password": "pw"}})
        calling_station_id = 31
        with d.radius(SECRET, listener="radius", source=NAS) as client:
            reply = client.access_request("bob", "wrong", attributes=[(calling_station_id, "00-11-22-33-44-01")],
                                           message_authenticator=True)
            self.assertEqual(reply.code_name, "Access-Reject")
            reply = client.access_request("bob", "pw", attributes=[(calling_station_id, "00-11-22-33-44-02")],
                                           message_authenticator=True)
            self.assertEqual(reply.code_name, "Access-Reject", "the address separates the counters")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests() if e["type"] != "INFO"], [("AUTH", "NAK")])


class TacauthLimitLongFile(DaemonTestCase):
    """tacauth_limit reads the count from a file of 80 bytes or more.

    The file has one "name = value" line for each attribute of the hash
    after the count line, so a long user name makes it long. The read could
    fill the whole buffer of 80 bytes, and the terminating zero then went
    one byte after its end.
    """

    CONFIG = None
    USER = "a-user-name-of-seventy-characters-" + "x" * 36

    def start(self, script=""):
        directory = tempfile.mkdtemp(prefix="tacauth-", dir="/tmp")
        self.addCleanup(shutil.rmtree, directory)
        d = self.start_daemon('''
	mavis module = tacauth_limit {
		directory = "%s"
		blacklist count = 3
		%s
	}
''' % (directory, script) + Stub.module(childs=(1, 1)) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={self.USER: {"password": "pw"}})
        return d, stub, directory

    def count_file(self, directory):
        files = glob.glob(os.path.join(directory, "*", "*"))
        self.assertEqual(len(files), 1, files)
        with open(files[0]) as f:
            return f.read()

    def test_refusal_after_failures_with_a_long_user_name(self):
        """One after the other: from the second login on, mavis_send_in() reads the file first."""
        d, stub, directory = self.start()
        self.assertEqual(len(self.USER), 70)
        for _ in range(3):
            with d.connect() as c:
                self.assertEqual(c.pap(self.USER, "wrong").status_name, "FAIL")
        content = self.count_file(directory)
        self.assertGreaterEqual(len(content), 80)
        self.assertTrue(content.startswith("count = 3\n"), content)
        with d.connect() as c:
            r = c.pap(self.USER, "pw")
        self.assertEqual(r.status_name, "FAIL")
        self.assertIn("banned", r.server_msg)
        self.assertEqual([e["result"] for e in stub.requests()], ["NAK"] * 3)

    def test_count_from_a_long_file(self):
        """ "skip" in "script in" keeps the refusal away: only the count of mavis_recv_out() reads the file."""
        d, stub, directory = self.start("script in { skip }")

        def login(_):
            with d.connect() as c:
                return c.pap(self.USER, "wrong").status_name
        self.assertEqual(concurrently(login, range(12)), ["FAIL"] * 12)
        content = self.count_file(directory)
        self.assertGreaterEqual(len(content), 80)
        self.assertTrue(content.startswith("count = 12\n"), content)
        self.assertEqual([e["result"] for e in stub.requests()], ["NAK"] * 12)


class TacauthLimitConcurrent(DaemonTestCase):
    """Two daemons with the same tacauth_limit directory count each failed login of the same user.

    mavis_recv_out() read the count and wrote the count + 1 to a new file. Two processes that did this at the same
    time for the same user both wrote the same count, so more failed logins went to the backend than "blacklist
    count" lets through. tactest/spawnd_hook.c holds the first daemon in its write, before the rename.
    """

    CONFIG = None
    LOCK_WAIT = 1.0         # the limit of the wait for the lock of another process

    def setUp(self):
        self._hook = None
        self.dir = os.path.abspath(scratch_dir("tacauth-concurrent"))
        self.addCleanup(shutil.rmtree, self.dir)

    @property
    def hook(self):
        """tactest/spawnd_hook.c (LD_PRELOAD of a Linux build) in the daemons that start() starts after the first use."""
        if not self._hook:
            from test_radius_udp_queue import SpawndHook
            self._hook = SpawndHook(self)
        return self._hook

    def start(self, name, check=True, hook=True):
        d = (self.hook if hook else self).start_daemon('\tmavis module = tacauth_limit { directory = "%s" blacklist count = 2 }\n'
                                   % self.dir + Stub.module(childs=(1, 1)) + BACKEND + PERMIT, name=name, check=check)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        return d, stub

    def count_files(self):
        """The count files in the directory, without temporary files."""
        return [p for p in glob.glob(os.path.join(glob.escape(self.dir), "*", "*")) if "-" not in os.path.basename(p)]

    def count(self):
        """The count of the count file of alice; 0 without the file."""
        paths = self.count_files()
        if not paths:
            return 0
        (path,) = paths
        with open(path) as f:
            return int(re.match(r"count = (\d+)\n", f.read()).group(1))

    def held_failure(self, d):
        """A failed login of alice to d, held before the rename of its count file; gives the connection, the session
        and the pid of the worker."""
        self.hook.arm("pause-rename-cache")
        c = self.connect(d)
        s = c.session()
        s.send(tacacs.Packet.authen_start(user="alice", data="wrong", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                          version=tacacs.VERSION_ONE))
        self.hook.wait(True, timeout=10)
        with open(self.hook.path("paused")) as f:
            pid, self.held_name = f.read().split()
        return c, s, int(pid)

    def locked(self, path=None):
        """True if another process holds the lock of the count file of held_failure() in path (default: the file lock)."""
        fd = os.open(path or os.path.join(self.dir, "lock"), os.O_RDWR)
        try:
            # the byte of the lock: the first 7 hex digits of the count file name
            fcntl.lockf(fd, fcntl.LOCK_EX | fcntl.LOCK_NB, 1, int(os.path.basename(self.held_name)[:7], 16))
        except OSError as e:
            if e.errno not in (errno.EAGAIN, errno.EACCES):
                raise
            return True
        finally:
            os.close(fd)        # also releases a lock of the test
        return False

    def background_failure(self, d):
        """A failed login of alice to d in a thread; gives the thread and a list that gets the status."""
        result = []
        c = self.connect(d)

        def run():
            result.append(c.pap("alice", "wrong").status_name)
        t = threading.Thread(target=run)
        t.start()
        self.addCleanup(t.join, 30)
        return t, result

    def wait_count(self, count, start, timeout):
        """The seconds from start (time.monotonic()) until the count file has count."""
        deadline = start + timeout
        while self.count() != count and time.monotonic() < deadline:
            time.sleep(0.005)
        self.assertEqual(self.count(), count)
        return time.monotonic() - start

    def assertLimitReached(self, d, stub):
        """The login with the right password after the limit does not go to the backend."""
        before = stub.count()
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        self.assertEqual(stub.requests()[before:], [])

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_concurrent_failures_are_both_counted(self):
        d1, _ = self.start("first")
        d2, stub2 = self.start("second")
        c, s, _ = self.held_failure(d1)
        # the hook lets the first daemon continue when the lock request of the second one fails, not the test:
        # a late test would make the second daemon stop its wait
        self.hook.arm("go-on-lock-busy")
        t, result = self.background_failure(d2)
        deadline = time.monotonic() + 10
        while t.is_alive() and os.path.exists(self.hook.path("paused")) and time.monotonic() < deadline:
            time.sleep(0.005)
        if os.path.exists(self.hook.path("paused")):
            # without a lock the second daemon did not wait
            self.hook.go()
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        t.join(10)
        self.assertEqual(result, ["FAIL"])
        self.assertEqual(self.count(), 2)
        self.assertTrue(os.path.exists(self.hook.path("lock-busy")), "the second daemon did not wait for the lock")
        self.assertTrue(os.path.exists(self.hook.path("lock-after-busy")), "the second daemon did not get the lock")
        self.assertFalse(self.locked(), "a daemon kept the lock after its update")
        self.assertLimitReached(d2, stub2)

    def path(self):
        (path,) = self.count_files()
        return path

    def age(self):
        """The count file of alice gets a time before the blacklist period (900 s)."""
        old = time.time() - 1000
        os.utime(self.path(), (old, old))

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_failure_during_the_check_of_an_old_count(self):
        """A failure in one daemon while the other one finds the count file of alice after the blacklist period.

        mavis_send_in() removed such a file. Between its check of the file time and the removal, the other daemon
        could write a new count file: mavis_send_in() then removed the new count.
        """
        d1, _ = self.start("first")
        d2, stub2 = self.start("second")
        for _ in range(2):
            with d2.connect() as c:
                self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        self.age()
        self.hook.arm("pause-unlink-cache")
        t, result = self.background_failure(d1)
        deadline = time.monotonic() + 10
        while t.is_alive() and not os.path.exists(self.hook.path("paused")) and time.monotonic() < deadline:
            time.sleep(0.005)
        with d2.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        if os.path.exists(self.hook.path("paused")):
            self.hook.go()
        elif os.path.exists(self.hook.path("pause-unlink-cache")):
            os.unlink(self.hook.path("pause-unlink-cache"))
        t.join(10)
        self.assertEqual(result, ["FAIL"])
        # the count of the old file does not continue: 1 for each daemon
        self.assertEqual(self.count(), 2)
        self.assertLimitReached(d2, stub2)

    def test_success_and_the_blacklist_period_end_the_count(self):
        d, stub = self.start("one", hook=False)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        self.assertEqual(self.count(), 1)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        self.assertEqual(self.count(), 0)
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        self.assertLimitReached(d, stub)
        self.age()
        before = stub.count()
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        self.assertEqual([e["user"] for e in stub.requests()[before:]], ["alice"])
        self.assertEqual(self.count(), 0)
        self.assertEqual(os.lstat(os.path.join(self.dir, "lock")).st_mode & 0o7777, 0o600)

    def test_failure_is_counted_without_the_lock_file(self):
        """The module does not use a lock file that is a symbolic link; it counts the failure without the lock.

        The link points to a missing file: an open that follows the link makes the file.
        """
        target = os.path.join(self.dir, "target")
        os.symlink(target, os.path.join(self.dir, "lock"))
        d, stub = self.start("one", hook=False)
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        self.assertEqual(self.count(), 2)
        self.assertLimitReached(d, stub)
        self.assertFalse(os.path.lexists(target), "the module followed the link")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    @needs_syslog
    def test_long_wait_for_the_lock_is_logged(self):
        from test_radius_udp_queue import c_compiler
        if not c_compiler():
            self.skipTest("no C compiler for the LD_PRELOAD hook")
        if syslog_outside(self):
            return
        log = Syslog(self)
        d1, _ = self.start("first")
        d2, _ = self.start("second")
        c, s, _ = self.held_failure(d1)
        with d2.connect() as c2:
            self.assertEqual(c2.pap("alice", "wrong").status_name, "FAIL")
        self.hook.go()
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        text = ("module tacauth_limit: another process holds the lock in %s/lock for more than 1000 ms"
                % self.dir).encode()
        deadline = time.monotonic() + 5
        while not any(text in m for m in log.messages) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertTrue(any(text in m for m in log.messages), log.messages)

    @contextlib.contextmanager
    def free_descriptors(self, d, count):
        """A connection to d; while it is used, the worker has count free descriptors (prlimit())."""
        (worker,) = d.workers()
        deadline = time.monotonic() + 10

        def users():
            # None before the worker writes its first count, at the end of its start
            try:
                return d.users(worker)
            except DaemonError:
                return None
        # the worker can close an earlier connection after the client got its reply
        while users() != 0:
            self.assertLess(time.monotonic(), deadline, "the worker did not close the earlier connections")
            time.sleep(0.01)
        c = self.connect(d)
        # the worker counts the connection after it has its descriptor
        while d.users(worker) < 1:
            self.assertLess(time.monotonic(), deadline, "the worker did not get the connection")
            time.sleep(0.01)
        used = {int(fd) for fd in os.listdir("/proc/%d/fd" % worker)}
        free = min(set(range(len(used) + 1)) - used)
        limits = resource.prlimit(worker, resource.RLIMIT_NOFILE)
        resource.prlimit(worker, resource.RLIMIT_NOFILE, (free + count, limits[1]))
        try:
            yield c
        finally:
            resource.prlimit(worker, resource.RLIMIT_NOFILE, limits)
            c.close()

    @unittest.skipUnless(LINUX, "/proc and prlimit()")
    def test_failure_is_counted_with_one_free_descriptor(self):
        """The lock needs no descriptor for an update: the module keeps the lock file open.

        The module opened the lock file for each update. With one free descriptor in the worker, the lock file took it,
        and the module could not read or write the count file.
        """
        d, _ = self.start("one", hook=False)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        with self.free_descriptors(d, 1) as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        self.assertEqual(self.count(), 2)

    @unittest.skipUnless(LINUX, "the record lock of the test and the OFD lock of the module exclude each other")
    def test_count_that_ends_during_the_wait_for_the_lock(self):
        """The blacklist period of the count ends while the module waits for the lock: the module starts a new count.

        The module compared the file time with the time of the event loop from before the wait. It took the count of
        the old period, and wrote it again with a new file time.
        """
        d, _ = self.start("one")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        path = self.path()
        # early in a second: the request has 0.8 s to reach the lock; time() and file times can be some ms late
        while not 0.1 < time.time() % 1 < 0.2:
            time.sleep(0.005)
        now = int(time.time())
        # the blacklist period (900 s) of the count ends at the end of this second, during the wait of 1 s
        os.utime(path, (now - 900, now - 900))
        fd = os.open(os.path.join(self.dir, "lock"), os.O_RDWR)
        try:
            # the byte of the lock: the first 7 hex digits of the count file name; the module waits 1 s
            fcntl.lockf(fd, fcntl.LOCK_EX | fcntl.LOCK_NB, 1, int(os.path.basename(path)[:7], 16))
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        finally:
            os.close(fd)
        self.assertEqual(self.count(), 1, "the count of the old blacklist period continued")
        self.assertGreaterEqual(os.stat(path).st_mtime, now, "no new blacklist period")
        # the hook writes "lock-busy" at the first busy lock request: the wait started before the end of the period
        self.assertLess(os.stat(self.hook.path("lock-busy")).st_mtime, now + 1, "the wait started after the period")

    @unittest.skipUnless(LINUX, "/proc and prlimit()")
    def test_first_failure_is_counted_with_one_free_descriptor(self):
        """The first update of a worker also needs no descriptor for the lock: the module opens the lock file at its start.

        The module opened the lock file at its first lock. With one free descriptor in the worker, the lock file took it,
        and the module could not write the count file.
        """
        d, _ = self.start("one", hook=False)
        with self.free_descriptors(d, 1) as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        self.assertEqual(self.count(), 1)

    @contextlib.contextmanager
    def unreadable(self, d, case, path):
        """A connection to d while the module cannot read the count file path."""
        if case == "no-descriptor":
            with self.free_descriptors(d, 0) as c:
                yield c
        elif case == "no-read-permission":
            os.chmod(path, 0)
            try:
                with self.connect(d) as c:
                    yield c
            finally:
                os.chmod(path, 0o600)
        elif case == "no-search-permission":
            # fstatat() of the subdirectory fails with EACCES
            os.chmod(self.dir, 0o600)
            try:
                with self.connect(d) as c:
                    yield c
            finally:
                os.chmod(self.dir, 0o700)
        else:
            # "read-error-once": only the read of mavis_send_in() fails, the one of mavis_recv_out() works
            name = "fail-read-count-once" if case == "read-error-once" else "fail-read-count"
            self.hook.arm(name)
            try:
                with self.connect(d) as c:
                    yield c
            finally:
                if os.path.exists(self.hook.path(name)):
                    os.unlink(self.hook.path(name))

    def check_unreadable_count(self, cases, hook):
        """For each user, case: a failed login, then the login with the right password while the module cannot read
        the count. It fails, does not go to the backend and does not change the count file."""
        d, stub = self.start("one", hook=hook)
        stub.set(users={user: {"password": "pw"} for user in cases})
        for user, case in cases.items():
            with self.subTest(case=case):
                if case in ("no-read-permission", "no-search-permission") and os.geteuid() == 0:
                    continue
                files = set(self.count_files())
                with d.connect() as c:
                    self.assertEqual(c.pap(user, "wrong").status_name, "FAIL")
                (path,) = set(self.count_files()) - files
                with open(path, "rb") as f:
                    data = f.read()
                    st = os.fstat(f.fileno())
                    before = stub.count()
                    with self.unreadable(d, case, path) as c:
                        r = c.pap(user, "pw")
                    self.assertEqual((r.status_name, stub.requests()[before:]), ("FAIL", []))
                    self.assertIn("try again later", r.server_msg)
                    # the refusal is not counted: the file is the same
                    now = os.stat(path)
                    self.assertEqual((now.st_ino, now.st_mtime_ns), (st.st_ino, st.st_mtime_ns))
                    f.seek(0)
                    self.assertEqual(f.read(), data)
                with d.connect() as c:
                    self.assertEqual(c.pap(user, "pw").status_name, "PASS")

    @unittest.skipUnless(LINUX, "/proc and prlimit()")
    def test_unreadable_count_fails_the_login(self):
        """The module cannot open the count file: the login fails and does not go to the backend.

        The module took a failed open as no count, so the login went to the backend without the limit.
        """
        self.check_unreadable_count({"alice": "no-descriptor", "bob": "no-read-permission", "erin": "no-search-permission"},
                                    hook=False)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_read_error_of_the_count_fails_the_login(self):
        """The module cannot read the open count file: the login fails and does not go to the backend.

        The module took a failed read as no count. "read-error-once": only the read of mavis_send_in() fails, so the
        refusal must not come back to mavis_recv_out() as a failed authentication.
        """
        self.check_unreadable_count({"carol": "read-error", "dave": "read-error-once"}, hook=True)

    def test_count_file_without_a_count_fails_the_login(self):
        """A count file whose first line is not "count = N" is a count that the module cannot read.

        The module took such a file as count 0: the login went to the backend without the limit.
        """
        d, stub = self.start("one", hook=False)
        cases = {"alice": b"", "bob": b"user = bob\n"}
        stub.set(users={user: {"password": "pw"} for user in cases})
        for user, content in cases.items():
            with self.subTest(content=content):
                files = set(self.count_files())
                with d.connect() as c:
                    self.assertEqual(c.pap(user, "wrong").status_name, "FAIL")
                (path,) = set(self.count_files()) - files
                with open(path, "r+b") as f:
                    f.write(content)
                    f.truncate()
                st = os.stat(path)
                before = stub.count()
                with d.connect() as c:
                    r = c.pap(user, "pw")
                self.assertEqual((r.status_name, stub.requests()[before:]), ("FAIL", []))
                self.assertIn("try again later", r.server_msg)
                now = os.stat(path)
                self.assertEqual((now.st_ino, now.st_mtime_ns, now.st_size), (st.st_ino, st.st_mtime_ns, len(content)))

    def check_count_unreadable_at_the_backend_answer(self, case):
        """The backend answers FAIL after the module made the count unreadable (case): the count file stays."""
        d, stub = self.start("one", hook=case == "read-error")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        n = stub.requests()[-1]["n"] + 1
        stub.set(users={"alice": {"password": "pw"}}, hold=n)
        with open(self.path(), "rb") as f, self.connect(d) as c:
            data = f.read()
            st = os.fstat(f.fileno())
            s = c.session()
            s.send(tacacs.Packet.authen_start(user="alice", data="wrong", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                              version=tacacs.VERSION_ONE))
            deadline = time.monotonic() + 10
            while stub.requests()[-1]["n"] < n:
                self.assertLess(time.monotonic(), deadline, "the request did not reach the backend")
                time.sleep(0.01)
            if case == "no-read-permission":
                os.chmod(self.path(), 0)
            elif case == "no-count":
                f.seek(0)
                with open(self.path(), "r+b") as g:
                    g.write(b"user = alice\n")
                    g.truncate()
                data = f.read()
                st = os.fstat(f.fileno())
            else:
                self.hook.arm("fail-read-count")
            try:
                stub.release(n)
                self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
            finally:
                if case == "no-read-permission":
                    os.chmod(self.path(), 0o600)
                elif case == "read-error":
                    os.unlink(self.hook.path("fail-read-count"))
            now = os.stat(self.path())
            self.assertEqual((now.st_ino, now.st_mtime_ns), (st.st_ino, st.st_mtime_ns))
            f.seek(0)
            self.assertEqual(f.read(), data)
        if case != "no-count":
            self.assertEqual(self.count(), 1)

    @unittest.skipIf(os.geteuid() == 0, "root reads a file with mode 0")
    def test_count_without_read_permission_at_the_backend_answer(self):
        """A count that the module cannot open when the backend answers FAIL stays as it is.

        The module took the count as 0 and wrote a new count file with count 1.
        """
        self.check_count_unreadable_at_the_backend_answer("no-read-permission")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_read_error_of_the_count_at_the_backend_answer(self):
        """A count that the module cannot read when the backend answers FAIL stays as it is."""
        self.check_count_unreadable_at_the_backend_answer("read-error")

    def test_count_file_without_a_count_at_the_backend_answer(self):
        """A count file without "count = N" when the backend answers FAIL stays as it is.

        The module took the count as 0 and wrote a new count file with count 1.
        """
        self.check_count_unreadable_at_the_backend_answer("no-count")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_unreadable_count_after_an_interim_script(self):
        """A refusal for an unreadable count that "script interim" changes does not replace the count file.

        Without its serial the refusal came back to mavis_recv_out() as a failed authentication. The module could not
        read the count, and wrote a new count file with count 1. "read-error-once": the read of mavis_recv_out()
        worked, and the module wrote count 3.
        """
        d = self.hook.start_daemon('\tmavis module = tacauth_limit { directory = "%s" blacklist count = 3\n'
                                   '\t\tscript interim { unset $$SERIAL }\n\t}\n' % self.dir
                                   + Stub.module(childs=(1, 1)) + BACKEND + PERMIT, name="interim")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        for case in ("read-error", "read-error-once"):
            with self.subTest(case=case):
                for path in self.count_files():
                    os.unlink(path)
                for _ in range(2):
                    with d.connect() as c:
                        self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
                with open(self.path(), "rb") as f:
                    st = os.fstat(f.fileno())
                    with self.unreadable(d, case, self.path()) as c:
                        r = c.pap("alice", "pw")
                    self.assertEqual(r.status_name, "FAIL")
                    self.assertIn("try again later", r.server_msg)
                    now = os.stat(self.path())
                    self.assertEqual((now.st_ino, now.st_mtime_ns), (st.st_ino, st.st_mtime_ns))
                self.assertEqual(self.count(), 2)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_unreadable_count_after_a_script_that_removes_the_serial(self):
        """A refusal for an unreadable count after "script in" removed SERIAL does not count as a failed login.

        The module kept no serial for the refusal. The refusal came back to mavis_recv_out() as a failed
        authentication, the read worked there, and the count went up.
        """
        d1, _ = self.start("first", hook=False)
        with d1.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        # the request goes to no backend: the module refuses it
        d2 = self.hook.start_daemon('\tmavis module = tacauth_limit { directory = "%s" blacklist count = 2\n'
                                    '\t\tscript in { unset $$SERIAL }\n\t}\n' % self.dir
                                    + Stub.module(childs=(1, 1)) + BACKEND + PERMIT, name="script")
        with self.unreadable(d2, "read-error-once", self.path()) as c:
            r = c.pap("alice", "pw")
        self.assertEqual(r.status_name, "FAIL")
        self.assertIn("try again later", r.server_msg)
        self.assertEqual(self.count(), 1, "the module counted its refusal")

    @unittest.skipUnless(LINUX, "/proc and prlimit()")
    def test_missing_count_without_a_free_descriptor(self):
        """A user without a count file goes to the backend, also without a free descriptor in the worker.

        Without the subdirectory of the count file, the module finds that it is missing and opens no file. In the
        subdirectory, the open of the count file fails with EMFILE, and the module then finds that the file is missing.
        """
        d, stub = self.start("one", hook=False)
        for case in ("no-subdirectory", "no-file"):
            with self.subTest(case=case):
                if case == "no-file":
                    with d.connect() as c:
                        self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
                    os.unlink(self.path())
                before = stub.count()
                with self.free_descriptors(d, 0) as c:
                    r = c.pap("alice", "pw")
                self.assertEqual(r.status_name, "PASS")
                self.assertEqual([e["user"] for e in stub.requests()[before:]], ["alice"])

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_open_lock_file_that_other_users_can_write_to(self):
        """The module checks the mode of the lock file that it keeps open at each lock, as at the open."""
        d, stub = self.start("one")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        os.chmod(os.path.join(self.dir, "lock"), 0o660)
        c, s, _ = self.held_failure(d)
        self.assertFalse(self.locked(), "the module locked a file that the group can write to")
        self.hook.go()
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        # without the lock the module counts as before
        self.assertEqual(self.count(), 2)
        self.assertLimitReached(d, stub)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_busy_lock_file_that_other_users_can_write_to(self):
        """The module checks the mode of its open lock file also when another process holds the byte: it does not wait.

        The module checked the mode only after a lock, so it waited for a lock in a file that it then refused.
        """
        d1, _ = self.start("first")
        d2, stub2 = self.start("second")
        stub2.set(users={"alice": {"password": "pw"}, "bob": {"password": "pw"}})
        # the second daemon opens the lock file (another key)
        with d2.connect() as c:
            self.assertEqual(c.pap("bob", "wrong").status_name, "FAIL")
        c, s, _ = self.held_failure(d1)
        os.chmod(os.path.join(self.dir, "lock"), 0o660)
        # a wait lets the held daemon continue; then the waiting daemon would get the byte
        self.hook.arm("go-on-lock-busy")
        t, result = self.background_failure(d2)
        t.join(10)
        self.assertEqual(result, ["FAIL"])
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        self.assertTrue(os.path.exists(self.hook.path("lock-busy")), "the second daemon did not find the byte busy")
        self.assertFalse(os.path.exists(self.hook.path("lock-after-busy")), "the second daemon waited for the byte")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_removed_lock_file(self):
        """A process that kept the removed lock file open uses the new file, as a process that starts later."""
        d1, _ = self.start("first")
        with d1.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        os.unlink(os.path.join(self.dir, "lock"))
        d2, _ = self.start("second")
        c, s, _ = self.held_failure(d1)
        self.hook.arm("go-on-lock-busy")
        t, result = self.background_failure(d2)
        deadline = time.monotonic() + 10
        while t.is_alive() and os.path.exists(self.hook.path("paused")) and time.monotonic() < deadline:
            time.sleep(0.005)
        if os.path.exists(self.hook.path("paused")):
            self.hook.go()
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        t.join(10)
        self.assertEqual(result, ["FAIL"])
        self.assertEqual(self.count(), 3)
        self.assertTrue(os.path.exists(self.hook.path("lock-busy")), "the processes used different lock files")
        self.assertTrue(os.path.exists(self.hook.path("lock-after-busy")), "the second daemon did not get the lock")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_removed_lock_file_that_another_process_holds(self):
        """A process that finds its open lock file busy and removed locks the new file: it does not wait for LOCK_WAIT.

        The module compared the open file with the directory entry only after a lock. While another process held the
        removed file, the module waited for LOCK_WAIT at each update. The held process keeps the old byte until the
        end, so a lock after the busy result is a lock of the new file.
        """
        d1, _ = self.start("first")
        d2, _ = self.start("second")
        with d2.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        c, s, _ = self.held_failure(d1)
        # a rename: the test can still open the old file
        old = os.path.join(self.dir, "lock.old")
        os.rename(os.path.join(self.dir, "lock"), old)
        t, result = self.background_failure(d2)
        self.wait_count(2, time.monotonic(), self.LOCK_WAIT + 10)
        t.join(10)
        self.assertEqual(result, ["FAIL"])
        self.assertTrue(os.path.exists(self.hook.path("lock-busy")), "the second daemon did not try the old file")
        self.assertTrue(os.path.exists(self.hook.path("lock-after-busy")), "the second daemon did not lock the new file")
        self.assertTrue(self.locked(old), "the held process lost the lock of the old file")
        self.hook.go()
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_failure_after_a_killed_lock_holder_is_counted(self):
        """The system releases the lock of a worker that ends while it holds it: the next failure does not wait."""
        d1, _ = self.start("first", check=False)
        d2, stub2 = self.start("second")
        c, _, pid = self.held_failure(d1)
        self.assertTrue(self.locked(), "the held worker has no lock")
        os.kill(pid, signal.SIGKILL)
        deadline = time.monotonic() + 10
        while daemon_alive(pid) and time.monotonic() < deadline:
            time.sleep(0.01)
        self.assertFalse(daemon_alive(pid))
        self.assertFalse(self.locked(), "the lock of the ended worker stayed")
        os.unlink(self.hook.path("paused"))
        c.close()
        with d2.connect() as c2:
            self.assertEqual(c2.pap("alice", "wrong").status_name, "FAIL")
        # no lock request of the second daemon had to wait
        self.assertFalse(os.path.exists(self.hook.path("lock-busy")), "the lock of the ended worker stayed")
        self.assertEqual(self.count(), 1)
        with d2.connect() as c2:
            self.assertEqual(c2.pap("alice", "wrong").status_name, "FAIL")
        self.assertEqual(self.count(), 2)
        self.assertLimitReached(d2, stub2)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_lock_holder_that_does_not_continue(self):
        """After LOCK_WAIT the other process counts its failure without the lock, as before the lock.

        The held process then writes the count that it read before: the count of the other process is lost.
        """
        d1, _ = self.start("first")
        d2, _ = self.start("second")
        c, s, _ = self.held_failure(d1)
        start = time.monotonic()
        t, result = self.background_failure(d2)
        elapsed = self.wait_count(1, start, self.LOCK_WAIT + 4)
        self.assertTrue(os.path.exists(self.hook.path("lock-busy")))
        self.assertFalse(os.path.exists(self.hook.path("lock-after-busy")), "the second daemon got a held lock")
        self.assertGreaterEqual(elapsed, self.LOCK_WAIT)
        self.assertLess(elapsed, self.LOCK_WAIT + 4)
        t.join(10)
        self.assertEqual(result, ["FAIL"])
        written = os.stat(self.path()).st_ino
        self.hook.go()
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        self.assertEqual(self.count(), 1)
        self.assertNotEqual(os.stat(self.path()).st_ino, written, "the held process did not write its count")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_success_removes_the_count_under_the_lock(self):
        """A successful login holds the lock while it removes the count file."""
        d, _ = self.start("one")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        self.held_name = self.path()
        self.hook.arm("pause-unlink-cache")
        c = self.connect(d)
        result = []
        t = threading.Thread(target=lambda: result.append(c.pap("alice", "pw").status_name))
        t.start()
        self.hook.wait(True, timeout=10)
        self.assertTrue(self.locked(), "the successful login removes the count without the lock")
        self.hook.go()
        t.join(10)
        self.assertEqual(result, ["PASS"])
        self.assertEqual(self.count(), 0)
        self.assertFalse(self.locked(), "the successful login kept the lock")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_success_during_a_failure_ends_the_count(self):
        """A successful login waits for the update of a failure in the other daemon, then removes the count."""
        d1, _ = self.start("first")
        d2, stub2 = self.start("second")
        c, s, _ = self.held_failure(d1)
        self.hook.arm("go-on-lock-busy")
        with d2.connect() as c2:
            self.assertEqual(c2.pap("alice", "pw").status_name, "PASS")
        if os.path.exists(self.hook.path("paused")):
            # without a lock the successful login did not wait
            self.hook.go()
        self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "FAIL")
        self.assertEqual(self.count(), 0)
        self.assertTrue(os.path.exists(self.hook.path("lock-busy")), "the successful login did not wait for the lock")
        self.assertTrue(os.path.exists(self.hook.path("lock-after-busy")), "the successful login did not get the lock")
        self.assertFalse(self.locked(), "a daemon kept the lock after its update")


class CacheDirectory(DaemonTestCase):
    """tacinfo_cache and tacauth_limit use only a directory of the daemon user that no other user can write to.

    The modules checked only that the directory exists, so they used a directory that another user created.
    """

    CONFIG = None
    MODULES = ("tacinfo_cache", "tacauth_limit")
    # the probe files of test_probe_file_in_a_directory_that_the_daemon_cannot_write_to() cover the pids below
    PROBE_PIDS = 4096

    def login(self, module, directory, name, kept=True, daemon=None, hook=None):
        """A login that module writes to directory (kept), or one that it does not write; gives the daemon."""
        d = daemon or (hook or self).start_daemon('\tmavis module = %s { directory = "%s" }\n' % (module, directory)
                                        + Stub.module(childs=(1, 1)) + BACKEND + PERMIT, name=name)
        stub = Stub(d)
        if not daemon:
            stub.set(users={"alice": {"password": "pw"}})
        before = stub.count()
        # tacinfo_cache writes an ACK, tacauth_limit a NAK
        ack = (module == "tacinfo_cache") == kept
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw" if ack else "wrong").status_name, "PASS" if ack else "FAIL")
        # the module gave the request to the backend
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()[before:]], [("AUTH", "alice")])
        return d

    @staticmethod
    def all_files(directory):
        """The files below directory."""
        return [os.path.join(top, f) for top, _, files in os.walk(directory) for f in files]

    @staticmethod
    def files(directory):
        """The files below directory, without the lock file of tacauth_limit."""
        return [p for p in CacheDirectory.all_files(directory) if p != os.path.join(directory, "lock")]

    def assertCacheFile(self, directory):
        """directory has one file, and it has its final name: <2 hex digits>/<MD5 that starts with them>."""
        (path,) = self.files(directory)
        self.assertRegex(os.path.relpath(path, directory), r"\A([0-9a-f]{2})/\1[0-9a-f]{30}\Z")

    def directory(self, name, mode=None):
        # absolute: the configuration and a symbolic link take the path as it is
        top = os.path.abspath(scratch_dir(name))
        self.addCleanup(shutil.rmtree, top)
        if mode is not None:
            os.chmod(top, mode)
        return top

    def test_directory_that_other_users_can_write_to_is_refused(self):
        for module in self.MODULES:
            for mode in (0o777, 0o1777, 0o720, 0o702):
                with self.subTest(module=module, mode=oct(mode)):
                    directory = self.directory("cache-mode", mode)
                    self.login(module, directory, "%s-%o" % (module, mode))
                    self.assertEqual(self.all_files(directory), [])

    def test_symbolic_link_is_refused(self):
        for module in self.MODULES:
            with self.subTest(module=module):
                target = self.directory("cache-link")
                link = target + ".link"
                os.symlink(target, link)
                self.addCleanup(os.unlink, link)
                self.login(module, link, module)
                self.assertEqual(self.all_files(target), [])

    def test_path_that_ends_in_dot_is_refused(self):
        """lstat() of "<link>/." and "<link>/.." follows the link."""
        for module in self.MODULES:
            for last in (".", ".."):
                with self.subTest(module=module, last=last):
                    target = self.directory("cache-dot")
                    inner = os.path.join(target, "inner")
                    os.mkdir(inner, 0o700)
                    link = target + ".link"
                    os.symlink(target if last == "." else inner, link)
                    self.addCleanup(os.unlink, link)
                    self.login(module, os.path.join(link, last), module)
                    self.assertEqual(self.all_files(target), [])

    def cache_daemon(self, module, directory, name, hook=None):
        """A daemon with module and directory, and its stub: alice is in the group admins."""
        limit = "blacklist count = 2" if module == "tacauth_limit" else ""
        d = (hook or self).start_daemon('\tmavis module = %s { directory = "%s" %s }\n' % (module, directory, limit)
                                        + Stub.module(childs=(1, 1)) + BACKEND + SHELL_BY_GROUP, name=name)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "member": ["admins"]}})
        return d, stub

    def cached(self, module, name, hook=None):
        """A daemon with module, after the request that writes one file; gives the daemon, the stub, the directory,
        the path of the file relative to the directory, and the data of a file that changes the next answer."""
        top = self.directory(name)
        directory = os.path.join(top, "cache")
        os.mkdir(directory, 0o700)
        d, stub = self.cache_daemon(module, directory, name, hook)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw" if module == "tacinfo_cache" else "wrong").status_name,
                             "PASS" if module == "tacinfo_cache" else "FAIL")
        (path,) = self.files(directory)
        with open(path, "rb") as f:
            data = f.read()
        # tacinfo_cache: a profile for staff; tacauth_limit: more failed logins than the limit
        other = data.replace(b"admins", b"staff") if module == "tacinfo_cache" else b"count = 9\n"
        self.assertNotEqual(other, data)
        return d, stub, directory, os.path.relpath(path, directory), other

    def assertAnswerOfTheBackend(self, module, d):
        """The next request does not use the file of cached(): tacinfo_cache gives the profile of admins,
        tacauth_limit lets the login go to the backend."""
        with d.connect() as c:
            if module == "tacinfo_cache":
                r = c.author("alice", ["service=shell", "cmd="])
                self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]))
            else:
                self.assertEqual(c.pap("alice", "pw").status_name, "PASS")

    def test_directory_replaced_after_the_init(self):
        """The module keeps the directory of its init: a symbolic link that replaces it later has no effect."""
        for module in self.MODULES:
            with self.subTest(module=module):
                d, stub, directory, name, other = self.cached(module, module)
                os.rename(directory, directory + ".old")
                replaced = directory + ".new"
                os.makedirs(os.path.join(replaced, os.path.dirname(name)), 0o700)
                with open(os.path.join(replaced, name), "wb") as f:
                    f.write(other)
                os.symlink(replaced, directory)
                before = stub.count()
                self.assertAnswerOfTheBackend(module, d)
                # tacinfo_cache: the file of the first request answers
                types = [e["type"] for e in stub.requests()[before:]]
                self.assertEqual(types, [] if module == "tacinfo_cache" else ["AUTH"])
                kept = os.path.join(directory + ".old", name)
                if module == "tacinfo_cache":
                    # the module writes the answer again
                    os.unlink(kept)
                    with d.connect() as c:
                        self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
                    self.assertTrue(os.path.exists(kept))
                else:
                    # the successful login removed the file
                    self.assertFalse(os.path.exists(kept))
                with open(os.path.join(replaced, name), "rb") as f:
                    self.assertEqual(f.read(), other)
                self.assertEqual(len(self.files(replaced)), 1)

    def test_entry_that_other_users_can_change_is_not_used(self):
        """A subdirectory or a file that is a symbolic link, or that the group or other users can write to.

        Another user could make it while the directory was not private.
        """
        for module in self.MODULES:
            for case in ("subdirectory-link", "subdirectory-mode", "file-link", "file-mode"):
                with self.subTest(module=module, case=case):
                    d, _, directory, name, other = self.cached(module, "%s-%s" % (module, case))
                    path = os.path.join(directory, name)
                    with open(path, "wb") as f:
                        f.write(other)
                    changed = os.path.dirname(path) if case.startswith("subdirectory") else path
                    if case.endswith("link"):
                        os.rename(changed, changed + ".moved")
                        os.symlink(changed + ".moved", changed)
                    else:
                        os.chmod(changed, 0o777 if case.startswith("subdirectory") else 0o666)
                    self.assertAnswerOfTheBackend(module, d)
                    if case == "file-mode":
                        # tacinfo_cache writes the answer again, the successful login removes the file
                        if module == "tacinfo_cache":
                            self.assertEqual(os.stat(path).st_mode & 0o777, 0o600)
                        else:
                            self.assertFalse(os.path.exists(path))
                    else:
                        # no write or removal through the link or in the subdirectory
                        moved = os.path.join(changed + ".moved", os.path.basename(path)) if case == "subdirectory-link" \
                            else changed + ".moved" if case == "file-link" else path
                        with open(moved, "rb") as f:
                            self.assertEqual(f.read(), other)

    def test_count_file_that_is_not_correct(self):
        """tacauth_limit: a failed login with a count file that is not correct starts a new count; in a subdirectory
        that is not correct, the module does not count."""
        for case in ("file-mode", "subdirectory-mode"):
            with self.subTest(case=case):
                d, stub, directory, name, other = self.cached("tacauth_limit", "tacauth_limit-count-" + case)
                path = os.path.join(directory, name)
                with open(path, "wb") as f:
                    f.write(other)
                os.chmod(os.path.dirname(path) if case == "subdirectory-mode" else path, 0o777)
                before = stub.count()
                # blacklist count = 2: the third failed login gets the refusal of the module
                for _ in range(3):
                    with d.connect() as c:
                        self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
                backend = [e["type"] for e in stub.requests()[before:]]
                if case == "file-mode":
                    self.assertEqual(backend, ["AUTH", "AUTH"])
                    self.assertEqual(os.stat(path).st_mode & 0o777, 0o600)
                    with open(path, "rb") as f:
                        self.assertTrue(f.read().startswith(b"count = 2\n"))
                else:
                    self.assertEqual(backend, ["AUTH", "AUTH", "AUTH"])
                    with open(path, "rb") as f:
                        self.assertEqual(f.read(), other)

    @unittest.skipUnless(LINUX, "/proc")
    def test_file_with_the_old_temporary_name_is_kept(self):
        """A file at the old temporary name "<cache file>-<pid of the worker>" stays; the module writes its own file.

        The temporary name of a cache file write ended in the process ID. A process with the same ID in another PID
        namespace and the same cache directory has its temporary file at this name. The module removed it.
        """
        for module in self.MODULES:
            with self.subTest(module=module):
                d, stub, directory, name, _ = self.cached(module, module + "-tmp")
                path = os.path.join(directory, name)
                others = ["%s-%s" % (path, struct.pack("=i", pid).hex()) for pid in d.workers()]
                for tmp in others:
                    with open(tmp, "wb") as f:
                        f.write(b"count = 0\n" + b"x" * 100)
                    os.chmod(tmp, 0o666)
                if module == "tacinfo_cache":
                    # the next request needs the second write
                    os.unlink(path)
                before = stub.count()
                with d.connect() as c:
                    # the second write of the file
                    self.assertEqual(c.pap("alice", "pw" if module == "tacinfo_cache" else "wrong").status_name,
                                     "PASS" if module == "tacinfo_cache" else "FAIL")
                self.assertEqual(os.stat(path).st_mode & 0o777, 0o600)
                with d.connect() as c:
                    if module == "tacinfo_cache":
                        r = c.author("alice", ["service=shell", "cmd="])
                        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]))
                    else:
                        # the second failed login reached "blacklist count = 2"
                        self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
                self.assertEqual([e["type"] for e in stub.requests()[before:]], ["AUTH"])
                for tmp in others:
                    with open(tmp, "rb") as f:
                        self.assertEqual(f.read(), b"count = 0\n" + b"x" * 100, tmp)

    def hook(self):
        """tactest/spawnd_hook.c in the daemon: "pause-rename-cache" holds a cache file write before its rename,
        "fail-entropy" fails each random value."""
        from test_radius_udp_queue import SpawndHook
        return SpawndHook(self)

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_temporary_file_of_another_process_is_not_renamed(self):
        """A process with the same pid writes the same cache file while the module holds its write before the rename.

        The other process, in another PID namespace with the same cache directory, removes the file at the old
        temporary name "<cache file>-<pid>" and makes its own there. The module renamed this file of the other
        process into place: tacinfo_cache gave the profile of the other answer, and tacauth_limit read an empty
        file as no failed login, so the login after the limit went to the backend.
        """
        for module in self.MODULES:
            with self.subTest(module=module):
                hook = self.hook()
                d, stub, directory, name, other = self.cached(module, module + "-pause", hook)
                path = os.path.join(directory, name)
                if module == "tacinfo_cache":
                    # the next request needs the second write
                    os.unlink(path)
                else:
                    # the other process has made its file, but has not written it yet
                    other = b""
                hook.arm("pause-rename-cache")
                c = self.connect(d)
                s = c.session()
                s.send(tacacs.Packet.authen_start(user="alice", data="pw" if module == "tacinfo_cache" else "wrong",
                                                  authen_type=tacacs.AUTHEN_TYPE_PAP, version=tacacs.VERSION_ONE))
                hook.wait(True, timeout=10)
                with open(hook.path("paused")) as f:
                    pid, held = f.read().split()
                self.assertEqual(held, name)
                tmp = "%s-%s" % (path, struct.pack("=i", int(pid)).hex())
                # the steps of the other process: remove a file at its temporary name, then make its own
                if os.path.exists(tmp):
                    os.unlink(tmp)
                fd = os.open(tmp, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
                os.write(fd, other)
                os.close(fd)
                hook.go()
                self.assertEqual(tacacs.AuthenReply(s.recv()).status_name,
                                 "PASS" if module == "tacinfo_cache" else "FAIL")
                c.close()
                before = stub.count()
                with d.connect() as c:
                    if module == "tacinfo_cache":
                        r = c.author("alice", ["service=shell", "cmd="])
                        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]),
                                         "the answer of the other process")
                    else:
                        self.assertEqual(c.pap("alice", "pw").status_name, "FAIL", "the count of the other process")
                self.assertEqual(stub.requests()[before:], [])
                with open(tmp, "rb") as f:
                    self.assertEqual(f.read(), other, "the file of the other process changed")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_probe_file_that_the_module_cannot_remove(self):
        """The module can make a file in the directory, but not remove it: the module is off, the login works.

        Each failed write would keep its temporary file with a new random name.
        """
        for module in self.MODULES:
            with self.subTest(module=module):
                hook = self.hook()
                hook.arm("fail-unlink-probe")
                directory = self.directory("cache-unlink")
                # a login that the module writes when it is on
                self.login(module, directory, module, hook=hook)
                files = self.files(directory)
                self.assertTrue(files, "no probe file")
                self.assertEqual([f for f in files if os.path.dirname(f) != directory], [], "a cache file")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_temporary_file_that_the_module_cannot_remove(self):
        """The rename and the removal of a temporary file fail, as in a subdirectory with the append-only attribute:
        the module makes no other temporary file there until the removal works again.

        The module made a temporary file with a new random name for each write, and kept each of them.
        """
        for module in self.MODULES:
            with self.subTest(module=module):
                hook = self.hook()
                d, stub, directory, name, _ = self.cached(module, module + "-left", hook)
                path = os.path.join(directory, name)
                if module == "tacinfo_cache":
                    # each login writes the file again
                    os.unlink(path)
                hook.arm("fail-rename-cache")
                hook.arm("fail-unlink-cache-tmp")
                before = stub.count()
                for _ in range(3):
                    with d.connect() as c:
                        self.assertEqual(c.pap("alice", "pw" if module == "tacinfo_cache" else "wrong").status_name,
                                         "PASS" if module == "tacinfo_cache" else "FAIL")
                self.assertEqual(stub.count() - before, 3)
                left = [f for f in self.files(directory) if f != path]
                self.assertEqual(len(left), 1, left)
                os.unlink(hook.path("fail-unlink-cache-tmp"))
                os.unlink(hook.path("fail-rename-cache"))
                with d.connect() as c:
                    self.assertEqual(c.pap("alice", "pw" if module == "tacinfo_cache" else "wrong").status_name,
                                     "PASS" if module == "tacinfo_cache" else "FAIL")
                self.assertEqual(self.files(directory), [path])
                if module == "tacauth_limit":
                    with open(path, "rb") as f:
                        self.assertTrue(f.read().startswith(b"count = 2\n"), "the write after the removal did not count")

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_failed_write_keeps_no_temporary_file(self):
        """The write, the close or the rename of a cache file fails: the module removes its temporary file, the old
        file stays.

        tacinfo_cache did not check the rename, and tacauth_limit did not check the write, the close or the rename:
        the temporary file of each failed write stayed in the directory, and tacauth_limit renamed a short file or a
        file after a failed close into place.
        """
        faults = ("fail-rename-cache", "fail-write-cache", "fail-close-cache")
        for module, fault in [(m, f) for m in self.MODULES for f in faults]:
            with self.subTest(module=module, fault=fault):
                hook = self.hook()
                d, stub, directory, name, _ = self.cached(module, "%s-%s" % (module, fault), hook)
                path = os.path.join(directory, name)
                with open(path, "rb") as f:
                    data = f.read()
                if module == "tacinfo_cache":
                    os.unlink(path)
                hook.arm(fault)
                with d.connect() as c:
                    self.assertEqual(c.pap("alice", "pw" if module == "tacinfo_cache" else "wrong").status_name,
                                     "PASS" if module == "tacinfo_cache" else "FAIL")
                if fault == "fail-rename-cache":
                    self.assertTrue(os.path.exists(hook.path("rename-failed")), "the fault did not happen")
                self.assertEqual(self.files(directory), [] if module == "tacinfo_cache" else [path])
                if module == "tacauth_limit":
                    with open(path, "rb") as f:
                        self.assertEqual(f.read(), data)
                os.unlink(hook.path(fault))
                with d.connect() as c:
                    self.assertEqual(c.pap("alice", "pw" if module == "tacinfo_cache" else "wrong").status_name,
                                     "PASS" if module == "tacinfo_cache" else "FAIL")
                self.assertEqual(self.files(directory), [path])
                if module == "tacauth_limit":
                    with open(path, "rb") as f:
                        self.assertTrue(f.read().startswith(b"count = 2\n"), "the next write did not count")

    @needs_syslog
    def test_failed_write_is_logged(self):
        """A short write, a failed close, a failed rename and no random bytes for a cache file write give a message
        with their cause.

        A short write sets no errno: the message showed the error of an earlier call.
        """
        skip_without_hook_compiler(self)
        if syslog_outside(self):
            return
        log = Syslog(self)
        for module in self.MODULES:
            for fault in ("fail-write-cache", "fail-close-cache", "fail-rename-cache", "fail-entropy"):
                with self.subTest(module=module, fault=fault):
                    hook = self.hook()
                    d, _, directory, name, _ = self.cached(module, "%s-%s-log" % (module, fault), hook)
                    if module == "tacinfo_cache":
                        os.unlink(os.path.join(directory, name))
                    tmp = re.escape(os.path.join(directory, name)) + "-[0-9a-f]{32}"
                    # the short write: no error text, as it sets no errno
                    text = {"fail-write-cache": r"can't write %s: \d+ of \d+ bytes written[\s\x00]*\Z" % tmp,
                            "fail-close-cache": "can't write %s: %s" % (tmp, re.escape(os.strerror(errno.EIO))),
                            "fail-rename-cache": "can't rename %s to %s: " % (tmp, re.escape(name)),
                            "fail-entropy": "no random bytes for a temporary file name in %s: " % re.escape(directory)
                            }[fault]
                    pattern = re.compile(("module %s: %s" % (module, text)).encode())
                    hook.arm(fault)
                    with d.connect() as c:
                        if (module, fault) == ("tacinfo_cache", "fail-entropy"):
                            # a successful login takes a random salt for the password cache
                            self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
                        else:
                            self.assertEqual(c.pap("alice", "pw" if module == "tacinfo_cache" else "wrong").status_name,
                                             "PASS" if module == "tacinfo_cache" else "FAIL")
                    deadline = time.monotonic() + 5
                    while not any(pattern.search(m) for m in log.messages) and time.monotonic() < deadline:
                        time.sleep(0.05)
                    self.assertTrue(any(pattern.search(m) for m in log.messages), (pattern, log.messages))

    @unittest.skipUnless(LINUX, "LD_PRELOAD of a Linux build")
    def test_no_random_bytes_for_the_temporary_name(self):
        """Without random bytes for a temporary name, the module does not write the file; the worker continues.

        tacauth_limit does not count the failed login. A later write, with random bytes, is successful.
        """
        for module in self.MODULES:
            with self.subTest(module=module):
                hook = self.hook()
                d, stub, directory, name, _ = self.cached(module, module + "-entropy", hook)
                path = os.path.join(directory, name)
                workers = d.workers()
                if module == "tacinfo_cache":
                    os.unlink(path)
                hook.arm("fail-entropy")
                with d.connect() as c:
                    # tacinfo_cache: an INFO request; a successful login takes a random salt for the password cache
                    if module == "tacinfo_cache":
                        r = c.author("alice", ["service=shell", "cmd="])
                        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]))
                    else:
                        self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
                self.assertTrue(os.path.exists(hook.path("entropy-failed")), "the fault did not happen")
                if module == "tacinfo_cache":
                    self.assertEqual(self.files(directory), [], "a cache file without random bytes")
                else:
                    with open(path, "rb") as f:
                        self.assertTrue(f.read().startswith(b"count = 1\n"), "a count without random bytes")
                os.unlink(hook.path("fail-entropy"))
                self.assertEqual(d.workers(), workers, "the worker stopped")
                before = stub.count()
                with d.connect() as c:
                    if module == "tacinfo_cache":
                        r = c.author("alice", ["service=shell", "cmd="])
                        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]))
                    else:
                        # the second counted failed login reaches "blacklist count = 2"
                        self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
                with d.connect() as c:
                    if module == "tacinfo_cache":
                        # the answer of the INFO request is in the cache now
                        r = c.author("alice", ["service=shell", "cmd="])
                        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]))
                    else:
                        self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
                self.assertEqual([e["type"] for e in stub.requests()[before:]],
                                 ["INFO"] if module == "tacinfo_cache" else ["AUTH"])
                self.assertEqual(d.workers(), workers, "the worker stopped")

    def test_directory_of_the_daemon_user_is_used(self):
        for module in self.MODULES:
            for mode in (0o700, 0o755):
                with self.subTest(module=module, mode=oct(mode)):
                    directory = self.directory("cache-used", mode)
                    self.login(module, directory, "%s-%o" % (module, mode))
                    self.assertCacheFile(directory)

    @unittest.skipUnless(LINUX, "search-only access needs O_SEARCH or O_PATH; the test knows O_PATH only on Linux")
    def test_directory_without_read_permission_is_used(self):
        """Mode 0300: the module searches and writes the directory, it does not list it."""
        for module in self.MODULES:
            with self.subTest(module=module):
                directory = self.directory("cache-noread", 0o300)
                self.addCleanup(os.chmod, directory, 0o700)
                self.login(module, directory, module)
                # os.walk() needs read permission
                os.chmod(directory, 0o700)
                self.assertCacheFile(directory)

    @unittest.skipIf(os.geteuid() == 0, "root can write to a directory with mode 0500")
    def test_directory_that_the_daemon_cannot_write_to(self):
        """The directory passes the checks, but the write probe fails: the module is off, the login works (#145)."""
        for module in self.MODULES:
            with self.subTest(module=module):
                directory = self.directory("cache-readonly", 0o500)
                d = self.login(module, directory, module, kept=False)
                workers = d.workers()
                # after the init the module could write: it stays off
                os.chmod(directory, 0o700)
                self.login(module, directory, module, daemon=d)
                self.assertEqual(d.workers(), workers, "a new worker did the second login")
                self.assertEqual(self.files(directory), [])

    @unittest.skipUnless(LINUX and shutil.which("unshare"), "a user and pid namespace (Linux, unshare)")
    @unittest.skipIf(os.geteuid() == 0, "root can write to a directory with mode 0500")
    def test_probe_file_in_a_directory_that_the_daemon_cannot_write_to(self):
        """A file with the name of the write probe opens also in a mode 0500 directory: the module stays off.

        The name has the pid of the worker. In a new pid namespace the worker has one of the first pids.
        """
        if run_in_pid_namespace(self):
            return
        for module in self.MODULES:
            with self.subTest(module=module):
                _, _, directory, name, other = self.cached(module, module + "-probe")
                with open(os.path.join(directory, name), "wb") as f:
                    f.write(other)
                for pid in range(1, self.PROBE_PIDS):
                    with open(os.path.join(directory, struct.pack("=i", pid).hex()), "wb"):
                        pass
                os.chmod(directory, 0o500)
                self.addCleanup(os.chmod, directory, 0o700)
                d, _ = self.cache_daemon(module, directory, module + "-probe-off")
                workers = d.workers()
                self.assertTrue(workers and max(workers) < self.PROBE_PIDS, workers)
                self.assertAnswerOfTheBackend(module, d)

    def test_missing_directory_is_created(self):
        for module in self.MODULES:
            with self.subTest(module=module):
                directory = os.path.join(self.directory("cache-missing"), "cache")
                self.login(module, directory, module)
                # a setgid parent gives its bit to the new directory
                self.assertEqual(os.lstat(directory).st_mode & 0o777, 0o700)
                self.assertCacheFile(directory)

    @needs_syslog
    def test_refusal_is_logged(self):
        """In the namespace the test user is uid 0, and /tmp belongs to an unmapped uid."""
        if syslog_outside(self):
            return
        log = Syslog(self)
        writable = self.directory("cache-log", 0o777)
        target = self.directory("cache-log")
        link = target + ".link"
        os.symlink(target, link)
        self.addCleanup(os.unlink, link)
        cases = [(writable, "group or other users can write to directory %s" % writable),
                 (link, "directory %s is a symbolic link" % link),
                 (link + "/.", "directory %s/. ends in ." % link)]
        owner = os.lstat("/tmp").st_uid
        if owner != os.geteuid():
            cases.append(("/tmp", "directory /tmp belongs to uid %d, not to uid %d" % (owner, os.geteuid())))
        for module in self.MODULES:
            for i, (directory, text) in enumerate(cases):
                with self.subTest(module=module, directory=directory):
                    # a login that the module does not write: without the check it writes nothing to /tmp
                    self.login(module, directory, "%s-%d" % (module, i), kept=False)
                    self.assertLogged(log, "module %s: %s" % (module, text))

    def assertLogged(self, log, text):
        text = text.encode()
        deadline = time.monotonic() + 5
        while not any(text in m for m in log.messages) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertTrue(any(text in m for m in log.messages), log.messages)

    @needs_syslog
    def test_entry_refusal_is_logged(self):
        """A subdirectory that is a symbolic link; in the namespace, a file of an unmapped uid (a bind mount)."""
        if syslog_outside(self):
            return
        log = Syslog(self)
        owner = os.lstat("/etc/passwd").st_uid
        for module in self.MODULES:
            for case in ("subdirectory-link", "file-owner"):
                if case == "file-owner" and owner == os.geteuid():
                    continue
                with self.subTest(module=module, case=case):
                    d, _, directory, name, _ = self.cached(module, "%s-%s-log" % (module, case))
                    path = os.path.join(directory, name)
                    if case == "subdirectory-link":
                        subdirectory = os.path.dirname(path)
                        os.rename(subdirectory, subdirectory + ".moved")
                        os.symlink(subdirectory + ".moved", subdirectory)
                        text = "directory %s is a symbolic link" % subdirectory
                    else:
                        subprocess.run(["mount", "--bind", "/etc/passwd", path], check=True)
                        self.addCleanup(subprocess.run, ["umount", path], check=True)
                        text = "file %s belongs to uid %d, not to uid %d" % (path, owner, os.geteuid())
                    self.assertAnswerOfTheBackend(module, d)
                    self.assertLogged(log, "module %s: %s" % (module, text))


class InterimReturn(DaemonTestCase):
    """ "return" in "script interim" keeps the answer away from the module, also when it comes back later.

    The external module delivers its answer through Mavis_send(), and there
    "return" went on to mavis_recv_out(). Mavis_recv() already skips it.
    """

    CONFIG = None

    def test_cache_does_not_keep_an_answer_after_return(self):
        cache = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
        self.addCleanup(shutil.rmtree, cache)
        d = self.start_daemon('''
	mavis module = tacinfo_cache {
		directory = "%s"
		script interim { if ($$TACTYPE == AUTH) return }
		script out { if ($$TACTYPE == AUTH) set $$RESULT = NAK }
	}
''' % cache + Stub.module(childs=(1, 1)) + BACKEND + SHELL_BY_GROUP)
        stub = Stub(d)
        for group in ("staff", "admins"):
            stub.set(users={"alice": {"password": "pw", "member": [group]}})
            if group == "admins":
                with d.connect() as c:
                    self.assertEqual(c.pap("alice", "pw").status_name, "FAIL", "no script out")
            with d.connect() as c:
                r = c.author("alice", ["service=shell", "cmd="])
            self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=1"]), group)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH"])


SHELL_BY_GROUP = """
	group staff { }
	group admins { }
	profile shell1 {
		script { if (service == shell) { set priv-lvl = 1 permit } }
	}
	profile shell15 {
		script { if (service == shell) { set priv-lvl = 15 permit } }
	}
	ruleset {
		rule { script { if (member == admins) { profile = shell15 permit } if (member == staff) { profile = shell1 permit } } }
	}
"""


class NonAckAnswerAttributes(DaemonTestCase):
    """A NAK or ERR answer with TACMEMBER and TACPROFILE: the daemon uses them only from an ACK (doc: external module)."""

    CONFIG = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$USER =~ /nak/) set $$RESULT = NAK
			if ($$USER =~ /err/) set $$RESULT = ERR
		}
""") + BACKEND + """
	group admins { }
	profile shell15 {
		script { if (service == shell) { set priv-lvl = 15 permit } }
	}
	ruleset {
		rule { script { if (member == admins) { profile = shell15 permit } } }
		rule { script { permit } }
	}
"""

    PROFILE = "{ profile { script { if (service == shell) { set priv-lvl = 7 permit } } } }"

    def setUp(self):
        super().setUp()
        self.stub = Stub(self.daemon)
        users = {}
        for result in ("ack", "nak", "err"):
            users["grp-" + result] = {"password": "pw", "member": ["admins"]}
            users["prof-" + result] = {"password": "pw", "profile": self.PROFILE}
        self.stub.set(users=users)

    def test_profile_attributes_of_a_non_ack_answer_do_not_apply(self):
        for user, login, author in (("grp-ack", "PASS", ("PASS_ADD", ["priv-lvl=15"])),
                                    ("prof-ack", "PASS", ("PASS_ADD", ["priv-lvl=7"])),
                                    ("grp-nak", "FAIL", ("FAIL", [])), ("prof-nak", "FAIL", ("FAIL", [])),
                                    ("grp-err", "ERROR", ("ERROR", [])), ("prof-err", "ERROR", ("ERROR", []))):
            with self.subTest(user=user):
                self.assertEqual(self.connect().pap(user, "pw").status_name, login)
                r = self.connect().author(user, ["service=shell", "cmd="])
                self.assertEqual((r.status_name, r.args), author)
        self.assertEqual({(e["user"], e["result"]) for e in self.stub.requests()},
                         {(u, "ACK") for r in ("ack", "nak", "err") for u in ("grp-" + r, "prof-" + r)})


# external-mt: ACK to each request; AUTH without IPADDR, and with PASSWORD_MUSTCHANGE once argv[1] exists
MT_NAME_BACKEND = r"""
import os, struct, sys

def exact(n):
    buf = b""
    while len(buf) < n:
        part = os.read(0, n - len(buf))
        if not part:
            sys.exit(0)
        buf += part
    return buf

while True:
    magic, length, _ = struct.unpack("!III", exact(12))
    av = dict(line.split(" ", 1) for line in exact(length).decode().split("\n") if line)
    with open(sys.argv[2], "a") as f:
        f.write(av.get("49", "") + "\n")
    av.pop("8", None)
    av["6"] = "ACK"
    if av.get("49") == "AUTH":
        av.pop("14", None)
        if os.path.exists(sys.argv[1]):
            av["53"] = "1"
    out = ("".join("%s %s\n" % kv for kv in av.items()) + "\n").encode()
    out = struct.pack("!III", magic, len(out), 0) + out
    while out:
        out = out[os.write(1, out):]
"""


class TacinfoCacheRequestName(DaemonTestCase):
    """tacinfo_cache names the file of an answer after the request, not after the answer.

    The answer of a backend (or its "script out") can lack a hash
    attribute of the request, here IPADDR. The file name then differed
    from the one that INFO reads, and the removal for a must-change
    answer missed the file that INFO reads.
    """

    CONFIG = None

    def start(self, module, policy=PERMIT_ADMIN):
        cache = self.cache = tempfile.mkdtemp(prefix="tacinfo-", dir="/tmp")
        self.addCleanup(shutil.rmtree, cache)
        return self.start_daemon('\tmavis module = tacinfo_cache { directory = "%s" }\n' % cache
                                 + module + BACKEND + policy)

    def scenario(self, d, must_change):
        """Two authorizations (the second from the file), a must-change login, one more authorization."""
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.author("alice", ["service=shell", "cmd="]).status_name, "PASS_ADD")
        must_change()
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        with d.connect() as c:
            c.author("alice", ["service=shell", "cmd="])

    def test_answer_without_a_hash_attribute_is_kept_for_the_request(self):
        """A successful AUTH answer without IPADDR replaces the file that INFO reads."""
        d = self.start(Stub.module(childs=(1, 1), script="""
		script out { if ($$TACTYPE == AUTH) { unset $$IPADDR } }
"""), policy=SHELL_BY_GROUP)
        stub = Stub(d)
        for group, level in (("staff", "1"), ("admins", "15")):
            stub.set(users={"alice": {"password": "pw", "member": [group]}})
            if group == "admins":
                with d.connect() as c:
                    self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
            with d.connect() as c:
                r = c.author("alice", ["service=shell", "cmd="])
            self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=" + level]), group)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH"])

    def test_answer_for_another_user_is_not_kept(self):
        """The answer names another user: the daemon refuses it, and the module does not keep it for the request."""
        d = self.start(Stub.module(childs=(1, 1), script="""
		script out { if ($$USER == alice) { set $$USER = bob } }
"""))
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        for _ in range(2):
            with d.connect() as c:
                c.author("alice", ["service=shell", "cmd="])
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "INFO"])
        self.assertEqual(cache_entries(self.cache), [])

    def test_answer_without_the_timestamp_is_not_kept(self):
        """The daemon refuses an answer without its TIMESTAMP; the module does not keep it for the request."""
        d = self.start(Stub.module(childs=(1, 1), script="""
		script out { if ($$TACTYPE == INFO) { unset $$TIMESTAMP } }
"""))
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        for _ in range(2):
            with d.connect() as c:
                c.author("alice", ["service=shell", "cmd="])
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "INFO"])
        self.assertEqual(cache_entries(self.cache), [])

    def test_answer_without_its_serial_removes_the_file(self):
        """A successful AUTH answer without SERIAL is not kept, and the next INFO asks the backend."""
        d = self.start(Stub.module(childs=(1, 1), script="""
		script out { if ($$TACTYPE == AUTH) { unset $$SERIAL } }
"""), policy=SHELL_BY_GROUP)
        stub = Stub(d)
        for group, level in (("admins", "15"), ("staff", "1")):
            stub.set(users={"alice": {"password": "pw", "member": [group]}})
            if group == "staff":
                self.assertEqual(len(cache_entries(self.cache)), 1)
                with d.connect() as c:
                    self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
                self.assertEqual(cache_entries(self.cache), [])
            with d.connect() as c:
                r = c.author("alice", ["service=shell", "cmd="])
            self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=" + level]), group)
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH", "INFO"])

    def test_must_change_answer_without_its_serial(self):
        """The serial does not decide a removal: a must-change answer without it removes the file of the request."""
        d = self.start(Stub.module(childs=(1, 1), script="""
		script out { if ($$TACTYPE == AUTH) { unset $$SERIAL } }
"""))
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        self.scenario(d, lambda: stub.set(users={"alice": {"password": "pw", "mustchange": True}}))
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH", "INFO"])

    def test_answer_of_the_next_module_after_notfound(self):
        """The remote module answers NOTFOUND to AUTH, the external module below it answers: its answer still has the entry."""
        state = {"password": b"pw", "notfound": ("AUTH",)}
        module, requests = TimedOutPasswordChange.remote_peer(self, state)
        d = self.start(module + Stub.module(childs=(1, 1)))
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        self.scenario(d, lambda: stub.set(users={"alice": {"password": "pw", "mustchange": True}}))
        self.assertEqual((requests, [e["type"] for e in stub.requests()]), (["INFO", "AUTH", "INFO"], ["AUTH"]))

    def test_answers_of_two_sessions_in_flight(self):
        """The answer for alice arrives after the one for bob: each goes into the file of its own request."""
        d = self.start(Stub.module(childs=(2, 2), script="""
		script out { if ($$TACTYPE == AUTH) { unset $$IPADDR } }
"""), policy=SHELL_BY_GROUP)
        stub = Stub(d)
        users = {"alice": {"password": "pw", "member": ["admins"]}, "bob": {"password": "pw", "member": ["staff"]}}
        stub.set(users=users, hold=1)
        with d.connect() as c:
            s = c.session()
            s.send(tacacs.Packet.authen_start(user="alice", data="pw", authen_type=tacacs.AUTHEN_TYPE_PAP,
                                              version=tacacs.VERSION_ONE))
            deadline = time.monotonic() + 10
            while stub.count() < 1 and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertEqual([(e["user"], e["type"]) for e in stub.requests()], [("alice", "AUTH")])
            stub.set(users=users)
            with d.connect() as other:
                self.assertEqual(other.pap("bob", "pw").status_name, "PASS")
            stub.release(1)
            self.assertEqual(tacacs.AuthenReply(s.recv()).status_name, "PASS")
        for user, level in (("alice", "15"), ("bob", "1")):
            with d.connect() as c:
                r = c.author(user, ["service=shell", "cmd="])
            self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=" + level]), user)
        self.assertEqual(sorted((e["user"], e["type"]) for e in stub.requests()), [("alice", "AUTH"), ("bob", "AUTH")])

    def test_external(self):
        d = self.start(Stub.module(childs=(1, 1), script="""
		script out { if ($$TACTYPE == AUTH) { unset $$IPADDR } }
"""))
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        self.scenario(d, lambda: stub.set(users={"alice": {"password": "pw", "mustchange": True}}))
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "AUTH", "INFO"])

    def test_remote(self):
        state = {"password": b"pw", "unset": {"AUTH": (b"14",)}}
        module, requests = TimedOutPasswordChange.remote_peer(self, state)
        d = self.start(module)
        self.scenario(d, lambda: state.update(auth_reply={b"53": b"1"}))
        self.assertEqual(requests, ["INFO", "AUTH", "INFO"])

    @unittest.skipUnless(os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so")),
                         "configure builds external-mt only if it finds pthread")
    def test_external_mt(self):
        backend = self.scratch_file("backend.py", MT_NAME_BACKEND)
        flag, log = self.scratch_file("flag", ""), self.scratch_file("requests", "")
        os.unlink(flag)
        d = self.start("""
	mavis module = external-mt {
		exec = "%s" "%s" "-u" "%s" "%s" "%s"
	}
""" % (sys.executable, sys.executable, backend, flag, log))
        self.scenario(d, lambda: open(flag, "w").close())
        with open(log) as f:
            self.assertEqual(f.read().split(), ["INFO", "AUTH", "INFO"])


class CacheFileNameFields(DaemonTestCase):
    """tacinfo_cache and tacauth_limit give two requests the same file only if each hash attribute is the same.

    get_hash() joined the values with a space and left out a missing
    attribute. The user "alice 10.1.2.3" without IPADDR (the client address
    of the device is no IP address) then got the file of "alice" with
    IPADDR 10.1.2.3.
    """

    CONFIG = None

    def start(self, module, policy):
        directory = tempfile.mkdtemp(prefix="cache-", dir="/tmp")
        self.addCleanup(shutil.rmtree, directory)
        return self.start_daemon(module % directory + Stub.module(childs=(1, 1)) + BACKEND + policy)

    def test_tacinfo_cache(self):
        d = self.start('\tmavis module = tacinfo_cache { directory = "%s" }\n', SHELL_BY_GROUP)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "member": ["admins"]}})
        with d.connect() as c:
            r = c.author("alice", ["service=shell", "cmd="], rem_addr="10.1.2.3")
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]))
        with d.connect() as c:
            self.assertEqual(c.author("alice 10.1.2.3", ["service=shell", "cmd="], rem_addr="async").status_name, "FAIL")
        with d.connect() as c:
            r = c.author("alice", ["service=shell", "cmd="], rem_addr="10.1.2.3")
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]), "the file of alice")
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests()],
                         [("alice", "ACK"), ("alice 10.1.2.3", "NOTFOUND")])

    def test_tacauth_limit(self):
        d = self.start("""
	mavis module = tacauth_limit {
		directory = "%s"
		blacklist count = 1
	}
""", PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}, "alice 10.1.2.3": {"password": "pw"}})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "wrong", rem_addr="10.1.2.3").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("alice 10.1.2.3", "pw", rem_addr="async").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw", rem_addr="10.1.2.3").status_name, "FAIL", "the file of alice")
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests()],
                         [("alice", "NAK"), ("alice 10.1.2.3", "ACK")])


class SessionUserAttributes(DaemonTestCase):
    """The attributes (av_ctx) of the MAVIS answers that a session-specific user keeps."""

    CONFIG = None

    def test_failed_answer_without_a_cache(self):
        """Without a cache the attributes of the last answer stay with the user, also for a failed one."""
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == INFO) { set $$DN = "cn=info" }
			if ($$TACTYPE == AUTH) { set $$DN = "cn=auth" }
		}
""")
        d = self.start_daemon(module + BACKEND.replace("login backend = mavis", "login backend = mavis prefetch") + """
	log dn {
		destination = "$tmp/dn.log"
		prefix = ""
		authentication format = "DN $${user} $${dn}"
	}
	authentication log = dn
""" + PERMIT)
        Stub(d).set(users={"alice": {"password": "pw", "profile": "{ password login = mavis }"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "wrong").status_name, "FAIL")
        self.assertEqual(d.wait_log("dn", "DN alice"), "DN alice cn=auth\n")

    def chap_daemon(self, user):
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        module = Stub.module(childs=(1, 1), script="""
		script out {
			if ($$TACTYPE == CHAP) { unset $$PASSWORD_MUSTCHANGE unset $$MEMBEROF }
		}
""")
        d = self.start_daemon(module + BACKEND + """
	chap backend = mavis
	ruleset {
		rule { script { if (memberof == "cn=staff,dc=example") permit deny } }
	}
""", template=template)
        stub = Stub(d)
        stub.set(users={"alice": dict(user, password="pw", memberof=["cn=staff,dc=example"])}, result={"CHAP": "ACK"})
        return d, stub

    def test_chap_answer_keeps_the_groups_of_the_info_answer(self):
        d, stub = self.chap_daemon({})
        with d.connect() as c:
            self.assertEqual(c.chap("alice", "pw").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "CHAP"])

    def test_chap_after_a_must_change_info_answer(self):
        """A CHAP session cannot change the password: the login fails, and the INFO answer does not go into the cache."""
        d, stub = self.chap_daemon({"mustchange": True})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.chap("alice", "pw").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "CHAP", "INFO", "CHAP"])

class TimedOutPasswordChange(DaemonTestCase):
    """A password change without an answer expires the cached password of the user.

    The backend can do the change and the answer can get lost. The cached
    hash of the old password then logged in until the cache period ended.
    """

    CONFIG = None

    def remote_peer(self, state):
        """A "remote" MAVIS peer that does each password change and does not answer it."""
        import socket

        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.bind(("127.0.0.1", 0))
        sock.settimeout(0.1)
        stop = threading.Event()
        requests = []

        def serve():
            while not stop.is_set():
                try:
                    data, addr = sock.recvfrom(65536)
                except TimeoutError:
                    continue
                av = dict(line.split(b" ", 1) for line in data.split(b"\n") if b" " in line)
                request = av[b"49"].decode()
                requests.append(request)
                password, new_password = av.pop(b"8", None), av.pop(b"50", None)
                if request == "CHPW":
                    if password == state["password"]:
                        state["password"] = new_password
                    continue
                av[b"6"] = b"ACK" if request == "INFO" or password == state["password"] else b"NAK"
                if av.get(b"4") in state.get("error_users", ()):
                    av[b"6"] = b"ERR"
                if request in state.get("notfound", ()):
                    # the next module checks the password: NOTFOUND keeps the request
                    av[b"6"] = b"NFD"
                    if password is not None:
                        av[b"8"] = password
                av.update(state.get("auth_reply", {}))
                for attribute in state.get("unset", {}).get(request, ()):
                    av.pop(attribute, None)
                sock.sendto(b"".join(b"%s %s\n" % item for item in av.items()), addr)

        thread = threading.Thread(target=serve, daemon=True)
        thread.start()
        self.addCleanup(sock.close)
        self.addCleanup(thread.join)
        self.addCleanup(stop.set)
        return """
	mavis module = remote {
		server { address = 127.0.0.1 port = %d }
		timeout = 1
		tries = 1
	}
""" % sock.getsockname()[1], requests

    def test_timed_out_password_change_expires_the_cached_password(self):
        state = {"password": b"old"}
        module, requests = self.remote_peer(state)
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        self.assertNotEqual(template, config.BASE)
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon(module + backend + PERMIT, template=template)
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        self.assertEqual(requests, ["AUTH"], "the password is not cached")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "", data=["old", "new", "new"]).status_name, "FAIL")
        self.assertEqual(state["password"], b"new")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "old").status_name, "FAIL", "the cached old password logs in")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        self.assertEqual(requests, ["AUTH", "CHPW", "AUTH", "AUTH"])

    def test_timed_out_mandatory_password_change_with_an_inline_profile(self):
        """The session keeps the uncached user: the profile of the user is still in use after the timeout."""
        state = {"password": b"old", "auth_reply": {b"53": b"1", b"48": b"{ profile { script { permit } } }"}}
        module, requests = self.remote_peer(state)
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon(module + backend + PERMIT, template=template)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "old", data=["new", "new"]).status_name, "FAIL")
        state.pop("auth_reply")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "new").status_name, "PASS")
        self.assertEqual(requests, ["AUTH", "CHPW", "AUTH"])

    def test_timed_out_change_to_the_cached_password_fails(self):
        """The new password is the cached one: without the answer of the backend the change is not confirmed."""
        state = {"password": b"old"}
        module, requests = self.remote_peer(state)
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon(module + backend + PERMIT, template=template)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "", data=["old", "old", "old"]).status_name, "FAIL")
        self.assertEqual(requests, ["AUTH", "CHPW"])

    def test_timed_out_change_in_the_fallback_period_fails(self):
        """In the authentication fallback period the fallback password is the cached one; the change still needs the backend."""
        state = {"password": b"old", "error_users": (b"bob",), "auth_reply": {b"48": b"{ password login fallback = login }"}}
        module, requests = self.remote_peer(state)
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon(module + backend + PERMIT + """
	authentication fallback = permit
	user carol {
		fallback-only
		password login = clear cpw
	}
""", template=template)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.pap("bob", "pw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("carol", "cpw").status_name, "PASS", "no fallback period")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "", data=["old", "old", "old"]).status_name, "FAIL")
        self.assertEqual(requests, ["AUTH", "AUTH", "CHPW"])

    def test_timeout_for_an_alias_expires_the_parent_cache(self):
        """In realm dev, alice is an alias of a static user; the change for alice can change the user alice of the parent."""
        state = {"password": b"old"}
        module, requests = self.remote_peer(state)
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon(module + backend + PERMIT + """
	realm dev {
		user bob {
			alias = alice
			password login = mavis
		}
	}
""", template=template, listen={"dev": "realm = dev"})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "", data=["old", "new", "new"]).status_name, "FAIL")
        self.assertEqual(state["password"], b"new")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "old").status_name, "FAIL", "the cached old password logs in")
        self.assertEqual(requests, ["AUTH", "CHPW", "AUTH"])

    def test_timeout_in_a_child_realm_takes_the_user_out_of_the_parent_cache_too(self):
        """Realm dev and its parent both cached the old password; after the timeout dev asks the backend."""
        state = {"password": b"old"}
        module, requests = self.remote_peer(state)
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        d = self.start_daemon(module + backend + PERMIT + "\trealm dev { }\n", template=template, listen={"dev": "realm = dev"})
        for listener in ("dev", None, "dev", None):
            with d.connect(listener=listener) as c:
                self.assertEqual(c.ascii_login("alice", "old").status_name, "PASS")
        self.assertEqual(requests, ["AUTH", "AUTH"], "dev and its parent do not cache their own logins")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "", data=["old", "new", "new"]).status_name, "FAIL")
        with d.connect(listener="dev") as c:
            self.assertEqual(c.ascii_login("alice", "old").status_name, "FAIL", "the old password of the parent cache logs in")
        self.assertEqual(requests, ["AUTH", "AUTH", "CHPW", "AUTH"])


@needs_loopback_net
class UserNameWithNul(DaemonTestCase):
    """MAVIS and the cache use a GETUSER name up to its first NUL, so the session must use that name too."""

    CONFIG = None   # a daemon per test: a password change changes the cached user and the journal
    POLICY = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) \
        + BACKEND.replace("login backend = mavis", "login backend = mavis chpass") + """
	device enforced {
		address = 127.0.0.93
		key = tactest
		anonymous-enable = deny
	}
""" + PERMIT

    def setUp(self):
        super().setUp()
        self.d = self.start_daemon(self.POLICY)
        self.stub = Stub(self.d)
        self.stub.set(users={"alice": {"password": "apw", "new_password": "new", "profile": "{ enable = login }"}})
        self.assertEqual(self.connect(daemon=self.d).ascii_login("alice", "apw").status_name, "PASS")

    def test_password_change_of_a_cached_user(self):
        r = self.connect(daemon=self.d).ascii_login("alice\x00x", "", data=["apw", "new", "new"], user_in_start=False)
        self.assertEqual(r.statuses, ["GETUSER", "GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
        self.assertEqual([(e["type"], e["user"]) for e in self.stub.requests()], [("AUTH", "alice"), ("CHPW", "alice")])

    def test_enforced_enable_of_a_cached_user(self):
        s = self.connect(daemon=self.d, source="127.0.0.93").session()
        first = s.start(user="", authen_type=tacacs.AUTHEN_TYPE_ASCII, service=tacacs.AUTHEN_SVC_ENABLE, priv_lvl=15)
        r = s.dialog(first, {"GETUSER": ["alice\x00x"], "GETPASS": ["apw"]})
        self.assertEqual(r.statuses, ["GETUSER", "GETPASS", "PASS"], r)
        self.assertEqual([(e["type"], e["user"]) for e in self.stub.requests()], [("AUTH", "alice")])


# a backend with a challenge for the users whose name starts with otpuser; argv[1] is the directory of mavis.py
CHALRESP_BACKEND = """
import sys
sys.path.insert(0, sys.argv[1])
import mavis as M

while True:
	d = M.Mavis()
	user, tactype = d.av_pairs.get(M.AV_A_USER), d.av_pairs.get(M.AV_A_TACTYPE)
	if not (user or "").startswith("otpuser"):
		d.write(M.MAVIS_DOWN, M.AV_V_RESULT_NOTFOUND, None)
	elif tactype == M.AV_V_TACTYPE_CHAL:
		d.av_pairs[M.AV_A_CHALLENGE] = "otp-md5 99 tactest"
		d.write(M.MAVIS_FINAL, M.AV_V_RESULT_OK, None)
	elif tactype == M.AV_V_TACTYPE_AUTH:
		ok = d.av_pairs.get(M.AV_A_PASSWORD) == "response99"
		d.write(M.MAVIS_FINAL, M.AV_V_RESULT_OK if ok else M.AV_V_RESULT_FAIL, None)
	else:
		d.write(M.MAVIS_FINAL, M.AV_V_RESULT_OK, None)
"""


class MavisTextLiteral(DaemonTestCase):
    """Text from a backend (TACMEMBER, TACPROFILE) keeps a ${VAR}: the daemon does not put its environment there.

    The configuration file replaces ${VAR}: "${TACTEST_ENV_LITERAL}" there is
    the group named with the literal text ${TACTEST_ENV_GROUP} ($$ is the $ of
    the test configuration template).
    """

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + r"""
	group admins { }
	group "$${TACTEST_ENV_LITERAL}" { }
	profile configuration { script { set "y$${TACTEST_ENV_GROUP}" = "v" permit } }
	profile logvariable { script { set "z$${user}" = "w" permit } }
	ruleset {
		rule admins { script { if (member == admins) { motd banner = "admins\n" permit } } }
		rule literal { script { if (member == "$${TACTEST_ENV_LITERAL}") { motd banner = "literal\n" permit } } }
		rule configuration { script { if (user == carol) { profile = configuration permit } } }
		rule logvariable { script { if (user == dave) { profile = logvariable permit } } }
		rule everyone { script { permit } }
	}
"""

    @classmethod
    def setUpClass(cls):
        # the daemon gets the environment of the tests
        for name, value in (("TACTEST_ENV_GROUP", "admins"), ("TACTEST_ENV_LITERAL", "${TACTEST_ENV_GROUP}"),
                            ("TACTEST_ENV_ADMINS", "admins")):
            os.environ[name] = value
            cls.addClassCleanup(os.environ.pop, name)
        super().setUpClass()

    def test_no_environment_variables(self):
        stub = Stub(self.daemon)
        for attributes in ({"member": '"${TACTEST_ENV_GROUP}"'}, {"profile": '{ member = "${TACTEST_ENV_GROUP}" }'}):
            with self.subTest(attributes=attributes):
                stub.set(users={"bob": dict(password="pw", **attributes)})
                r = self.connect().ascii_login("bob", "pw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", "literal\n"), r)

    def test_profile_script_condition(self):
        """The parser reads a condition again from its text: ${VAR} stays literal there too."""
        script = 'if (member == "${TACTEST_ENV_GROUP}") { set priv-lvl = 15 permit } set priv-lvl = 1 permit'
        Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": "{ member = admins profile { script { %s } } }" % script}})
        r = self.connect().author("bob", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=1"]), r)

    def test_profile_script_condition_unknown_group(self):
        """No group has the literal name: the profile is invalid, and the worker keeps its connections."""
        workers = self.daemon.workers()
        script = 'if (member == "${TACTEST_ENV_ADMINS}") { set priv-lvl = 15 permit } set priv-lvl = 1 permit'
        Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": "{ member = admins profile { script { %s } } }" % script},
                                     "alice": {"password": "pw"}})
        with self.connect() as other:
            r = self.connect().author("bob", ["service=shell", "cmd="])
            self.assertEqual((r.status_name, r.args), ("FAIL", []), r)
            self.assertEqual(other.pap("alice", "pw").status_name, "PASS")
        self.assertEqual(self.daemon.workers(), workers)

    def test_profile_script_attribute_name(self):
        """In the name of a "set" attribute, ${VAR} is a log variable: an unknown one makes the profile invalid."""
        script = 'set "x${TACTEST_ENV_GROUP}" = "v" permit'
        Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": "{ profile { script { %s } } }" % script}})
        r = self.connect().author("bob", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("FAIL", []), r)

    def test_configuration_attribute_name(self):
        """The configuration file replaces ${VAR} in the name of a "set" attribute."""
        Stub(self.daemon).set(users={"carol": {"password": "pw"}})
        r = self.connect().author("carol", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["yadmins=v"]), r)

    def test_profile_attribute_name_with_a_log_variable(self):
        """All parts of an attribute name stay before the value: "x${user}" is "x" and the user name."""
        Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": '{ profile { script { set "x${user}" = "v" permit } } }'}})
        r = self.connect().author("bob", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["xbob=v"]), r)

    def test_configuration_attribute_name_with_a_log_variable(self):
        Stub(self.daemon).set(users={"dave": {"password": "pw"}})
        r = self.connect().author("dave", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["zdave=w"]), r)


@needs_loopback_net
class ProfileParserInput(DaemonTestCase):
    """Profile text of the backend goes through the parser of the configuration: bad text fails the login, the worker stays."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + """
	device mavis6 {
		address = 127.0.0.6
		mavis backend = yes
	}
""" + PERMIT

    def assert_refused(self, profiles):
        stub = Stub(self.daemon)
        workers = self.daemon.workers()
        for profile in profiles:
            with self.subTest(profile=profile):
                stub.set(users={"alice": {"password": "pw", "profile": profile}})
                self.assertEqual(self.connect().pap("alice", "pw").status_name, "FAIL")
        stub.set(users={"alice": {"password": "pw"}})
        self.assertEqual(self.connect().pap("alice", "pw").status_name, "PASS")
        self.assertEqual(self.daemon.workers(), workers)

    def test_time_with_more_than_five_fields(self):
        """A value and then "*" in the last field wrote a sixth field into the stack; text after five fields was ignored."""
        self.assert_refused(['{ time t { " *0 2**" } }', '{ time t { "* * * * 1*" } }', '{ time t { "* * * * * 1" } }',
                             '{ time t { "0 0 1 1 1 1" } }'])

    def test_time_with_an_empty_list_item(self):
        """A comma without an item before it reset the field, so a "*" after it was taken as the whole field."""
        self.assert_refused(['{ time t { ",* * * * *" } }', '{ time t { "* * * * ,*" } }', '{ time t { "1,,2 * * * *" } }',
                             '{ time t { "1, * * * *" } }', '{ time t { "* * * * 1," } }'])

    def test_time_with_a_star_in_a_list(self):
        """A "*" after a value, a range start or a list item, or before another "*", was taken as the whole field."""
        self.assert_refused(['{ time t { "%s" } }' % entry for entry in ("1* * * * *", "1-* * * * *", "1,* * * * *", "** * * *")])

    def test_time_with_an_incomplete_field(self):
        """A range without an end, a missing field, or two values without a separator was taken."""
        self.assert_refused(['{ time t { "%s" } }' % entry for entry in (
            "1- * * * *", "* * * * 1-", "-5 * * * *", "1-2-3 * * * *", "* * * *", "0 0 1 1", "", " * * * *",
            "* * * * 1mon", "* * * * sun1")])

    def test_radius_attribute_without_a_dictionary(self):
        """No RADIUS dictionary is loaded: the lookup of a radius[] attribute read through a NULL dictionary."""
        self.assert_refused(["{ profile { script { if (radius[User-Name] == x) permit } } }",
                             "{ profile { script { set radius[User-Name] = x permit } } }"])
        stub = Stub(self.daemon)
        stub.set(users={"alice": {"password": "pw"}}, hosts={"127.0.0.6": "{ key = hostkey script { if (radius[x] == y) permit } }"})
        self.assertRejected(source="127.0.0.6", key="hostkey", msg="the daemon accepted the host")
        stub.set(users={"alice": {"password": "pw"}}, hosts={"127.0.0.6": "{ key = hostkey }"})
        self.assertEqual(self.connect(source="127.0.0.6", key="hostkey").pap("alice", "pw").status_name, "PASS")

    def test_empty_block_in_a_script(self):
        """An empty block is a statement that does nothing; before, the statement after it was written through NULL."""
        stub = Stub(self.daemon)
        for script, args in (("{} set priv-lvl = 15 permit", ["priv-lvl=15"]),
                             ("{ { } {} } set priv-lvl = 15 permit", ["priv-lvl=15"]),
                             # the statement after a block went to the first statement of the block, and replaced the others
                             ("{ set priv-lvl = 15 set idletime = 5 } permit", ["priv-lvl=15", "idletime=5"])):
            with self.subTest(script=script):
                stub.set(users={"alice": {"password": "pw", "profile": "{ profile { script { %s } } }" % script}})
                r = self.connect().author("alice", ["service=shell", "cmd="])
                self.assertEqual((r.status_name, sorted(r.args)), ("PASS_ADD", sorted(args)), r)
        stub.set(users={"alice": {"password": "pw"}}, hosts={"127.0.0.6": "{ key = hostkey script { {} permit } }"})
        self.assertEqual(self.connect(source="127.0.0.6", key="hostkey").pap("alice", "pw").status_name, "PASS")


PARSE_ERROR_MESSAGE = (r"\AAn error occurred while parsing your user profile\. Please ask your TACACS\+\n"
                       r"administrator to have a look at the TACACS\+ logs, providing the following\ninformation:\n\n"
                       r"        Device: 127\.0\.0\.1\n        User:   bob\n"
                       r"        Date:   \d{4}-\d\d-\d\d \d\d:\d\d:\d\d [+-]\d{4}\n\Z")


class ProfileParseError(DaemonTestCase):
    """A backend profile that does not parse: the client gets the default MAVIS_PARSE_ERROR message, the log its first line."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT + """
	password max-attempts = 3
	log result {
		destination = "$tmp/result.log"
		authentication format = "$${user} $${result} $${hint}"
	}
	authentication log = result
"""

    def setUp(self):
        super().setUp()
        Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": "{ nonsense }"}})

    def logged(self, offset):
        log = self.daemon.wait_log("result", " bob ", offset=offset)
        # after the time stamp
        self.assertEqual([line.split(" ", 3)[3] for line in log.splitlines()],
                         ["bob deny failed [%s]" % PARSE_ERROR_FIRST_LINE])

    def test_whole_message(self):
        offset = self.daemon.log_end("result")
        r = self.connect().pap("bob", "pw")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertRegex(r.server_msg, PARSE_ERROR_MESSAGE)
        self.logged(offset)

    def test_ascii_login(self):
        """The interactive login gets the message at once, not "Password incorrect." and a new password prompt."""
        offset = self.daemon.log_end("result")
        r = self.connect().ascii_login("bob", ["pw", "pw", "pw"])
        self.assertEqual(r.statuses, ["GETPASS", "FAIL"], r)
        self.assertRegex(r.server_msg, PARSE_ERROR_MESSAGE)
        self.logged(offset)


class ProfileParseErrorAfterInfo(DaemonTestCase):
    """With prefetch, the INFO or the AUTH answer does not parse: the client gets MAVIS_PARSE_ERROR."""

    CONFIG = Stub.module(childs=(1, 1)) + """
	user backend = mavis
	login backend = mavis prefetch chpass chalresp
	pap backend = mavis prefetch
	pap password mapping = login
	password max-attempts = 3
	password expiry warning = 86400
""" + PERMIT

    def ascii_login(self, passwords, stub, change):
        """An ASCII login of bob; change(stub) runs before the last password."""
        s = self.connect().session()
        r = s.start(user="bob", authen_type=tacacs.AUTHEN_TYPE_ASCII)
        for password in passwords[:-1]:
            self.assertEqual(r.status_name, "GETPASS", r)
            r = s.cont(password)
        self.assertEqual(r.status_name, "GETPASS", r)
        change(stub)
        r = s.cont(passwords[-1])
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertRegex(r.server_msg, PARSE_ERROR_MESSAGE)

    def test_info_answer(self):
        """The login ends before the password prompt, also before the password change dialog."""
        stub = Stub(self.daemon)
        stub.set(users={"bob": {"password": "pw", "profile": "{ nonsense }"}})
        before = len(stub.requests())
        r = self.connect().ascii_login("bob", ["", "pw"], data=["pw", "new", "new"])
        self.assertEqual(r.statuses, ["FAIL"], r)
        self.assertRegex(r.server_msg, PARSE_ERROR_MESSAGE)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()[before:]], [("INFO", "ACK")])

    def test_password_expiry_of_the_info_answer(self):
        """The password expiry message of the INFO answer does not replace the message."""
        stub = Stub(self.daemon)
        user = {"password": "pw", "expiry": int(time.time()) + 3600, "non_ack": {"member": '"ops",'}}
        stub.set(users={"bob": user})
        r = self.connect().pap("bob", "wrong")
        self.assertEqual(r.status_name, "FAIL", r)
        self.assertRegex(r.server_msg, PARSE_ERROR_MESSAGE)
        self.ascii_login(["wrong"], stub, lambda s: None)

    def test_same_wrong_password_again(self):
        """The check of a repeated wrong password does not replace the message with "Password incorrect."."""
        stub = Stub(self.daemon)
        stub.set(users={"bob": {"password": "pw"}})
        self.ascii_login(["wrong", "wrong"], stub, lambda s: s.set(users={"bob": {"password": "pw", "non_ack": {"member": '"ops",'}}}))

    def test_challenge_answer(self):
        """A CHAL answer that does not parse ends the login: no AUTH, and no password change after it."""
        stub = Stub(self.daemon)
        stub.set(users={"bob": {"password": "pw", "challenge": "otp 1", "mustchange": True, "non_ack": {"member": '"ops",'}}},
                 result={"bob:CHAL": "NAK"})
        before = len(stub.requests())
        r = self.connect().ascii_login("bob", ["pw", "pw"], data=["new", "new"])
        self.assertEqual(r.statuses, ["FAIL"], r)
        self.assertRegex(r.server_msg, PARSE_ERROR_MESSAGE)
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()[before:]], [("INFO", "ACK"), ("CHAL", "NAK")])


# COND_DEPTH_MAX in mavis/mavis.h: the condition parsers recurse at most this many levels
COND_DEPTH_MAX = 4096

# conditions without an outer bracket: sym_normalize_cond_start() leaves them to the recursive parser as they are
DEEP_CONDITIONS = ("!" * (COND_DEPTH_MAX + 1) + "user == bob", "!" * 30000 + "user == bob", "!" * 50000 + "user == bob",
                   "!(" * 15000 + "user == bob" + ")" * 15000, "!" + "(" * 30000 + "user == bob" + ")" * 30000,
                   "!(user == alice || " * 3000 + "user == bob" + ")" * 3000,
                   "!(user == alice && !(" * 2000 + "user == bob" + "))" * 2000)


class ScriptConditionParser(DaemonTestCase):
    """The parser of a script condition has the restrictions and the parse error handling of the profile parser."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT

    def author(self, user):
        return self.connect().author(user, ["service=shell", "cmd="])

    def test_no_include_in_a_backend_condition(self):
        """The condition does not read the file: "include" is not a condition, the profile is invalid."""
        path = self.scratch_file("condition", "user == bob\n")
        script = 'if (include = "%s") { set priv-lvl = 15 permit } set priv-lvl = 1 permit' % path
        Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": "{ profile { script { %s } } }" % script}})
        r = self.author("bob")
        self.assertEqual((r.status_name, r.args), ("FAIL", []), r)

    def test_parse_error_in_a_backend_condition(self):
        """The profile is invalid; the worker keeps its connections and answers the next request."""
        workers = self.daemon.workers()
        for condition in ("nonsense", "acl == missing", 'include = "/nonexistent"', 'user == "%s"' % ("x" * 41000)):
            with self.subTest(condition=condition[:30]):
                script = "if (%s) { permit } permit" % condition
                Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": "{ profile { script { %s } } }" % script},
                                             "alice": {"password": "pw"}})
                with self.connect() as other:
                    self.assertEqual(self.author("bob").status_name, "FAIL")
                    self.assertEqual(other.pap("alice", "pw").status_name, "PASS")
                self.assertEqual(self.daemon.workers(), workers)

    def test_deep_backend_condition(self):
        """1000 levels of brackets or of negations work; a much deeper condition makes the profile invalid."""
        workers = self.daemon.workers()
        for condition, expected in (("(" * 1000 + "user == bob" + ")" * 1000, ("PASS_ADD", ["priv-lvl=15"])),
                                    ("!" * 1000 + "(user == bob)", ("PASS_ADD", ["priv-lvl=15"])),
                                    ("(" * 9000 + "user == bob" + ")" * 9000, ("FAIL", [])),
                                    ("!" * 10000 + "(user == bob)", ("FAIL", []))):
            with self.subTest(condition=condition[:12], length=len(condition)):
                script = "if (%s) { set priv-lvl = 15 permit } permit" % condition
                Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": "{ profile { script { %s } } }" % script}})
                r = self.author("bob")
                self.assertEqual((r.status_name, r.args), expected, r)
                self.assertEqual(self.daemon.workers(), workers)

    def test_deep_backend_condition_without_brackets(self):
        """A condition that starts with "!" has the same depth limit; before, the worker stopped (stack overflow)."""
        workers = self.daemon.workers()
        for condition, expected in ([("!" * COND_DEPTH_MAX + "user == bob", ("PASS_ADD", ["priv-lvl=15"]))]
                                    + [(condition, ("FAIL", [])) for condition in DEEP_CONDITIONS]):
            with self.subTest(condition=condition[:24], length=len(condition)):
                script = "if %s { set priv-lvl = 15 permit } permit" % condition
                Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": "{ profile { script { %s } } }" % script}})
                r = self.author("bob")
                self.assertEqual((r.status_name, r.args), expected, r)
                self.assertEqual(self.daemon.workers(), workers)

    def test_deep_configuration_condition(self):
        """In the configuration file, a too deep condition is a parse error; before, the parser stopped (stack overflow)."""
        rule = "\truleset {\n\t\trule { script { if %s { permit } } }\n\t}\n"
        module = Stub.module(script="\t\tscript in { if %s { set $$RESULT = NAK } }")
        for name, body in (("ruleset", BACKEND + rule), ("mavis module", module + BACKEND + PERMIT)):
            user = "$$USER ==" if name == "mavis module" else "user =="
            for condition in ["!" * 100000 + "user == bob"] + list(DEEP_CONDITIONS):
                with self.subTest(name=name, condition=condition[:24], length=len(condition)):
                    path = self.scratch_file("deep.cfg", config.render(body=body % condition.replace("user ==", user)))
                    code, out = parse_only(path)
                    self.assertEqual(code, 78, out[-2000:])
                    self.assertIn("Condition nested too deeply.", out)
            with self.subTest(name=name, condition="at the limit"):
                path = self.scratch_file("deep.cfg", config.render(body=body % ("!" * COND_DEPTH_MAX + user + " bob")))
                code, out = parse_only(path)
                self.assertEqual(code, 0, out[-2000:])

    def test_configuration_condition(self):
        """In the configuration file, a condition can include a file and replaces ${VAR}."""
        path = self.scratch_file("condition", "user == carol\n")
        script = 'if (include = "%s") { profile = p15 permit } if (user == "$${TACTEST_COND_USER}") { profile = p7 permit }' % path
        with mock.patch.dict(os.environ, {"TACTEST_COND_USER": "dave"}):
            d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + """
	profile p15 { script { set priv-lvl = 15 permit } }
	profile p7 { script { set priv-lvl = 7 permit } }
	profile p1 { script { set priv-lvl = 1 permit } }
	ruleset {
		rule { script { %s profile = p1 permit } }
	}
""" % script)
        Stub(d).set(users={user: {"password": "pw"} for user in ("carol", "dave", "erin")})
        for user, level in (("carol", 15), ("dave", 7), ("erin", 1)):
            with self.subTest(user=user):
                r = self.connect(daemon=d).author(user, ["service=shell", "cmd="])
                self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=%d" % level]), r)


# NEST_DEPTH_MAX in mavis/mavis.h: script blocks (and nets of tac_plus-ng) nest at most this many levels
NEST_DEPTH_MAX = 4096

# (conditions in a list, place of the one that matches): at the edges of the room of a list as it grows
LIST_PLACES = [(n, place) for n in (8, 9, 16, 17, 33, 1000) for place in sorted({0, 7, 8, n // 2, n - 1}) if place < n]

# a script with n levels of blocks or if/else statements; "if (...) { }" is two levels
NESTED_SCRIPTS = {
    "blocks": lambda n: "{ " * n + "set priv-lvl = 15 permit" + " }" * n,
    "if": lambda n: "if (user == bob) " * n + "set priv-lvl = 15 permit",
    "if with block": lambda n: ("if (user == bob) { " * (n // 2) + "{ " * (n % 2) + "set priv-lvl = 15 permit"
                                + " }" * (n % 2) + " }" * (n // 2)),
    "else": lambda n: "if (user == alice) deny else " * n + "set priv-lvl = 15 permit",
}


def nested_nets(n):
    return "".join("net n%d { address = 10.0.0.0/8 " % i for i in range(n)) + "}" * n


def chained_nets(n):
    """n nets, each one the parent of the next: n levels."""
    return "net n0 { address = 10.0.0.0/8 } " + "".join("net n%d { parent = n%d } " % (i, i - 1) for i in range(1, n))


def mixed_nets(n):
    """A chain of n - 1 nets, then a net with "parent =" to its end after a nested net: n levels for the parent =."""
    return chained_nets(n - 1) + "net outer { net inner { } parent = n%d }" % (n - 2)


@unittest.skipUnless(LINUX, "processes are found through /proc")
class ScriptNesting(DaemonTestCase):
    """The parsers of scripts and nets recurse once per level and stop at NEST_DEPTH_MAX levels.

    Before, a back-end profile with very deeply nested blocks or nets stopped the worker (stack overflow).
    """

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT

    def author(self, profile):
        """A profile of 1 to 3 MB takes up to 2 s of CPU time in an ASan build: under load, the reply takes longer."""
        Stub(self.daemon).set(users={"bob": {"password": "pw", "profile": profile}, "alice": {"password": "pw"}})
        with self.connect() as other:
            with cpu_bound_connection(self.daemon) as c:
                r = c.author("bob", ["service=shell", "cmd="])
            self.assertEqual(other.pap("alice", "pw").status_name, "PASS")
        return r.status_name, r.args

    def test_nested_backend_script(self):
        """At the limit, the script works; one level more and 100000 levels make the profile invalid."""
        workers = self.daemon.workers()
        for name, script in NESTED_SCRIPTS.items():
            for n, expected in ((NEST_DEPTH_MAX, ("PASS_ADD", ["priv-lvl=15"])), (NEST_DEPTH_MAX + 1, ("FAIL", [])),
                                (100000, ("FAIL", []))):
                with self.subTest(name=name, levels=n):
                    self.assertEqual(self.author("{ profile { script { %s } } }" % script(n)), expected)
                    self.assertEqual(self.daemon.workers(), workers)

    def test_deepest_condition_in_the_deepest_block(self):
        """The limits of blocks and of conditions together fit on the stack."""
        condition = "!" * COND_DEPTH_MAX + "user == bob"
        script = "if (user == bob) { " * (NEST_DEPTH_MAX // 2 - 1) + "if %s { set priv-lvl = 15 permit }" % condition
        self.assertEqual(self.author("{ profile { script { %s } } }" % (script + " }" * (NEST_DEPTH_MAX // 2 - 1))),
                         ("PASS_ADD", ["priv-lvl=15"]))

    def test_long_backend_script(self):
        """A list of statements is no nesting: 100000 statements work. Before, the worker stopped."""
        workers = self.daemon.workers()
        for statement in ("context = x", "{ context = x }"):
            with self.subTest(statement=statement):
                script = (statement + " ") * 100000 + "set priv-lvl = 15 permit"
                self.assertEqual(self.author("{ profile { script { %s } } }" % script), ("PASS_ADD", ["priv-lvl=15"]))
                self.assertEqual(self.daemon.workers(), workers)

    def test_many_backend_conditions(self):
        """Conditions take CPU time in proportion to their number, below the budget of the connection.

        Before, each condition in brackets freed a node with mem_free(), and each list of more than 8 conditions grew
        with mem_realloc(). Each of them searched all the memory of the profile: 100000 conditions in brackets took
        about 30 s of CPU time in a gcc build, 40000 lists of 9 conditions about 10 s.
        """
        nine = "(" + " || ".join(["user == u%d"] * 9) + ")"
        for condition, n in (("(user == u%d)", 100000), ("(user == u%d && user == x)", 100000), ("!(user != u%d)", 100000),
                             (nine, 40000)):
            with self.subTest(condition=condition):
                script = "".join(("if %s deny " % condition) % ((i,) * condition.count("%d")) for i in range(n))
                profile = "{ profile { script { %s set priv-lvl = 15 permit } } }" % script
                self.assertEqual(self.author(profile), ("PASS_ADD", ["priv-lvl=15"]))

    def test_long_backend_condition_list(self):
        """Each condition of a long list stays in it as the list grows: a match at each place of the list counts."""
        for n, place in LIST_PLACES:
            with self.subTest(conditions=n, place=place):
                condition = " || ".join("user == bob" if i == place else "user == u%d" % i for i in range(n))
                profile = "{ profile { script { if (%s) { set priv-lvl = 15 permit } deny } } }" % condition
                self.assertEqual(self.author(profile), ("PASS_ADD", ["priv-lvl=15"]))

    def test_nested_backend_nets(self):
        """At the limit, the nets work; one level more and 300000 levels make the profile invalid.

        Before, 300000 nets in a chain of "parent =" stopped the worker after minutes.
        """
        workers = self.daemon.workers()
        for nets in (nested_nets, chained_nets, mixed_nets):
            for n, expected in ((NEST_DEPTH_MAX, ("PASS_ADD", ["priv-lvl=15"])), (NEST_DEPTH_MAX + 1, ("FAIL", [])),
                                (300000, ("FAIL", []))):
                with self.subTest(nets=nets.__name__, levels=n):
                    profile = "{ %s profile { script { set priv-lvl = 15 permit } } }" % nets(n)
                    self.assertEqual(self.author(profile), expected)
                    self.assertEqual(self.daemon.workers(), workers)

    def test_nested_configuration(self):
        """In the configuration file, too deep nesting is a parse error; a long list of statements is not."""
        rule = "\truleset {\n\t\trule { script { %s permit } }\n\t}\n"
        acl = "\tacl deep { %s }\n" + PERMIT
        cases = [("ruleset %s" % name, rule % script(n), n) for name, script in NESTED_SCRIPTS.items()
                 for n in (NEST_DEPTH_MAX, NEST_DEPTH_MAX + 1, 100000)]
        cases += [("acl", acl % NESTED_SCRIPTS["blocks"](n), n) for n in (NEST_DEPTH_MAX, NEST_DEPTH_MAX + 1, 100000)]
        cases += [("net", nets(n) + PERMIT, n) for nets in (nested_nets, chained_nets, mixed_nets)
                  for n in (NEST_DEPTH_MAX, NEST_DEPTH_MAX + 1, 100000)]
        cases.append(("long ruleset", rule % ("context = x " * 100000), 1))
        for name, body, n in cases:
            with self.subTest(name=name, levels=n):
                code, out = parse_only(self.scratch_file("deep.cfg", config.render(body=BACKEND + body)))
                if n <= NEST_DEPTH_MAX:
                    self.assertEqual(code, 0, out[-2000:])
                else:
                    self.assertEqual(code, 78, out[-2000:])
                    self.assertIn("Nets nested too deeply." if name == "net" else "Script blocks nested too deeply.", out)


# a module script with n levels of blocks or if/else statements, as NESTED_SCRIPTS
NESTED_MODULE_SCRIPTS = {
    "blocks": lambda n: "{ " * n + "set $$CUSTOM_0 = deep" + " }" * n,
    "if": lambda n: "if ($$USER == alice) " * n + "set $$CUSTOM_0 = deep",
    "if with block": lambda n: ("if ($$USER == alice) { " * (n // 2) + "{ " * (n % 2) + "set $$CUSTOM_0 = deep"
                                + " }" * (n % 2) + " }" * (n // 2)),
    "else": lambda n: "if ($$USER == bob) skip else " * n + "set $$CUSTOM_0 = deep",
}


@unittest.skipUnless(LINUX, "processes are found through /proc")
class ModuleScriptLists(DaemonTestCase):
    """The parser of a module script reads lists of statements in a loop, and blocks nest at most NEST_DEPTH_MAX levels.

    Before, mavis_script_parse_r() called itself once for each statement and each level: 200000 statements or
    300000 levels stopped "tac_plus-ng -P" (SIGSEGV). After a block, it set the next statement of the first statement
    of the block, so the other statements of the block were lost. After an empty block, it stopped (SIGSEGV).
    """

    CONFIG = None

    def parse(self, script):
        body = Stub.module(script="\t\tscript in { %s }" % script) + BACKEND + PERMIT
        return parse_only(self.scratch_file("module.cfg", config.render(body=body)))

    def custom(self, script, user="alice"):
        """The CUSTOM_0 to CUSTOM_3 that the stub gets after the script in, for a PAP login."""
        d = self.start_daemon(Stub.module(childs=(1, 1), script="\t\tscript in { %s }" % script) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={user: {"password": "pw"}})
        with cpu_bound_connection(d) as c:
            self.assertEqual(c.pap(user, "pw").status_name, "PASS")
        return stub.requests(type="AUTH")[-1]["custom"]

    def test_nested_script(self):
        """At the limit, the script parses; one level more and 300000 levels are a parse error."""
        for name, script in NESTED_MODULE_SCRIPTS.items():
            for n in (NEST_DEPTH_MAX, NEST_DEPTH_MAX + 1, 300000):
                with self.subTest(name=name, levels=n):
                    code, out = self.parse(script(n))
                    if n <= NEST_DEPTH_MAX:
                        self.assertEqual(code, 0, out[-2000:])
                    else:
                        self.assertEqual(code, 78, out[-2000:])
                        self.assertIn("Script blocks nested too deeply.", out)

    def test_long_script_and_empty_blocks_parse(self):
        for script in ("set $$CUSTOM_0 = x " * 200000, "{ } set $$CUSTOM_0 = x", "{ { } } { } set $$CUSTOM_0 = x",
                       "if ($$USER == alice) { } else { } set $$CUSTOM_0 = x", "{ }"):
            with self.subTest(script=script[:40]):
                code, out = self.parse(script)
                self.assertEqual(code, 0, out[-2000:])

    def test_statements_after_a_block_run(self):
        script = "{ set $$CUSTOM_0 = a set $$CUSTOM_1 = b } set $$CUSTOM_2 = c { { set $$CUSTOM_3 = d } }"
        self.assertEqual(self.custom(script), ["a", "b", "c", "d"])

    def test_statements_after_an_empty_block_run(self):
        self.assertEqual(self.custom("{ } set $$CUSTOM_0 = a { { } } set $$CUSTOM_1 = b"), ["a", "b", None, None])

    def test_statements_in_the_script_out_after_a_block_run(self):
        """The stub refuses the login; the script out sets the message that the client gets."""
        script = "\t\tscript out { { set $$USER_RESPONSE = one set $$USER_RESPONSE = two } eval $$USER == x }"
        d = self.start_daemon(Stub.module(childs=(1, 1), script=script) + BACKEND + PERMIT)
        Stub(d).set(users={"alice": {"password": "pw"}}, result={"*": "NAK"}, message="stub")
        with d.connect() as c:
            r = c.pap("alice", "pw")
        self.assertEqual((r.status_name, r.server_msg.strip()), ("FAIL", "two"), r)

    @with_syslog
    def test_long_script_runs_and_is_freed(self, log):
        """600000 statements run at a login, and the worker frees them when it exits."""
        # "retire limit = 1": the worker exits when its first user ends; a long "cleanup interval" keeps it until then
        script = "\t\tscript in { %s }" % ("set $$CUSTOM_0 = x " * 599999 + "set $$CUSTOM_1 = last")
        top = "\tcleanup interval = 60\n\tretire limit = 1\n"
        d = self.start_daemon(top + Stub.module(childs=(1, 1), script=script) + BACKEND + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}})
        with cpu_bound_connection(d) as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
            ((worker, start),) = d.workers().items()
            d.baseline.forget(worker)
            d.baseline.forget_mavis_children()
        # the hang probe of the cleanup starts a new worker, which reads the file again: without the long script, it is fast
        d.body = top + Stub.module(childs=(1, 1)) + BACKEND + PERMIT
        d.write_config()
        self.assertEqual(stub.requests(type="AUTH")[-1]["custom"], ["x", "last", None, None])
        # the SIGSEGV handler of the worker cannot run when the stack is full: only spawnd sees the signal
        end = b"child (pid %d) terminated " % worker
        deadline = time.monotonic() + 30
        while not any(end in m for m in log.messages) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertIn(end + b"normally", b"".join(m for m in log.messages if end in m))

    def test_long_condition_list(self):
        """Each condition of a long list stays in it as the list grows: a match at each place of the list counts."""
        for n, place in LIST_PLACES:
            with self.subTest(conditions=n, place=place):
                condition = " || ".join("$$USER == alice" if i == place else "$$USER == u%d" % i for i in range(n))
                self.assertEqual(self.custom("if (%s) set $$CUSTOM_0 = found" % condition)[0], "found")

    def test_deepest_condition_in_the_deepest_block(self):
        """The limits of blocks and of conditions together fit on the stack."""
        condition = "! " * COND_DEPTH_MAX + "$$USER == alice"
        script = "if ($$USER == alice) " * (NEST_DEPTH_MAX - 1) + "if %s set $$CUSTOM_0 = deep" % condition
        self.assertEqual(self.custom(script)[0], "deep")


@unittest.skipUnless(LINUX, "processes are found through /proc")
class ModuleScriptAtExit(DaemonTestCase):
    """A worker that exits frees the script of its MAVIS module, with each type of condition.

    Before, the worker stopped (SIGSEGV) when it freed a condition with "!", "&&" or "||" of an "eval".
    """

    CONFIG = None

    def retire(self, **kw):
        """A worker with each type of condition in an "eval" and in an "if" of a module script retires and exits."""
        conditions = ["$$USER != x", "($$USER == x && $$PASSWORD == y)", '($$USER == x || !($$USER =~ "y"))',
                      "($$USER == $$PASSWORD)", "($$USER == $$NOSUCHATTRIBUTE)", "(defined($$USER))", "(undef($$USER))",
                      "(" + " || ".join("$$USER == u%d" % i for i in range(17)) + ")"]
        if "pcre2" in features():
            conditions.append("($$USER =~ /z/)")
        script = "\n".join("\t\tscript in { eval %s }\n\t\tscript in { if %s { continue } }" % (c, c) for c in conditions)
        # "retire limit = 1": the worker exits when its first user ends; a long "cleanup interval" keeps it until then
        d = self.start_daemon("\tcleanup interval = 60\n\tretire limit = 1\n" + Stub.module(script=script) + PERMIT, **kw)
        c = self.connect(daemon=d)
        self.assertEqual(c.pap("tactest-generation-%d" % d.generation, "tactest").status_name, "PASS")
        ((worker, start),) = d.workers().items()
        if d.baseline:  # None for check=False
            d.baseline.forget(worker)
            d.baseline.forget_mavis_children()
        c.close()
        deadline = time.monotonic() + 10
        while daemon_alive(worker, start) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertFalse(daemon_alive(worker, start), "the retired worker did not exit")
        return d, worker

    def test_retired_worker_exits(self):
        d, _ = self.retire()
        self.assertEqual(d.baseline.marker() + d.baseline.sanitizer(), [])

    @unittest.skipUnless("address" in sanitizers("tac_plus-ng"), "LeakSanitizer needs an AddressSanitizer build")
    def test_conditions_freed(self):
        """No condition of the script stays allocated: the condition of an "if" and the regex_t of "=~" too."""
        with mock.patch.dict(os.environ, {"ASAN_OPTIONS": "detect_leaks=1:fast_unwind_on_malloc=0"}):
            d, worker = self.retire(check=False)
        report = ""
        for path in glob.glob(os.path.join(glob.escape(d.tmp), "*san.%d" % worker)):
            with open(path) as f:
                report += f.read()
        # the configuration pools always leak: a complete, symbolized report has them
        for text in ("ERROR: LeakSanitizer", " in main ", "SUMMARY: AddressSanitizer"):
            self.assertIn(text, report)
        self.assertEqual([b for b in re.split(r"\n(?=(?:Direct|Indirect) leak)", report) if " in mavis_cond_" in b], [])


class ChallengeResponse(DaemonTestCase):
    """"login backend = mavis chalresp": the backend sends a challenge, the user answers it."""

    CONFIG = None

    def start(self, policy=""):
        script = self.scratch_file("backend.py", CHALRESP_BACKEND)
        return self.start_daemon("""
	mavis module = external {
		exec = "%s" "%s" "-u" "%s" "%s"
		childs min = 1
		childs max = 1
	}
	user backend = mavis
	login backend = mavis chalresp
""" % (sys.executable, sys.executable, script, os.path.join(prefix(), "lib", "mavis")) + policy + PERMIT)

    def prompt(self, policy="", user="otpuser", **kw):
        r = self.connect(daemon=self.start(policy)).ascii_login(user, "response99", **kw)
        self.assertTrue(r.ok, r)
        return r.prompts[-1]

    def test_right_response(self):
        self.assertTrue(self.connect(daemon=self.start()).ascii_login("otpuser", "response99").ok)

    def test_wrong_response_is_response_incorrect(self):
        """The RESPONSE_INCORRECT user message, as PASSWORD_INCORRECT for a password."""
        r = self.connect(daemon=self.start()).ascii_login("otpuser", "bad")
        self.assertEqual((r.status_name, r.server_msg), ("FAIL", "Response incorrect.\n"), r)

    def test_prompt_after_getuser(self):
        self.assertEqual(self.prompt(user_in_start=False), "otp-md5 99 tactest\nResponse: ")

    def test_prompt_without_banner(self):
        """The user is in START, so the GETPASS prompt is the first text the user sees."""
        self.assertEqual(self.prompt(), "\notp-md5 99 tactest\nResponse: ")

    def test_prompt_after_welcome_banner(self):
        """The line breaks around the challenge reach the client as line breaks, not as "\\012"."""
        self.assertEqual(self.prompt('\twelcome banner = "Welcome.\\n"\n'), "Welcome.\n\notp-md5 99 tactest\nResponse: ")

    def test_banner_escapes_the_user_name(self):
        """Only the challenge is unescaped: a control character in the user name from the client stays escaped."""
        prompt = self.prompt('\twelcome banner = "Hello $${user}.\\n"\n', user="otpuser\x07")
        self.assertEqual(prompt, "Hello otpuser\\007.\n\notp-md5 99 tactest\nResponse: ")


SHADOW = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_shadow.pl")


class MustChangeWithoutDialog(DaemonTestCase):
    """The backend answers OK with PASSWORD_MUSTCHANGE to a login that has no dialog for a new password.

    Only ASCII login and CHPASS can change a password. For PAP and CHAP
    the daemon set the MAVIS result to FAIL, but permitted the login
    anyway and cached the password. mavis_tacplus_shadow.pl sends
    PASSWORD_MUSTCHANGE for an expired password whatever the caller can do.
    """

    CONFIG = None
    MESSAGE = "Please change your password."

    def daemon_and_stub(self, policy=BACKEND, template=config.BASE):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + policy + PERMIT, template=template)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "mustchange": True}}, message=self.MESSAGE)
        return d, stub

    def test_pap_fails_and_caches_nothing(self):
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        d, stub = self.daemon_and_stub(template=template)
        for _ in range(2):
            with d.connect() as c:
                r = c.pap("alice", "pw")
            self.assertEqual((r.status_name, r.server_msg.strip()), ("FAIL", self.MESSAGE), r)
        # the second login was not answered from the cache
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("AUTH", "ACK")])

    def test_pap_fails_and_drops_the_cached_login_password(self):
        """An ASCII login cached the password before it expired; the next ASCII login must ask the backend again."""
        template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60")
        d, stub = self.daemon_and_stub(policy=BACKEND.replace("login backend = mavis", "login backend = mavis chpass"),
                                       template=template)
        stub.set(users={"alice": {"password": "pw"}})
        with d.connect() as c:
            self.assertEqual(c.ascii_login("alice", "pw").statuses, ["GETPASS", "PASS"])
        stub.set(users={"alice": {"password": "pw", "mustchange": True}}, message=self.MESSAGE)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        with d.connect() as c:
            r = c.ascii_login("alice", "pw", data=["new", "new"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "PASS"], r)
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "AUTH", "AUTH", "CHPW"])

    def test_chap_fails(self):
        d, stub = self.daemon_and_stub(policy=BACKEND + "\tchap backend = mavis\n")
        stub.set(users={"alice": {"password": "pw", "mustchange": True}}, result={"CHAP": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.chap("alice", "pw").status_name, "FAIL")
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", "CHAP"])

    def test_ascii_login_still_changes_the_password(self):
        d, stub = self.daemon_and_stub(policy=BACKEND.replace("login backend = mavis", "login backend = mavis chpass"))
        with d.connect() as c:
            r = c.ascii_login("alice", "pw", data=["new", "new"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "PASS"], r)
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "CHPW"])

    @unittest.skipUnless(shutil.which("perl"), "the backend is a Perl script")
    def test_expired_shadow_password(self):
        """lastchange 0 in the shadow file: the password has expired."""
        shadow = self.scratch_file("shadow", "alice:%s:0:0:99999:7:::\n" % crypt_hash("pw"))
        d = self.start_daemon("""
	mavis module = external {
		setenv SHADOWFILE = "%s"
		exec = "%s"
	}
""" % (shadow, SHADOW) + BACKEND.replace("login backend = mavis", "login backend = mavis chpass") + PERMIT)
        with d.connect() as c:
            r = c.pap("alice", "pw")
        self.assertEqual((r.status_name, r.server_msg.strip()), ("FAIL", self.MESSAGE), r)
        with d.connect() as c:
            r = c.ascii_login("alice", "pw", data=["new", "new"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "PASS"], r)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "new").status_name, "PASS")



CHAP_BACKEND = """
	mavis module = external {
		exec = "%s" "perl" "-I%s" "%s"
	}
	chap backend = mavis
	include = "%s"
	device radius-nas {
		address = 127.0.0.6
		key = tactest
		radius.key = radsecret
	}
	user alice { }
	user expired { valid until = 2001-01-01 }
""" % (shutil.which("perl"), os.path.join(SOURCE, "mavis", "perl"),
       os.path.join(SOURCE, "mavis", "perl", "mavis_tacplus-ng-demo-chap.pl"),
       os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg"))


@unittest.skipUnless(shutil.which("perl"), "the backend is a Perl script")
class ChapBackend(DaemonTestCase):
    """mavis_tacplus-ng-demo-chap.pl checks the CHAP response from the CHALLENGE attribute (password "demo")."""

    CONFIG = CHAP_BACKEND + PERMIT
    DENY_CONFIG = CHAP_BACKEND + "\truleset {\n\t\trule { script { deny } }\n\t}\n"
    UDP = True

    def test_backend_checks_the_response(self):
        for password, status in (("demo", "PASS"), ("wrong", "FAIL")):
            with self.subTest(password=password):
                self.assertEqual(self.connect().chap("alice", password).status_name, status)
        self.wait_log("authentication", "chap login succeeded")
        self.wait_log("authentication", "\tchap login failed\n")
        self.assertNotIn("no such user", self.daemon.read_log("authentication"))

    def test_expired_user_fails(self):
        self.assertEqual(self.connect().chap("expired", "demo").status_name, "FAIL")
        self.wait_log("authentication", "\texpired\ttty0\t127.0.0.1\tchap login failed (expired)")

    @needs_loopback_net
    def test_radius(self):
        for password, code in (("demo", "Access-Accept"), ("wrong", "Access-Reject")):
            with self.subTest(password=password):
                c = self.radius("radsecret", source="127.0.0.6")
                r = c.chap_request("alice", password, message_authenticator=True)
                self.assertEqual(r.code_name, code, r)

    def test_ruleset_applies(self):
        """The ruleset denies: the CHAP answer of the backend alone does not log in."""
        d = self.start_daemon(self.DENY_CONFIG)
        with d.connect() as c:
            self.assertEqual(c.chap("alice", "demo").status_name, "FAIL")
        d.wait_log("authentication", "\tchap login denied by ACL")

    @needs_loopback_net
    def test_radius_ruleset_applies(self):
        d = self.start_daemon(self.DENY_CONFIG, udp=True)
        with d.radius("radsecret", source="127.0.0.6") as c:
            self.assertEqual(c.chap_request("alice", "demo", message_authenticator=True).code_name, "Access-Reject")

    def test_no_challenge_fails_before_the_backend(self):
        """START data of the id and a 15-byte or 16-byte response: no challenge, no MAVIS query."""
        for length in (16, 17):
            with self.subTest(length=length):
                offset = self.daemon.log_end("authentication")
                r = self.connect().session().start(user="alice", data=bytes(length), authen_type=tacacs.AUTHEN_TYPE_CHAP,
                                                   service=tacacs.AUTHEN_SVC_PPP, version=tacacs.VERSION_ONE)
                self.assertEqual(r.status_name, "FAIL")
                self.daemon.wait_log("authentication", "chap login denied (invalid challenge length)", offset=offset)
        self.assertNotIn("Challenge/Response not set.", self.daemon.read_log("authentication"))



class UncachedReplyProfile(DaemonTestCase):
    """Without a cache period, the account dates of the final CHAP or MS-CHAP reply apply to the INFO user of the session."""

    CONFIG = None

    def login(self, method, reply_profile):
        tactype = {"chap": "CHAP", "mschap": "MSCH"}[method]
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == %s) { set $$TACPROFILE = "%s" }
        }
""" % (tactype, reply_profile))
        d = self.start_daemon(module + BACKEND + "\t%s backend = mavis prefetch\n" % {"chap": "chap", "mschap": "ms-chap"}[method]
                              + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "profile": "{ }"}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            status = getattr(c, method)("alice", "apw").status_name
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", tactype])
        return status

    def test_chap_reply_expiry_applies(self):
        self.assertEqual(self.login("chap", "{ valid until = 2001-01-01 }"), "FAIL")

    def test_chap_active_reply_passes(self):
        self.assertEqual(self.login("chap", "{ }"), "PASS")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_reply_expiry_applies(self):
        self.assertEqual(self.login("mschap", "{ valid until = 2001-01-01 }"), "FAIL")


class UncachedReplyAttributes(DaemonTestCase):
    """Without a cache period, a CHAP, MS-CHAP or MFA reply keeps the attributes of the answer that made the user."""

    CONFIG = None

    DENY_BLOCKED = """
	ruleset { rule { script { if (memberof == "cn=blocked,dc=example") { deny } permit } } }
"""

    def login(self, method, info_memberof, reply):
        """reply: the script out action for the final reply, for example "unset $$MEMBEROF"."""
        tactype = {"chap": "CHAP", "mschap": "MSCH"}[method]
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == %s) { %s }
        }
""" % (tactype, reply))
        backend = "\t%s backend = mavis prefetch\n" % {"chap": "chap", "mschap": "ms-chap"}[method]
        d = self.start_daemon(module + BACKEND + backend + self.DENY_BLOCKED)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "memberof": [info_memberof]}}, result={"MSCH": "ACK"})
        with d.connect() as c:
            status = getattr(c, method)("alice", "apw").status_name
        self.assertEqual([e["type"] for e in stub.requests()], ["INFO", tactype])
        return status

    def check(self, method):
        for info, reply, status in (("cn=blocked,dc=example", "unset $$MEMBEROF", "FAIL"),
                                    ("cn=blocked,dc=example", 'set $$MEMBEROF = "\\"cn=other,dc=example\\""', "FAIL"),
                                    ("cn=other,dc=example", "unset $$MEMBEROF", "PASS")):
            with self.subTest(info=info, reply=reply):
                self.assertEqual(self.login(method, info, reply), status)

    def test_chap_reply_keeps_the_info_memberof(self):
        self.check("chap")

    @unittest.skipUnless("crypto" in features(), "MS-CHAP needs a build with WITH_CRYPTO")
    def test_mschap_reply_keeps_the_info_memberof(self):
        self.check("mschap")

    def test_mfa_reply_keeps_the_memberof_of_the_auth_answer(self):
        module = Stub.module(childs=(1, 1), script="""
        script out {
            if ($$TACTYPE == MFA) { unset $$MEMBEROF }
        }
""")
        log = 'log memberof { destination = "$tmp/memberof.log" authentication format = "$${user} memberof=[$${memberof}]" }\n'
        d = self.start_daemon(module + BACKEND + "\tmavis mfa = yes\n" + log + "\tauthentication log = memberof\n" + PERMIT)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw", "memberof": ["cn=staff,dc=example"]}}, result={"MFA": "ACK"})
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "apw").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests()], ["AUTH", "MFA"])
        line = d.wait_log("memberof", "alice memberof=").splitlines()[-1]
        self.assertTrue(line.endswith(' alice memberof=["cn=staff,dc=example"]'), line)

@unittest.skipUnless(shutil.which("perl"), "the backend is a Perl script")
class ShadowPasswordSalt(DaemonTestCase):
    """The salt of a changed password in mavis_tacplus_shadow.pl comes from /dev/urandom, not from Perl's rand().

    rand() is drand48() with a 32-bit seed: from a few salts in a shadow
    file the next ones follow. To show where the salt comes from, the
    backend runs with rand() seeded to the same value twice (PERL5OPT);
    with rand() both password changes get the same salt.
    """

    CONFIG = None

    def changed_hash(self, seed_dir, name):
        shadow = self.scratch_file(name, "alice:%s:0:0:99999:7:::\n" % crypt_hash("pw"))
        d = self.start_daemon("""
	mavis module = external {
		setenv SHADOWFILE = "%s"
		setenv PERL5OPT = "-I%s -MFixedSeed"
		exec = "%s"
	}
""" % (shadow, seed_dir, SHADOW) + BACKEND.replace("login backend = mavis", "login backend = mavis chpass") + PERMIT)
        with d.connect() as c:
            r = c.ascii_login("alice", "pw", data=["new", "new"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "PASS"], r)
        with open(shadow) as f:
            return f.read().split(":")[1]

    def test_salt_does_not_come_from_rand(self):
        seed_dir = os.path.dirname(self.scratch_file("FixedSeed.pm", "package FixedSeed;\nsrand(1);\n1;\n"))
        first, second = self.changed_hash(seed_dir, "shadow1"), self.changed_hash(seed_dir, "shadow2")
        salts = [re.match(r"\$(?:1\$([^$]+)\$|2b\$10\$(.{22}))", h) for h in (first, second)]    # MD5, or bcrypt
        self.assertTrue(all(salts), (first, second))
        self.assertNotEqual(salts[0].groups(), salts[1].groups(), "the same salt twice: it comes from rand()")

class ProfileConflict(DaemonTestCase):
    """The backend authenticates the user, but the profile it sends sets a password that is not "mavis".

    The daemon logged the conflict and set S_deny, but then permitted the
    login anyway.
    """

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT

    def test_profile_with_its_own_password_fails(self):
        Stub(self.daemon).set(users={"alice": {"password": "pw", "profile": "{ password pap = clear other }"}})
        self.assertEqual(self.connect().pap("alice", "pw").status_name, "FAIL")
        self.wait_log("authentication", "pap login failed")

    def test_cached_profile_password_does_not_log_in(self):
        """With a cache timeout, the refused user was cached with the clear text password of its profile."""
        d = self.start_daemon(self.CONFIG, template=config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = 60"))
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "profile": "{ password pap = clear other }"}})
        for password in ("pw", "other"):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.pap("alice", password).status_name, "FAIL")
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("AUTH", "ACK"), ("AUTH", "NAK")])

    def test_profile_password_does_not_log_in_in_the_same_session(self):
        """The refused user stayed in the session, so the next attempt checked the password of its profile."""
        for timeout in (0, 60):
            template = config.BASE.replace("mavis cache timeout = 0", "mavis cache timeout = %d" % timeout)
            d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + "\tpassword max-attempts = 3\n" + PERMIT,
                                  template=template)
            stub = Stub(d)
            stub.set(users={"alice": {"password": "pw", "profile": "{ password login = clear other }"}})
            with self.subTest(timeout=timeout), d.connect() as c:
                r = c.ascii_login("alice", ["pw", "other", "other"])
                self.assertEqual(r.statuses, ["GETPASS", "GETPASS", "GETPASS", "FAIL"], r)
                # each attempt goes to the backend
                self.assertEqual([e["result"] for e in stub.requests(type="AUTH")], ["ACK", "NAK", "NAK"])


class UserProfileWithSubProfile(DaemonTestCase):
    """A MAVIS user profile cannot define a profile: it would go into the profiles of the realm."""

    CONFIG = Stub.module(childs=(1, 1)) + BACKEND + PERMIT

    def test_sub_profile_is_refused(self):
        d = self.start_daemon(self.CONFIG, debug=DEBUG_MAVIS)
        Stub(d).set(users={"alice": {"password": "pw", "profile": "{ profile { profile sub { } } }"}})
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        with open(d.stderr_path) as f:
            self.assertIn("User profiles may not contain sub profiles", f.read())


BANNER_HOST = "127.0.0.6"
BANNER_POLICY = """
	device mavis6 {
		address = %s
		mavis backend = yes
	}
	user alice {
		password pap = clear alicepw
	}
""" % BANNER_HOST
# each banner line of a host profile gets "${message}${umessage}" at its end
BANNER_PROFILE = "{ key = hostkey %s }" % " ".join(
    '%s banner = "%s"' % (kind, kind) for kind in ("welcome", "motd", "reject", "failed authentication") for _ in range(25))
DACL_POLICY = """
	include = "%s"
	device radius-nas {
		address = %s
		radius.key = %s
	}
""" % (os.path.join(SOURCE, "tac_plus-ng", "sample", "radius-dict.cfg"), DACL_NAS, DACL_SECRET)
DACL_DATA = "\n".join("permit ip host 10.0.0.%d any" % i for i in range(1, 65))
# name: (profile from the backend, RADIUS answer)
DACL_ANSWERS = {"dacl": ('{ prefix = "ip:inacl" data = "%s" }' % DACL_DATA, "Access-Accept"),
                "dacl-with-a-parse-error": ('{ prefix = "ip:inacl" data = "%s" bogus }' % DACL_DATA, "Access-Reject")}


def banner_host_logins(case, d, n):
    """n logins from BANNER_HOST: each one is a new context and a new MAVIS host answer."""
    for _ in range(n):
        with d.connect(source=BANNER_HOST, key="hostkey") as c:
            case.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")


def dacl_downloads(case, d, name, n):
    """n downloads of the DACL name over one RADIUS/TCP connection: each one is a MAVIS DACL answer."""
    event = b"aaa:event=acl-download"
    c = case.radius(DACL_SECRET, daemon=d, source=DACL_NAS, tcp=True)
    try:
        for _ in range(n):
            r = c.access_request("#ACSACL#%s-00000000" % name, "", message_authenticator=True,
                                 attributes=[(VENDOR_SPECIFIC, struct.pack("!IBB", CISCO_VENDOR, 1, len(event) + 2) + event)])
            case.assertEqual(r.code_name, DACL_ANSWERS[name][1], r)
    finally:
        c.close()


def worker_leaks(test, d, worker):
    """The LeakSanitizer reports of a worker, (pid, starttime), of a daemon started with detect_leaks=1, after it exits."""
    pid, start = worker
    os.kill(pid, signal.SIGTERM)
    deadline = time.monotonic() + 30
    while daemon_alive(pid, start) and time.monotonic() < deadline:
        time.sleep(0.1)
    test.assertFalse(daemon_alive(pid, start), "worker %d did not exit" % pid)
    report = ""
    for path in glob.glob(os.path.join(glob.escape(d.tmp), "*san.%d" % pid)):
        with open(path) as f:
            report += f.read()
    # the configuration pools always leak: a complete, symbolized report has them
    for text in ("ERROR: LeakSanitizer", " in main ", "SUMMARY: AddressSanitizer"):
        test.assertIn(text, report)
    return re.split(r"\n(?=(?:Direct|Indirect) leak)", report)


@unittest.skipUnless(LINUX and "address" in sanitizers("tac_plus-ng"), "LeakSanitizer needs an AddressSanitizer build on Linux")
class MavisAnswerFreed(DaemonTestCase):
    """mavis_switch() and mavis_dacl_switch() freed the MAVIS answer only when a user took it, mavis_ctx_switch() never."""

    CONFIG = None

    def start(self, policy, **kw):
        # the slow unwinder finds av_new() in the stack through the module
        with mock.patch.dict(os.environ, {"ASAN_OPTIONS": "detect_leaks=1:fast_unwind_on_malloc=0"}):
            return self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + policy + PERMIT, check=False, **kw)

    def worker(self, d):
        """The one worker, as (pid, starttime): leak_reports() checks that the same process ends."""
        (worker,) = d.workers().items()
        return worker

    def leak_reports(self, d, worker):
        """All LeakSanitizer reports of the worker, after the worker exits."""
        self.assertEqual(self.worker(d), worker)
        return worker_leaks(self, d, worker)

    def leaked_answers(self, d, worker, function="av_new"):
        """The LeakSanitizer reports of function (av_new()) of the worker, after it exits."""
        return [b for b in self.leak_reports(d, worker) if " in %s " % function in b]

    def test_refused_logins_free_the_answer(self):
        d = self.start("")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "mustchange": True}, "bob": {"password": "pw"}})
        worker = self.worker(d)
        for user, password in (("alice", "pw"), ("bob", "wrong"), ("nobody", "pw")):
            with self.subTest(user=user), d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, "FAIL")
        self.assertEqual([e["result"] for e in stub.requests(type="AUTH")], ["ACK", "NAK", "NOTFOUND"])
        self.assertEqual(self.leaked_answers(d, worker), [])

    def test_user_profile_is_freed_with_the_user(self):
        """The enable passwords and the script of a MAVIS user profile were outside the memory of the user."""
        d = self.start("")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "profile": "{ profile { enable 15 = clear enablepw script { if (user =~ '^ali') permit } } }"}})
        worker = self.worker(d)
        for _ in range(3):
            with d.connect() as c:
                self.assertEqual(c.enable("enablepw", user="alice").status_name, "PASS")
        self.assertEqual(self.leaked_answers(d, worker, "parse_profile_attr"), [])

    def test_refused_time_entries_free_their_table(self):
        """A "time" entry that does not parse refuses the profile; the time table of the user goes with the user."""
        d = self.start("")
        stub = Stub(d)
        worker = self.worker(d)
        for profile in ('{ time t { "* * * * * 1" } }', '{ time ok { "* * * * *" } time t { "* * * * *,1" } }'):
            stub.set(users={"alice": {"password": "pw", "profile": profile}})
            with self.subTest(profile=profile), d.connect() as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        self.assertEqual(self.leaked_answers(d, worker, "parse_user_attr"), [])

    def test_session_specific_users_are_freed(self):
        """Without a cache period, the session frees the users that MAVIS answers made for it."""
        d = self.start("")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "profile": "{ enable 15 = clear enablepw }"},
                        "bob": {"password": "pw", "profile": "{ enable 15 = login }"}})
        worker = self.worker(d)
        for _ in range(3):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
            with d.connect() as c:
                self.assertEqual(c.enable("enablepw", user="alice").status_name, "PASS")
            # one session with two users: the INFO answer, then the AUTH answer for the login password
            with d.connect() as c:
                self.assertEqual(c.enable("pw", user="bob").status_name, "PASS")
        self.assertEqual([e["type"] for e in stub.requests(user="bob")][:2], ["INFO", "AUTH"])
        self.assertEqual(self.leaked_answers(d, worker, "new_user"), [])

    def test_refused_fallback_only_user_is_freed(self):
        """A session-specific user with "fallback-only" outside the fallback period; the login drops it."""
        d = self.start("")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "profile": "{ fallback-only }"}})
        worker = self.worker(d)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "FAIL")
        self.assertEqual([e["result"] for e in stub.requests()], ["ACK"])
        self.assertEqual(self.leaked_answers(d, worker, "mavis_lookup_final"), [])

    def test_fallback_only_user_after_the_end_of_the_fallback_period(self):
        """The fallback period ends in the password change dialog; the denial report reads the inline profile of the user."""
        d = self.start('\tauthentication fallback = permit\n\tauthentication fallback file = "$tmp/backend-failure"\n')
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw", "mustchange": True,
                                  "profile": "{ fallback-only profile { script { permit } } }"}},
                 result={"bob:AUTH": "ERROR"})
        worker = self.worker(d)
        with d.connect() as c:
            c.pap("bob", "pw")
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="alice").status_name, "GETPASS")
            self.assertEqual(s.cont("pw").status_name, "GETDATA", "no password change dialog")
            self.assertEqual(s.cont("new").status_name, "GETDATA")
            # the fallback period (60 s) ends: the daemon reads the time of the last backend error from the file
            past = time.time() - 120
            os.utime(os.path.join(d.tmp, "backend-failure"), (past, past))
            self.assertEqual(s.cont("new").status_name, "FAIL")
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests()], [("bob", "ERROR"), ("alice", "ACK")])
        self.assertEqual(self.leaked_answers(d, worker, "new_user"), [])

    @needs_loopback_net
    def test_host_lookups_free_the_answer(self):
        d = self.start("""
	device mavis6 {
		address = 127.0.0.6
		mavis backend = yes
	}
	user alice {
		password pap = clear alicepw
	}
""")
        stub = Stub(d)
        stub.set(hosts={"127.0.0.6": "{ key = hostkey }"})
        worker = self.worker(d)
        for _ in range(3):
            with d.connect(source="127.0.0.6", key="hostkey") as c:
                self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        self.assertEqual([e["result"] for e in stub.requests(type="HOST")], ["ACK", "ACK", "ACK"])
        self.assertEqual(self.leaked_answers(d, worker), [])

    @needs_loopback_net
    def test_dacl_downloads_free_the_answer(self):
        d = self.start(DACL_POLICY)
        stub = Stub(d)
        stub.set(dacls={"demoacl": '{ data = "%s" }' % DACL_ACE})
        worker = self.worker(d)
        event = b"aaa:event=acl-download"
        # RADIUS/TCP: the context ends with the connection, a UDP context lives for at least 60 s
        c = self.radius(DACL_SECRET, daemon=d, source=DACL_NAS, tcp=True)
        for name in ("demoacl", "demoacl", "unknown"):
            r = c.access_request("#ACSACL#%s-00000000" % name, "", message_authenticator=True,
                                 attributes=[(VENDOR_SPECIFIC, struct.pack("!IBB", CISCO_VENDOR, 1, len(event) + 2) + event)])
            with self.subTest(name=name):
                self.assertEqual(r.code_name, "Access-Accept" if name == "demoacl" else "Access-Reject", r)
        c.close()
        self.assertEqual([e["result"] for e in stub.requests(type="DACL")], ["ACK", "ACK", "NOTFOUND"])
        self.assertEqual(self.leaked_answers(d, worker), [])

    def test_invalid_script_conditions_free_their_parser(self):
        """A parse error in a backend condition frees the condition parser before the profile is refused."""
        # at the parse error, the expansion of the alias in the condition parser has a token left
        d = self.start("\talias badcond { nonsense more }\n\talias bracecond { { permit } }\n", debug=DEBUG_MAVIS)
        stub = Stub(d)
        worker = self.worker(d)
        # the long string fails before the condition parser exists; bracecond fails in the condition text with a token left
        profiles = ["{ profile { script { if (%s) { permit } permit } } }" % condition
                    for condition in ("nonsense", 'include = "/nonexistent"', "badcond", "bracecond", 'user == "%s"' % ("x" * 41000))]
        # the error comes with the token after the ")", before the condition parser exists
        profiles.append('{ profile { script { if (user == bob) include = "/nonexistent" permit } } }')
        for profile in profiles:
            stub.set(users={"bob": {"password": "pw", "profile": profile}})
            with self.subTest(profile=profile[:40]), d.connect() as c:
                self.assertEqual(c.author("bob", ["service=shell", "cmd="]).status_name, "FAIL")
        # each profile came, and the parser read it
        self.assertEqual([e["result"] for e in stub.requests(type="INFO")], ["ACK"] * len(profiles))
        with open(d.stderr_path, errors="replace") as f:
            log = f.read()
        for text in ("Got '{' -- did you omit a ')' somewhere?", "'include' is not available in text from a backend"):
            self.assertIn(text, log)
        blocks = self.leak_reports(d, worker)
        self.assertEqual([b for b in blocks if " in sym_normalize_cond_start " in b], [])
        self.assertEqual([b for b in blocks if " in sym_get " in b and " in tac_script_cond_parse_r " in b], [])

    @needs_loopback_net
    def test_invalid_host_script_conditions_free_their_parser(self):
        """As above, for the script of a host profile: the alias expansion has a token left at the parse error."""
        d = self.start("""
	alias bracecond { { permit } }
	device mavis6 {
		address = 127.0.0.6
		mavis backend = yes
	}
""", debug=DEBUG_MAVIS)
        stub = Stub(d)
        stub.set(hosts={"127.0.0.6": "{ key = hostkey script { if (bracecond) permit } }"})
        worker = self.worker(d)
        for _ in range(2):
            self.assertRejected(daemon=d, source="127.0.0.6", key="hostkey", msg="the daemon accepted the host")
        # the profile came, and the parser read it
        self.assertEqual([e["result"] for e in stub.requests(type="HOST")], ["ACK", "ACK"])
        with open(d.stderr_path, errors="replace") as f:
            self.assertIn("Got '{' -- did you omit a ')' somewhere?", f.read())
        self.assertEqual([b for b in self.leak_reports(d, worker) if " in sym_normalize_cond_start " in b], [])

    @needs_loopback_net
    def test_host_banners_are_freed_with_the_host(self):
        d = self.start(BANNER_POLICY)
        Stub(d).set(hosts={BANNER_HOST: BANNER_PROFILE})
        worker = self.worker(d)
        banner_host_logins(self, d, 3)
        self.assertEqual(self.leaked_answers(d, worker, "fixup_banner"), [])

    @needs_loopback_net
    def test_dynamic_dacls_are_freed(self):
        """Without a cache period the session frees the DACL, with one the next answer for the name frees it."""
        for cache in (0, 60):
            for name in DACL_ANSWERS:
                with self.subTest(cache=cache, name=name):
                    d = self.start(DACL_POLICY + "\tmavis cache timeout = %d\n" % cache)
                    Stub(d).set(dacls={name: DACL_ANSWERS[name][0]})
                    worker = self.worker(d)
                    dacl_downloads(self, d, name, 3)
                    self.assertEqual(self.leaked_answers(d, worker, "add_dacl"), [])


def anonymous_bytes(pid):
    """The anonymous memory of a process, also the swapped part, from its page tables (Linux).

    Not VmRSS: VmRSS also counts the file pages of the program and its libraries, which the kernel can drop.
    """
    with open("/proc/%d/smaps_rollup" % pid) as f:
        fields = dict(line.split()[:2] for line in f if line.endswith(" kB\n"))
    return (int(fields["Anonymous:"]) + int(fields["Swap:"])) * 1024


@needs_loopback_net
@unittest.skipUnless(LINUX, "the memory of the worker is read from /proc")
class BackendAnswerMemory(DaemonTestCase):
    """The worker does not grow with each MAVIS host answer with banners and each MAVIS DACL answer.

    The appended banner end and each dynamic DACL had memory that nothing freed.
    After a warm-up, two equal batches of answers follow: a kept answer makes each batch grow,
    a step of the allocator comes in one batch only. Thus the smaller growth counts.
    """

    CONFIG = None
    WARMUP = 1000
    ROUNDS = 1000
    # each answer kept 2 KB (DACL) to 13 KB (BANNER_PROFILE): 2 MB or more in ROUNDS answers; without, 48 KB at most
    LIMIT = 512 * 1024

    def start(self, policy):
        # without the quarantine of AddressSanitizer, freed memory is used again at once
        with mock.patch.dict(os.environ, {"ASAN_OPTIONS": "quarantine_size_mb=0"}):
            return self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + policy + PERMIT)

    def assertBounded(self, d, tactype, answers, *args):
        """answers(self, d, *args, n) gives n MAVIS answers of tactype to the one worker of d."""
        (worker,) = d.workers().items()
        answers(self, d, *args, self.WARMUP)
        growth = []
        for _ in range(2):
            before = anonymous_bytes(worker[0])
            answers(self, d, *args, self.ROUNDS)
            growth.append(anonymous_bytes(worker[0]) - before)
        self.assertEqual(d.workers(), dict([worker]))
        results = [e["result"] for e in Stub(d).requests(type=tactype)]
        self.assertEqual(results, ["ACK"] * (self.WARMUP + 2 * self.ROUNDS))
        self.assertLess(min(growth), self.LIMIT, "the worker grew by %s bytes in %d answers" % (growth, self.ROUNDS))

    def test_host_answers_with_banners(self):
        d = self.start(BANNER_POLICY)
        Stub(d).set(hosts={BANNER_HOST: BANNER_PROFILE})
        self.assertBounded(d, "HOST", banner_host_logins)

    def test_dacl_answers(self):
        for cache in (0, 60):
            for name in DACL_ANSWERS:
                with self.subTest(cache=cache, name=name):
                    d = self.start(DACL_POLICY + "\tmavis cache timeout = %d\n" % cache)
                    Stub(d).set(dacls={name: DACL_ANSWERS[name][0]})
                    self.assertBounded(d, "DACL", dacl_downloads, name)


def crypt_hash(password):
    """MD5-crypt, or bcrypt where crypt(3) has no MD5 (OpenBSD)."""
    return crypto.crypt(password, "$1$tactest$", "$2b$04$tactesttactesttactestu")


# answers each request with OK, and also with attribute 56 (AV_A_ARRAYSIZE, one past the last attribute)
PAST_LAST_BACKEND = """
import sys
sys.path.insert(0, sys.argv[1])
import mavis as M

while True:
	d = M.Mavis()
	d.av_pairs[56] = "x"
	d.write(M.MAVIS_FINAL, M.AV_V_RESULT_OK, None)
"""


class AttributePastLast(DaemonTestCase):
    """An answer line with the attribute number 56: libmavis drops it and reads no attribute past the last."""

    CONFIG = None

    def test_login_passes(self):
        script = self.scratch_file("backend.py", PAST_LAST_BACKEND)
        d = self.start_daemon("""
	mavis module = external {
		exec = "%s" "%s" "-u" "%s" "%s"
		childs min = 1
		childs max = 1
	}
""" % (sys.executable, sys.executable, script, os.path.join(prefix(), "lib", "mavis")) + BACKEND + PERMIT)
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")


@unittest.skipUnless(os.path.exists(os.path.join(prefix(), "lib", "libmavis.so")), "no installed libmavis.so")
@unittest.skipIf(os.path.exists(os.path.join(prefix(), "lib", "libmavis.so")) and sanitizers("lib/libmavis.so"),
                 "a sanitizer build of libmavis.so needs the sanitizer runtime of the daemon; AttributePastLast runs there")
class AttributePastLastInLibrary(unittest.TestCase):
    """av_get() and av_char_to_array() of the installed libmavis.so with the attribute number 56.

    The app_cb pointer of struct av_ctx follows the attribute array, so an
    unchecked av_get(ac, 56) returns it.
    """

    def setUp(self):
        lib = self.lib = ctypes.CDLL(os.path.join(prefix(), "lib", "libmavis.so"))
        lib.av_new.restype = ctypes.c_void_p
        lib.av_new.argtypes = (ctypes.c_void_p, ctypes.c_void_p)
        lib.av_get.restype = ctypes.c_char_p
        lib.av_get.argtypes = (ctypes.c_void_p, ctypes.c_int)
        lib.av_char_to_array.argtypes = (ctypes.c_void_p, ctypes.c_char_p, ctypes.c_void_p)
        lib.av_free.argtypes = (ctypes.c_void_p,)
        self.cb = ctypes.create_string_buffer(b"a\rb")
        self.ac = lib.av_new(ctypes.addressof(self.cb), None)
        self.addCleanup(lib.av_free, self.ac)

    def test_av_get(self):
        self.assertIsNone(self.lib.av_get(self.ac, 56))

    def test_av_char_to_array(self):
        self.lib.av_char_to_array(self.ac, ctypes.create_string_buffer(b"56 x\n"), None)
        self.assertEqual(self.cb.value, b"a\rb")
        self.assertIsNone(self.lib.av_get(self.ac, 56))


class Children(DaemonTestCase):
    """MAVIS children that die or misbehave; one child, so the stub's request counter is the child's."""

    CONFIG = None
    POLICY = Stub.module(childs=(1, 1)) + BACKEND + PERMIT

    def daemon_and_stub(self, check=True, **state):
        d = self.start_daemon(self.POLICY, check=check)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}}, **state)
        return d, stub

    def test_child_exits_on_the_second_request(self):
        """The request a dying child took is sent to a new child."""
        d, stub = self.daemon_and_stub(exit=2)
        for _ in range(3):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        d.baseline.forget_mavis_children()     # the children exit on purpose
        children = [(e["n"], e["result"]) for e in stub.requests()]
        self.assertEqual(children, [(1, "ACK"), (2, "exit"), (1, "ACK"), (2, "exit"), (1, "ACK")])
        self.assertEqual(len({e["pid"] for e in stub.requests()}), 3)

    @unittest.skipUnless(LINUX, "CPU time from /proc")
    def test_issue197_no_busy_loop_after_a_child_quit(self):
        """#197: after a child of the external module quit, the worker kept polling its closed pipe at 100% CPU.

        The child quits after it answered its second request (a backend
        without a request loop quits after the first; the daemon handles a
        child that dies before its second request otherwise). It quits
        once the client has the answer: the answer of a child that exits
        right after writing it is occasionally lost, which is not what
        this test is about.
        """
        d, stub = self.daemon_and_stub(quit=2)
        (worker,) = d.workers()
        for _ in range(2):
            with d.connect() as c:
                self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        stub.release(2)
        child = stub.requests()[-1]["pid"]
        deadline = time.monotonic() + 5
        while daemon_alive(child) and time.monotonic() < deadline:
            time.sleep(0.05)
        self.assertFalse(daemon_alive(child), "the child didn't quit")
        d.baseline.forget_mavis_children()     # the children exit on purpose
        before = cpu_seconds(worker)
        time.sleep(2)
        self.assertLess(cpu_seconds(worker) - before, 0.5)

    def test_issue228_demo_backend_answers_once(self):
        """#228: mavis_tacplus_demo.py wrote a second answer after is_tacplus()/valid() had answered."""
        demo = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_demo.py")
        env = dict(os.environ, PYTHONPATH=os.path.dirname(demo))
        for request in ("0 TACPLUS\n4 demo\n49 AUTH\n=\n",        # no password: valid() answers
                        "0 FTP\n4 demo\n8 demo\n49 AUTH\n=\n",   # not TACACS+: is_tacplus() answers
                        "0 TACPLUS\n4 demo\n8 demo\n49 AUTH\n=\n"):
            with self.subTest(request=request):
                out = subprocess.run([sys.executable, demo], input=request.encode(), stdout=subprocess.PIPE,
                                     timeout=30, env=env).stdout.decode()
                self.assertEqual(len([line for line in out.splitlines() if line.startswith("=")]), 1, out)

    def test_issue145_cache_directory_not_writable(self):
        """#145: tacinfo_cache and tacauth_limit dereferenced NULL when they couldn't write to their directory."""
        for module in ("tacinfo_cache", "tacauth_limit"):
            with self.subTest(module=module):
                body = "\tmavis module = %s { directory = /proc/tactest-not-writable }\n" % module + self.POLICY
                d = self.start_daemon(body, name=module)
                Stub(d).set(users={"alice": {"password": "pw"}})
                with d.connect() as c:
                    self.assertEqual(c.pap("alice", "pw").status_name, "PASS")


# Answers every request of the external-mt protocol with ACK and the profile from argv[1].
MT_BACKEND = r"""
import os, struct, sys

def exact(n):
    buf = b""
    while len(buf) < n:
        part = os.read(0, n - len(buf))
        if not part:
            sys.exit(0)
        buf += part
    return buf

with open(sys.argv[1]) as f:
    profile = f.read()
while True:
    magic, length, _ = struct.unpack("!III", exact(12))
    av = dict(line.split(" ", 1) for line in exact(length).decode().split("\n") if line)
    av["6"], av["48"] = "ACK", profile
    out = ("".join("%s %s\n" % kv for kv in av.items()) + "\n").encode()
    out = struct.pack("!III", magic, len(out), 0) + out
    while out:
        out = out[os.write(1, out):]
"""


@unittest.skipUnless(os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so")),
                     "configure builds external-mt only if it finds pthread")
class MtBackend(DaemonTestCase):
    """The external-mt module, with a backend that speaks its protocol."""

    CONFIG = None

    def login_with_profile(self, text):
        backend, profile = self.scratch_file("backend.py", MT_BACKEND), self.scratch_file("profile", text)
        d = self.start_daemon("""
	mavis module = external-mt {
		exec = "%s" "%s" "-u" "%s" "%s"
	}
""" % (sys.executable, sys.executable, backend, profile) + BACKEND + """
	group admins { }
	profile admin {
		script { if (service == shell) { set priv-lvl = 15 permit } }
	}
	ruleset {
		rule admins {
			script { if (member == admins) { profile = admin permit } }
		}
	}
""")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        with d.connect() as c:
            r = c.author("alice", ["service=shell", "cmd="])
        self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=15"]))

    def test_login_uses_the_profile_of_the_backend(self):
        """The sanitizer builds catch the use of the freed serial of the request."""
        self.login_with_profile("{ member = admins }")

    def test_profile_above_the_limit_of_the_external_module(self):
        """external-mt can deliver a profile that the 66536 bytes reply buffer of external can't hold."""
        self.login_with_profile("{" + " " * 140000 + "member = admins }")

    def test_profile_larger_than_the_stack(self):
        """16 MB is above the stack limit of 8 MB set here; a stack buffer of that size killed the worker."""
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        limit = 8 * 1024 * 1024 if hard == resource.RLIM_INFINITY else min(8 * 1024 * 1024, hard)
        resource.setrlimit(resource.RLIMIT_STACK, (limit, hard))
        self.addCleanup(resource.setrlimit, resource.RLIMIT_STACK, (soft, hard))
        self.login_with_profile("{" + " " * 16000000 + "member = admins }")


BACKEND_TIMEOUT = 60
MAVIS_DOWN = 16              # mavis/mavis.h
# below the large replies; glibc gives a thread the stack limit of the process
BACKEND_STACK = 8 * 1024 * 1024


def limit_stack():
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    soft = BACKEND_STACK if hard == resource.RLIM_INFINITY else min(BACKEND_STACK, hard)
    resource.setrlimit(resource.RLIMIT_STACK, (soft, hard))


def read_framed(out):
    """Return the body and the result from the header."""
    header = out.read(12)
    if len(header) != 12:
        return b"", None
    _, length, result = struct.unpack("!III", header)
    return out.read(length), result


def read_legacy(out):
    """The legacy reply ends with the result line "=<result>"."""
    lines = []
    for line in iter(out.readline, b""):
        lines.append(line)
        if line.startswith(b"="):
            break
    return b"".join(lines)


def backend_built(name):
    """configure found the library of the backend: the installation has the backend, its -mt variant, or both.

    With only the backend, the -mt variant is missing because configure found no pthreads, and the test fails.
    """
    return any(os.path.exists(os.path.join(prefix(), "sbin", n)) for n in (name, name + "-mt"))


class MtWorker(unittest.TestCase):
    """The real -mt backends, through the external-mt protocol. They need no server: a worker thread writes the reply."""

    def exchange(self, name, body, args=(), env=None, legacy=False, result=None):
        """Send one request and return the reply. With legacy, the request has no header.

        With result, the result in the header of a framed reply must be that value.
        """
        path = os.path.join(prefix(), "sbin", name)
        self.assertTrue(os.path.exists(path), "configure found the library, but no pthreads")
        request = body + b"=\n" if legacy else struct.pack("!III", 0x4d610001, len(body), 0) + body
        with subprocess.Popen([path, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              env={**sanitizer_env(), **(env or {})}, preexec_fn=limit_stack) as p:
            # a hung backend fails the test, it does not block the run
            watchdog = threading.Timer(BACKEND_TIMEOUT, p.kill)
            watchdog.start()
            try:
                p.stdin.write(request)
                p.stdin.flush()
                reply, header_result = (read_legacy(p.stdout), None) if legacy else read_framed(p.stdout)
            finally:
                watchdog.cancel()
                p.kill()
        self.assertTrue(reply, "no reply, exit status %s" % p.returncode)
        if result is not None and not legacy:
            self.assertEqual(header_result, result)
        return reply

    def round_trip(self, name, size, args=(), env=None, legacy=False):
        """With legacy, the request has no header and the main thread answers."""
        value = b"x" * size
        # an existing user makes pammavis-mt start a thread, which writes the reply
        user = pwd.getpwuid(os.getuid()).pw_name.encode()
        body = b"4 " + user + b"\n8 pw\n21 serial\n49 AUTH\n32 " + value + b"\n"
        reply = self.exchange(name, body if legacy else body + b"\n", args, env, legacy)
        self.assertIn(b"21 serial\n", reply)
        self.assertTrue(value in reply, "the reply lost the value")
        self.assertFalse(re.search(rb"(?m)^17 \w+\(\): ", reply), "the main thread answered: no worker thread started")
        if legacy:
            self.assertRegex(reply, rb"\n=\d+\n\Z")
        return reply


@unittest.skipUnless(backend_built("pammavis"), "the build has no PAM backends")
class PamMtBackend(MtWorker):
    """pammavis-mt. No PAM service is necessary, the answer is a NAK."""

    def round_trip_pam(self, size, legacy=False):
        reply = self.round_trip("pammavis-mt", size, legacy=legacy)
        self.assertTrue(b"\n6 ACK\n" in reply or b"\n6 NAK\n" in reply, "no PAM result")

    def test_reply_above_the_default_thread_stack_of_musl(self):
        self.round_trip_pam(1000000)

    def test_reply_above_the_thread_stack(self):
        """The reply must not go on the stack of the worker thread, which has 8 MB."""
        self.round_trip_pam(16000000)

    def test_legacy_protocol(self):
        self.round_trip_pam(1000, legacy=True)

    def test_short_attributes_before_attribute_10(self):
        """av_array_to_char_len() took the digits of the attribute number from the length so far, not the number."""
        # no tactype: the main thread answers MAVIS_DOWN. A legacy request needs 12 bytes, the size of the header.
        body = b"4 u\n10 a\n21 s\n"
        for legacy, reply in ((False, body), (True, body + b"=16\n")):
            with self.subTest(legacy=legacy):
                self.assertEqual(self.exchange("pammavis-mt", body, legacy=legacy, result=MAVIS_DOWN), reply)


@unittest.skipUnless(os.path.exists(os.path.join(prefix(), "sbin", "ldapmavis-mt")), "the build has no LDAP backend")
class LdapMtBackend(MtWorker):
    """ldapmavis-mt without a server. The worker thread answers with the connection error."""

    def round_trip_ldap(self, size, legacy=False):
        self.round_trip("ldapmavis-mt", size, env={"LDAP_HOSTS": "ldap://127.0.0.1:1", "LDAP_BASE": "dc=example"},
                        legacy=legacy)

    def test_reply_above_the_default_thread_stack_of_musl(self):
        self.round_trip_ldap(1000000)

    def test_reply_above_the_thread_stack(self):
        self.round_trip_ldap(16000000)

    def test_legacy_protocol(self):
        self.round_trip_ldap(1000, legacy=True)


@unittest.skipUnless(backend_built("radmavis"), "the build has no RADIUS backend")
class RadiusMtBackend(MtWorker):
    """radmavis-mt without a server."""

    CONFIG = """
nas-identifier tactest
authserver 127.0.0.1:1:secret
acctserver 127.0.0.1:1:secret
dictionary /etc/radcli/dictionary
seqfile %s/seq
mapfile /dev/null
auth_order radius
login_tries 1
radius_timeout 1
radius_retries 1
serv-type udp
"""

    def round_trip_radius(self, size, legacy=False):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "radiusclient.conf")
            with open(path, "w") as f:
                f.write(self.CONFIG % tmp)
            self.round_trip("radmavis-mt", size, args=["-c", path], legacy=legacy)

    def test_reply_above_the_default_thread_stack_of_musl(self):
        self.round_trip_radius(1000000)

    def test_reply_above_the_thread_stack(self):
        self.round_trip_radius(16000000)

    def test_legacy_protocol(self):
        self.round_trip_radius(1000, legacy=True)


class ConfigurePthread(unittest.TestCase):
    """configure must find the same pthread support whatever the path of the temporary directory is."""

    def finds_pthread(self, name):
        source = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "configure")
        with tempfile.TemporaryDirectory() as top:
            tmp = os.path.join(top, name)
            os.mkdir(tmp)
            os.makedirs(os.path.join(top, "spawnd", "perl"))  # configure writes a file there
            shutil.copy(source, top)
            subprocess.run(["./configure"], cwd=top, env={**os.environ, "TMPDIR": tmp}, check=True,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            (makefile,) = glob.glob(os.path.join(top, "build", "Makefile.inc.*"))
            with open(makefile) as f:
                return "WITH_PTHREAD=1" in f.read()

    def test_tmpdir_with_special_characters(self):
        expected = self.finds_pthread("plain")
        if LINUX:
            self.assertTrue(expected, "configure found no pthread support, glibc and musl have it")
        for name in ("with space", "with'quote"):
            with self.subTest(name):
                self.assertEqual(self.finds_pthread(name), expected)



# Cisco type 6 values under the key "demo": "alicepw" and "naskey" (with a "\" that escape processing would drop)
TYPE6_ALICEPW = r"g^^PIBaDAZOHeG^fIU^eY_RUPZ`^]X"
TYPE6_NASKEY = r"KIXTPG^HRJ]FIdaO\IN]fRbFKaTAAB"
# "alicepw" again; in quotes with escape processing, its last "\" would escape the closing quote
TYPE6_ALICEPW_BACKSLASH = "MSdDeYGRL]eJ^CdYFR^IdeeiSRiIV\\"


# the startup message for a setenv value that has the form of a type 6 value but does not decrypt
WRONG_KEY = "the value has the form of a type 6 value, but it does not decrypt with the type6-key. The value is used as written."
NO_KEY = "the value has the form of a type 6 value, but no type6-key applies. The value is used as written."
# the messages of the start go to syslog, and with a debug mask also to stderr
DEBUG_MAVIS = 1 << 19


def startup_messages(d):
    with open(d.stderr_path) as f:
        return f.read()


@unittest.skipUnless("openssl" in features(), "type 6 needs a build with OpenSSL")
class SetenvType6(DaemonTestCase):
    """"setenv" of the external module: the realm's final type6-key decrypts the value when the module starts.

    A value that does not decrypt goes to the child as written, with the normal escape processing.
    If it has the form of a type 6 value, the start logs a warning with its file and line.
    """

    CONFIG = None

    def module(self, value, plain=None):
        setenv = {"TACTEST_SECRET": "'%s'" % value}
        if plain is not None:
            setenv["TACTEST_PLAIN"] = "'%s'" % plain
        return Stub.module(childs=(1, 1), setenv=setenv) + BACKEND + PERMIT

    def child_env(self, d, listener=None):
        stub = Stub(d)
        stub.set(users={"alice": {"password": "pw"}}, env=["TACTEST_SECRET", "TACTEST_PLAIN"])
        with d.connect(listener=listener) as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        return stub.requests(type="AUTH")[-1]["env"]

    def child_value(self, d, listener=None):
        return self.child_env(d, listener)["TACTEST_SECRET"]

    def reports(self, d):
        """The startup messages about TACTEST_SECRET, each with the file and line of its setenv."""
        with open(d.cfg) as f:
            line = next(n for n, text in enumerate(f, 1) if "setenv TACTEST_SECRET" in text)
        log = startup_messages(d)
        prefix = "%s:%d: setenv TACTEST_SECRET: " % (d.cfg, line)
        return [text.split(prefix, 1)[1] for text in log.splitlines() if prefix in text]

    def test_key_after_the_module(self):
        d = self.start_daemon(self.module(TYPE6_ALICEPW) + "\ttype6-key = demo\n")
        self.assertEqual(self.child_value(d), "alicepw")

    def test_directive_in_an_alias(self):
        """The read of the value as written used the token list of the alias after the list was freed."""
        module = self.module(TYPE6_ALICEPW).replace("\t\tsetenv TACTEST_SECRET = '%s'" % TYPE6_ALICEPW, "\t\tSECRETENV")
        d = self.start_daemon("\talias SECRETENV { setenv TACTEST_SECRET = '%s' }\n" % TYPE6_ALICEPW + module
                              + "\ttype6-key = demo\n")
        self.assertEqual(self.child_value(d), "alicepw")

    def test_value_from_an_included_file(self):
        """The two reads of the value mapped the file at two addresses, so the value was not decrypted.

        An include also lost the read without escape processing, and the flag stayed for the text after it.
        """
        for value, key_first, expected in ((TYPE6_ALICEPW, False, "alicepw"), (TYPE6_ALICEPW, True, "alicepw"),
                                           (TYPE6_NASKEY, True, "naskey")):
            with self.subTest(value=value, key_first=key_first):
                path = self.scratch_file("secret-%s-%s.cfg" % (expected, key_first), "'%s'\n" % value)
                module = self.module(value, r"a\tb").replace("setenv TACTEST_SECRET = '%s'" % value,
                                                             'setenv TACTEST_SECRET = include = "%s"' % path)
                key = "\ttype6-key = demo\n"
                d = self.start_daemon((key if key_first else "") + module + ("" if key_first else key), debug=DEBUG_MAVIS)
                self.assertEqual(self.child_env(d), {"TACTEST_SECRET": expected, "TACTEST_PLAIN": "a\tb"})
                self.assertNotIn("setenv TACTEST_SECRET: ", startup_messages(d))

    def test_value_with_a_backslash(self):
        d = self.start_daemon("\ttype6-key = demo\n" + self.module(TYPE6_NASKEY))
        self.assertEqual(self.child_value(d), "naskey")

    def test_key_inherited_from_the_parent_realm(self):
        d = self.start_daemon("\ttype6-key = demo\n\trealm lab {\n" + self.module(TYPE6_ALICEPW) + "\t}\n",
                              listen={"lab": "realm = lab"})
        self.assertEqual(self.child_value(d, "lab"), "alicepw")

    def test_key_of_the_parent_of_a_sibling_parent_realm(self):
        """Realms complete in name order, so "a" completes before its parent "z" inherits the key."""
        d = self.start_daemon("\trealm z {\n\t}\n\trealm a {\n\t\tparent = z\n" + self.module(TYPE6_ALICEPW)
                              + "\t}\n\ttype6-key = demo\n", listen={"a": "realm = a"}, debug=DEBUG_MAVIS)
        self.assertEqual(self.child_value(d, "a"), "alicepw")
        self.assertEqual(self.reports(d), [])

    def test_each_realm_uses_its_own_key(self):
        realms = (("a", "\t\ttype6-key = demo\n", "alicepw"),
                  ("b", "", TYPE6_ALICEPW),
                  ("c", "\t\ttype6-key = other\n", TYPE6_ALICEPW))
        body = "".join("\trealm %s {\n%s%s\t}\n" % (name, key, self.module(TYPE6_ALICEPW)) for name, key, _ in realms)
        d = self.start_daemon(body, listen={name: "realm = %s" % name for name, _, _ in realms})
        for name, _, expected in realms:
            with self.subTest(realm=name):
                self.assertEqual(self.child_value(d, name), expected)

    def test_value_that_is_not_type6(self):
        d = self.start_daemon("\ttype6-key = demo\n" + self.module(r"plain\tvalue"), debug=DEBUG_MAVIS)
        self.assertEqual(self.child_value(d), "plain\tvalue")
        self.assertEqual(self.reports(d), [])

    def test_type6_value_with_a_wrong_key_is_reported(self):
        d = self.start_daemon("\ttype6-key = other\n" + self.module(TYPE6_ALICEPW), debug=DEBUG_MAVIS)
        self.assertEqual(self.child_value(d), TYPE6_ALICEPW)
        self.assertEqual(set(self.reports(d)), {WRONG_KEY})

    def test_type6_value_without_a_key_is_reported(self):
        d = self.start_daemon(self.module(TYPE6_ALICEPW), debug=DEBUG_MAVIS)
        self.assertEqual(self.child_value(d), TYPE6_ALICEPW)
        self.assertEqual(set(self.reports(d)), {NO_KEY})

    def test_value_that_ends_with_a_backslash(self):
        d = self.start_daemon("\ttype6-key = demo\n" + self.module(TYPE6_ALICEPW_BACKSLASH, "next"))
        self.assertEqual(self.child_env(d), {"TACTEST_SECRET": "alicepw", "TACTEST_PLAIN": "next"})

    def test_value_that_ends_with_a_backslash_with_the_key_of_the_parent_realm(self):
        d = self.start_daemon("\ttype6-key = demo\n\trealm lab {\n" + self.module(TYPE6_ALICEPW_BACKSLASH, "next") + "\t}\n",
                              listen={"lab": "realm = lab"})
        self.assertEqual(self.child_env(d, "lab"), {"TACTEST_SECRET": "alicepw", "TACTEST_PLAIN": "next"})

    def test_value_that_ends_with_a_backslash_with_another_key_of_the_parent_realm(self):
        """Only the nearest type6-key before the module counts: the matching key of the realm after the module is too late."""
        body = ("\ttype6-key = other\n\trealm lab {\n" + self.module(TYPE6_ALICEPW_BACKSLASH, "next")
                + "\t\ttype6-key = demo\n\t}\n")
        code, out = parse_only(self.scratch_file("type6.cfg", config.render(body=body)))
        self.assertEqual(code, 78, out)
        self.assertIn("but got 'next'", out)
        moved = body.replace("\t\ttype6-key = demo\n", "").replace("\trealm lab {\n", "\trealm lab {\n\t\ttype6-key = demo\n")
        code, out = parse_only(self.scratch_file("type6-first.cfg", config.render(body=moved)))
        self.assertEqual(code, 0, out)

    def test_empty_value_with_the_key_of_the_parent_realm(self):
        d = self.start_daemon("\ttype6-key = demo\n\trealm lab {\n" + self.module("", "next") + "\t}\n",
                              listen={"lab": "realm = lab"})
        self.assertEqual(self.child_env(d, "lab"), {"TACTEST_SECRET": "", "TACTEST_PLAIN": "next"})

    def test_value_with_an_escaped_quote(self):
        d = self.start_daemon("\ttype6-key = demo\n" + self.module(r"it\'s", "next"))
        self.assertEqual(self.child_env(d), {"TACTEST_SECRET": "it's", "TACTEST_PLAIN": "next"})

    def test_short_value_of_type6_letters_with_an_escaped_quote(self):
        """Read without escape processing, "AB\\" would be a token of type 6 letters and the quote would end the string."""
        d = self.start_daemon("\ttype6-key = demo\n" + self.module(r"AB\'C", "next"))
        self.assertEqual(self.child_env(d), {"TACTEST_SECRET": "AB'C", "TACTEST_PLAIN": "next"})

    def test_long_value_of_type6_letters_with_an_escaped_quote(self):
        """Without escape processing, the 20 "A" and the "\\" would pass a check of the base41 format."""
        d = self.start_daemon("\ttype6-key = demo\n" + self.module("A" * 20 + r"\'C", "next"))
        self.assertEqual(self.child_env(d), {"TACTEST_SECRET": "A" * 20 + "'C", "TACTEST_PLAIN": "next"})

    def test_short_value_of_type6_letters_with_an_escape(self):
        d = self.start_daemon("\ttype6-key = demo\n" + self.module(r"AA\bAA"))
        self.assertEqual(self.child_value(d), "AA\bAA")

    def test_key_after_the_module_and_a_value_that_continues_after_an_escaped_quote(self):
        """Without escape processing, the value would end at the quote, with a valid type 6 value before it."""
        d = self.start_daemon(self.module(TYPE6_ALICEPW_BACKSLASH + "'C", "next") + "\ttype6-key = demo\n")
        self.assertEqual(self.child_env(d), {"TACTEST_SECRET": TYPE6_ALICEPW_BACKSLASH[:-1] + "'C", "TACTEST_PLAIN": "next"})


@unittest.skipUnless("openssl" in features(), "type 6 needs a build with OpenSSL")
@unittest.skipUnless(os.path.exists(os.path.join(prefix(), "lib", "mavis", "libmavis_external-mt.so")),
                     "configure builds external-mt only if it finds pthread")
class SetenvType6Mt(DaemonTestCase):
    """"setenv" of the external-mt module."""

    CONFIG = None

    def child_env(self, value, key_first=False, key="demo", alias=False, include=False):
        key = "\ttype6-key = %s\n" % key
        profile = self.scratch_file("profile", "{ }")
        dump = profile + ".env"
        backend = self.scratch_file("backend.py", "import json, os, sys\nwith open(sys.argv[2], 'w') as f:\n"
                                    "    json.dump({k: v for k, v in os.environ.items() if k.startswith('TACTEST_')}, f)\n"
                                    + MT_BACKEND)
        setenv = "setenv TACTEST_SECRET = '%s'" % value
        if include:
            setenv = 'setenv TACTEST_SECRET = include = "%s"' % self.scratch_file("secret.cfg", "'%s'\n" % value)
        d = self.start_daemon((key if key_first else "") + ("\talias SECRETENV { %s }\n" % setenv if alias else "") + """
	mavis module = external-mt {
		exec = "%s" "%s" "-u" "%s" "%s" "%s"
		%s
		setenv TACTEST_PLAIN = 'next'
	}
""" % (sys.executable, sys.executable, backend, profile, dump, "SECRETENV" if alias else setenv) + ("" if key_first else key)
                              + BACKEND + PERMIT, debug=DEBUG_MAVIS)
        self.started = d
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "pw").status_name, "PASS")
        with open(dump) as f:
            return json.load(f)

    def test_key_after_the_module(self):
        self.assertEqual(self.child_env(TYPE6_ALICEPW), {"TACTEST_SECRET": "alicepw", "TACTEST_PLAIN": "next"})

    def test_directive_in_an_alias(self):
        self.assertEqual(self.child_env(TYPE6_ALICEPW, alias=True), {"TACTEST_SECRET": "alicepw", "TACTEST_PLAIN": "next"})

    def test_value_from_an_included_file(self):
        self.assertEqual(self.child_env(TYPE6_ALICEPW, include=True), {"TACTEST_SECRET": "alicepw", "TACTEST_PLAIN": "next"})

    def test_value_that_ends_with_a_backslash(self):
        """The parser reads the value as written only if it decrypts with the key known at that time."""
        self.assertEqual(self.child_env(TYPE6_ALICEPW_BACKSLASH, key_first=True),
                         {"TACTEST_SECRET": "alicepw", "TACTEST_PLAIN": "next"})

    def test_short_value_of_type6_letters_with_an_escaped_quote(self):
        self.assertEqual(self.child_env(r"AB\'C"), {"TACTEST_SECRET": "AB'C", "TACTEST_PLAIN": "next"})

    def test_key_after_the_module_and_a_value_that_continues_after_an_escaped_quote(self):
        self.assertEqual(self.child_env(TYPE6_ALICEPW_BACKSLASH + "'C"),
                         {"TACTEST_SECRET": TYPE6_ALICEPW_BACKSLASH[:-1] + "'C", "TACTEST_PLAIN": "next"})

    def test_type6_value_with_a_wrong_key_is_reported(self):
        self.assertEqual(self.child_env(TYPE6_ALICEPW, key="other"), {"TACTEST_SECRET": TYPE6_ALICEPW, "TACTEST_PLAIN": "next"})
        self.assertIn("setenv TACTEST_SECRET: " + WRONG_KEY, startup_messages(self.started))


def regex_script(regexes):
    return "script { %s }" % " ".join('if (user =~ "%s") permit' % r.replace("\\", "\\\\") for r in regexes)


# counts stay at most 255: musl regcomp() refuses larger ones (RE_DUP_MAX)
# each has the size 1000 (the limit of one regex), and 4 * 1000^2 is the budget of one answer
REGEXES_AT_THE_LIMITS = ["^al(.{0,249}){0,4}$"] + ["(a{0,250}){0,4}"] * 3
# size 1000 each, as costly as a{0,999}: glibc regcomp() uses 8 MB for each; the first 4 are in the budget
REGEXES_OVER_THE_BUDGET = ["((a?){0,250}){0,2}"] * 24


@needs_loopback_net
@unittest.skipUnless(LINUX, "the memory of the worker is read from /proc")
class PosixRegexSize(DaemonTestCase):
    """glibc regcomp() copies the item before each repetition and keeps its tables while the regex lives.

    A POSIX regex of a MAVIS profile went to regcomp() without a limit: each
    stacked repetition operator doubled the memory of the worker, each regex of
    the answer added its own tables, and deeply nested groups used up the stack.
    """

    CONFIG = None
    STACKED = ["a" + "+" * 17]                  # origin/main, gcc: the worker grows by 84 MB
    MANY = REGEXES_OVER_THE_BUDGET
    NESTED = ["(" * 16000 + "a" + ")" * 16000]  # origin/main: the worker stops
    EMPTY_GROUPS = ["()" * 2000]                # size 0 before the fix: the worker grows by 63 MB
    ASSERTIONS = [r"\b" * 32]                   # size 32 before the fix: the worker grows by 61 MB
    REPEATED_ASSERTIONS = [r"(\b)*" * 10]       # size 20 before the fix: 0.45 s of CPU for each parse
    OPTIONAL_COPIES = ["^(a?){0,200}"]          # size 401 before the fix: the worker grows by 47 MB

    def start(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + """
	device mavis6 {
		address = 127.0.0.6
		mavis backend = yes
	}
""" + PERMIT)
        return d, Stub(d)

    def pap(self, d, stub, body):
        stub.set(users={"alice": {"password": "pw", "profile": "{ profile { %s } }" % body}})
        return self.connect(d).pap("alice", "pw").status_name

    def assert_refused(self, regexes, growth_kb=16 * 1024):
        d, stub = self.start()
        parse_error = self.pap(d, stub, "bogus")
        self.assertEqual(self.pap(d, stub, regex_script(["^ali"])), "PASS")
        before = d.worker_peak_kb()
        status = self.pap(d, stub, regex_script(regexes))
        grown = d.worker_peak_kb() - before
        self.assertLess(grown, growth_kb, "the worker grew by %d kB" % grown)
        self.assertEqual(status, parse_error)
        self.assertEqual(self.pap(d, stub, regex_script(["^ali"])), "PASS")

    def test_stacked_repetitions(self):
        self.assert_refused(self.STACKED)

    def test_many_regexes_in_one_answer(self):
        self.assert_refused(self.MANY, growth_kb=96 * 1024)

    def test_deeply_nested_groups(self):
        self.assert_refused(self.NESTED)

    def test_empty_groups(self):
        self.assert_refused(self.EMPTY_GROUPS)

    def test_assertions(self):
        self.assert_refused(self.ASSERTIONS)

    def test_repeated_assertion_groups(self):
        self.assert_refused(self.REPEATED_ASSERTIONS)

    def test_optional_copies_after_an_anchor(self):
        self.assert_refused(self.OPTIONAL_COPIES)

    def test_assertions_at_the_limit(self):
        d, stub = self.start()
        self.assertEqual(self.pap(d, stub, regex_script([r"\b" * 8, "^" * 16, r"(\b){0,8}ali", "^(a?){0,15}"])), "PASS")

    def test_regexes_at_the_limits(self):
        d, stub = self.start()
        self.assertEqual(self.pap(d, stub, regex_script(REGEXES_AT_THE_LIMITS)), "PASS")

    def test_host_profile(self):
        d, stub = self.start()
        stub.set(users={"alice": {"password": "pw"}},
                 hosts={"127.0.0.6": "{ key = hostkey %s }" % regex_script(REGEXES_AT_THE_LIMITS)})
        self.assertEqual(self.connect(d, source="127.0.0.6", key="hostkey").pap("alice", "pw").status_name, "PASS")
        stub.set(users={"alice": {"password": "pw"}}, hosts={"127.0.0.6": "{ key = hostkey %s }" % regex_script(self.MANY)})
        self.assertRejected(d, source="127.0.0.6", key="hostkey", msg="the daemon accepted the host")


@needs_loopback_net
class AugmentedEnableLine(DaemonTestCase):
    """The one augmented-enable line: the MFA setting of its AUTH answer and the password for the device script."""

    CONFIG = None
    DEVICE = """
	device enablelogin {
		address = 127.0.0.92
		key = $key
		enable 15 = login
		augmented-enable = permit
	}
"""

    def enable(self, d, line):
        with d.connect(source="127.0.0.92") as c:
            return c.enable(line, user="$enable$").statuses

    def test_answer_with_mfa_goes_to_the_second_factor(self):
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + "\tmavis noauthcache\n" + PERMIT + self.DEVICE)
        stub = Stub(d)
        for mfa, status in (("ACK", "PASS"), ("NAK", "FAIL")):
            with self.subTest(mfa=mfa):
                before = stub.count()
                stub.set(users={"alice": {"password": "apw", "profile": "{ password login = mavis mfa = yes }"}}, result={"MFA": mfa})
                self.assertEqual(self.enable(d, "alice apw"), ["GETPASS", status])
                self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub.requests()[before:]], [("AUTH", "alice", "ACK"), ("MFA", "alice", mfa)])

    def test_device_script_sees_the_password_of_the_line(self):
        """The device script permits alice only with the password apw: other lines fail without a query."""
        script = "\t\tscript { if (user == alice) { if (password == apw) permit deny } }\n"
        device = self.DEVICE.replace("\t\taugmented-enable = permit\n", "\t\taugmented-enable = permit\n" + script)
        d = self.start_daemon(Stub.module(childs=(1, 1)) + BACKEND + PERMIT + device)
        stub = Stub(d)
        stub.set(users={"alice": {"password": "apw"}})
        for line in ("alice ", "alice wrong"):
            with self.subTest(line=line):
                self.assertEqual(self.enable(d, line), ["GETPASS", "FAIL"])
        self.assertEqual(stub.requests(), [])
        self.assertEqual(self.enable(d, "alice apw"), ["GETPASS", "PASS"])
        self.assertEqual([(e["type"], e["user"]) for e in stub.requests()], [("AUTH", "alice")])


MFA_DEVICE = "127.0.0.82"


@needs_loopback_net
class MfaConfirmsTheSessionUser(DaemonTestCase):
    """The MFA answer confirms the user that passed the first step: it builds no user and leaves the cache entry and its time as they are.

    The second factor is asked on the device mfa-dev only. The next session is an authorization from localhost, which asks no second factor.
    """

    CONFIG = None
    MODULE = Stub.module(childs=(2, 2), script="""
        script out {
            if ($$TACTYPE == MFA) {
                unset $$TACMEMBER
                unset $$MEMBEROF
            } else {
                unset $$PASSWORD_MUSTCHANGE
            }
        }
""")
    POLICY = f"""
\tinclude = "{DICTIONARY}"
\tdevice mfa-dev {{
\t\taddress = {MFA_DEVICE}
\t\tkey = $key
\t\tradius.key = {SECRET}
\t}}
\tacl on-mfa-dev {{ if (device == mfa-dev) permit }}
\tmavis mfa acl = on-mfa-dev
\tgroup staff {{ }}
\tgroup admins {{ }}
\tprofile p1 {{
\t\tscript {{ if (device == mfa-dev) {{ mfa = yes }} if (service == shell) {{ set priv-lvl = 1 }} permit }}
\t}}
\tprofile p15 {{
\t\tscript {{ if (device == mfa-dev) {{ mfa = yes }} if (service == shell) {{ set priv-lvl = 15 }} permit }}
\t}}
\tlog mfa {{
\t\tdestination = "$tmp/mfa.log"
\t\tprefix = ""
\t\tauthentication format = "MFA $${{device.address}} $${{user}} $${{memberof}}"
\t\tauthorization format = "MFA $${{device.address}} $${{user}} $${{memberof}}"
\t\tradius.access format = "MFA $${{device.address}} $${{user}} $${{memberof}}"
\t}}
\tauthentication log = mfa
\tauthorization log = mfa
\tradius.access log = mfa
"""
    RULESET = """
	ruleset {
		rule { script {
			%s
			if (member == admins) { profile = p15 permit }
			if (member == staff) { profile = p1 permit }
			deny
		} }
	}
"""
    ALICE = {"password": "apw", "new_password": "new", "member": ["staff"], "memberof": ["cn=first,dc=example"]}
    NEWER = {"password": "apw", "member": ["admins"], "memberof": ["cn=newer,dc=example"]}

    def mfa_daemon(self, cache=120, rewrite="", extra=""):
        backend = BACKEND.replace("login backend = mavis", "login backend = mavis chpass")
        if rewrite:
            extra += "\trewrite upper {\n\t\trewrite /^alice$$/ ALICE\n\t}\n"
        body = "\tmavis cache timeout = %d\n" % cache + self.MODULE + backend + self.POLICY + extra + self.RULESET % rewrite
        d = self.start_daemon(body)
        return d, Stub(d)

    def first_step(self, d, path, user="alice"):
        """The login, RADIUS request or authorization on mfa-dev that asks the second factor; its result."""
        if path == "radius":
            c = self.radius(SECRET, daemon=d, source=MFA_DEVICE, tcp=True, timeout=40.0)
            return c.access_request(user, "apw", message_authenticator=True).code_name
        with d.connect(source=MFA_DEVICE, timeout=40.0) as c:
            if path == "author":
                return c.author(user, ["service=shell", "cmd="]).status_name
            return c.ascii_login(user, "apw").status_name

    PASSED = {"login": "PASS", "radius": "Access-Accept", "author": "PASS_ADD"}

    def wait_count(self, stub, count):
        deadline = time.monotonic() + 10
        while stub.count() < count and time.monotonic() < deadline:
            time.sleep(0.02)
        self.assertEqual(stub.count(), count, stub.requests())

    def held_second_factor(self, d, stub, path, during=None, after=None):
        """The first step on mfa-dev, with the MFA answer held until during() ran."""
        from concurrent.futures import ThreadPoolExecutor

        stub.set(users={"alice": self.ALICE}, result={"MFA": "ACK"}, hold=2)
        with ThreadPoolExecutor(max_workers=1) as pool:
            pending = pool.submit(self.first_step, d, path)
            self.wait_count(stub, 2)
            self.assertEqual([e["type"] for e in stub.requests()], ["INFO" if path == "author" else "AUTH", "MFA"])
            if during:
                during()
            stub.release(2)
            self.assertEqual(pending.result(), self.PASSED[path])
        self.assertEqual([(e["user"], e["result"]) for e in stub.requests(type="MFA")], [("alice", "ACK")])
        # no request of the other child is held from now on
        stub.set(users={"alice": after or self.ALICE}, result={"MFA": "NAK"})

    def next_authorization(self, d, stub, user="alice"):
        before = stub.count()
        with d.connect() as c:
            r = c.author(user, ["service=shell", "cmd="])
        return (r.status_name, r.args), [e["type"] for e in stub.requests()[before:]]

    def origin_log(self, d):
        """The one log line of the session on mfa-dev."""
        mark = "MFA %s " % MFA_DEVICE
        lines = [line for line in d.wait_log("mfa", mark).splitlines() if line.startswith(mark)]
        self.assertEqual(len(lines), 1, lines)
        return lines[0]

    def unchanged_entry(self, path):
        d, stub = self.mfa_daemon()
        self.held_second_factor(d, stub, path)
        self.assertIn("cn=first,dc=example", self.origin_log(d), "the log of the session shows the user of the first step")
        self.assertEqual(self.next_authorization(d, stub), (("PASS_ADD", ["priv-lvl=1"]), []))

    def test_login_with_an_unchanged_entry(self):
        self.unchanged_entry("login")

    def test_radius_with_an_unchanged_entry(self):
        self.unchanged_entry("radius")

    def test_authorization_with_an_unchanged_entry(self):
        self.unchanged_entry("author")

    def expired_entry(self, path):
        d, stub = self.mfa_daemon(cache=11)
        released = []

        def expire():
            time.sleep(12.5)
            released.append(time.monotonic())

        self.held_second_factor(d, stub, path, expire)
        self.assertIn("cn=first,dc=example", self.origin_log(d), "the log of the session shows the user of the first step")
        result = self.next_authorization(d, stub)
        self.assertLess(time.monotonic(), released[0] + 11, "the check ran before a cache time from the MFA answer would end")
        self.assertEqual(result, (("PASS_ADD", ["priv-lvl=1"]), ["INFO"]), "the MFA answer is not the cached user")

    def test_login_after_the_entry_expired(self):
        self.expired_entry("login")

    def test_radius_after_the_entry_expired(self):
        self.expired_entry("radius")

    def test_authorization_after_the_entry_expired(self):
        self.expired_entry("author")

    def replaced_entry(self, path):
        d, stub = self.mfa_daemon()

        def newer_answer():
            stub.set(users={"alice": self.NEWER}, result={"MFA": "ACK"}, hold=2)
            with d.connect() as other:
                self.assertEqual(other.pap("alice", "apw").status_name, "PASS")

        self.held_second_factor(d, stub, path, newer_answer, after=self.NEWER)
        self.assertIn('MFA 127.0.0.1 alice "cn=newer,dc=example"', d.wait_log("mfa", "cn=newer"), "the newer answer came first")
        self.assertIn("cn=first,dc=example", self.origin_log(d), "the log of the session shows the user of the first step")
        self.assertEqual(self.next_authorization(d, stub), (("PASS_ADD", ["priv-lvl=15"]), []), "the newer answer stays the cache entry")

    def test_login_after_a_newer_answer(self):
        self.replaced_entry("login")

    def test_radius_after_a_newer_answer(self):
        self.replaced_entry("radius")

    def test_authorization_after_a_newer_answer(self):
        self.replaced_entry("author")

    def password_change_during_the_second_factor(self, path):
        d, stub = self.mfa_daemon()

        def failed_change():
            with d.connect() as other:
                self.assertEqual(other.ascii_login("alice", "", data=["wrong", "new", "new"]).status_name, "FAIL")
            self.assertEqual([(e["type"], e["result"]) for e in stub.requests()[2:]], [("CHPW", "NAK")])

        self.held_second_factor(d, stub, path, failed_change)
        self.assertIn("cn=first,dc=example", self.origin_log(d), "the log of the session shows the user of the first step")
        self.assertEqual(self.next_authorization(d, stub), (("PASS_ADD", ["priv-lvl=1"]), ["INFO"]))

    def test_login_after_a_password_change_of_another_session(self):
        self.password_change_during_the_second_factor("login")

    def test_radius_after_a_password_change_of_another_session(self):
        self.password_change_during_the_second_factor("radius")

    def test_authorization_after_a_password_change_of_another_session(self):
        self.password_change_during_the_second_factor("author")

    def cache_time(self, path):
        """The cache time starts with the first answer: an authorization after its end asks INFO, also with an MFA answer 6 s later."""
        d, stub = self.mfa_daemon(cache=11)
        answered = []

        def hold():
            answered.append(time.monotonic())
            time.sleep(6)

        start = time.monotonic()
        self.held_second_factor(d, stub, path, hold)
        self.assertLess(time.monotonic(), start + 11, "the MFA answer came before the cache time of the first answer ended")
        time.sleep(max(0, answered[0] + 12.5 - time.monotonic()))
        result = self.next_authorization(d, stub)
        self.assertLess(time.monotonic(), answered[0] + 17, "the check ran before a cache time from the MFA answer would end")
        self.assertEqual(result, (("PASS_ADD", ["priv-lvl=1"]), ["INFO"]))

    def test_second_factor_of_a_login_does_not_extend_the_cache_time(self):
        self.cache_time("login")

    def test_second_factor_of_an_authorization_does_not_extend_the_cache_time(self):
        self.cache_time("author")

    def rewrite_after_the_lookup(self, path):
        """The ruleset rewrites alice to ALICE after the lookup: the MFA answer for ALICE is not the cached ALICE."""
        d, stub = self.mfa_daemon(rewrite="rewrite user = upper")
        stub.set(users={"alice": self.ALICE, "ALICE": self.ALICE}, result={"MFA": "ACK"})
        self.assertEqual(self.first_step(d, path), self.PASSED[path])
        self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub.requests(type="MFA")], [("MFA", "ALICE", "ACK")])
        self.assertIn("cn=first,dc=example", self.origin_log(d), "the log of the session shows the user of the first step")
        stub.set(users={"alice": self.ALICE, "ALICE": self.ALICE}, result={"MFA": "NAK"})
        self.assertEqual(self.next_authorization(d, stub, "ALICE"), (("PASS_ADD", ["priv-lvl=1"]), ["INFO"]))

    def test_password_change_answer_after_a_rewrite_ends_the_entry_of_the_rewritten_name(self):
        """A must-change MFA answer for ALICE ends the cache entry of ALICE; the entry of alice stays."""
        d, stub = self.mfa_daemon(rewrite="rewrite user = upper")
        stub.set(users={"alice": self.ALICE, "ALICE": self.ALICE}, result={"MFA": "NAK"})
        self.assertEqual(self.next_authorization(d, stub, "ALICE"), (("PASS_ADD", ["priv-lvl=1"]), ["INFO"]))
        must_change = dict(self.ALICE, mustchange=True)
        stub.set(users={"alice": must_change, "ALICE": must_change}, result={"MFA": "ACK"})
        self.assertEqual(self.first_step(d, "login"), "FAIL")
        self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub.requests()[-2:]], [("AUTH", "alice", "ACK"), ("MFA", "ALICE", "ACK")])
        stub.set(users={"alice": self.ALICE, "ALICE": self.ALICE}, result={"MFA": "NAK"})
        self.assertEqual(self.next_authorization(d, stub, "alice"), (("PASS_ADD", ["priv-lvl=1"]), []))
        self.assertEqual(self.next_authorization(d, stub, "ALICE"), (("PASS_ADD", ["priv-lvl=1"]), ["INFO"]))

    def test_login_after_a_rewrite_of_the_ruleset(self):
        self.rewrite_after_the_lookup("login")

    def test_authorization_after_a_rewrite_of_the_ruleset(self):
        self.rewrite_after_the_lookup("author")

    def test_second_factor_without_a_cache(self):
        d, stub = self.mfa_daemon(cache=0)
        for path in ("login", "radius", "author"):
            with self.subTest(path=path):
                stub.set(users={"alice": self.ALICE}, result={"MFA": "ACK"})
                self.assertEqual(self.first_step(d, path), self.PASSED[path])
                self.assertEqual([(e["type"], e["result"]) for e in stub.requests()][-1:], [("MFA", "ACK")])
                stub.set(users={"alice": self.ALICE}, result={"MFA": "NAK"})
                self.assertEqual(self.next_authorization(d, stub), (("PASS_ADD", ["priv-lvl=1"]), ["INFO"]))

    def configured_user_attributes(self, path):
        """A configured user with MFA: the MEMBEROF of the MFA answer of the parent module reaches no later session."""
        ruleset = """
	ruleset {
		rule { script {
			if (memberof == "cn=first,dc=example") { profile = p15 permit }
			profile = p1 permit
		} }
	}
"""
        body = "\tmavis cache timeout = 120\n" + Stub.module(childs=(1, 1)) + BACKEND + self.POLICY + ruleset + """
	user alice {
		password login = clear apw
	}
	device other {
		address = 127.0.0.77
		key = $key
	}
	acl not-other { if (device == other) deny permit }
	mavis backend acl = not-other
	realm lab {
""" + Stub2.module(childs=(1, 1)) + BACKEND + ruleset + """
	}
"""
        d = self.start_daemon(body, listen={"lab": "realm = lab"})
        stub, stub2 = Stub(d), Stub2(d)
        stub.set(users={"alice": {"password": "apw", "memberof": ["cn=first,dc=example"]}}, result={"MFA": "ACK"})
        stub2.set(users={"alice": {"password": "apw"}})
        self.assertEqual(self.first_step(d, path), self.PASSED[path])
        self.assertEqual([(e["type"], e["result"]) for e in stub.requests()], [("MFA", "ACK")])
        for source, listener in (("127.0.0.1", "lab"), ("127.0.0.77", None), ("127.0.0.1", None)):
            with self.subTest(source=source, listener=listener), d.connect(source=source, listener=listener) as c:
                r = c.author("alice", ["service=shell", "cmd="])
                self.assertEqual((r.status_name, r.args), ("PASS_ADD", ["priv-lvl=1"]))
        self.assertEqual([e["type"] for e in stub.requests()], ["MFA"])
        self.assertEqual(stub2.requests(), [])

    def test_configured_user_in_a_login_does_not_take_the_attributes_of_the_answer(self):
        self.configured_user_attributes("login")

    def test_configured_user_in_an_authorization_does_not_take_the_attributes_of_the_answer(self):
        self.configured_user_attributes("author")

    CONFIGURED_ALICE = "\tuser alice {\n\t\tpassword login = clear apw\n\t\tmember = staff\n\t}\n"

    def configured_rewrite_after_the_lookup(self, path):
        """A configured alice, rewritten to ALICE by the ruleset: the MFA answer for ALICE gives only its result."""
        d, stub = self.mfa_daemon(rewrite="rewrite user = upper", extra=self.CONFIGURED_ALICE)
        stub.set(users={"ALICE": self.ALICE}, result={"MFA": "ACK"})
        self.assertEqual(self.first_step(d, path), self.PASSED[path])
        self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub.requests()], [("MFA", "ALICE", "ACK")])
        stub.set(users={"ALICE": self.ALICE}, result={"MFA": "NAK"})
        self.assertEqual(self.next_authorization(d, stub, "ALICE"), (("PASS_ADD", ["priv-lvl=1"]), ["INFO"]))

    def test_login_of_a_configured_user_after_a_rewrite_of_the_ruleset(self):
        self.configured_rewrite_after_the_lookup("login")

    def test_authorization_of_a_configured_user_after_a_rewrite_of_the_ruleset(self):
        self.configured_rewrite_after_the_lookup("author")

    def cached_rewritten_name(self, path, extra=""):
        """ALICE is cached with its own groups: the MFA answer for alice, rewritten to ALICE, leaves that entry and its time as they are."""
        d, stub = self.mfa_daemon(cache=11, rewrite="rewrite user = upper", extra=extra)
        users = {"alice": self.ALICE, "ALICE": self.NEWER}
        stub.set(users=users, result={"MFA": "ACK"})
        asked = time.monotonic()
        self.assertEqual(self.next_authorization(d, stub, "ALICE"), (("PASS_ADD", ["priv-lvl=15"]), ["INFO"]))
        cached = time.monotonic()
        time.sleep(6)
        confirmed = time.monotonic()
        self.assertEqual(self.first_step(d, path), self.PASSED[path])
        self.assertEqual([(e["type"], e["user"], e["result"]) for e in stub.requests(type="MFA")], [("MFA", "ALICE", "ACK")])
        if not extra:
            self.assertIn("cn=first,dc=example", self.origin_log(d), "the log of the session shows the user of the first step")
        stub.set(users=users, result={"MFA": "NAK"})
        result = self.next_authorization(d, stub, "ALICE")
        self.assertLess(time.monotonic(), asked + 11, "the check ran before the cache time of ALICE ended")
        self.assertEqual(result, (("PASS_ADD", ["priv-lvl=15"]), []), "the entry of ALICE stays")
        time.sleep(max(0, cached + 12.5 - time.monotonic()))
        result = self.next_authorization(d, stub, "ALICE")
        self.assertLess(time.monotonic(), confirmed + 11, "the check ran before a cache time from the MFA answer would end")
        self.assertEqual(result, (("PASS_ADD", ["priv-lvl=15"]), ["INFO"]), "with its own time")

    def test_login_keeps_the_cached_rewritten_name(self):
        self.cached_rewritten_name("login")

    def test_authorization_keeps_the_cached_rewritten_name(self):
        self.cached_rewritten_name("author")

    def test_login_of_a_configured_user_keeps_the_cached_rewritten_name(self):
        self.cached_rewritten_name("login", self.CONFIGURED_ALICE)

    def test_authorization_of_a_configured_user_keeps_the_cached_rewritten_name(self):
        self.cached_rewritten_name("author", self.CONFIGURED_ALICE)


if __name__ == "__main__":
    unittest.main()

"""Request type matrix: no MAVIS back-end answers ACK to a request type that it does not check.

Each back-end is one row of BACKENDS. A row names the credential types
(AUTH, CHPW, CHAP, MSCH, MFA; MFA also from the authorization script,
without a password) that the back-end checks, the ones it
refuses, and the lookups (INFO, CHAL, MAB, HOST, DACL) that it answers.
Most rows check AUTH; the CHAP, MFA and HOST demos check or answer only
that one type. The real
back-end runs in tac_plus-ng with the stub back-end as the next module,
and the journal of the stub shows the result that the back-end gave on:

  checks      wrong credentials fail; the next module does not get the
              request (gives_on: only with the result of the row)
  refuses     the right credentials fail with the message of the row,
              and the next module is not asked
  other       the back-end gives the request on and keeps the result
              that it came with: the right credentials fail, also for
              users that the back-end does not know (also BAD_NAME), and
              the next module gets the request without a result
              (unknown_result and bad_name_result: NFD, "user not
              found", for a back-end that looks at the user first); for
              MFA, an ACK of the
              next module passes; with no module before or after it,
              the login fails; an earlier module that answers ACK and
              gives the request on (the stub before the back-end): the
              ACK stays and the login passes; "action not-found =
              reject" on the back-end does not stop the request after
              an earlier ACK, the next module gets the ACK and decides;
              an expired account (if the row names
              one) fails, and the next module is not asked
  lookups     the INFO request for an unknown user fails, and a login
              with a wrong password after the CHAL request fails
  other       the next module gets the lookup with the result of the
  lookups     earlier module (none, or ACK), also for BAD_NAME (NFD if
              the row has bad_name_lookup_result NFD)
  bad name    BAD_NAME fails the user name check of each back-end that
              has one: the back-end gives the AUTH request to the next
              module, and that module decides (unless the row has
              unknown_nak)

MAB is a RADIUS Call-Check request for the MAC of an endpoint (a lookup):
a back-end that answers it gives the endpoint profile, the other ones
give it on with the result of the earlier module.

HOST and DACL requests look up a device address or an ACL name, as MAB
does: a back-end that answers them gives the device profile or the ACL,
the other ones give them on with the result of the earlier module, or
with their "user not found" (unknown_result).

The rows use the fixtures of test_ldapmavis, test_pammavis, test_radmavis
and test_shadowmavis. A new back-end needs one more row.
"""

from __future__ import annotations

import concurrent.futures
import json
import os
import secrets
import shutil
import string
import struct
import subprocess
import sys
import time
import unittest
from collections.abc import Callable
from dataclasses import dataclass, field

import test_ldapmavis
import test_pammavis
import test_radmavis
import test_shadowmavis
from tactest import (LINUX, LOOPBACK_NET, SOURCE, DaemonTestCase, Stub, concurrently, features, prefix, system_user,
                     tacacs)

WRONG = "wrongpw"
NEW = "Newpw123"
UNKNOWN = "nosuchuser"
# a user that no back-end knows; it fails the user name check of each back-end (LDAP filter characters, no
# letter or digit) and passes the user name ACL of the daemon
BAD_NAME = ",&."
PASSWD_PL = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_passwd.pl")
OPIE_PL = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_opie.pl")
OPIE_RESPONSE = "opieresponse"
PAM_SERVICE = "tactest-matrix"
# the password check of the PAM service: pam_exec writes the password and a NUL byte to stdin
PAM_CHECK = "#!/bin/sh\n[ \"$(tr -d '\\000')\" = {password} ]\n"
PAM_SERVICE_FILE = """\
auth required pam_exec.so expose_authtok quiet /etc/pam.d/tactest-check
account required pam_permit.so
password required pam_permit.so
"""
# argv: directory, back-end, its arguments; no mount(8) child, which the census of the test would see die
PAM_MOUNT = """\
import ctypes, os, sys
if ctypes.CDLL(None, use_errno=True).mount(sys.argv[1].encode(), b"/etc/pam.d", None, 4096, None):  # MS_BIND
    sys.exit("mount: " + os.strerror(ctypes.get_errno()))
os.execv(sys.argv[2], sys.argv[2:])
"""


@dataclass(frozen=True)
class Backend:
    """One row: module(case, script) is the "mavis module" block of the back-end, with the script lines in it.

    user, password: a user of the back-end and its password; user None: the user that runs the tests, whose
    password the tests do not know (password None), and denied: the message of the back-end for a wrong
    password. gives_on: {type: result} for the checked types for which the back-end gives a failed check to the next
    module (older behavior). any_user: the back-end knows every user name (a demo): it answers INFO for an unknown
    user itself. unknown_nak: the back-end answers NAK (final) to an AUTH request for a user that it does not know, so the
    next module is not asked. bad_name_result: as unknown_result, for BAD_NAME; bad_name_lookup_result: the same for
    the lookups that the back-end does not answer.
    expired: a user whose account the back-end refuses before it gives a
    request on, so the next module is not asked. unknown_result: the result that the back-end gives on for a user
    that it does not know ("NFD": user not found; None: it gives the request on before it looks for the user).
    host_key: the device key of the HOST answer of the back-end. wait: how long a client waits for an answer (None:
    the default of the tests).
    problem(): why the row cannot run here, or None.
    required(): the row must run, a problem fails it (as TACTEST_REQUIRE_PAM does for test_pammavis).
    """

    name: str
    module: Callable
    checks: frozenset[str]
    lookups: frozenset[str]
    problem: Callable[[], str | None]
    user: str | None = None
    password: str | None = None
    refuses: dict[str, str] = field(default_factory=dict)
    gives_on: dict[str, str] = field(default_factory=dict)
    any_user: bool = False
    denied: str | None = None
    unknown_nak: bool = False
    bad_name_result: str | None = None
    bad_name_lookup_result: str | None = None
    expired: str | None = None
    unknown_result: str | None = None
    host_key: str | None = None
    wait: float | None = None
    required: Callable[[], bool] = lambda: False


def ldap_problem(*more):
    def problem():
        if not os.access(test_ldapmavis.SLAPD, os.X_OK):
            return "no OpenLDAP slapd"
        for check, reason in more:
            if not check():
                return reason
        return None
    return problem


PERL_LDAP = (test_ldapmavis.perl_ldap, "no Net::LDAP or IO::Socket::SSL for Perl")


def ldap_module(kind, exe, env="", entries=""):
    """The "mavis module" block of an LDAP back-end; entries: more LDIF for slapd (string.Template, $base)."""
    def module(case, script):
        if not hasattr(case, "ldap_url"):  # one slapd for all daemons of the test
            ldif = string.Template(entries).substitute(base=test_ldapmavis.BASE)
            case.ldap_url = test_ldapmavis.LdapHarness.slapd(case, ldif).url
        ldap_env = test_ldapmavis.setenv({"LDAP_USER": test_ldapmavis.READER, "LDAP_PASSWD": "readerpw",
                                         "LDAP_SKIP_STARTTLS": "1"})
        return test_ldapmavis.MODULE.substitute(module=kind, url=case.ldap_url, base=test_ldapmavis.BASE,
                                                uid="%s", extra=ldap_env + env + script, exec=exe(case))
    return module


def perl_module(script, env=""):
    return ldap_module("external", lambda case: test_ldapmavis.perl_exec(case, script), env)


def passwd_module(case, script):
    return (f'\tmavis module = external {{\n\t\tsetenv AUTHORIZE_ONLY = "0"\n{script}'
            f'\t\texec = "{test_ldapmavis.PERL}" "perl" "{PASSWD_PL}"\n\t}}\n')


def opie_module(case, script):
    """The Authen::OPIE module is a fake: opie_verify() accepts only OPIE_RESPONSE as the one-time password."""
    lib = os.path.join(os.path.dirname(case.scratch_file("opie-fake", "")), "perl5")
    os.makedirs(os.path.join(lib, "Authen"), exist_ok=True)
    # replaced, not rewritten: a back-end of an earlier daemon of the test can still be loading it
    case.scratch_file(os.path.join("perl5", "Authen", "OPIE.pm"),
                      "package Authen::OPIE;\nuse Exporter 'import';\nour @EXPORT_OK = qw(opie_challenge opie_verify);\n"
                      "sub opie_challenge { 'otp-md5 99 fake' }\n"
                      f"sub opie_verify {{ $_[1] eq '{OPIE_RESPONSE}' ? 0 : 1 }}\n1;\n")
    return (f'\tmavis module = external {{\n\t\tsetenv PERL5LIB = "{lib}"\n'
            f'{script}\t\texec = "{test_ldapmavis.PERL}" "perl" "{OPIE_PL}"\n\t}}\n')


def pam_module(name, kind):
    """The PAM back-end in a user and mount namespace of its own, with the PAM service of the row on /etc/pam.d."""
    path = os.path.join(prefix(), "sbin", name)

    def module(case, script):
        pamd = os.path.join(os.path.dirname(case.scratch_file("pam-dir", "")), "pam.d")
        os.makedirs(pamd, exist_ok=True)
        for file, text, mode in ((PAM_SERVICE, PAM_SERVICE_FILE, 0o644),
                                 ("tactest-check", PAM_CHECK.format(password=case.row.password), 0o755)):
            case.scratch_file(os.path.join("pam.d", file), text, mode=mode)
        wrapper = case.scratch_file("pam-mount.py", PAM_MOUNT)
        argv = " ".join(f'"{a}"' for a in test_pammavis.UNSHARE + [sys.executable, wrapper, pamd, path, "-s", PAM_SERVICE])
        return f'\tmavis module = {kind} {{\n{script}\t\texec = "{shutil.which("unshare")}" {argv}\n\t}}\n'

    def required():
        return bool(os.environ.get(test_pammavis.REQUIRE)) and os.path.exists(path)

    return module, lambda: test_pammavis.namespace_problem(path), required


def radius_module(path, kind):
    """The RADIUS back-end, with daemon B of test_radmavis as the RADIUS server."""
    def module(case, script):
        if not hasattr(case, "radius_conf"):  # one server B for all daemons of the test
            server = test_radmavis.RadmavisTestCase.start_server(case)
            # freeradius-client refuses the radcli configuration file and dictionary
            fixture = (test_radmavis.FreeradiusClient if test_radmavis.library(path) == "freeradius-client"
                       else test_radmavis.RadmavisTestCase)
            case.radius_conf = fixture.radcli_conf(case, server.udp_port)
        name = os.path.basename(path)
        return f'\tmavis module = {kind} {{\n{script}\t\texec = "{path}" "{name}" "-c" "{case.radius_conf}"\n\t}}\n'

    return module


def radius_problem(path):
    def problem():
        if not os.path.exists(path):
            return f"the build has no {os.path.basename(path)}"
        # the RADIUS client of test_radmavis binds 127.0.0.6
        return None if LOOPBACK_NET else "not all 127.0.0.0/8 addresses of the tests are local (see needs_loopback_net)"
    return problem


def demo_perl_module(name):
    """A Perl demo back-end, run from the source tree (most are not installed); the database profiles need the dictionary."""
    def module(case, script):
        return (f'\tinclude = "{test_radmavis.DICTIONARY}"\n\tmavis module = external {{\n{script}'
                f'\t\texec = "{test_ldapmavis.PERL}" "perl" "-I{os.path.join(SOURCE, "mavis", "perl")}" "-MMavis" '
                f'"{os.path.join(SOURCE, "mavis", "perl", name)}"\n\t}}\n')
    return module


def demo_python_module(name):
    """A Python demo back-end from the source tree, next to the mavis.py that it imports."""
    def module(case, script):
        return (f'\tinclude = "{test_radmavis.DICTIONARY}"\n\tmavis module = external {{\n'
                f'\t\tsetenv USERNAME = "demo"\n\t\tsetenv PASSWORD = "demo"\n{script}'
                f'\t\texec = "{test_ldapmavis.PYTHON}" "python3" "{os.path.join(SOURCE, "mavis", "python", name)}"\n\t}}\n')
    return module


def shadow_module(case, script):
    entry = f"carol:{test_shadowmavis.sha512('carolpw')}:{int(time.time()) // 86400}:0:99999:7:::\n"
    shadow = case.scratch_file("shadow", entry)
    return (f'\tmavis module = external {{\n\t\tsetenv SHADOWFILE = "{shadow}"\n{script}'
            f'\t\texec = "{test_shadowmavis.PERL}" "perl" "{test_shadowmavis.SCRIPT}"\n\t}}\n')


def shadow_problem():
    if test_shadowmavis.sha512("x").startswith(test_shadowmavis.SALT):
        return None
    return "the crypt() of the C library has no SHA-512"


def system_user_problem():
    return None if system_user() else "the user that runs the tests has no passwd entry or an unusual name"


CHPW_REFUSED = {"CHPW": "Password change is not supported."}
# mavis_tacplus-ng-demo-mfa.pl accepts the second factor of user U once /tmp/mfa-U-succeeded is there (it waits up to
# 10 s for it), and removes the file; a random part keeps a file of an earlier run with the same PID from a match
MFA_DEMO_USER = f"mfademo{os.getpid()}x{secrets.token_hex(4)}"
PAM_MT = pam_module("pammavis-mt", "external-mt")
PAM = pam_module("pammavis", "external")
AUTH_CHPW = frozenset({"AUTH", "CHPW"})
INFO = frozenset({"INFO"})
INFO_CHAL = frozenset({"INFO", "CHAL"})
NONE = frozenset()

BACKENDS = (
    Backend("ldapmavis-mt", ldap_module("external-mt", lambda case: f'"{test_ldapmavis.LDAPMAVIS}" "ldapmavis-mt"'),
            AUTH_CHPW, INFO, user="carol", password="carolpw", gives_on={"AUTH": "NAK"}, unknown_nak=True,
            problem=ldap_problem((lambda: os.path.exists(test_ldapmavis.LDAPMAVIS), "the build has no ldapmavis-mt"))),
    Backend("mavis_tacplus-ng_ldap.pl", perl_module(test_ldapmavis.LDAP_PERL),
            AUTH_CHPW, INFO, user="carol", password="carolpw", problem=ldap_problem(PERL_LDAP)),
    Backend("mavis_tacplus_ldap.pl", perl_module(test_ldapmavis.LDAP_PERL_OLD, '\t\tsetenv LDAP_SERVER_TYPE = "generic"\n'),
            frozenset({"AUTH"}), INFO_CHAL, refuses=CHPW_REFUSED, user="carol", password="carolpw",
            expired="heidi", unknown_result="NFD", bad_name_result="NFD", problem=ldap_problem(PERL_LDAP)),
    Backend("mavis_tacplus_ldap.py",
            ldap_module("external", lambda case: f'"{test_ldapmavis.PYTHON}" "python3" "{test_ldapmavis.LDAP_PYTHON}"',
                        entries=test_ldapmavis.LdapPythonServerName.ENTRY),
            AUTH_CHPW, INFO_CHAL, user="ivan", password="ivanpw",
            problem=ldap_problem((test_ldapmavis.python_ldap3, f"no ldap3 module for {test_ldapmavis.PYTHON}"))),
    Backend("mavis_ldap_authonly.pl", perl_module(test_ldapmavis.LDAP_PERL_AUTHONLY), frozenset({"AUTH"}), NONE,
            user="carol", password="carolpw", bad_name_lookup_result="NFD", problem=ldap_problem(PERL_LDAP)),
    Backend("mavis_tacplus_passwd.pl", passwd_module, AUTH_CHPW, INFO_CHAL,
            denied="Permission denied.", unknown_result="NFD", bad_name_result="NFD",
            problem=system_user_problem),
    # it refuses a password change only after the right password
    Backend("mavis_tacplus_opie.pl", opie_module, frozenset({"AUTH"}), INFO_CHAL, refuses={"CHPW": "Not implemented."},
            password=OPIE_RESPONSE, unknown_result="NFD", bad_name_result="NFD", problem=system_user_problem),
    Backend("mavis_tacplus_shadow.pl", shadow_module, AUTH_CHPW, NONE, user="carol", password="carolpw",
            problem=shadow_problem),
    Backend("pammavis-mt", PAM_MT[0], AUTH_CHPW, INFO, user="root", password="pampw",
            problem=PAM_MT[1], required=PAM_MT[2]),
    Backend("pammavis", PAM[0], AUTH_CHPW, INFO, user="root", password="pampw", problem=PAM[1], required=PAM[2]),
    Backend("mavis_tacplus-ng-demo-database.pl", demo_perl_module("mavis_tacplus-ng-demo-database.pl"), frozenset({"AUTH"}), INFO | {"MAB", "HOST", "DACL"},
            refuses=CHPW_REFUSED, user="demo", password="demo", any_user=True, unknown_nak=True, host_key="demo",
            problem=lambda: None),
    Backend("mavis_tacplus_demo.py", demo_python_module("mavis_tacplus_demo.py"), frozenset({"AUTH"}), INFO,
            refuses=CHPW_REFUSED, user="demo", password="demo", gives_on={"AUTH": "NFD"}, problem=lambda: None),
    Backend("mavis_tacplus_demo_database.py", demo_python_module("mavis_tacplus_demo_database.py"), frozenset({"AUTH"}),
            INFO | {"HOST", "DACL"}, refuses=CHPW_REFUSED, user="demo", password="demo", gives_on={"AUTH": "NFD"},
            any_user=True, host_key="demo", problem=lambda: None),
    # the demos that check or answer one request type; every password is "demo"
    Backend("mavis_tacplus-ng-demo-chap.pl", demo_perl_module("mavis_tacplus-ng-demo-chap.pl"), frozenset({"CHAP"}), NONE,
            user="demo", password="demo", problem=lambda: None),
    Backend("mavis_tacplus-ng-demo-mfa.pl", demo_perl_module("mavis_tacplus-ng-demo-mfa.pl"), frozenset({"MFA"}), NONE,
            user=MFA_DEMO_USER, password="firstpw", wait=20, problem=lambda: None),
    Backend("mavis_tacplus-ng-demo-host.pl", demo_perl_module("mavis_tacplus-ng-demo-host.pl"), NONE, frozenset({"HOST"}),
            user="demo", host_key="demo", problem=lambda: None),
    Backend("radmavis-mt", radius_module(test_radmavis.RADMAVIS_MT, "external-mt"), frozenset({"AUTH", "MFA"}), NONE,
            refuses=CHPW_REFUSED, user="bob", password="bobpw", unknown_nak=True, problem=radius_problem(test_radmavis.RADMAVIS_MT)),
    Backend("radmavis", radius_module(test_radmavis.RADMAVIS, "external"), frozenset({"AUTH", "MFA"}), NONE,
            refuses=CHPW_REFUSED, user="bob", password="bobpw", unknown_nak=True, problem=radius_problem(test_radmavis.RADMAVIS)),
)

# for each request type: the daemon lines, the lines for each user, and the client call that makes the daemon send it
LOCAL_CHAP = "\tuser \"{user}\" {{\n\t\tpassword chap = mavis\n\t\tpassword ms-chap = mavis\n\t}}\n"
REQUESTS = {
    "AUTH": ("\tuser backend = mavis\n\tpap backend = mavis\n", "", lambda c, user, pw: c.pap(user, pw)),
    "CHPW": ("\tuser backend = mavis\n\tlogin backend = mavis chpass\n", "",
             lambda c, user, pw: c.ascii_login(user, "", data=[pw, NEW, NEW])),
    "CHAP": ("", LOCAL_CHAP, lambda c, user, pw: c.chap(user, pw)),
    "MSCH v1": ("", LOCAL_CHAP, lambda c, user, pw: c.mschap(user, pw, version=1)),
    "MSCH v2": ("", LOCAL_CHAP, lambda c, user, pw: c.mschap(user, pw, version=2)),
    # the first factor is local; the MFA request has its password
    "MFA": ("", "\tuser \"{user}\" {{\n\t\tpassword pap = clear {pw}\n\t\tmfa = yes\n\t}}\n",
            lambda c, user, pw: c.pap(user, pw)),
    # the second factor in the authorization script: the MFA request has no password; only the users of the test
    # have the profile, so the hang check of the harness gets no MFA request
    "MFA authorization": ("\tprofile mfa { script { if (service == shell) { mfa = yes permit } } }\n",
                          "\tuser \"{user}\" {{\n\t\tpassword pap = clear {pw}\n\t\tprofile = mfa\n\t}}\n",
                          lambda c, user, pw: c.author(user, ["service=shell", "cmd="])),
    "INFO": ("\tuser backend = mavis\n\tprofile shell { script { if (service == shell) permit } }\n", "",
             lambda c, user, pw: c.author(user, ["service=shell", "cmd="])),
    "CHAL": ("\tuser backend = mavis\n\tlogin backend = mavis chalresp\n", "",
             lambda c, user, pw: c.ascii_login(user, pw)),
}
RULES = {"INFO": "profile = shell permit"}
# a local user that can log in only in the fallback period, which a back-end ERROR starts
FALLBACK_USER = "\tauthentication fallback = permit\n\tuser rescue {\n\t\tfallback-only\n\t\tpassword pap = clear rescuepw\n\t}\n"
# on the back-end: a result NFD that it gives on ends the chain with NAK
NOTFOUND_REJECT = "\t\taction not-found = reject\n"
# a script in that sets ACK and gives the request on, as an earlier module that answers ACK and MAVIS_DOWN
ACK_BEFORE = "\t\tscript in {{\n\t\t\tif ($$TACTYPE == {}) set $$RESULT = ACK\n\t\t}}\n"
# a script in that sets NFD ("user not found") and gives the request on
NFD_SCRIPT = ACK_BEFORE.replace("= ACK", "= NFD")
# an earlier module that answers NFD and MAVIS_DOWN for one request type
NFD_BEFORE = "\tmavis module = null {{\n" + NFD_SCRIPT + "\t}}\n"


# MAB: a RADIUS Call-Check request (Service-Type 10) from the NAS, with the MAC in Calling-Station-Id
MAB_MAC = "11:22:33:44:55:66"
RADIUS_NAS = (f'\tinclude = "{test_radmavis.DICTIONARY}"\n'
              f"\tdevice radius-nas {{\n\t\taddress = {test_radmavis.NAS}\n\t\tradius.key = {test_radmavis.SECRET}\n\t}}\n")
MAB_COMMON = RADIUS_NAS + "\tendpoint backend = mavis\n"
# HOST: a device address that only MAVIS knows; the stub gives it STUB_HOST_KEY, a back-end that answers HOST its own key
HOST_ADDRESS = "127.0.0.66"
STUB_HOST_KEY = "stubhostkey"
HOST_COMMON = (f"\tdevice mavis-host {{\n\t\taddress = {HOST_ADDRESS}\n\t\tmavis backend = yes\n\t}}\n"
               "\tuser alice {\n\t\tpassword pap = clear alicepw\n\t}\n")
# DACL: a Cisco dACL download (aaa:event=acl-download) of DACL_NAME
DACL_NAME = "demoacl"
DACL_ACE = "permit ip host 192.0.2.1 any"
DACL_COMMON = RADIUS_NAS + "\tuser backend = mavis\n"


# client inputs that no back-end may answer with ERROR; None: as long as the protocol permits (CLIENT_PROTOCOLS)
USER_INPUTS = (("empty", ""), ("one byte", "a"), ("long", None), ("trailing backslash", "x\\"),
               ("filter characters", "a&b,c!~#+;%\\2a"), ("UTF-8", "zo\u00eb"), ("invalid UTF-8", b"x\xff\xfe"),
               ("control characters", "a\tb\x01c\x7f"), ("newline", "a\nb\rc"),
               ("spaces at the ends", " a "))
PASSWORD_INPUTS = (("empty", ""), ("long", None), ("control characters", "a\tb\x01c\x7f"), ("newline", "p\nq\rr"),
                   ("invalid UTF-8", b"p\xff\xfe"), ("UTF-8", "p\u00e4ss\u2003"))
# the longest user name and password of each protocol: TACACS+ START fields, RADIUS attributes (RFC 2865 5.1, 5.2)
CLIENT_PROTOCOLS = {"TACACS+ PAP": (255, 255), "RADIUS PAP": (253, 128), "ASCII login": (1000, 4000),
                    "password change": (1000, 4000)}


def client_value(value, limit, fill):
    return fill * limit if value is None else value


class Matrix:
    CONFIG = None
    ROW = None

    @classmethod
    def setUpClass(cls):
        cls.problem = cls.ROW.problem()
        super().setUpClass()

    def setUp(self):
        if self.problem:
            if self.ROW.required():
                self.fail(f"{self.ROW.name} must run here, but {self.problem}")
            self.skipTest(self.problem)
        super().setUp()
        self.row = self.ROW
        self.user = self.ROW.user or system_user()

    def start(self, body, stub=True, script="", rule="permit", before=""):
        """stub: the stub back-end is the next module (True), the module before the back-end ("before"), or none.

        before: more modules before the back-end.
        """
        modules = before + self.row.module(self, script)
        if stub:
            modules = Stub.module(childs=(1, 1)) + modules if stub == "before" else modules + Stub.module(childs=(1, 1))
        return self.start_daemon(modules + body + f"\truleset {{ rule {{ script {{ {rule} }} }} }}\n")

    def send(self, name, users, pw, stub=True, script="", answer=None, before=""):
        """Start the daemon, send the requests of all users at the same time; the replies and the new stub entries of each.

        answer: the result of the stub for this request type.
        """
        common, per_user, login = REQUESTS[name]
        d = self.start(common + "".join(per_user.format(user=u, pw=pw) for u in users), stub=stub, script=script,
                       rule=RULES.get(name, "permit"), before=before)
        self.last_daemon = d
        if answer:
            Stub(d).set(result={name.split()[0]: answer})
        start = Stub(d).count()

        def request(user):
            with d.connect(**({"timeout": self.row.wait} if self.row.wait else {})) as c:
                return login(c, user, pw)

        replies = concurrently(request, users)
        entries = [e for e in Stub(d).requests()[start:] if e["type"] == name.split()[0]]
        results = [(user, r, [e for e in entries if e["user"] == user]) for user, r in zip(users, replies)]
        self.assertEqual(sum(len(own) for _, _, own in results), len(entries), "a stub entry for another user name")
        return results

    def credentials(self, name):
        tactype = name.split()[0]
        if tactype == "MSCH" and "crypto" not in features():
            self.skipTest("MS-CHAP needs a build with WITH_CRYPTO")
        if tactype in self.row.checks:
            # the client cannot send a second factor: the MFA request has the right first password
            wrong = self.row.password or WRONG if tactype == "MFA" else WRONG
            ((_, r, entries),) = self.send(name, [self.user], wrong)
            self.assertEqual(r.status_name, "FAIL", r)
            expected = [self.row.gives_on[tactype]] if tactype in self.row.gives_on else []
            self.assertEqual([e["in_result"] for e in entries], expected, f"{tactype} to the next module")
            return
        pw = self.row.password or WRONG
        if tactype in self.row.refuses:
            ((_, r, entries),) = self.send(name, [self.user], pw)
            self.assertEqual(r.status_name, "FAIL", r)
            self.assertIn(self.row.refuses[tactype], r.server_msg)
            self.assertEqual(entries, [], f"{tactype} went to the next module")
            return
        passed = "PASS_ADD" if name == "MFA authorization" else "PASS"
        # the back-end gives the request on and keeps its result: here none
        users = [self.user, UNKNOWN, BAD_NAME]
        for user, r, entries in self.send(name, users + [self.row.expired] * bool(self.row.expired), pw):
            with self.subTest(user=user):
                self.assertEqual(r.status_name, "FAIL", r)
                results = [e["in_result"] for e in entries]
                if user == self.row.expired:  # the back-end refuses the request, the next module is not asked
                    self.assertEqual(results, [], "an expired account went to the next module")
                elif user == self.user:
                    self.assertEqual(results, [None], "the next module did not get the request as it came")
                else:  # "user not found", or given on before the back-end looks for the user
                    expected = self.row.bad_name_result if user == BAD_NAME else self.row.unknown_result
                    self.assertEqual(results, [expected], "not the result for an unknown user")
        if tactype == "MFA":
            # the next module decides: its ACK passes the second factor
            Stub(self.last_daemon).set(result={tactype: "ACK"})
            with self.last_daemon.connect() as c:
                r = REQUESTS[name][2](c, self.user, pw)
            self.assertEqual(r.status_name, passed, r)
        with self.subTest("no module before or after"):
            ((_, r, _),) = self.send(name, [self.user], pw, stub=False)
            self.assertEqual(r.status_name, "FAIL", r)
        # an earlier ACK stays; "user not found" and an expired account replace it
        users = [self.user, UNKNOWN, BAD_NAME] + [self.row.expired] * bool(self.row.expired)
        for user, r, _ in self.send(name, users, pw, stub="before", answer="ACK_DOWN"):
            with self.subTest("an earlier ACK", user=user):
                fails = user == self.row.expired or (user == UNKNOWN and self.row.unknown_result == "NFD") or (
                    user == BAD_NAME and self.row.bad_name_result == "NFD")
                self.assertEqual(r.status_name, "FAIL" if fails else passed, r)
        # "action not-found = reject" on the back-end, after an earlier ACK: the next module gets the ACK and decides
        for answer, status in (("ACK", passed), ("NAK", "FAIL")):
            ((_, r, entries),) = self.send(name, [self.user], pw, script=NOTFOUND_REJECT + ACK_BEFORE.format(tactype),
                                           answer=answer)
            with self.subTest("action not-found = reject", next_module=answer):
                self.assertEqual((r.status_name, [e["in_result"] for e in entries]), (status, ["ACK"]), r)
        # the same after an earlier NFD: the back-end does not get it, so only its own NFD (unknown_result) ends the chain
        for answer, status in (("ACK", passed), ("NAK", "FAIL")):
            for user, r, entries in self.send(name, [self.user, UNKNOWN], pw, answer=answer,
                                              script=NOTFOUND_REJECT, before=NFD_BEFORE.format(tactype)):
                with self.subTest("action not-found = reject after NFD", next_module=answer, user=user):
                    if user == UNKNOWN and self.row.unknown_result == "NFD":
                        self.assertEqual((r.status_name, entries), ("FAIL", []), r)
                    else:
                        self.assertEqual((r.status_name, [e["in_result"] for e in entries]), (status, [None]), r)

    def lookup(self, tactype):
        if tactype in self.row.lookups:
            if tactype == "INFO" and self.row.any_user:  # it answers INFO for every name: the next module is not asked
                ((_, _, entries),) = self.send(tactype, [UNKNOWN], WRONG)
                self.assertEqual(entries, [], "the next module got INFO")
                return
            user = UNKNOWN if tactype == "INFO" else self.user
            ((_, r, _),) = self.send(tactype, [user], WRONG)
            self.assertEqual(r.status_name, "FAIL", r)
            if tactype == "INFO":  # its own user, with no module after it: the ACK comes from the back-end
                ((_, r, _),) = self.send(tactype, [self.user], WRONG, stub=False)
                self.assertEqual(r.status_name, "PASS_ADD", r)
            return
        for script, earlier in (("", None), (ACK_BEFORE.format(tactype), "ACK")):
            for user, r, entries in self.send(tactype, [self.user, BAD_NAME], WRONG, script=script):
                with self.subTest(earlier=earlier, user=user):
                    self.assertEqual(r.status_name, "FAIL", r)
                    expected = self.row.bad_name_lookup_result or earlier if user == BAD_NAME else earlier
                    self.assertEqual([e["in_result"] for e in entries], [expected], "not the result of the earlier module")

    def mab(self, script=""):
        """Start the daemon and send one MAB request: the reply, and the MAB entries of the stub."""
        d = self.start(MAB_COMMON, script=script)
        user = MAB_MAC.replace(":", "")
        c = self.radius(test_radmavis.SECRET, daemon=d, source=test_radmavis.NAS, tcp=True)
        r = c.access_request(user, user, attributes=[(6, struct.pack("!I", 10)), (31, MAB_MAC.encode())],
                             message_authenticator=True)
        return r, Stub(d).requests(type="MAB")

    def test_mab(self):
        if not LOOPBACK_NET:
            self.skipTest("not all 127.0.0.0/8 addresses of the tests are local (see needs_loopback_net)")
        if "MAB" in self.row.lookups:  # the endpoint profile of the back-end: the next module is not asked
            r, entries = self.mab()
            self.assertEqual(r.code_name, "Access-Accept", r)
            self.assertEqual(entries, [], "the next module got MAB")
            return
        # no back-end knows the MAC as a user: "user not found" (unknown_result) of a back-end that looks first
        for script, earlier in (("", None), (ACK_BEFORE.format("MAB"), "ACK")):
            r, entries = self.mab(script)
            with self.subTest(earlier=earlier):
                # the stub answers NOTFOUND
                self.assertEqual(r.code_name, "Access-Reject", r)
                self.assertEqual([e["in_result"] for e in entries], [self.row.unknown_result or earlier],
                                 "not the result of the earlier module")

    def host(self, key, script=""):
        """Start the daemon and log in from HOST_ADDRESS with key: the status (None: the daemon closed the connection),
        and the HOST entries of the stub."""
        d = self.start(HOST_COMMON, script=script)
        Stub(d).set(hosts={HOST_ADDRESS: "{ key = %s }" % STUB_HOST_KEY})
        try:
            with d.connect(source=HOST_ADDRESS, key=key) as c:
                status = c.pap("alice", "alicepw").status_name
        except (tacacs.Closed, ConnectionError):
            status = None
        return status, Stub(d).requests(type="HOST")

    def test_host(self):
        if not LOOPBACK_NET:
            self.skipTest("not all 127.0.0.0/8 addresses of the tests are local (see needs_loopback_net)")
        if "HOST" in self.row.lookups:  # the device profile of the back-end: the next module is not asked
            self.assertEqual(self.host(self.row.host_key), ("PASS", []))
            return
        for script, earlier in (("", None), (ACK_BEFORE.format("HOST"), "ACK")):
            status, entries = self.host(STUB_HOST_KEY, script)
            with self.subTest(earlier=earlier):
                self.assertEqual((status, [e["in_result"] for e in entries]), ("PASS", [self.row.unknown_result or earlier]))

    def dacl(self, script=""):
        """Start the daemon and download DACL_NAME: the RADIUS code, the Cisco AV pairs, and the DACL entries of the stub."""
        d = self.start(DACL_COMMON, script=script)
        Stub(d).set(dacls={DACL_NAME: '{ data = "%s" }' % DACL_ACE})
        event = b"aaa:event=acl-download"
        c = self.radius(test_radmavis.SECRET, daemon=d, source=test_radmavis.NAS, tcp=True)
        r = c.access_request(f"#ACSACL#{DACL_NAME}-00000000", "", message_authenticator=True,
                             attributes=[(26, struct.pack("!IBB", 9, 1, len(event) + 2) + event)])
        return r.code_name, b"".join(r.get(26) or []), Stub(d).requests(type="DACL")

    def test_dacl(self):
        if not LOOPBACK_NET:
            self.skipTest("not all 127.0.0.0/8 addresses of the tests are local (see needs_loopback_net)")
        if "DACL" in self.row.lookups:  # the ACL of the back-end: the next module is not asked
            code, avpairs, entries = self.dacl()
            self.assertEqual((code, entries), ("Access-Accept", []))
            self.assertIn(b"ip:inacl#", avpairs)
            return
        for script, earlier in (("", None), (ACK_BEFORE.format("DACL"), "ACK")):
            code, avpairs, entries = self.dacl(script)
            with self.subTest(earlier=earlier):
                self.assertEqual((code, [e["in_result"] for e in entries]), ("Access-Accept", [self.row.unknown_result or earlier]))
                self.assertIn(DACL_ACE.encode(), avpairs)

    def test_bad_name(self):
        """BAD_NAME: the next module decides; its ACK passes, its NAK fails."""
        d = self.start(REQUESTS["AUTH"][0])
        Stub(d).set(users={BAD_NAME: {"password": "stubpw"}})
        for pw, status in (("stubpw", "PASS"), (WRONG, "FAIL")):
            with self.subTest(password=pw):
                before = Stub(d).count(type="AUTH")
                with d.connect() as c:
                    r = c.pap(BAD_NAME, pw)
                asked = Stub(d).count(type="AUTH") - before
                self.assertEqual((r.status_name, asked), ("FAIL", 0) if self.row.unknown_nak else (status, 1), r)

    def test_backend_answers(self):
        """The row works: the back-end accepts its password, checks the password of the system user, or checks or
        answers its one request type."""
        if self.row.checks and "AUTH" not in self.row.checks:
            (tactype,) = self.row.checks
            if tactype == "MFA":
                path = f"/tmp/mfa-{self.user}-succeeded"
                open(path, "w").close()
                self.addCleanup(lambda: os.path.exists(path) and os.remove(path))
            ((_, r, _),) = self.send(tactype, [self.user], self.row.password, stub=False)
            self.assertEqual(r.status_name, "PASS", r)
            return
        if not self.row.checks:
            if not LOOPBACK_NET:
                self.skipTest("not all 127.0.0.0/8 addresses of the tests are local (see needs_loopback_net)")
            self.assertEqual(self.host(self.row.host_key)[0], "PASS")
            return
        d = self.start(REQUESTS["AUTH"][0], stub=False)
        with d.connect() as c:
            if self.row.password:
                self.assertEqual(c.pap(self.user, self.row.password).status_name, "PASS")
            else:
                r = c.pap(self.user, WRONG)
                self.assertEqual(r.status_name, "FAIL", r)
                self.assertIn(self.row.denied, r.server_msg)

    def client_requests(self):
        """(protocol, input name, user, password, new password) for each client input of the table."""
        password = self.row.password or WRONG
        for proto, (user_max, pw_max) in CLIENT_PROTOCOLS.items():
            if proto == "password change":
                for name, value in PASSWORD_INPUTS:
                    yield proto, f"new password {name}", self.user, password, client_value(value, pw_max, "n")
                continue
            for name, value in USER_INPUTS:
                # no MAVIS request: TACACS+ PAP answers ERROR itself ("No username in packet"), ASCII asks again
                if not (proto in ("TACACS+ PAP", "ASCII login") and value == ""):
                    yield proto, f"user name {name}", client_value(value, user_max, "u"), password, None
            for name, value in PASSWORD_INPUTS:
                # an ASCII login with an empty password starts the password change ("chpass")
                if not (proto == "ASCII login" and value == ""):
                    yield proto, f"password {name}", self.user, client_value(value, pw_max, "p"), None

    def client_request(self, d, proto, user, password, new):
        """Send one request; the TACACS+ status or the RADIUS code."""
        if proto == "RADIUS PAP":
            c = self.radius(test_radmavis.SECRET, daemon=d, source=test_radmavis.NAS, tcp=True)
            return c.access_request(user, password, message_authenticator=True).code_name
        with d.connect() as c:
            if proto == "TACACS+ PAP":
                return c.pap(user, password).status_name
            if proto == "ASCII login":
                return c.ascii_login(user, password, user_in_start=False).status_name
            return c.ascii_login(user, "", user_in_start=False, data=[password, new, new]).statuses[-1]

    def test_client_inputs(self):
        """No client input makes the back-end answer ERROR: each request of the table gets no ERROR, and right after
        it the fallback-only user fails (no fallback period). A back-end ERROR is for a real back-end failure only.

        Each failed login waits for the failure delay of the daemon, so all requests run at once first. Only if one
        gets ERROR or starts the fallback period, they run again one by one, with the check after each.
        """
        body = (REQUESTS["CHPW"][0] + "\tpap backend = mavis\n" + FALLBACK_USER
                + (MAB_COMMON if LOOPBACK_NET else ""))
        cases = [case for case in self.client_requests() if LOOPBACK_NET or case[0] != "RADIUS PAP"]
        d = self.start(body, stub=False)

        def attempt(case):
            try:
                return self.client_request(d, case[0], *case[2:])
            except Exception as e:  # the run one by one below names the input
                return f"no answer: {e!r}"

        with concurrent.futures.ThreadPoolExecutor(4) as pool:
            statuses = list(pool.map(attempt, cases))
        with d.connect() as c:
            if (not any(s == "ERROR" or s.startswith("no answer") for s in statuses)
                    and c.pap("rescue", "rescuepw").status_name == "FAIL"):
                return
        for proto, name, user, password, new in cases:
            with self.subTest(protocol=proto, input=name):
                d = self.start(body, stub=False)  # a daemon without a fallback period for each input
                status = self.client_request(d, proto, user, password, new)
                with d.connect() as c:
                    fallback = c.pap("rescue", "rescuepw").status_name != "FAIL"
                self.assertNotEqual(status, "ERROR")
                self.assertFalse(fallback, "the request started the fallback period")

    def test_enable_without_a_user_name(self):
        """An enable request without a user name (a Cisco line without login authentication): the enable password of
        the device decides, also after the INFO for the empty user name, and no fallback period starts."""
        for enable, cases in (("clear enpw", (("enpw", "PASS"), (WRONG, "FAIL"))), ("permit", ((WRONG, "PASS"),)),
                              ("login", (("enpw", "FAIL"),))):
            with self.subTest(enable=enable):
                d = self.start(REQUESTS["AUTH"][0] + f"\tenable 15 = {enable}\n" + FALLBACK_USER, stub=False)
                for pw, status in cases:
                    with d.connect() as c:
                        self.assertEqual(c.enable(pw).status_name, status, pw)
                self.assert_no_fallback(d)

    def assert_no_fallback(self, d):
        """No fallback period: the fallback-only user cannot log in."""
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")

    def test_auth(self):
        self.credentials("AUTH")

    def test_chpw(self):
        self.credentials("CHPW")

    def test_chap(self):
        self.credentials("CHAP")

    def test_mschap_v1(self):
        self.credentials("MSCH v1")

    def test_mschap_v2(self):
        self.credentials("MSCH v2")

    def test_mfa(self):
        self.credentials("MFA")

    def test_mfa_authorization(self):
        self.credentials("MFA authorization")

    def test_info(self):
        self.lookup("INFO")

    def test_chal(self):
        self.lookup("CHAL")


for _row in BACKENDS:
    _name = "Matrix_" + "".join(ch if ch.isalnum() else "_" for ch in _row.name)
    globals()[_name] = type(_name, (Matrix, DaemonTestCase), {"ROW": _row, "__doc__": _row.name})
del _row, _name


class RejectAfterAnEarlierNotFound(DaemonTestCase):
    """mavis_tacplus_passwd.pl answers NFD for UNKNOWN; the module after it has "action not-found = reject"."""

    CONFIG = None

    def setUp(self):
        if shadow_problem():
            self.skipTest(shadow_problem())
        super().setUp()

    def test_only_the_own_nfd_ends_the_chain(self):
        """mavis_tacplus_shadow.pl gives CHAP on without a result, and the stub decides; its own NFD ends AUTH."""
        modules = passwd_module(self, "") + shadow_module(self, NOTFOUND_REJECT) + Stub.module(childs=(1, 1))
        for name, status, results in (("CHAP", "PASS", [None]), ("AUTH", "FAIL", [])):
            common, per_user, login = REQUESTS[name]
            d = self.start_daemon(modules + common + per_user.format(user=UNKNOWN, pw=WRONG)
                                  + "\truleset { rule { script { permit } } }\n")
            Stub(d).set(result={name: "ACK"})
            with d.connect() as c:
                r = login(c, UNKNOWN, WRONG)
            with self.subTest(name):
                self.assertEqual((r.status_name, [e["in_result"] for e in Stub(d).requests(type=name)]), (status, results), r)

    def test_the_own_script_nfd_reaches_the_back_end(self):
        """An NFD that the "script in" of the reject module sets is its own: the back-end (the stub) gets it."""
        d = self.start_daemon(Stub.module(childs=(1, 1), script=NOTFOUND_REJECT + NFD_SCRIPT.format("AUTH"))
                              + REQUESTS["AUTH"][0] + "\truleset { rule { script { permit } } }\n")
        Stub(d).set(result={"AUTH": "ACK"})
        with d.connect() as c:
            r = c.pap(UNKNOWN, WRONG)
        self.assertEqual((r.status_name, [e["in_result"] for e in Stub(d).requests(type="AUTH")]), ("PASS", ["NFD"]), r)

    def test_a_skipped_module_keeps_the_earlier_nfd(self):
        """The script in of the reject module skips the module: the next module gets the earlier NFD."""
        skip = "\t\tscript in {\n\t\t\tif ($$TACTYPE == AUTH) skip\n\t\t}\n"
        d = self.start_daemon(NFD_BEFORE.format("AUTH") + Stub.module(script=NOTFOUND_REJECT + skip)
                              + Stub.module(childs=(1, 1)) + REQUESTS["AUTH"][0]
                              + "\truleset { rule { script { permit } } }\n")
        Stub(d).set(result={"AUTH": "ACK"})
        with d.connect() as c:
            r = c.pap(UNKNOWN, WRONG)
        self.assertEqual((r.status_name, [e["in_result"] for e in Stub(d).requests(type="AUTH")]), ("PASS", ["NFD"]), r)

    def test_a_module_that_answers_at_once(self):
        """The cache module (no TACACS+ table, so a miss) gives the earlier NFD on, and its reject ends the chain."""
        d = self.start_daemon(passwd_module(self, "") + "\tmavis module = cache {\n" + NOTFOUND_REJECT + "\t}\n"
                              + Stub.module(childs=(1, 1)) + REQUESTS["AUTH"][0] + "\truleset { rule { script { permit } } }\n")
        Stub(d).set(result={"AUTH": "ACK"})
        with d.connect() as c:
            r = c.pap(UNKNOWN, WRONG)
        self.assertEqual((r.status_name, Stub(d).count("AUTH")), ("FAIL", 0), r)


class RadiusRows(unittest.TestCase):
    @unittest.skipUnless(LINUX and shutil.which("unshare") and shutil.which("ip"),
                         "a network namespace (Linux, unshare, ip)")
    def test_need_the_loopback_addresses(self):
        """The RADIUS client of the rows binds 127.0.0.6, as in test_radmavis (needs_loopback_net): in a network
        namespace where lo has only 127.0.0.1/32, 127.0.0.6 is not local, and the rows cannot run."""
        code = ("import json, test_mavis_type_matrix as m\n"
                "rows = {r.name: r.problem() for r in m.BACKENDS if r.name.startswith('radmavis')}\n"
                "print(json.dumps([m.LOOPBACK_NET, rows]))")
        # lo must be up: a new namespace with lo down has no local table, and there each bind passes
        network = ('ip link set lo up && ip addr del 127.0.0.1/8 dev lo && ip addr add 127.0.0.1/32 dev lo'
                   ' && exec "$0" -c "$1"')
        p = subprocess.run(["unshare", "--user", "--net", "--map-root-user", "sh", "-c", network, sys.executable, code],
                           cwd=os.path.dirname(os.path.abspath(__file__)), stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, stdin=subprocess.DEVNULL, timeout=120, check=False)
        err = p.stderr.decode("utf-8", "replace")
        if p.returncode and err.startswith("unshare:"):
            self.skipTest("no user and network namespace: " + err.strip())
        self.assertEqual(p.returncode, 0, err)
        loopback, problems = json.loads(p.stdout.splitlines()[-1])
        self.assertFalse(loopback)
        paths = {"radmavis-mt": test_radmavis.RADMAVIS_MT, "radmavis": test_radmavis.RADMAVIS}
        self.assertEqual(problems.keys(), paths.keys())
        for name, problem in problems.items():
            with self.subTest(name):
                self.assertRegex(problem or "", "127.0.0.0/8" if os.path.exists(paths[name]) else "the build has no")


if __name__ == "__main__":
    unittest.main()

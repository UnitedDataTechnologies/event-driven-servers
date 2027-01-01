"""LDAP backends against a real OpenLDAP slapd: ldapmavis-mt, mavis_tacplus-ng_ldap.pl, mavis_tacplus_ldap.pl and
mavis_tacplus_ldap.py.

Every test starts a slapd of its own, as a normal process on a free
loopback port, with a database that slapadd fills before the start. The
anonymous user can only bind, so the backend must bind as LDAP_USER to
search. alice is a member of netadmins, and netadmins is a member of
staff; dave is a direct member of staff; bob is in no group. erin and
frank have the tacacs schema of mavis/perl; the password of frank expired.
The password of grace does not expire (shadowExpire -1), that of heidi expired.
milo, nina, oscar and pete have directory values with the characters of
the list format of TACMEMBER, MEMBEROF and SSHKEY.
"""

import base64
import contextlib
import ctypes
import ctypes.util
import datetime
import errno
import glob
import hashlib
import os
import re
import resource
import select
import shlex
import shutil
import signal
import socket
import ssl
import string
import struct
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import types
import unittest
import unittest.mock
import urllib.parse
from typing import ClassVar

from tactest import (LINUX, PARSE_ERROR_FIRST_LINE, DaemonTestCase, Stub, concurrently, config, cpu_bound,
                     cpu_bound_connection, detect, ipv6_available, portspace, prefix, program, tls)
from tactest.daemon import (CPU_BUDGET, REPLY_TIMEOUT, candidate_ports, cpu_seconds, features, free_port, line_end,
                            sanitizer_env, sanitizers, socket_inodes)
from test_core_files import check_backends, known_limits
from test_tac_plus import MAVIS_BACKEND, TAC_PLUS

SLAPD = shutil.which("slapd") or "/usr/sbin/slapd"
SCHEMA_DIRS = ("/etc/ldap/schema", "/etc/openldap/schema")
# Debian and Ubuntu build the back-ends as modules in /usr/lib/ldap, Alpine in /usr/lib/openldap
MODULE_DIRS = ("/usr/lib/ldap", "/usr/lib/openldap", "/usr/lib64/openldap", "/usr/libexec/openldap")
LDAPMAVIS = os.path.join(prefix(), "sbin", "ldapmavis-mt")
LDAP_PERL = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus-ng_ldap.pl")
LDAP_PERL_OLD = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_ldap.pl")
LDAP_PERL_AUTHONLY = os.path.join(prefix(), "lib", "mavis", "mavis_ldap_authonly.pl")
LDAP_PERL_ADS = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_ads.pl")
TACACS_SCHEMA = os.path.join(prefix(), "lib", "mavis", "extra", "tacacs.schema")
PERL = shutil.which("perl") or "/usr/bin/perl"
LDAP_PYTHON = os.path.join(prefix(), "lib", "mavis", "mavis_tacplus_ldap.py")
# the interpreter of the "#!" line of the Python back-end
PYTHON = "/usr/bin/python3" if os.access("/usr/bin/python3", os.X_OK) else shutil.which("python3") or "python3"
START_TIMEOUT = 10.0
LDAP_OPT_X_TLS_PACKAGE = 0x6011  # from ldap.h
LDAP_OPT_PROTOCOL_VERSION = 0x0011  # from ldap.h
LDAP_OPT_NETWORK_TIMEOUT = 0x5005  # from ldap.h
CLOSE_TIMEOUT = 5.0
# a stack limit for ldapmavis-mt, so its worker threads get stacks of this size, and a value larger than such a stack
STACK = 8 * 1024 * 1024
LARGE = 16 * 1024 * 1024
DAY = 86400

BASE = "dc=example,dc=com"
READER = "cn=reader," + BASE
STAFF = "cn=staff,ou=groups," + BASE
NETADMINS = "cn=netadmins,ou=groups," + BASE
WIDE = 2000                 # groups of one user, above the 1024 of the old fixed array
WIDE_REPLY_TIMEOUT = 120.0  # the login of the user with WIDE groups: WIDE + 1 groupOfNames searches, and others
LDAP_WAIT = "25"            # LDAP_CONNECT_TIMEOUT (ldap3: also the wait for each answer) for the tests with long waits
FAIL_CPU = 4.0 if LINUX else 5.0  # a FAIL reply has a 1 s delay without CPU time; off Linux, the wait of the old test
# the wide login: a search for the user, one for its groups, one for the groups of each group, and a few more
WIDE_SEARCHES = WIDE + 16
SLAPD_CPU = 5.0             # the CPU time of slapd for the other logins of a test
FALLBACK_PERIOD = 60        # the default "authentication fallback period"
# the external module starts a back-end process when all are busy (up to 20): about 0.4 s of CPU time for ldap3
FIXED_CHILDS = "\t\tchilds min = 4\n\t\tchilds max = 4\n"
ALICE, BOB, DAVE = (f"uid={uid},ou=people,{BASE}" for uid in ("alice", "bob", "dave"))
QUOTE_GROUP = 'cn=q\\"r,ou=groups,' + BASE
COMMA_GROUP = 'cn=a\\,b,ou=groups,' + BASE
BLOCKED_GROUP = 'cn=c\\,d,ou=groups,' + BASE
ESCAPED_GROUP = 'cn=e\\,f,ou=groups,' + BASE
# memberOf as in Active Directory (OpenLDAP has it only with the memberof overlay), sshPublicKey as in openssh-lpk
EXTRA_SCHEMA = """\
attributetype ( 1.2.840.113556.1.2.102 NAME 'memberOf' SUP distinguishedName )
attributetype ( 1.3.6.1.4.1.24552.500.1.1.1.13 NAME 'sshPublicKey' EQUALITY octetStringMatch
	SYNTAX 1.3.6.1.4.1.1466.115.121.1.40 )
"""
# slapd -d 256 logs 'conn=1000 fd=12 TLS established ...' and 'conn=1000 op=1 BIND dn="..." method=128' (simple)
CLEAR_TEXT_WARNING = "the connection to the LDAP server has no TLS: the binds send the passwords in clear text"
# runs the back-end argv[1]; on SIGUSR1 it writes the number of its ldap3.Connection objects to argv[2]
COUNT_CONNECTIONS = """\
import gc, os, runpy, signal, sys
script, out = sys.argv[1:3]

def count(*_):
    import ldap3
    gc.collect()
    with open(out + ".tmp", "w") as f:
        f.write(str(sum(isinstance(o, ldap3.Connection) for o in gc.get_objects())))
    os.replace(out + ".tmp", out)

signal.signal(signal.SIGUSR1, count)
# the daemon can start the back-end with SIGUSR1 blocked
signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGUSR1})
sys.argv = [script]
sys.path.insert(0, os.path.dirname(script))
runpy.run_path(script, run_name="__main__")
"""
TLS_OR_BIND = re.compile(r'conn=(\d+) (?:fd=\d+ (TLS) established|op=\d+ BIND dn="([^"]*)" method=128)')
# an acl for Slapd: the root DSE without supportedExtension, so the server does not offer password modify (RFC 3062)
NO_PASSWORD_MODIFY = 'access to dn.base="" attrs=supportedExtension by * none\n'
# slapd -d 256 logs 'conn=1000 op=0 EXT oid=1.3.6.1.4.1.1466.20037' for a StartTLS request
START_TLS_OID = "1.3.6.1.4.1.1466.20037"

ACCESS = """\
access to attrs=userPassword by self write by anonymous auth by * none
access to * by users read by * none"""
# for a back-end without LDAP_USER: only an anonymous client can search, the users can only bind
ANONYMOUS_ONLY = """\
access to attrs=userPassword by anonymous auth by * none
access to * by anonymous read by * none"""
# only LDAP_USER can search, the users can only bind
READER_ONLY = f"""\
access to attrs=userPassword by anonymous auth by * none
access to * by dn.exact="{READER}" read by * none"""


def ssh_ed25519_key(comment):
    """An OpenSSH public key line ("ssh-ed25519 <base64> comment"), the key itself made up."""
    def string(b):
        return struct.pack("!I", len(b)) + b
    blob = string(b"ssh-ed25519") + string(bytes(range(32)))
    return f"ssh-ed25519 {base64.b64encode(blob).decode()} {comment}"


# values that contain the quote, the separator or a line break of the list format
NINA_KEY = ssh_ed25519_key('nina "laptop", 2026')
PETE_KEY = ssh_ed25519_key("pete") + "\nmore"

SLAPD_CONF = string.Template("""\
include $core
include $cosine
include $inetorgperson
include $nis
include $tacacs
include $extra
$modules
sizelimit $sizelimit
$tls
pidfile $pidfile
argsfile $argsfile

${acl}access to dn.base="" $root_dse
access to dn.base="cn=Subschema" by * read
$access

database mdb
suffix "$base"
directory $db
$database
""")

LDIF = string.Template("""\
dn: $base
objectClass: dcObject
objectClass: organization
o: Example
dc: example

dn: ou=people,$base
objectClass: organizationalUnit
ou: people

dn: ou=groups,$base
objectClass: organizationalUnit
ou: groups

dn: $reader
objectClass: organizationalRole
objectClass: simpleSecurityObject
cn: reader
userPassword: readerpw

dn: uid=alice,ou=people,$base
objectClass: inetOrgPerson
uid: alice
cn: Alice
sn: Alice
userPassword: alicepw

dn: uid=bob,ou=people,$base
objectClass: inetOrgPerson
uid: bob
cn: Bob
sn: Bob
userPassword: bobpw

dn: uid=carol,ou=people,$base
objectClass: inetOrgPerson
uid: carol
cn: Carol
sn: Carol
userPassword: carolpw

dn: uid=dave,ou=people,$base
objectClass: inetOrgPerson
uid: dave
cn: Dave
sn: Dave
userPassword: davepw

dn: cn=netadmins,ou=groups,$base
objectClass: groupOfNames
cn: netadmins
member: uid=alice,ou=people,$base

dn: $staff
objectClass: groupOfNames
cn: staff
member: cn=netadmins,ou=groups,$base
member: uid=dave,ou=people,$base

dn: uid=erin,ou=people,$base
objectClass: inetOrgPerson
objectClass: tacacsAccount
uid: erin
cn: Erin
sn: Erin
userPassword: erinpw

dn: uid=frank,ou=people,$base
objectClass: inetOrgPerson
objectClass: shadowAccount
objectClass: tacacsAccount
uid: frank
cn: Frank
sn: Frank
userPassword: frankpw
shadowExpire: 1

dn: uid=grace,ou=people,$base
objectClass: inetOrgPerson
objectClass: shadowAccount
uid: grace
cn: Grace
sn: Grace
userPassword: gracepw
shadowExpire: -1

dn: uid=heidi,ou=people,$base
objectClass: inetOrgPerson
objectClass: shadowAccount
uid: heidi
cn: Heidi
sn: Heidi
userPassword: heidipw
shadowExpire: 1

dn: uid=milo,ou=people,$base
objectClass: inetOrgPerson
objectClass: posixAccount
uid: milo
cn: Milo
sn: Milo
uidNumber: 5001
gidNumber: 5000
homeDirectory: /home/milo
userPassword: milopw

dn: cn=users,ou=groups,$base
objectClass: posixGroup
cn: users
gidNumber: 5000

dn: cn=x\\"\\,\\"admins,ou=groups,$base
objectClass: posixGroup
cn: x","admins
gidNumber: 5001
memberUid: milo

dn: uid=nina,ou=people,$base
objectClass: inetOrgPerson
objectClass: extensibleObject
uid: nina
cn: Nina
sn: Nina
userPassword: ninapw
sshPublicKey: $nina_key

dn: $quote_group
objectClass: organizationalRole
cn: q"r

dn: uid=oscar,ou=people,$base
objectClass: inetOrgPerson
objectClass: extensibleObject
uid: oscar
cn: Oscar
sn: Oscar
userPassword: oscarpw
memberOf: $quote_group
memberOf: $staff

dn: $comma_group
objectClass: organizationalRole
cn: a,b

dn: uid=kit,ou=people,$base
objectClass: inetOrgPerson
objectClass: extensibleObject
uid: kit
cn: Kit
sn: Kit
userPassword: kitpw
memberOf: $comma_group

dn: $blocked_group
objectClass: organizationalRole
cn: c,d

dn: uid=tess,ou=people,$base
objectClass: inetOrgPerson
objectClass: extensibleObject
uid: tess
cn: Tess
sn: Tess
userPassword: tesspw
memberOf: $staff
memberOf: $blocked_group

dn: uid=pete,ou=people,$base
objectClass: inetOrgPerson
objectClass: extensibleObject
uid: pete
cn: Pete
sn: Pete
userPassword: petepw
sshPublicKey:: $pete_key

dn: $escaped_group
objectClass: organizationalRole
cn: e,f

dn: uid=kiri,ou=people,$base
objectClass: inetOrgPerson
objectClass: extensibleObject
uid: kiri
cn: Kiri
sn: Kiri
userPassword: kiripw
memberOf: $escaped_group
""").substitute(base=BASE, reader=READER, staff=STAFF, quote_group=QUOTE_GROUP, comma_group=COMMA_GROUP,
               blocked_group=BLOCKED_GROUP, escaped_group=ESCAPED_GROUP, nina_key=NINA_KEY,
               pete_key=base64.b64encode(PETE_KEY.encode()).decode())

# for start(ldif=...): kim is a posixAccount in the group users (1000), and in netadmins (1001) by memberUid
POSIX_ENTRIES = string.Template("""
dn: ou=posix,$base
objectClass: organizationalUnit
ou: posix

dn: uid=kim,ou=people,$base
objectClass: inetOrgPerson
objectClass: posixAccount
uid: kim
cn: kim
sn: kim
userPassword: kimpw
uidNumber: 2000
gidNumber: 1000
homeDirectory: /home/kim

dn: cn=users,ou=posix,$base
objectClass: posixGroup
cn: users
gidNumber: 1000

dn: cn=netadmins,ou=posix,$base
objectClass: posixGroup
cn: netadmins
gidNumber: 1001
memberUid: kim
""").substitute(base=BASE)


# a posixAccount and its posixGroup, for the posixGroup lookup of ldapmavis-mt
POSIX_LDIF = string.Template("""
dn: uid=ivan,ou=people,$base
objectClass: inetOrgPerson
objectClass: posixAccount
uid: ivan
cn: Ivan
sn: Ivan
uidNumber: 1005
gidNumber: 1005
homeDirectory: /home/ivan
userPassword: ivanpw

dn: cn=ops,ou=groups,$base
objectClass: posixGroup
cn: ops
gidNumber: 1005
memberUid: ivan
""").substitute(base=BASE)


def match_error(name, dn):
    """The stderr line of ldapmavis-mt for a PCRE2_ERROR_MATCHLIMIT of the group regex name; MAVIS logs it."""
    return f'{name}: PCRE2 error -47 (match limit exceeded) for group "{dn}": group skipped\n'


def slapd_arg(value):
    """A slapd.conf argument or tac_plus-ng string: double quotes keep blanks, a backslash escapes a quote or a backslash."""
    escaped = value.replace("\\", "\\\\").replace('"', '\\"')
    return f'"{escaped}"'


def person(uid, extra=""):
    """An LDIF entry for a user of one test, password <uid>pw; extra: more lines."""
    return (f"\ndn: uid={uid},ou=people,{BASE}\nobjectClass: inetOrgPerson\n{extra}"
            f"uid: {uid}\ncn: {uid}\nsn: {uid}\nuserPassword: {uid}pw\n")


def krb_schema(syntax="1.3.6.1.4.1.1466.115.121.1.24 EQUALITY generalizedTimeMatch"):
    """The slapd.conf line of krbPasswordExpiration; syntax: its SYNTAX and rules (default: GeneralizedTime)."""
    return f"attributetype ( 2.16.840.1.113719.1.301.4.6.1 NAME 'krbPasswordExpiration' SYNTAX {syntax} SINGLE-VALUE )"


def generalized_time(t, fmt="%Y%m%d%H%M%S", zone="Z", offset=0):
    """POSIX time t as an LDAP GeneralizedTime: fmt (strftime) of the clock offset seconds east of UTC, then zone."""
    # datetime, not gmtime(): POSIX time has no leap seconds, also with TZ=right/UTC
    return (datetime.datetime(1970, 1, 1) + datetime.timedelta(seconds=t + offset)).strftime(fmt) + zone


def long_fraction(t):
    """POSIX time t as a GeneralizedTime with a fraction of the hour of 20 digits; t % 3600 % 9 is not 0.

    Its first nine digits give a time before t.
    """
    digits = -(-(t % 3600) * 10 ** 20 // 3600)  # rounded up
    return generalized_time(t - t % 3600, f"%Y%m%d%H.{digits:020d}")


def printable(value):
    """The bytes value as a back-end writes it to stderr: other bytes than printable ASCII as \\xHH."""
    return "".join(chr(b) if 32 <= b < 127 else f"\\x{b:02x}" for b in value)


def not_a_generalized_time(value, dn):
    """The stderr line of a back-end for a krbPasswordExpiration that is not a GeneralizedTime."""
    return f'krbPasswordExpiration "{value}" of {dn} is not a GeneralizedTime: no expiry'


def perl_string(value):
    """value as a Perl string literal: TLS_OPTIONS of the Perl back-end is Perl source."""
    return "'" + value.replace("\\", "\\\\").replace("'", "\\'") + "'"


def perl_exec(case, script, stderr_log=None):
    """The exec line of a Perl back-end; stderr_log: a file for its stderr, which MAVIS logs to syslog only."""
    if not stderr_log:
        return f'"{PERL}" "perl" "{script}"'
    name = os.path.basename(stderr_log) + ".sh"
    wrapper = case.scratch_file(name, f'#!/bin/sh\nexec "{PERL}" "{script}" 2>>"{stderr_log}"\n', mode=0o755)
    return f'"{wrapper}" "{name}"'


def wait_for_idle_close(slapd):
    """Wait until slapd closed a connection for its idletimeout."""
    deadline = time.monotonic() + START_TIMEOUT
    while time.monotonic() < deadline:
        with open(slapd.log, errors="replace") as f:
            if "closed (idletimeout)" in f.read():
                return
        select.select([], [], [], 0.1)
    raise AssertionError("slapd closed no connection for its idletimeout")


def first_existing(paths):
    return next((p for p in paths if os.path.isdir(p)), None)


def ppolicy_module():
    """The slapd.conf lines for the ppolicy overlay, None if slapd has no such module."""
    for d in MODULE_DIRS:
        if glob.glob(os.path.join(d, "ppolicy.*")):
            # OpenLDAP 2.4 has the schema in a file, 2.5 and later in the module
            schema = os.path.join(first_existing(SCHEMA_DIRS) or "", "ppolicy.schema")
            include = f"include {slapd_arg(schema)}\n" if os.path.isfile(schema) else ""
            return f"modulepath {slapd_arg(d)}\nmoduleload ppolicy\n{include}"
    return None


def modules():
    """moduleload lines for the mdb back-end, empty if slapd has it built in."""
    for d in MODULE_DIRS:
        if glob.glob(os.path.join(d, "back_mdb.*")):
            return f"modulepath {slapd_arg(d)}\nmoduleload back_mdb"
    return ""


def backend_pids(d, program):
    """The process IDs of the back-end processes of daemon d that run program (executable or script)."""
    pids = []
    for pid in d.descendants():
        try:
            with open(f"/proc/{pid}/cmdline", "rb") as f:
                if program.encode() in f.read().split(b"\0"):
                    pids.append(pid)
        except OSError:
            continue
    return pids


def backend_pid(d, program):
    """The process ID of the back-end process of daemon d that runs program (executable or script)."""
    pids = backend_pids(d, program)
    if not pids:
        raise AssertionError(f"no process of {program}")
    return pids[0]


def backend_fds(d, program):
    """The number of open files of the back-end process of daemon d that runs program (executable or script)."""
    return len(os.listdir(f"/proc/{backend_pid(d, program)}/fd"))


def perl_ldap():
    """The Perl back-end needs Net::LDAP and IO::Socket::SSL."""
    try:
        return subprocess.run([PERL, "-MNet::LDAP", "-MIO::Socket::SSL", "-e", "1"], stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL, check=False).returncode == 0
    except OSError:
        return False


def perl_resolves(address):
    """True if IO::Socket::IP of the Perl back-ends resolves address: it asks getaddrinfo() with AI_ADDRCONFIG.

    glibc then skips IPv6 if the host has an IPv4 address other than 127.0.0.1 and no IPv6 address other than ::1.
    """
    try:
        socket.getaddrinfo(address, None, type=socket.SOCK_STREAM, flags=socket.AI_ADDRCONFIG)
    except socket.gaierror:
        return False
    return True


def python_ldap3():
    """The Python back-end needs the ldap3 module."""
    try:
        return subprocess.run([PYTHON, "-c", "import ldap3"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                              check=False).returncode == 0
    except OSError:
        return False


def ldap3_matches_ip():
    """True if the host name check of ldap3 accepts an IP address SAN.

    ldap3 2.9.1 on Python 3.12 does so only with backports.ssl_match_hostname 3.5.0.1 or later.
    """
    probe = ("from ldap3.core.tls import match_hostname\n"
             "match_hostname({'subjectAltName': (('IP Address', '127.0.0.1'),)}, '127.0.0.1')")
    return subprocess.run([PYTHON, "-c", probe], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                          check=False).returncode == 0


def libldap():
    """The libldap of ldapmavis-mt; ctypes.util.find_library needs the development files on some systems."""
    try:
        out = subprocess.run(["ldd", LDAPMAVIS], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=False).stdout
    except OSError:  # no ldd, e.g. on macOS
        out = b""
    m = re.search(rb"^\s*libldap\S*\s+=>\s+(/\S+)", out, re.MULTILINE)
    name = m.group(1).decode() if m else ctypes.util.find_library("ldap")
    if name is None:  # ctypes.CDLL(None) is the Python binary, which has no ldap_* symbols
        raise AssertionError("cannot find libldap")
    return name


def accepts_tls12(port):
    """True if the TLS server on 127.0.0.1:port completes a TLS 1.2 handshake."""
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    ctx.maximum_version = ssl.TLSVersion.TLSv1_2
    try:
        with socket.create_connection(("127.0.0.1", port), timeout=5.0) as sock, ctx.wrap_socket(sock):
            return True
    except (ssl.SSLError, ConnectionResetError):  # an alert, or a reset without one
        return False


def libldap_tls_package():
    """The TLS library that libldap uses, for example "OpenSSL" or "GnuTLS"."""
    lib = ctypes.CDLL(libldap())
    lib.ldap_get_option.argtypes = (ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p)
    value = ctypes.c_char_p()
    if lib.ldap_get_option(None, LDAP_OPT_X_TLS_PACKAGE, ctypes.byref(value)) != 0 or value.value is None:
        raise AssertionError("libldap does not tell its TLS package")
    package = value.value.decode()
    lib.ldap_memfree(value)
    return package


def accept_thread(accept):
    """A started daemon thread that runs accept, the accept() loop of a listener; stop it with stop_listener()."""
    thread = threading.Thread(target=accept, daemon=True)
    thread.start()
    return thread


def stop_listener(sock, thread):
    """End the accept() loop of thread on the listening socket sock, then close sock."""
    # join() before close(): after shutdown(), musl accept4() calls accept() again with the same descriptor number
    try:
        sock.shutdown(socket.SHUT_RDWR)
    except OSError:
        pass
    thread.join(10)
    if thread.is_alive():
        raise AssertionError("the accept() thread did not end after shutdown()")
    sock.close()


def shut(*socks):
    """shutdown(SHUT_RDWR) of each socket: a recv() or send() on it in another thread returns at once."""
    for sock in socks:
        try:
            sock.shutdown(socket.SHUT_RDWR)
        except OSError:
            pass    # not connected (a reset)


class Relay:
    """The two threads of one connection of a proxy: to_server() and to_client(), each a function without arguments.

    The threads shut a socket down, they do not close it: the other thread can still use it, and a new socket can get
    the same descriptor number after a close. The thread that ends last closes both sockets.
    """

    def __init__(self, client, server, to_server, to_client):
        self.socks = (client, server)
        self.running = 2
        self.lock = threading.Lock()
        self.threads = [threading.Thread(target=self.run, args=(f,), name="relay", daemon=True)
                        for f in (to_server, to_client)]
        for t in self.threads:
            t.start()

    def run(self, copy):
        try:
            copy()
        except BaseException as e:
            self.shut()     # the other thread can wait in recv() for ever
            if not isinstance(e, OSError):  # a reset, or a send after a shutdown
                raise
        finally:
            with self.lock:     # shut() of another thread must not get a closed descriptor
                self.running -= 1
                if not self.running:
                    for sock in self.socks:
                        sock.close()

    def shut(self):
        """Shut both sockets down, if the threads did not close them yet; for each thread but the two of the relay."""
        with self.lock:
            if self.running:
                shut(*self.socks)

    def stop(self):
        """End the connection: shut both sockets down, and wait for both threads."""
        self.shut()
        for t in self.threads:
            t.join(10)
            if t.is_alive():
                raise AssertionError("a relay thread did not end after shutdown()")


def fail_on_thread_exceptions(case):
    """An exception in a thread (a relay, a proxy, a peer) fails test case. Call it in setUp(): the check is the last
    cleanup, after the daemons and servers of the test stopped. It waits for the relay and peer connection threads that
    the test started: such a thread often fails at the end of its connection."""
    errors, before = [], set(threading.enumerate())
    hook = threading.excepthook
    threading.excepthook = lambda args: errors.append(f"thread {args.thread.name if args.thread else '?'}: "
                                                      + "".join(traceback.format_exception(args.exc_value)))

    def check():
        try:
            for t in set(threading.enumerate()) - before:
                if t.name in ("relay", "peer"):
                    t.join(10)
                    if t.is_alive():
                        errors.append(f"a {t.name} thread did not end after the test")
        finally:
            threading.excepthook = hook
        if errors:
            case.fail("exceptions in the threads of the test:\n" + "\n".join(errors))
    case.addCleanup(check)


class Timeval(ctypes.Structure):
    _fields_ = (("tv_sec", ctypes.c_long), ("tv_usec", ctypes.c_long))


class Berval(ctypes.Structure):
    _fields_ = (("bv_len", ctypes.c_ulong), ("bv_val", ctypes.c_char_p))


def libldap_set_password(url, dn, old, new):
    """dn binds with the password old and sets the password new (password modify, RFC 3062), with libldap."""
    lib = ctypes.CDLL(libldap())
    lib.ldap_initialize.argtypes = (ctypes.POINTER(ctypes.c_void_p), ctypes.c_char_p)
    lib.ldap_set_option.argtypes = (ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p)
    lib.ldap_simple_bind_s.argtypes = (ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p)
    lib.ldap_passwd_s.argtypes = (ctypes.c_void_p, *[ctypes.POINTER(Berval)] * 4, ctypes.c_void_p, ctypes.c_void_p)
    lib.ldap_unbind_ext_s.argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p)
    ld = ctypes.c_void_p()
    if lib.ldap_initialize(ctypes.byref(ld), url.encode()) != 0:
        raise AssertionError("ldap_initialize failed")
    try:
        version, timeout = ctypes.c_int(3), Timeval(5, 0)
        lib.ldap_set_option(ld, LDAP_OPT_PROTOCOL_VERSION, ctypes.byref(version))
        lib.ldap_set_option(ld, LDAP_OPT_NETWORK_TIMEOUT, ctypes.byref(timeout))
        rc = lib.ldap_simple_bind_s(ld, dn.encode(), old.encode())
        if rc != 0:
            raise AssertionError(f"bind of {dn}: LDAP result {rc}")
        user, oldpw, newpw = (Berval(len(v.encode()), v.encode()) for v in (dn, old, new))
        rc = lib.ldap_passwd_s(ld, ctypes.byref(user), ctypes.byref(oldpw), ctypes.byref(newpw), ctypes.byref(Berval()),
                               None, None)
        if rc != 0:
            raise AssertionError(f"password modify of {dn}: LDAP result {rc}")
    finally:
        lib.ldap_unbind_ext_s(ld, None, None)


def listener_address(addresses, client):
    """The address that client(port) connects to first, with a listener on each of addresses (one port); None if it
    connects to none of them. Each listener closes the connection that it accepts."""
    port = free_port(addresses[0])
    listeners = []
    try:
        for addr in addresses:     # SO_REUSEADDR: host mode, port in TIME_WAIT on an address after the pick
            listeners.append(socket.create_server((addr, port), family=socket.AF_INET6 if ":" in addr else socket.AF_INET))
    except BaseException:
        for s in listeners:
            s.close()
        raise
    errors = []

    def run():
        try:
            client(port)
        except Exception as e:  # the caller raises it
            errors.append(e)
    thread = threading.Thread(target=run)
    thread.start()
    found = None
    try:
        deadline = time.monotonic() + 30
        while found is None and time.monotonic() < deadline:
            alive = thread.is_alive()
            ready, _, _ = select.select(listeners, [], [], 0.1 if alive else 0)
            if ready:
                conn, _ = ready[0].accept()
                conn.close()
                found = ready[0].getsockname()[0]
            elif not alive:
                break
    finally:
        # closed listeners end a client that waits
        for s in listeners:
            s.close()
        thread.join(60)
    if thread.is_alive():
        raise AssertionError("the client of the address probe did not end")
    if errors:
        raise errors[0]
    return found


class ListenerAddress(unittest.TestCase):
    @unittest.skipUnless(ipv6_available(), "no IPv6")
    @unittest.skipIf(portspace.in_host_mode(), "host mode: an earlier run can leave the number in TIME_WAIT on ::1")
    def test_port_in_time_wait_on_the_second_address(self):
        """Host mode after an earlier run: the number is free on ::1 and in TIME_WAIT on 127.0.0.1."""
        port = free_port("127.0.0.1")
        with socket.create_server(("127.0.0.1", port)) as listener, \
                socket.create_connection(("127.0.0.1", port), timeout=10) as client:
            listener.accept()[0].close()    # the side of the port closes first: it keeps TIME_WAIT
            self.assertEqual(client.recv(1), b"")
        fd, counter = tempfile.mkstemp(dir=os.environ.get("TACTEST_WORKDIR"))
        os.close(fd)
        self.addCleanup(os.unlink, counter)
        ports = []

        def client(p):
            ports.append(p)
            socket.create_connection(("127.0.0.1", p), timeout=10).close()
        self.addCleanup(candidate_ports.cache_clear)    # the numbers of the run again
        with unittest.mock.patch.dict(os.environ, {portspace.RANGES: "%d-%d" % (port, port), portspace.COUNTER: counter}):
            candidate_ports.cache_clear()
            found = listener_address(["::1", "127.0.0.1"], client)
        self.assertEqual((found, ports), ("127.0.0.1", [port]))


def libldap_bind(port):
    """An anonymous bind of the libldap of ldapmavis-mt to ldap://localhost:port."""
    lib = ctypes.CDLL(libldap())
    lib.ldap_initialize.argtypes = (ctypes.POINTER(ctypes.c_void_p), ctypes.c_char_p)
    lib.ldap_set_option.argtypes = (ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p)
    lib.ldap_simple_bind_s.argtypes = (ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p)
    lib.ldap_unbind_ext_s.argtypes = (ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p)
    ld = ctypes.c_void_p()
    if lib.ldap_initialize(ctypes.byref(ld), f"ldap://localhost:{port}".encode()) != 0:
        raise AssertionError("ldap_initialize failed")
    try:
        version, timeout = ctypes.c_int(3), Timeval(5, 0)
        lib.ldap_set_option(ld, LDAP_OPT_PROTOCOL_VERSION, ctypes.byref(version))
        lib.ldap_set_option(ld, LDAP_OPT_NETWORK_TIMEOUT, ctypes.byref(timeout))
        # the listener closes the connection, so the bind fails at once
        lib.ldap_simple_bind_s(ld, None, None)
    finally:
        lib.ldap_unbind_ext_s(ld, None, None)


class Slapd:
    """slapd on 127.0.0.1, configuration and database in directory/"slapd data" (the blank tests the quoting)."""

    def __init__(self, directory, entries="", tls="", starttls=False, root_dse="by * read", access=ACCESS, *, acl="",
                 sizelimit="unlimited", addr="127.0.0.1", database="", modules_more="", ldapi=False, port=None,
                 program=SLAPD):
        """entries: more LDIF entries; tls: TLS lines for slapd.conf, with them slapd listens on ldaps:// only, or on
        ldap:// for StartTLS; root_dse: the "by" clauses of the root DSE.

        access: the global access lines of slapd.conf; acl, sizelimit: see slapd.conf. addr: the server address.
        database: more lines for the database section, for example limits; modules_more: more module lines.
        ldapi: also listen on a Unix socket. port: the port of url (default: from free_port()), also before start().
        program: the slapd executable.
        """
        self.program = program
        self.scheme = "ldaps" if tls and not starttls else "ldap"
        self.addr = addr
        self.port = port or free_port(addr)     # before the directories: a failed pick leaves none
        # a short directory: the path of a Unix socket has a limit of about 100 bytes
        self.ldapi_dir = tempfile.mkdtemp(prefix="ldapi-") if ldapi else None
        directory = os.path.join(directory, "slapd data")
        os.mkdir(directory)
        self.dir = directory
        self.proc = None
        self.log = os.path.join(directory, "slapd.log")
        self.conf = os.path.join(directory, "slapd.conf")
        schema = first_existing(SCHEMA_DIRS)
        if schema is None:
            raise AssertionError(f"no OpenLDAP schema directory in {SCHEMA_DIRS}")
        paths = {n: os.path.join(schema, n + ".schema") for n in ("core", "cosine", "inetorgperson", "nis")}
        paths.update(tacacs=TACACS_SCHEMA)
        paths.update(pidfile=os.path.join(directory, "slapd.pid"), argsfile=os.path.join(directory, "slapd.args"),
                     db=os.path.join(directory, "db"), extra=os.path.join(directory, "extra.schema"))
        with open(self.conf, "w") as f:
            f.write(SLAPD_CONF.substitute({k: slapd_arg(v) for k, v in paths.items()},
                                          modules=modules() + "\n" + modules_more, tls=tls, root_dse=root_dse,
                                          access=access, base=BASE, acl=acl, sizelimit=sizelimit,
                                          database=database))
        with open(paths["extra"], "w") as f:
            f.write(EXTRA_SCHEMA)
        os.mkdir(os.path.join(directory, "db"))
        ldif = os.path.join(directory, "data.ldif")
        with open(ldif, "w") as f:
            f.write(LDIF + entries)
        p = subprocess.run([program, "-T", "add", "-f", self.conf, "-l", ldif], stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, check=False)
        if p.returncode:
            raise AssertionError("slapadd failed:\n" + p.stdout.decode("utf-8", "replace"))

    @property
    def url(self):
        host = f"[{self.addr}]" if ":" in self.addr else self.addr
        return f"{self.scheme}://{host}:{self.port}"

    @property
    def ldapi_url(self):
        return "ldapi://" + urllib.parse.quote(os.path.join(self.ldapi_dir, "s"), safe="")

    def start(self):
        """Start slapd on the port of url; a restart keeps it."""
        offset = os.path.getsize(self.log) if os.path.exists(self.log) else 0
        with open(self.log, "ab") as log:
            # -d keeps slapd in the foreground; 256 logs the connections and operations
            urls = self.url + "/" + (" " + self.ldapi_url if self.ldapi_dir else "")
            self.proc = subprocess.Popen([self.program, "-d", "256", "-h", urls, "-f", self.conf],
                                         stdout=log, stderr=log, stdin=subprocess.DEVNULL)
        if self.started(offset):
            return
        self.end()
        text = self.log_after(offset)
        self.stop()
        raise AssertionError(f"slapd did not start on {self.url}:\n{text[-3000:]}")

    def started(self, offset):
        """slapd bound its port (its log after offset says "slapd starting") and accepts, before START_TIMEOUT."""
        deadline = time.monotonic() + START_TIMEOUT
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                return False
            # without "slapd starting", a connection can go to another process on the port
            if "slapd starting" in self.log_after(offset) and self.accepts():
                return True
            select.select([], [], [], 0.05)
        return False

    def log_after(self, offset):
        with open(self.log, "rb") as f:
            f.seek(offset)
            return f.read().decode("utf-8", "replace")

    def accepts(self):
        """The TCP listener and, with ldapi, the Unix socket accept a connection."""
        with socket.socket(socket.AF_INET6 if ":" in self.addr else socket.AF_INET) as s:
            if s.connect_ex((self.addr, self.port)):
                return False
        if not self.ldapi_dir:
            return True
        with socket.socket(socket.AF_UNIX) as s:
            return s.connect_ex(os.path.join(self.ldapi_dir, "s")) == 0

    def open_connections(self):
        """The IDs of the client connections that slapd accepted and did not close, from its log."""
        with open(self.log, errors="replace") as f:
            text = f.read()
        return set(re.findall(r"conn=(\d+) fd=\d+ ACCEPT", text)) - set(re.findall(r"conn=(\d+) fd=\d+ closed", text))
    def binds(self):
        """(DN, TLS) for each simple bind with a name, from the log; TLS: the connection had TLS before the bind."""
        with open(self.log, errors="replace") as f:
            text = f.read()
        binds = []
        # a restarted slapd counts its connections from the start again
        for run in text.split("slapd starting"):
            tls = set()
            for conn, established, dn in TLS_OR_BIND.findall(run):
                if established:
                    tls.add(conn)
                elif dn:
                    binds.append((dn, conn in tls))
        return binds

    def stop(self):
        self.end()
        if self.ldapi_dir:
            shutil.rmtree(self.ldapi_dir, ignore_errors=True)

    def end(self):
        """End the slapd process; stop() also removes the ldapi:// directory."""
        if self.proc is not None and self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(5)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def ber(tag, *parts):
    """A BER element with a definite length."""
    body = b"".join(parts)
    size = (len(body).bit_length() + 7) // 8
    length = bytes([len(body)]) if len(body) < 0x80 else bytes([0x80 | size]) + len(body).to_bytes(size, "big")
    return bytes([tag]) + length + body


def ber_split(data):
    """(tag, value, rest) of the first BER element of data, None while data holds only a part of it."""
    if len(data) < 2:
        return None
    tag, size, start = data[0], data[1], 2
    if size & 0x80:
        start += size & 0x7F
        if len(data) < start:
            return None
        size = int.from_bytes(data[2:start], "big")
    return (tag, data[start:start + size], data[start + size:]) if len(data) >= start + size else None


class StartTlsPeer:
    """An LDAP peer on ldap:// that accepts StartTLS, fails the handshake, and keeps the connection open.

    after_failure lists the operation tags that a client sent after the failed handshake (an unbind excepted),
    ops the operation tags (the request name for an extended request), hellos counts the ClientHello records.
    offer: the root DSE lists StartTLS.
    """

    SUCCESS = ber(0x0A, b"\0") + ber(0x04) + ber(0x04)
    ROOT_DSE = ber(0x64, ber(0x04), ber(0x30, ber(0x30, ber(0x04, b"supportedExtension"),
                                                  ber(0x31, ber(0x04, b"1.3.6.1.4.1.1466.20037")))))
    TLS_ALERT = bytes.fromhex("15030300020228")  # fatal handshake_failure

    def __init__(self, offer=True):
        self.sock = socket.create_server(("127.0.0.1", 0))
        self.url = f"ldap://127.0.0.1:{self.sock.getsockname()[1]}"
        self.root_dse = self.ROOT_DSE if offer else ber(0x64, ber(0x04), ber(0x30))
        self.after_failure = []
        self.ops = []
        self.hellos = 0
        self.thread = accept_thread(self.accept)

    def accept(self):
        while True:
            try:
                conn, _ = self.sock.accept()
            except OSError:
                return
            threading.Thread(target=self.serve, args=(conn,), name="peer", daemon=True).start()

    def serve(self, conn):
        data, failed = b"", False
        with conn, contextlib.suppress(OSError):    # the client closed or reset: end quietly, as Relay.run()
            while True:
                size = 5 + int.from_bytes(data[3:5], "big") if len(data) >= 5 else None
                if data[:1] in (b"\x15", b"\x16") and size and len(data) >= size:
                    # a TLS record: the ClientHello after the StartTLS response, or an alert of the client
                    if data[:1] == b"\x16":
                        self.hellos += 1
                        conn.sendall(self.TLS_ALERT)
                        failed = True
                    data = data[size:]
                    continue
                if data[:1] not in (b"", b"\x15", b"\x16", b"\x30"):
                    data = b""
                element = ber_split(data) if data[:1] == b"\x30" else None
                if element is None:
                    chunk = conn.recv(65536)
                    if not chunk:
                        return
                    data += chunk
                    continue
                _, message, data = element
                _, msgid, op = ber_split(message)
                msgid = ber(0x02, msgid)
                self.ops.append(ber_split(ber_split(op)[1])[1].decode() if op[0] == 0x77 else op[0])
                if failed and op[0] != 0x42:
                    self.after_failure.append(op[0])
                if op[0] == 0x42:  # unbind
                    return
                if op[0] == 0x60:  # bind
                    conn.sendall(ber(0x30, msgid, ber(0x61, self.SUCCESS)))
                elif op[0] == 0x63:  # search
                    conn.sendall(ber(0x30, msgid, self.root_dse) + ber(0x30, msgid, ber(0x65, self.SUCCESS)))
                elif op[0] == 0x77:  # extended: StartTLS
                    conn.sendall(ber(0x30, msgid, ber(0x78, self.SUCCESS, ber(0x8A, b"1.3.6.1.4.1.1466.20037"))))

    def stop(self):
        stop_listener(self.sock, self.thread)


class DropPeer:
    """An LDAP peer on ldap:// that accepts StartTLS (with ca) and closes the connection after it found alice.

    binds lists (DN, password, TLS) of each bind. A search with base "" gets an empty root DSE, a search for
    inetOrgPerson gets alice, any other search gets no entry. done: the search for alice also gets its result. path:
    a Unix socket (ldapi://) instead of TCP.
    """

    ALICE = ber(0x64, ber(0x04, f"uid=alice,ou=people,{BASE}".encode()), ber(0x30))

    def __init__(self, ca=None, done=True, path=None):
        self.context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        if ca:
            self.context.load_cert_chain(*ca.server)
        self.done = done
        if path:
            self.sock = socket.socket(socket.AF_UNIX)
            self.sock.bind(path)
            self.sock.listen()
            self.url = "ldapi://" + urllib.parse.quote(path, safe="")
        else:
            self.sock = socket.create_server(("127.0.0.1", 0))
            self.url = f"ldap://127.0.0.1:{self.sock.getsockname()[1]}"
        self.binds = []
        self.thread = accept_thread(self.accept)

    def accept(self):
        while True:
            try:
                conn, _ = self.sock.accept()
            except OSError:
                return
            threading.Thread(target=self.serve, args=(conn,), name="peer", daemon=True).start()

    def serve(self, conn):
        data, over_tls = b"", False
        try:
            while True:
                element = ber_split(data)
                if element is None:
                    chunk = conn.recv(65536)
                    if not chunk:
                        return
                    data += chunk
                    continue
                _, message, data = element
                _, msgid, op = ber_split(message)
                msgid = ber(0x02, msgid)
                tag, value, _ = ber_split(op)
                fields = []
                while value and ber_split(value):
                    _, field, value = ber_split(value)
                    fields.append(field)
                if tag == 0x42:  # unbind
                    return
                if tag == 0x60:  # bind: version, name, simple password
                    self.binds.append((fields[1].decode(), fields[2].decode(), over_tls))
                    conn.sendall(ber(0x30, msgid, ber(0x61, StartTlsPeer.SUCCESS)))
                elif tag == 0x63:  # search: base, scope, deref, size, time, types only, filter, attributes
                    entry = ber(0x64, ber(0x04), ber(0x30)) if not fields[0] else \
                        self.ALICE if b"inetOrgPerson" in fields[6] else b""
                    result = self.done or entry != self.ALICE
                    done = ber(0x30, msgid, ber(0x65, StartTlsPeer.SUCCESS)) if result else b""
                    conn.sendall((ber(0x30, msgid, entry) if entry else b"") + done)
                    if entry == self.ALICE:
                        return
                elif tag == 0x77:  # extended: StartTLS
                    conn.sendall(ber(0x30, msgid, ber(0x78, StartTlsPeer.SUCCESS, ber(0x8A, b"1.3.6.1.4.1.1466.20037"))))
                    conn = self.context.wrap_socket(conn, server_side=True)
                    over_tls = True
        except (OSError, ssl.SSLError):
            return
        finally:
            conn.close()

    def stop(self):
        stop_listener(self.sock, self.thread)


class AdPeer:
    """An LDAP peer on ldap:// with the root DSE of Active Directory and a user alice without a uid attribute.

    While down is set, the peer closes each new connection at once. The user search finds alice only with a
    sAMAccountName filter; the bind takes the passwords in passwords (readerpw and alicepw), and is busy for busypw.
    bind_errors: the diagnostic message of a failed bind for a password. The peer refuses StartTLS; offer: the root
    DSE lists StartTLS. ops lists the tag of each request.
    filters: the filter (BER) of each search. answers: for a search whose filter contains a key, the entries and the
    result code of the value. reader_binds: the number of binds as the reader that succeed, then busy (None: all).
    modifies: the protocol op (BER) of each modify request. users: {login (bytes): entry} for a sAMAccountName search
    with that login; other logins find ALICE.
    """

    CAPABILITIES = ber(0x30, ber(0x04, b"supportedCapabilities"), ber(0x31, ber(0x04, b"1.2.840.113556.1.4.800")))
    OFFER = ber(0x30, ber(0x04, b"supportedExtension"), ber(0x31, ber(0x04, b"1.3.6.1.4.1.1466.20037")))
    MUST_CHANGE = b"80090308: LdapErr: DSID-0C09044E, comment: AcceptSecurityContext error, data 773, v4563"
    ALICE = ber(0x64, ber(0x04, b"cn=alice,cn=users," + BASE.encode()),
                ber(0x30, ber(0x30, ber(0x04, b"sAMAccountName"), ber(0x31, ber(0x04, b"alice")))))

    def __init__(self, offer=False):
        self.sock = socket.create_server(("127.0.0.1", 0))
        self.url = f"ldap://127.0.0.1:{self.sock.getsockname()[1]}"
        self.down = True
        self.offer = offer
        self.ops = []
        self.filters = []
        self.modifies = []
        self.answers = {}
        self.users = {}
        self.reader_binds = None
        self.passwords = {b"readerpw", b"alicepw"}
        self.bind_errors = {}
        self.thread = accept_thread(self.accept)

    def accept(self):
        while True:
            try:
                conn, _ = self.sock.accept()
            except OSError:
                return
            if self.down:
                conn.close()
            else:
                threading.Thread(target=self.serve, args=(conn,), name="peer", daemon=True).start()

    def serve(self, conn):
        data = b""
        with conn, contextlib.suppress(OSError):    # the client closed or reset: end quietly, as Relay.run()
            while True:
                element = ber_split(data)
                if element is None:
                    chunk = conn.recv(65536)
                    if not chunk:
                        return
                    data += chunk
                    continue
                _, message, data = element
                _, msgid, op = ber_split(message)
                msgid = ber(0x02, msgid)
                tag, value, _ = ber_split(op)
                self.ops.append(tag)
                fields = []
                while value and ber_split(value):
                    _, field, value = ber_split(value)
                    fields.append(field)
                if tag == 0x42:  # unbind
                    return
                if tag == 0x60:  # bind: version, name, simple password
                    code = b"\0" if fields[2] in self.passwords else b"\x33" if fields[2] == b"busypw" else b"\x31"
                    if fields[2] == b"readerpw" and self.reader_binds is not None:
                        code = b"\0" if self.reader_binds > 0 else b"\x33"
                        self.reader_binds -= 1
                    # the password mustchange: the AD error of a correct password that must change
                    diag = self.MUST_CHANGE if fields[2] == b"mustchange" else self.bind_errors.get(fields[2], b"")
                    conn.sendall(ber(0x30, msgid, ber(0x61, ber(0x0A, code), ber(0x04), ber(0x04, diag))))
                elif tag == 0x63:  # search: base, scope, deref, size, time, types only, filter, attributes
                    self.filters.append(fields[6])
                    attributes, rest = [], fields[7]
                    while rest and ber_split(rest):
                        _, attribute, rest = ber_split(rest)
                        attributes.append(attribute.lower())
                    # as AD: supportedCapabilities only for all attributes, "+" or the name itself
                    found = [self.CAPABILITIES] if not attributes or {b"+", b"supportedcapabilities"} & set(attributes) else []
                    if self.offer and (not attributes or b"supportedextension" in attributes):
                        found.append(self.OFFER)
                    root_dse = ber(0x64, ber(0x04), ber(0x30, *found))
                    entry = (root_dse if not fields[0] else b"" if b"sAMAccountName" not in fields[6] else
                             next((e for login, e in self.users.items() if ber(0x04, login) in fields[6]), self.ALICE))
                    entries, code = next((a for key, a in self.answers.items() if key in fields[6]),
                                         ((entry,) if entry else (), b"\0"))
                    conn.sendall(b"".join(ber(0x30, msgid, e) for e in entries) +
                                 ber(0x30, msgid, ber(0x65, ber(0x0A, code), ber(0x04), ber(0x04))))
                elif tag == 0x66:  # modify: the AD password change
                    self.modifies.append(op)
                    conn.sendall(ber(0x30, msgid, ber(0x67, StartTlsPeer.SUCCESS)))
                elif tag == 0x77:  # extended: StartTLS, refused as by a DC without a certificate (unavailable)
                    conn.sendall(ber(0x30, msgid, ber(0x78, ber(0x0A, b"\x34"), ber(0x04),
                                                      ber(0x04, b"Error initializing SSL/TLS"))))

    def stop(self):
        stop_listener(self.sock, self.thread)


def uid_entry(rdn, login, uids):
    """The search result entry (BER) for AdPeer with the sAMAccountName login and the uid values uids. The DN is rdn
    (bytes) with ",cn=users,<base>" after it, unless rdn ends with a backslash."""
    dn = rdn if rdn.endswith(b"\\") else rdn + b",cn=users," + BASE.encode()
    return ber(0x64, ber(0x04, dn),
               ber(0x30, ber(0x30, ber(0x04, b"sAMAccountName"), ber(0x31, ber(0x04, login.encode()))),
                   ber(0x30, ber(0x04, b"uid"), ber(0x31, *(ber(0x04, u) for u in uids)))))


def recv_exact(sock, n):
    """n bytes from sock, fewer only at the end of the stream."""
    data = b""
    while len(data) < n:
        chunk = sock.recv(n - len(data))
        if not chunk:
            break
        data += chunk
    return data


def ldap_message(sock):
    """The next LDAP message (BER) from sock as (bytes, message ID, protocol op tag), None at the end."""
    head = recv_exact(sock, 2)
    if len(head) < 2:
        return None
    long_form = head[1] & 0x80
    length = recv_exact(sock, head[1] & 0x7f) if long_form else b""
    if long_form and len(length) < head[1] & 0x7f:
        return None     # the stream ended in the message
    size = int.from_bytes(length, "big") if long_form else head[1]
    body = recv_exact(sock, size)
    if len(body) < size or size < 3 or size < 3 + body[1]:
        return None     # the stream ended in the message, or the message has no message ID and protocol op
    id_len = body[1]
    return head + length + body, int.from_bytes(body[2:2 + id_len], "big"), body[2 + id_len]


def abandoned_id(data):
    """The message ID that an AbandonRequest (bytes from ldap_message()) abandons."""
    body = data[2 + (data[1] & 0x7f if data[1] & 0x80 else 0):]
    n = 3 + body[1]     # the length of the abandoned message ID
    return int.from_bytes(body[n + 1:n + 1 + body[n]], "big")


class HoldingProxy:
    """A TCP proxy to slapd that holds back the answer to a search with `hold` in its request.

    `abandoned` is set when the client abandons that search.
    """

    def __init__(self, port, hold):
        self.upstream = ("127.0.0.1", port)
        self.hold = hold.encode()
        self.abandoned = threading.Event()
        self.sock = socket.create_server(("127.0.0.1", 0))
        self.url = f"ldap://127.0.0.1:{self.sock.getsockname()[1]}"
        self.thread = accept_thread(self.accept)

    def close(self):
        stop_listener(self.sock, self.thread)

    def accept(self):
        while True:
            try:
                client, _ = self.sock.accept()
            except OSError:
                return
            server = socket.create_connection(self.upstream)
            state = {"ids": set(), "lock": threading.Lock()}
            Relay(client, server, lambda c=client, s=server, st=state: self.to_server(c, s, st),
                  lambda c=client, s=server, st=state: self.to_client(s, c, st))

    def to_server(self, client, server, state):
        while (m := ldap_message(client)) is not None:
            data, msgid, op = m
            with state["lock"]:
                if op == 0x63 and self.hold in data:      # SearchRequest
                    state["ids"].add(msgid)
                elif op == 0x50 and abandoned_id(data) in state["ids"]:     # AbandonRequest
                    self.abandoned.set()
            server.sendall(data)
        shut(server)

    def to_client(self, server, client, state):
        while (m := ldap_message(server)) is not None:
            data, msgid, _ = m
            with state["lock"]:
                if msgid not in state["ids"]:
                    client.sendall(data)
        shut(client)


class BindProxy:
    """A TCP proxy to slapd on 127.0.0.1:port that calls before() before it sends on the first bind request of dn.

    The proxy listens on addr:listen (listen 0: a free port).
    """

    def __init__(self, port, dn, before, addr="127.0.0.1", listen=0):
        self.upstream = ("127.0.0.1", port)
        self.dn = dn.encode()
        self.before = before
        family = socket.AF_INET6 if ":" in addr else socket.AF_INET
        self.sock = socket.create_server((addr, listen), family=family)
        self.port = self.sock.getsockname()[1]
        self.url = f"ldap://127.0.0.1:{self.port}"
        self.thread = accept_thread(self.accept)

    def close(self):
        stop_listener(self.sock, self.thread)

    def accept(self):
        while True:
            try:
                client, _ = self.sock.accept()
            except OSError:
                return
            server = socket.create_connection(self.upstream)
            Relay(client, server, lambda c=client, s=server: self.to_server(c, s),
                  lambda c=client, s=server: StartTlsProxy.copy(s, c))

    def to_server(self, client, server):
        while (m := ldap_message(client)) is not None:
            data, _, op = m
            if op == 0x60 and self.dn in data and self.before:     # BindRequest
                try:
                    self.before()
                except OSError as e:    # Relay.run() ends the thread quietly for an OSError of a socket
                    raise AssertionError("before() failed") from e
                self.before = None
            server.sendall(data)
        shut(server)


class StartTlsProxy:
    """A TCP proxy to slapd on 127.0.0.1:port that answers some StartTLS requests itself.

    By default the proxy refuses StartTLS after any other request on the
    connection (operationsError), as slapd does while an earlier operation is
    still outstanding. unsupported: the proxy refuses each StartTLS
    (protocolError), as a server without StartTLS. After a StartTLS that it
    sends on, the proxy copies the bytes (TLS) without a check.
    ops has one list per connection: the tag of each request, STARTTLS_OID for StartTLS.
    """

    STARTTLS_OID = "1.3.6.1.4.1.1466.20037"

    def __init__(self, port, unsupported=False):
        self.upstream = ("127.0.0.1", port)
        self.unsupported = unsupported
        self.ops = []
        self.sock = socket.create_server(("127.0.0.1", 0))
        self.url = f"ldap://127.0.0.1:{self.sock.getsockname()[1]}"
        self.thread = accept_thread(self.accept)

    def close(self):
        stop_listener(self.sock, self.thread)

    def accept(self):
        while True:
            try:
                client, _ = self.sock.accept()
            except OSError:
                return
            server = socket.create_connection(self.upstream)
            state = {"ops": [], "starttls": None, "lock": threading.Lock()}
            self.ops.append(state["ops"])
            Relay(client, server, lambda c=client, s=server, st=state: self.to_server(c, s, st),
                  lambda c=client, s=server, st=state: self.to_client(s, c, st))

    @staticmethod
    def copy(source, destination):
        """Copy until the end of the stream; an OSError goes to Relay.run(), which shuts both sockets down."""
        while chunk := source.recv(65536):
            destination.sendall(chunk)
        destination.shutdown(socket.SHUT_WR)

    def to_server(self, client, server, state):
        while (m := ldap_message(client)) is not None:
            data, msgid, op = m
            starttls = op == 0x77 and self.STARTTLS_OID.encode() in data
            state["ops"].append(self.STARTTLS_OID if starttls else op)
            if starttls and (self.unsupported or len(state["ops"]) > 1):
                code, text = ((2, b"unsupported extended operation") if self.unsupported
                              else (1, b"cannot start TLS when operations are outstanding"))
                msgid = ber(0x02, msgid.to_bytes(msgid.bit_length() // 8 + 1, "big"))
                with state["lock"]:
                    client.sendall(ber(0x30, msgid, ber(0x78, ber(0x0A, bytes([code])), ber(0x04), ber(0x04, text))))
                continue
            if starttls:
                state["starttls"] = msgid
            server.sendall(data)
            if starttls:
                break
        self.copy(client, server)

    def to_client(self, server, client, state):
        while (m := ldap_message(server)) is not None:
            data, msgid, _ = m
            with state["lock"]:
                client.sendall(data)
            if msgid == state["starttls"]:
                break
        self.copy(server, client)


class DropProxy:
    """A TCP proxy to 127.0.0.1:port; when the first client sends after a second client sent, it closes the second.

    Only a client that sent data counts: the ServerPool of ldap3 opens connections without data to check the
    server. For the Python back-end, the first client is conn and the second one user_conn: the proxy closes
    user_conn when the group walk after the user bind starts. Set port before the first connection.
    """

    def __init__(self):
        self.sock = socket.create_server(("127.0.0.1", 0))
        self.url = "ldap://127.0.0.1:%d" % self.sock.getsockname()[1]
        self.port = None
        self.relays = []
        self.clients = []
        self.dropped = False
        self.lock = threading.Lock()
        self.thread = accept_thread(self.accept)

    def accept(self):
        while True:
            try:
                client, _ = self.sock.accept()
            except OSError:
                return
            server = socket.create_connection(("127.0.0.1", self.port))
            with self.lock:
                self.relays.append(Relay(client, server, lambda c=client, s=server: self.pump(c, s, True),
                                         lambda c=client, s=server: self.pump(s, c, False)))

    def pump(self, src, dst, client):
        while True:
            try:
                data = src.recv(65536)
            except OSError:
                data = b""
            with self.lock:     # accept() adds the relay of src under the lock
                relay = next(r for r in self.relays if src in r.socks)
                if data and client and relay not in self.clients:
                    self.clients.append(relay)
                if data and client and self.clients[0] is relay and len(self.clients) > 1 and not self.dropped:
                    self.dropped = True
                    self.clients[1].shut()
            if not data:
                shut(src, dst)
                return
            try:
                dst.sendall(data)
            except OSError:
                pass

    def stop(self):
        stop_listener(self.sock, self.thread)
        with self.lock:
            relays = list(self.relays)
        for relay in relays:
            relay.stop()


class SecondBoundaryProxy:
    """A TCP proxy to 127.0.0.1:port that holds the first TLS handshake answer of the server over a full second.

    After a ClientHello (client data that starts with a TLS handshake record), the proxy holds the answer of the
    server until 20 ms after the next full second of time.time(). With TLS 1.2 the client must then wait again,
    for the last server flight: the server sends it only after the next client flight, and the proxy holds it
    for 0.2 s more. The proxy does not hold an answer if the next full second is more than `limit` seconds after
    the ClientHello. forced counts the held answers. drop() closes all connections.
    """

    def __init__(self, port, limit):
        self.upstream = ("127.0.0.1", port)
        self.limit = limit
        self.forced = 0
        self.relays = []
        self.lock = threading.Lock()
        self.sock = socket.create_server(("127.0.0.1", 0))
        self.port = self.sock.getsockname()[1]
        self.thread = accept_thread(self.accept)

    def accept(self):
        while True:
            try:
                client, _ = self.sock.accept()
            except OSError:
                return
            server = socket.create_connection(self.upstream)
            state = {"hello": None, "answered": False, "flight": False, "held": False}
            with self.lock:
                self.relays.append(Relay(client, server,
                                         lambda c=client, s=server, st=state: self.to_server(c, s, st),
                                         lambda c=client, s=server, st=state: self.to_client(s, c, st)))

    @staticmethod
    def to_server(client, server, state):
        try:
            while data := client.recv(65536):
                if state["hello"] is None and data[:2] == b"\x16\x03":
                    state["hello"] = time.time()
                elif state["answered"]:
                    state["flight"] = True
                server.sendall(data)
        except OSError:
            pass
        shut(client, server)

    def to_client(self, server, client, state):
        try:
            while data := server.recv(65536):
                if state["hello"] is not None and not state["answered"]:
                    state["answered"] = self.hold(state["hello"])
                elif state["flight"] and not state["held"]:
                    state["held"] = True
                    time.sleep(0.2)
                client.sendall(data)
        except OSError:
            pass
        shut(client, server)

    def hold(self, hello):
        """Wait until after the next full second, if it is not too far; True if the proxy held the answer."""
        boundary = int(hello) + 1
        if boundary - hello > self.limit:
            return False
        with self.lock:
            self.forced += 1
        time.sleep(max(0.0, boundary + 0.02 - time.time()))
        return True

    def drop(self):
        with self.lock:
            relays, self.relays = self.relays, []
        for relay in relays:
            relay.stop()

    def stop(self):
        stop_listener(self.sock, self.thread)
        self.drop()


class ModuleTemplate(string.Template):
    """A string.Template whose substitute() also fills $sanitizer with backend_sanitizer()."""

    def substitute(self, **kws):
        return super().substitute(kws, sanitizer=backend_sanitizer())


# the last setenv line of a name wins: the lines of the test (extra) come after the sanitizer lines
MODULE = ModuleTemplate("""
	mavis module = $module {
		setenv LDAP_HOSTS = "$url"
		setenv LDAP_BASE = "$base"
		setenv LDAP_FILTER = "(&(objectClass=inetOrgPerson)(uid=$uid))"
$sanitizer$extra		exec = $exec
	}
""")

class PolicyTemplate(string.Template):
    """A string.Template whose substitute() also fills the group keys of POLICY_GROUPS."""

    def substitute(self, **kws):
        return super().substitute(POLICY_GROUPS, **kws)


POLICY_GROUPS = {"quote_group": slapd_arg(QUOTE_GROUP), "comma_group": slapd_arg(COMMA_GROUP),
                 "blocked_group": slapd_arg(BLOCKED_GROUP), "escaped_group": slapd_arg(ESCAPED_GROUP)}
POLICY = PolicyTemplate("""
$module
	user backend = mavis
	login backend = mavis chpass
	pap backend = mavis
	authentication fallback = permit
	user rescue {
		fallback-only
		password pap = clear rescuepw
	}
	group netadmins { }
	group staff { }
	group admins { }
	group ops { }
	group people { }
	group dev { }
	group e { }
	ruleset {
		rule ou {
			script { if (member == ops && member == people) { motd banner = "ops in people\\n" permit } }
		}
		rule posix {
			script { if (member == ops && member == dev) { motd banner = "ops and dev\\n" permit } }
		}
		rule blocked {
			script { if (memberof == $blocked_group) { deny } }
		}
		rule wide {
			script { if (memberof == "cn=wide-$last,ou=groups,$base") { motd banner = "wide\\n" permit } }
		}
		rule sneaky {
			script { if (memberof == "cn=sneaky,ou=groups,$base") { motd banner = "sneaky\\n" permit } }
		}
		rule special {
			script {
				if (memberof == "cn=labs,ou=groups,$base" && memberof == "cn=xparent,ou=groups,$base") {
					motd banner = "labs and xparent\\n"
					permit
				}
			}
		}
		rule top {
			script { if (memberof == "cn=l3,ou=groups,$base") { motd banner = "l3\\n" permit } }
		}
		rule cycle {
			script {
				if (memberof == "cn=cyc-a,ou=groups,$base" && memberof == "cn=cyc-b,ou=groups,$base") {
					motd banner = "cycle\\n"
					permit
				}
			}
		}
		rule admins {
			script { if (member == admins) { motd banner = "admins\\n" permit } }
		}
		rule nested {
			script { if (member == netadmins && memberof == "$staff") { motd banner = "netadmins in staff\\n" permit } }
		}
		rule netadmins {
			script { if (member == netadmins) { motd banner = "netadmins only\\n" permit } }
		}
		rule quote {
			script { if (memberof == $quote_group && memberof == "$staff") { motd banner = "quote and staff\\n" permit } }
		}
		rule comma {
			script { if (memberof == $comma_group) { motd banner = "comma\\n" permit } }
		}
		rule escaped_e {
			script { if (memberof == $escaped_group && member == e) { motd banner = "escaped, member e\\n" permit } }
		}
		rule escaped {
			script { if (memberof == $escaped_group) { motd banner = "escaped\\n" permit } }
		}
		rule empty {
			script { if (memberof == "") { motd banner = "empty\\n" permit } }
		}
		rule staff {
			script { if (memberof == "$staff") { motd banner = "staff\\n" permit } }
		}
		rule everyone { script { permit } }
	}
""")


def setenv(env):
    """The setenv lines of a "mavis module" block; a value None sets nothing."""
    return "".join(f"\t\tsetenv {name} = {slapd_arg(value)}\n" for name, value in env.items() if value is not None)


def backend_sanitizer():
    """The setenv lines with the sanitizer options of a back-end, as setenv lines replace its environment. The reports
    go to $tmp, the scratch directory of the daemon (config.render() fills it in), where the crash detectors read them."""
    mark = "\0tmp\0"
    lines = setenv({k: v for k, v in sanitizer_env(mark).items() if k in ("ASAN_OPTIONS", "UBSAN_OPTIONS")})
    return lines.replace("$", "$$").replace(mark, "$tmp")     # an inherited option can have a "$"


def assert_user_name_is_a_filter_value(case, d):
    """Names with filter syntax fail with the password of alice, no fallback follows, and alice still logs in."""
    for user in ("al\\69ce", "alic*", "*", "alice\\", "alice)"):
        with case.subTest(user=user), d.connect() as c:
            case.assertEqual(c.pap(user, "alicepw").status_name, "FAIL")
    with d.connect() as c:
        case.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
    with d.connect() as c:
        case.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")


class LdapHarness:
    """CA, slapd and login helpers for the test classes of the LDAP back-ends."""

    # the LDAP_SCOPE values of the back-end for subtree, one level and base
    SCOPES = ("sub", "one", "base")
    # the back-end gives the daemon the expiry of the password (PASSWORD_EXPIRY)
    TELLS_EXPIRY = True
    # the reply message after the LDAP server refused the bind of the user (result 49)
    REFUSED_BIND_MESSAGE = None
    # module lines for concurrent logins in cpu_bound_connection(): the logins start no more back-end processes
    # (external-mt has one back-end process)
    FIXED_CHILDS = ""
    # with a file name, the back-end writes its stderr there (see perl_exec())
    stderr_log = None

    def setUp(self):
        super().setUp()
        fail_on_thread_exceptions(self)

    @contextlib.contextmanager
    def slapd_cpu(self, slapd, budget=SLAPD_CPU):
        """slapd uses less than budget s of CPU time in the block (Linux): cpu_bound_connection() counts only the daemon."""
        before = cpu_seconds(slapd.proc.pid) if LINUX else 0.0
        yield
        if LINUX:
            used = cpu_seconds(slapd.proc.pid) - before
            self.assertLess(used, budget, "slapd used %.2f s of CPU time" % used)

    @contextlib.contextmanager
    def slapd_searches(self, slapd, searches, entries):
        """slapd starts at most searches searches and sends at most entries entries in the block, from its log."""
        offset = line_end(slapd.log)
        yield
        deadline = time.monotonic() + 30    # slapd writes the RESULT line after it sends the result
        while True:
            text = slapd.log_after(offset)
            started = set(re.findall(r"\bconn=(\d+) op=(\d+) SRCH base=", text))
            results = {(c, o): int(n) for c, o, n in
                       re.findall(r"\bconn=(\d+) op=(\d+) SEARCH RESULT .*\bnentries=(\d+) ", text)}
            if started and started <= results.keys() or time.monotonic() >= deadline:
                break
            time.sleep(0.05)
        self.assertTrue(started, "slapd started no search")
        self.assertFalse(started - results.keys(), "(conn, op) of searches without a result in the slapd log")
        self.assertLessEqual(len(started), searches, "slapd started %d searches" % len(started))
        sent = sum(results[op] for op in started)
        self.assertLessEqual(sent, entries, "slapd sent %d entries" % sent)

    def wrong_password(self, slapd, d, user, batch=False):
        """The reply to a PAP login of user with a wrong password; slapd_cpu(), cpu_bound_connection().

        slapd must refuse the bind of user (result 49), and the back-end must get that result (REFUSED_BIND_MESSAGE):
        a FAIL for another reason, such as an LDAP timeout or a closed connection, does not count. batch: one login of
        logins at the same time, which the caller bounds as a whole (off Linux, the wait for the reply is the bound).
        """
        offset = line_end(slapd.log)
        if batch:
            with d.connect(timeout=REPLY_TIMEOUT if LINUX else FAIL_CPU) as c:
                r = c.pap(user, "wrong")
        else:
            with self.slapd_cpu(slapd, FAIL_CPU), cpu_bound_connection(d, budget=FAIL_CPU) as c:
                r = c.pap(user, "wrong")
        self.assert_refused_bind(slapd, offset, user)
        self.assertEqual((r.status_name, r.server_msg), ("FAIL", self.REFUSED_BIND_MESSAGE), "%s: %s" % (user, r))
        return r

    def assert_refused_bind(self, slapd, offset, user):
        """The slapd log after offset has a bind of uid=user that slapd refused with result 49 (invalidCredentials)."""
        deadline = time.monotonic() + 30    # slapd writes the RESULT line after it sends the result
        while True:
            text = slapd.log_after(offset)
            ops = re.findall(r'conn=(\d+) op=(\d+) BIND dn="uid=%s,' % re.escape(user), text)
            if any(re.search(r"conn=%s op=%s RESULT tag=97 err=49\b" % op, text) for op in ops):
                return
            if time.monotonic() >= deadline:
                self.fail("slapd did not refuse a bind of %s (binds: %s)" % (user, ops))
            time.sleep(0.05)

    def assert_no_fallback(self, d, start):
        """No backend error since start (time.monotonic()): the fallback-only user cannot log in.

        A backend error opens the fallback for FALLBACK_PERIOD s: a later check would not see it.
        """
        with cpu_bound_connection(d, budget=FAIL_CPU) as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        self.assertLess(time.monotonic() - start, FALLBACK_PERIOD, "the logins took longer than the fallback period")

    def ca(self):
        """A CA with a server certificate for 127.0.0.1 and a client certificate."""
        ca = tls.CA("ldap ca")  # the blank tests the quoting in slapd.conf
        self.addCleanup(ca.remove)
        ca.client = ca.issue("client", "/O=tactest/CN=ldapmavis-mt")
        return ca

    @staticmethod
    def ldaps(ca, more="", server=None):
        """The TLS lines of slapd; server: (certificate, key), default the server certificate of ca."""
        cert, key = server or ca.server
        return (f"TLSCACertificateFile {slapd_arg(ca.cert)}\nTLSCertificateFile {slapd_arg(cert)}\n"
                f"TLSCertificateKeyFile {slapd_arg(key)}\n{more}")

    def ldapi_slapd(self):
        """slapd without TLS on ldap:// and ldapi://; it refuses simple binds without TLS, except on ldapi://."""
        return self.slapd(tls="security simple_bind=1\n", starttls=True, ldapi=True)

    def assert_ldapi_binds(self, slapd, stderr):
        """The binds had no TLS and no StartTLS was tried; stderr of the back-end has no clear text warning."""
        self.assertIn((READER, False), slapd.binds())
        with open(slapd.log, errors="replace") as f:
            self.assertNotIn(START_TLS_OID, f.read())
        self.assertNotIn(CLEAR_TEXT_WARNING, stderr)

    def certificate_cases(self, starttls):
        """(case, slapd, TLS_OPTIONS, passes, log) for the check of the server certificate by a Perl back-end.

        slapd listens on ldaps:// or (starttls) on ldap:// with StartTLS.
        TLS_OPTIONS None sets nothing. log: a text in the stderr of the
        back-end for a failed login.
        """
        ca = self.ca()
        capath = os.path.join(ca.dir, "capath")
        os.mkdir(capath)
        name = subprocess.run(["openssl", "x509", "-noout", "-hash", "-in", ca.cert], stdout=subprocess.PIPE,
                              check=True, timeout=60).stdout.decode().strip()
        shutil.copy(ca.cert, os.path.join(capath, name + ".0"))
        # a certificate of the trusted CA for another name than 127.0.0.1 of the URL
        other = ca.issue("other", "/O=tactest/CN=ldap.invalid", server=True, san="DNS:ldap.invalid")
        slapd = self.slapd(tls=self.ldaps(ca), starttls=starttls)
        other_name = self.slapd(tls=self.ldaps(ca, server=other), starttls=starttls)
        cafile = f"cafile => {perl_string(ca.cert)}"
        missing = f"cafile => {perl_string(os.path.join(ca.dir, 'no such ca.pem'))}"
        cases = [("CA not trusted", slapd, None, False, "certificate verify failed"),
                 ("cafile", slapd, cafile, True, None),
                 ("capath", slapd, f"capath => {perl_string(capath)}", True, None),
                 ("other name", other_name, cafile, False, "hostname verification failed"),
                 ("sslserver", other_name, f"{cafile}, sslserver => 'ldap.invalid'", True, None),
                 ("cafile missing", slapd, missing, False, "no such ca.pem"),
                 ("verify none", slapd, "verify => 'none'", True, None),
                 ("-verify none", slapd, "-verify => 'none'", True, None),
                 ("verify none, other name", other_name, "verify => 'none'", True, None)]
        if ipv6_available() and perl_resolves("::1"):  # the URL has the address in brackets, the certificate names ::1
            cases.append(("IPv6", self.slapd(tls=self.ldaps(ca), starttls=starttls, addr="::1"), cafile, True, None))
        elif ipv6_available():
            with self.subTest(starttls=starttls, case="IPv6"):
                self.skipTest("getaddrinfo() with AI_ADDRCONFIG does not resolve ::1: no IPv6 address other than ::1")
        return cases

    def slapd(self, ldif="", tls="", starttls=False, root_dse="by * read", access=ACCESS, *, acl="",
              sizelimit="unlimited", addr="127.0.0.1", database="", ldapi=False):
        """A running slapd; ldif: more entries, tls, starttls, root_dse, access, acl, sizelimit, addr, database, ldapi:
        see Slapd."""
        # a directory of its own for every slapd: a test may start more than one
        slapd = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))), ldif,
                      tls, starttls, root_dse, access, acl=acl, sizelimit=sizelimit, addr=addr, database=database,
                      ldapi=ldapi)
        self.addCleanup(slapd.stop)
        slapd.start()
        return slapd

    def login(self, d):
        with d.connect(timeout=15.0) as c:
            return c.pap("alice", "alicepw").status_name

    def backend_stderr(self):
        """The stderr of the back-end for an assertion message, None if stderr_log is not set."""
        if not self.stderr_log:
            return None
        with open(self.stderr_log, errors="replace") as f:
            return "stderr of the back-end:\n" + f.read()

    def logins(self, d):
        """The status of alice and of the fallback-only user, for assert_logins()."""
        alice = self.login(d)
        with d.connect() as c:
            return alice, c.pap("rescue", "rescuepw").status_name

    def assert_logins(self, statuses, status):
        """alice gets status; the fallback-only user can log in only if it is the backend error (FAIL)."""
        self.assertEqual(statuses, (status, "PASS" if status == "FAIL" else "FAIL"), self.backend_stderr())

    def assert_login(self, d, status):
        self.assert_logins(self.logins(d), status)


class LdapTests(LdapHarness):
    """The tests for both back-ends; a subclass sets module(url, extra) to its "mavis module" block.

    TRUST and NO_CHECK are the environment variables of the back-end that
    trust a CA file and that turn the check of the server certificate off.
    STARTTLS is the environment that makes StartTLS mandatory on ldap://.
    """

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_tls_server_certificate_is_checked(self):
        """By default the back-end checks the certificate of the server: a CA it does not trust is a backend error."""
        ca = self.ca()
        for env, status in (({}, "FAIL"), (self.TRUST(ca.cert), "PASS"), (dict(self.NO_CHECK), "PASS")):
            with self.subTest(env=sorted(env)):
                _, d = self.start(tls=self.ldaps(ca), **env)
                self.assertEqual(self.login(d), status)
                with d.connect() as c:
                    self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS" if status == "FAIL" else "FAIL")

    def test_failed_starttls_stops_the_connection(self):
        """After a failed StartTLS the back-end does not use the connection again, also if the peer keeps it open.

        This also applies without STARTTLS: a failed handshake is never a reason for clear text.
        """
        for name, env in (("STARTTLS", self.STARTTLS), ("default", {})):
            with self.subTest(name):
                peer = StartTlsPeer(offer=False)
                self.addCleanup(peer.stop)
                extra = setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", **env})
                d = self.start_daemon(POLICY.substitute(module=self.module(peer.url, extra), staff=STAFF, base=BASE,
                                                        last=WIDE - 1))
                for _ in range(2):
                    self.assertEqual(self.login(d), "FAIL")
                    with d.connect() as c:
                        self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")
                # a new connection and handshake in each round: the logins failed in the handshake, not before it
                self.assertGreaterEqual(peer.hellos, 2)
                self.assertEqual(peer.after_failure, [])

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_required(self):
        """STARTTLS: StartTLS before all binds; a server without StartTLS is a backend error."""
        ca = self.ca()
        with self.subTest("StartTLS"):
            # slapd refuses simple binds without TLS
            slapd, d = self.start(tls=self.ldaps(ca, "security simple_bind=1\n"), starttls=True, **self.STARTTLS,
                                  **self.TRUST(ca.cert))
            self.assert_login(d, "PASS")
            self.assertTrue(slapd.binds())
            self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])
        with self.subTest("no StartTLS"):
            slapd, d = self.start(**self.STARTTLS)
            self.assert_login(d, "FAIL")
            self.assertEqual(slapd.binds(), [])

    def start_starttls_proxy(self, ca, unsupported=False, more="", **env):
        """slapd behind a StartTlsProxy and the daemon; slapd has StartTLS unless unsupported, more: slapd.conf lines.

        env: of the back-end.
        """
        slapd = self.slapd(tls=more if unsupported else self.ldaps(ca, "security simple_bind=1\n" + more), starttls=True)
        proxy = StartTlsProxy(slapd.port, unsupported)
        self.addCleanup(proxy.close)
        extra = setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", **self.TRUST(ca.cert), **env})
        d = self.start_daemon(POLICY.substitute(module=self.module(proxy.url, extra), staff=STAFF, base=BASE,
                                                last=WIDE - 1))
        return slapd, proxy, d

    def assert_starttls_first(self, proxy):
        """StartTLS is the first request on each connection that sent a request."""
        first = [ops[0] for ops in proxy.ops if ops]
        self.assertTrue(first)
        self.assertEqual(first, [StartTlsProxy.STARTTLS_OID] * len(first))

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_first(self):
        """STARTTLS: StartTLS is the first request, as slapd refuses it while an earlier request is outstanding."""
        slapd, proxy, d = self.start_starttls_proxy(self.ca(), **self.STARTTLS)
        self.assert_login(d, "PASS")
        self.assert_starttls_first(proxy)
        self.assertTrue(slapd.binds())
        self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])

    def start(self, ldif="", policy="", tls="", starttls=False, root_dse="by * read", access=ACCESS, settings="",
              check=True, *, acl="", sizelimit="unlimited", database="", module_config="", **env):
        """Start slapd (ldif, tls, starttls, root_dse, access, acl, sizelimit, database: see slapd()) and the daemon; settings,
        policy: tac_plus-ng lines before and after the policy.

        env: of the back-end; None unsets a variable (LDAP_USER=None: no bind as LDAP_USER). module_config adds
        module lines after env.
        """
        slapd = self.slapd(ldif, tls, starttls, root_dse, access, acl=acl, sizelimit=sizelimit, database=database)
        env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", **env}
        extra = setenv(env) + module_config
        body = settings + POLICY.substitute(module=self.module(slapd.url, extra), staff=STAFF,
                                            base=BASE, last=WIDE - 1) + policy
        return slapd, self.start_daemon(body, check=check)

    def test_pap(self):
        _, d = self.start()
        for password, status in (("alicepw", "PASS"), ("wrong", "FAIL")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.pap("alice", password).status_name, status)

    def test_ascii_login(self):
        _, d = self.start()
        for password, status in (("bobpw", "PASS"), ("wrong", "FAIL")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.ascii_login("bob", password).status_name, status)

    def test_unknown_user(self):
        _, d = self.start()
        with d.connect() as c:
            self.assertEqual(c.pap("mallory", "alicepw").status_name, "FAIL")

    def assert_connections_closed(self, slapd, d, logins=10):
        """logins of unknown users through d leave no connection to slapd open."""
        # the first request starts the back-end, which may keep a connection of its own
        with d.connect(timeout=15.0) as c:
            c.pap("nobody", "x")
        before = slapd.open_connections()
        for i in range(logins):
            with d.connect(timeout=15.0) as c:
                self.assertEqual(c.pap(f"nobody{i}", "x").status_name, "FAIL")
        deadline = time.monotonic() + CLOSE_TIMEOUT
        # compare IDs, not counts: a baseline connection that closes late must not hide a new one
        while slapd.open_connections() - before and time.monotonic() < deadline:
            select.select([], [], [], 0.05)
        self.assertEqual(slapd.open_connections() - before, set())

    def test_unknown_user_closes_the_connection(self):
        slapd, d = self.start()
        self.assert_connections_closed(slapd, d)

    def test_invalid_user_name(self):
        """A user name with a filter character: FAIL, not a back-end error, so no fallback for the next logins."""
        _, d = self.start()
        for user in ("x,y", "x&y"):
            with self.subTest(user=user), d.connect() as c:
                self.assertEqual(c.pap(user, "alicepw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")

    def test_user_name_with_filter_escapes(self):
        """The user name is one value in the filter: a "*" or "\\61" in it does not find alice, a lone "\\" is no
        back-end error."""
        assert_user_name_is_a_filter_value(self, self.start()[1])

    def test_groups(self):
        """groupOfNames, nested without a limit (no LDAP_NESTED_GROUP_DEPTH): names become TACMEMBER, DNs MEMBEROF."""
        _, d = self.start()
        for user, password, motd in (("alice", "alicepw", "netadmins in staff\n"), ("dave", "davepw", "staff\n"),
                                     ("bob", "bobpw", "")):
            with self.subTest(user=user), d.connect() as c:
                r = c.ascii_login(user, password)
                self.assertEqual((r.status_name, r.server_msg), ("PASS", motd), r)

    def test_deep_groups(self):
        """groupOfNames without LDAP_NESTED_GROUP_DEPTH: a chain of 12 levels, the user gets the top group l3."""
        chain = [f"deep-{i}" for i in range(1, 12)] + ["l3"]
        ldif = person("deep")
        for name, member in zip(chain, [f"uid=deep,ou=people,{BASE}"] + [f"cn={g},ou=groups,{BASE}" for g in chain]):
            ldif += f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: {name}\nmember: {member}\n"
        _, d = self.start(ldif=ldif)
        with d.connect() as c:
            r = c.ascii_login("deep", "deeppw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "l3\n"), r)

    def test_list_values(self):
        """A quote, a comma or a line break in a directory value stays in that one value of TACMEMBER or SSHKEY.

        milo is in the posixGroup x","admins, nina has a quote in the
        comment of her SSH key, pete has a line break in his. None of them
        is a member of admins, and all can log in.
        """
        _, d = self.start()
        # without OpenSSL the daemon has no ssh-key, so the SSH keys fail the profile
        for user in ("milo", "nina", "pete") if "openssl" in features() else ("milo",):
            with self.subTest(user=user), d.connect() as c:
                r = c.ascii_login(user, user + "pw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", ""), r)

    def test_memberof_with_a_quote(self):
        """A group DN with a quote is one MEMBEROF value, as the server sent it, and the next value is there too."""
        _, d = self.start()
        with d.connect() as c:
            r = c.ascii_login("oscar", "oscarpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "quote and staff\n"), r)

    def test_memberof_with_an_escaped_comma(self):
        """A group DN with an escaped comma is one MEMBEROF value, as the server sent it.

        The default LDAP_MEMBEROF_REGEX gives the TACMEMBER value a\\ (up
        to the escaped comma), which the list cannot carry: the back-end
        makes the list malformed, and the daemon refuses the answer. The
        other one gives a.
        """
        for regex in (None, "^cn=([a-z]+)"):
            with self.subTest(regex=regex):
                _, d = self.start(**({"LDAP_MEMBEROF_REGEX": regex} if regex else {}))
                with d.connect() as c:
                    r = c.ascii_login("kit", "kitpw")
                if regex:
                    self.assertEqual((r.status_name, r.server_msg), ("PASS", "comma\n"), r)
                else:
                    self.assertEqual(r.status_name, "FAIL", r)
                    # the profile parse error: the log shows the first line of its message
                    d.wait_log("authentication", "\tkit\ttty0\t127.0.0.1\tshell login failed [%s]\n" % PARSE_ERROR_FIRST_LINE)

    def test_memberof_deny_rule_with_an_escaped_comma(self):
        """A memberof deny rule matches a group DN with an escaped comma; tess is also in staff.

        With the default LDAP_MEMBEROF_REGEX, the TACMEMBER value c\\ makes
        the list malformed, and the daemon refuses the answer before the rule.
        """
        for regex in (None, "^cn=([a-z]+)"):
            with self.subTest(regex=regex):
                _, d = self.start(**({"LDAP_MEMBEROF_REGEX": regex} if regex else {}))
                with d.connect() as c:
                    r = c.ascii_login("tess", "tesspw")
                self.assertEqual(r.status_name, "FAIL", r)
                if regex:
                    # the rule denies it, not a profile parse error
                    d.wait_log("authentication", "\ttess\ttty0\t127.0.0.1\tshell login denied by ACL")
                else:
                    # the profile parse error, not the rule
                    d.wait_log("authentication", "\ttess\ttty0\t127.0.0.1\tshell login failed [%s]\n" % PARSE_ERROR_FIRST_LINE)

    def test_scope(self):
        """LDAP_SCOPE takes the documented values; the users are two levels below LDAP_BASE."""
        for scope, status in zip(self.SCOPES, ("PASS", "FAIL", "FAIL")):
            with self.subTest(scope=scope):
                _, d = self.start(LDAP_SCOPE=scope)
                with d.connect() as c:
                    self.assertEqual(c.pap("alice", "alicepw").status_name, status)

    def test_setenv_twice(self):
        """A variable set twice for the module: the back-end gets the last value only."""
        sub, base = self.SCOPES[0], self.SCOPES[2]
        for scopes, status in (((base, sub), "PASS"), ((sub, base), "FAIL")):
            with self.subTest(scopes=scopes):
                first, last = scopes
                _, d = self.start(LDAP_SCOPE=first, module_config=setenv({"LDAP_SCOPE": last}))
                self.assertEqual(self.login(d), status)

    def test_group_scope(self):
        """LDAP_SCOPE_GROUP = one below LDAP_BASE_GROUP = ou=groups finds both groups of alice."""
        _, d = self.start(LDAP_SCOPE_GROUP=self.SCOPES[1], LDAP_BASE_GROUP="ou=groups," + BASE)
        with d.connect() as c:
            r = c.ascii_login("alice", "alicepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "netadmins in staff\n"), r)

    def test_group_cycle(self):
        """cyc-a and cyc-b are members of each other: the walk ends, and both groups count."""
        ldif = person("cade") + string.Template("""
dn: cn=cyc-a,ou=groups,$base
objectClass: groupOfNames
cn: cyc-a
member: uid=cade,ou=people,$base
member: cn=cyc-b,ou=groups,$base

dn: cn=cyc-b,ou=groups,$base
objectClass: groupOfNames
cn: cyc-b
member: cn=cyc-a,ou=groups,$base
""").substitute(base=BASE)
        _, d = self.start(ldif=ldif)
        with d.connect() as c:
            r = c.ascii_login("cade", "cadepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "cycle\n"), r)

    def test_filter_characters_in_a_group_dn(self):
        """A group DN with "(" or "*" finds its own parent group, and "*" matches no other group (RFC 4515)."""
        ldif = person("hank") + string.Template("""
dn: cn=ops(lab),ou=groups,$base
objectClass: groupOfNames
cn: ops(lab)
member: uid=hank,ou=people,$base

dn: cn=labs,ou=groups,$base
objectClass: groupOfNames
cn: labs
member: cn=ops(lab),ou=groups,$base

dn: cn=x*,ou=groups,$base
objectClass: groupOfNames
cn: x*
member: uid=hank,ou=people,$base

dn: cn=xparent,ou=groups,$base
objectClass: groupOfNames
cn: xparent
member: cn=x*,ou=groups,$base

dn: cn=sneaky,ou=groups,$base
objectClass: groupOfNames
cn: sneaky
member: cn=xylophone,ou=groups,$base
""").substitute(base=BASE)
        _, d = self.start(ldif=ldif)
        with d.connect() as c:
            r = c.ascii_login("hank", "hankpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "labs and xparent\n"), r)

    def test_filter_characters_in_the_user_name(self):
        """A "*" in the user name matches no other user (RFC 4515), also when "mavis user filter" lets it through.

        The user alic* exists: the escaped filter finds this user only.
        """
        _, d = self.start(ldif=person("alic*"), policy="\tacl any-user { permit }\n\tmavis user filter = any-user\n")
        for user in ("alic*", "*"):
            with self.subTest(user=user), d.connect() as c:
                self.assertEqual(c.pap(user, "alicepw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("alic*", "alic*pw").status_name, self.LITERAL_STAR_USER)

    def test_empty_user_name(self):
        """tac_plus-ng passes no empty user name on (PAP: ERROR, ASCII: it asks again); the next login works."""
        _, d = self.start()
        with d.connect() as c:
            self.assertEqual(c.pap("", "alicepw").status_name, "ERROR")
        with d.connect() as c:
            s = c.session()
            self.assertEqual(s.start(user="").status_name, "GETUSER")
            self.assertEqual(s.cont("").status_name, "GETUSER")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")

    def test_nested_memberof(self):
        """memberOf over three levels: nell is in l1, l1 in l2, l2 in l3."""
        ldif = person("nell", f"objectClass: extensibleObject\nmemberOf: cn=l1,ou=groups,{BASE}\n")
        for name, parent in (("l1", "l2"), ("l2", "l3"), ("l3", None)):
            ldif += f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: groupOfNames\nobjectClass: extensibleObject\n"
            ldif += f"cn: {name}\nmember: cn=nobody,{BASE}\n"
            if parent:
                ldif += f"memberOf: cn={parent},ou=groups,{BASE}\n"
        _, d = self.start(ldif=ldif)
        with d.connect() as c:
            r = c.ascii_login("nell", "nellpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "l3\n"), r)

    def test_memberof_searches_once(self):
        """Depth 10, mos-1 in mos-2 ... in mos-9, the user is in all nine: the walk searches each group once."""
        chain = [f"mos-{i}" for i in range(1, 10)]
        ldif = person("mos", "objectClass: extensibleObject\n" + "".join(f"memberOf: cn={g},ou=groups,{BASE}\n"
                                                                         for g in chain))
        for name, parent in zip(chain, chain[1:] + [None]):
            ldif += f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: groupOfNames\nobjectClass: extensibleObject\n"
            ldif += f"cn: {name}\nmember: cn=nobody,{BASE}\n"
            ldif += f"memberOf: cn={parent},ou=groups,{BASE}\n" if parent else ""
        slapd, d = self.start(ldif=ldif, LDAP_NESTED_GROUP_DEPTH="10")
        with d.connect() as c:
            self.assertEqual(c.pap("mos", "mospw").status_name, "PASS")
        with open(slapd.log, errors="replace") as f:
            log = f.read()
        for name in chain:
            searches = re.findall(rf'SRCH base="cn={name},ou=groups,{BASE}" scope=0 ', log, re.IGNORECASE)
            self.assertEqual(len(searches), 1, name)

    def test_group_depth(self):
        """LDAP_NESTED_GROUP_DEPTH = 1: only the groups that have the user as a member, not staff."""
        _, d = self.start(LDAP_NESTED_GROUP_DEPTH="1")
        with d.connect() as c:
            r = c.ascii_login("alice", "alicepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "netadmins only\n"), r)

    def test_tacmember_map_ou(self):
        """LDAP_TACMEMBER_MAP_OU: each OU of the user DN after the first RDN becomes a TACMEMBER, with its name only."""
        ldif = (f"\ndn: ou=ops,ou=people,{BASE}\nobjectClass: organizationalUnit\nou: ops\n"
                f"\ndn: uid=olga,ou=ops,ou=people,{BASE}\nobjectClass: inetOrgPerson\n"
                "uid: olga\ncn: olga\nsn: olga\nuserPassword: olgapw\n")
        for env, motd in (({}, ""), ({"LDAP_TACMEMBER_MAP_OU": "1"}, "ops in people\n")):
            with self.subTest(env=env):
                _, d = self.start(ldif=ldif, **env)
                with d.connect() as c:
                    r = c.ascii_login("olga", "olgapw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", motd), r)

    def test_wide_group_tree(self):
        """More groups than the old group walk array of ldapmavis-mt had, an answer above 64 KB: the last group counts."""
        ldif = "".join(f"\ndn: cn=wide-{i},ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: wide-{i}\n"
                       f"member: uid=wide,ou=people,{BASE}\n" for i in range(WIDE))
        slapd, d = self.start(ldif=person("wide") + ldif, LDAP_SIZELIMIT=str(2 * WIDE), LDAP_CONNECT_TIMEOUT=LDAP_WAIT)
        # under load, the reply takes much longer than the CPU time of the daemon; off Linux, 30 s
        connection = cpu_bound_connection(d, timeout=WIDE_REPLY_TIMEOUT) if LINUX else d.connect(timeout=30.0)
        # the work of slapd, not its CPU time: the searches have no index, and their CPU time grows with the load
        with self.slapd_searches(slapd, WIDE_SEARCHES, WIDE_SEARCHES), connection as c:
            r = c.ascii_login("wide", "widepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "wide\n"), r)

    def test_nested_group_depth(self):
        """LDAP_NESTED_GROUP_DEPTH=1 gives the groups of the user, 2 also the groups of these groups."""
        for depth, motd in (("0", ""), ("1", "netadmins only\n"), ("2", "netadmins in staff\n")):
            with self.subTest(depth=depth):
                _, d = self.start(LDAP_NESTED_GROUP_DEPTH=depth)
                with d.connect() as c:
                    r = c.ascii_login("alice", "alicepw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", motd), r)

    def test_posix_groups_by_member_uid(self):
        """Each name of each posixGroup of the user (memberUid or gidNumber) is a TACMEMBER value, not only the first one."""
        def paula(gid):
            return (f"\ndn: uid=paula,ou=people,{BASE}\nobjectClass: inetOrgPerson\nobjectClass: posixAccount\n"
                    f"uid: paula\ncn: Paula\nsn: Paula\nuidNumber: 5002\ngidNumber: {gid}\nhomeDirectory: /home/paula\n"
                    "userPassword: paulapw\n")
        two_groups = "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\n"
                             "memberUid: paula\n" for name, gid in (("ops", 6001), ("people", 6002)))
        two_names = f"\ndn: cn=ops,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: ops\ncn: people\ngidNumber: 6001\n"
        # two groups by memberUid; one group with two names by memberUid; that group as the primary group
        for ldif in (paula(5000) + two_groups, paula(5000) + two_names + "memberUid: paula\n", paula(6001) + two_names):
            with self.subTest(ldif=ldif):
                _, d = self.start(ldif=ldif)
                with d.connect() as c:
                    r = c.ascii_login("paula", "paulapw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)

    def test_password_change_with_a_refused_group(self):
        """A group that the list cannot carry fails a password change before the server changes the password."""
        slapd, d = self.start()
        with d.connect() as c:
            r = c.ascii_login("kit", "", data=["kitpw", "newpw", "newpw"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        with open(slapd.log, errors="replace") as f:
            self.assertNotIn("PASSMOD", f.read())

    def test_password_change(self):
        """An empty password at an ASCII login starts the password change dialog ("login backend = mavis chpass")."""
        _, d = self.start()
        with d.connect() as c:
            r = c.ascii_login("carol", "", data=["carolpw", "newpw", "newpw"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
        for password, status in (("newpw", "PASS"), ("carolpw", "FAIL")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.pap("carol", password).status_name, status)

    def test_new_password_in_the_directory(self):
        """The daemon keeps no password of an LDAP user: a password that changes in the directory applies at once.

        The daemon keeps the user for 120 s; the logins are in that period.
        """
        slapd, d = self.start(settings="\tmavis cache timeout = 120\n")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        libldap_set_password(slapd.url, ALICE, "alicepw", "alicenew")
        for password, status in (("alicepw", "FAIL"), ("alicenew", "PASS")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.pap("alice", password).status_name, status, self.backend_stderr())

    def test_server_stopped(self):
        """With slapd stopped the backend reports an error, so the fallback-only user can log in."""
        slapd, d = self.start()
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        slapd.stop()
        with d.connect(timeout=15.0) as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")

    def test_no_root_dse(self):
        """A server that does not give the root DSE to LDAP_USER: the generic server type, not a backend error."""
        _, d = self.start(root_dse=f'by dn.exact="{READER}" none by * read')
        with d.connect() as c:
            r = c.ascii_login("alice", "alicepw")
            self.assertEqual((r.status_name, r.server_msg), ("PASS", "netadmins in staff\n"), r)
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")

    def test_expired_password_without_chpw(self):
        """An expired password at a PAP login is a FAIL without a user bind: PAP cannot change the password."""
        # shadowExpire (nis schema) counts days from 1970-01-01
        slapd, d = self.start(ldif=person("gwen", "objectClass: shadowAccount\nshadowExpire: 1\n"))
        for password in ("gwenpw", "wrong"):
            with self.subTest(password=password), d.connect() as c:
                r = c.pap("gwen", password)
                self.assertEqual((r.status_name, r.server_msg), ("FAIL", "Password has expired.\n"), r)
        self.assertNotIn(f"uid=gwen,ou=people,{BASE}", [dn for dn, _ in slapd.binds()])

    def test_shadow_expire_as_tacmember(self):
        """LDAP_TACMEMBER=shadowExpire: shadowExpire still comes before krbPasswordExpiration."""
        ldif = "".join(person(uid, "objectClass: shadowAccount\nobjectClass: extensibleObject\n"
                              f"shadowExpire: {days}\nkrbPasswordExpiration: 20000101000000+0100\n")
                       for uid, days in (("sina", "-1"), ("gwen", "1")))
        _, d = self.start(ldif=ldif, access=ACCESS + "\n" + krb_schema(), LDAP_TACMEMBER="shadowExpire")
        for uid, result in (("sina", ("PASS", "")), ("gwen", ("FAIL", "Password has expired.\n"))):
            with self.subTest(uid=uid), d.connect() as c:
                r = c.pap(uid, uid + "pw")
                self.assertEqual((r.status_name, r.server_msg), result, r)

    def test_tacmember_with_groups(self):
        """The LDAP_TACMEMBER values are groups of the user also if the user has other groups.

        ivan has memberOf staff and the tacMember netadmins; judy has only the tacMember netadmins.
        """
        schema = ("attributetype ( 1.3.6.1.4.1.32473.1 NAME 'tacMember' EQUALITY caseIgnoreMatch "
                  "SYNTAX 1.3.6.1.4.1.1466.115.121.1.15 )")
        users = "".join(person(uid, f"objectClass: extensibleObject\n{more}tacMember: netadmins\n")
                        for uid, more in (("ivan", f"memberOf: {STAFF}\n"), ("judy", "")))
        _, d = self.start(access=ACCESS + "\n" + schema, ldif=users)
        for user, motd in (("ivan", "netadmins in staff\n"), ("judy", "netadmins only\n")):
            with self.subTest(user=user), d.connect() as c:
                r = c.ascii_login(user, user + "pw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", motd), r)

    def test_posix_group_base(self):
        """LDAP_BASE_POSIXGROUP is the base of the posixGroup searches.

        kim is in netadmins by memberUid; netadmins is the primary group (gidNumber) of lars.
        """
        lars = person("lars", "objectClass: posixAccount\nuidNumber: 2001\ngidNumber: 1001\n"
                              "homeDirectory: /home/lars\n")
        for base, motd in (("ou=people," + BASE, ""), ("ou=posix," + BASE, "netadmins only\n")):
            _, d = self.start(ldif=POSIX_ENTRIES + lars, LDAP_BASE_POSIXGROUP=base)
            for user in ("kim", "lars"):
                with self.subTest(base=base, user=user), d.connect() as c:
                    r = c.ascii_login(user, user + "pw")
                    self.assertEqual((r.status_name, r.server_msg), ("PASS", motd), r)

    def test_posix_gids(self):
        """GIDS: the gidNumber of the user and of the posixGroups with the user in memberUid."""
        log = 'log gids { destination = "$tmp/gids.log" authentication format = "$${user} gids=$${gids}" }\n'
        _, d = self.start(ldif=POSIX_ENTRIES, settings=log + "authentication log = gids\n")
        with d.connect() as c:
            self.assertEqual(c.pap("kim", "kimpw").status_name, "PASS")
        line = d.wait_log("gids", "kim gids=").splitlines()[0]
        self.assertEqual(sorted(line.split("=", 1)[1].split(",")), ["1000", "1001"], line)

    def test_krb_password_expiration_format(self):
        """krbPasswordExpiration in each GeneralizedTime form of RFC 4517 3.3.13 sets the expiry.

        Another value gives no expiry and a line on stderr; the back-end continues. Most logins go in batches of up to
        16 at the same time (the malformed values with the right password one after the other). Under load a reply
        takes much longer than its CPU time: cpu_bound_connection(). For a batch, cpu_bound() bounds the whole batch
        with the sum of the budgets of its logins: the CPU time while one login of a batch waits for its reply is also
        the CPU time of the other logins.
        """
        now = int(time.time())
        # an hour, at :00 or :30 UTC, that started 15 to 45 minutes ago: HH.999 is in 15 to 45 minutes, HH is past
        hour_offset = next(o for o in (0, 1800) if 900 <= (now + o) % 3600 < 2700)
        hour = now - (now + hour_offset) % 3600
        hour_zone = "Z" if hour_offset == 0 else "+0030"
        past, future = now - DAY - (now - DAY) % 60, now + DAY - (now + DAY) % 60  # at :00 seconds
        midnight = now - now % DAY + 2 * DAY  # UTC
        lisa = now + DAY + (now % 3600 % 9 == 0)
        valid = (  # uid, value, its POSIX time
            ("zed", generalized_time(now - DAY), now - DAY),
            ("zara", generalized_time(now + DAY), now + DAY),
            ("ida", "19700102000000Z", DAY),
            ("ines", "19600101000000Z", -315619200),
            ("vera", "0900010100Z", -33765897600),  # the calendar repeats every 400 years
            ("nora", "00000229000000Z", -62162121600),
            ("kurt", "20991231235959+0100", 4102444799 - 3600),
            ("karl", "20000101000000+0100", 946684800 - 3600),
            # read as UTC, these values are on the other side of now
            ("olga", generalized_time(now - 1800, zone="+0100", offset=3600), now - 1800),
            ("otto", generalized_time(now + 1800, zone="-0130", offset=-5400), now + 1800),
            ("hans", generalized_time(now + 1800, zone="-02", offset=-7200), now + 1800),
            ("hilde", generalized_time(now - 1800, zone="+02", offset=7200), now - 1800),
            ("hedda", generalized_time(now - 1800, zone="-02", offset=-7200), now - 1800),
            ("mina", generalized_time(past, "%Y%m%d%H%M"), past),
            ("mike", generalized_time(future, "%Y%m%d%H%M"), future),
            ("hugo", generalized_time(past, "%Y%m%d%H"), past - past % 3600),
            ("hera", generalized_time(future, "%Y%m%d%H"), future - future % 3600),
            ("fred", generalized_time(now - DAY, "%Y%m%d%H%M%S.5"), now - DAY),
            ("fritz", generalized_time(now + DAY, "%Y%m%d%H%M%S,923456"), now + DAY),  # cut, not rounded
            ("moritz", generalized_time(past, "%Y%m%d%H%M,5", "-0800", -28800), past + 30),
            ("mona", generalized_time(future, "%Y%m%d%H%M,5", "-0800", -28800), future + 30),
            # the fraction is of the hour: without it, or as a fraction of a second, the value is past
            ("fiona", generalized_time(hour, "%Y%m%d%H.999", hour_zone, hour_offset), hour + 3596),
            ("fabian", generalized_time(past, "%Y%m%d%H.5"), past - past % 3600 + 1800),
            # a leap second is the last second of a UTC day
            ("leo", "20161231235960Z", 1483228800),
            ("lena", generalized_time(midnight - 60, "%Y%m%d%H%M60", "+0100", 3600), midnight),
            # all digits of the fraction count
            ("lisa", long_fraction(lisa), lisa),
        )
        # shadowExpire (days) comes first, krbPasswordExpiration counts only without it
        shadow = (("sven", "1", generalized_time(now + DAY, zone="+0100", offset=3600), True),
                  ("sina", "-1", "20000101000000Z", False),
                  ("sam", "30000", None, 30000 * DAY < now),  # 2052: more seconds than a 32-bit int
                  ("saul", "50000", None, False),  # 2106: as a 32-bit int, a time in 1970
                  ("sid", "4294967296", None, False))  # as a 32-bit int, 0
        log = self.capture_stderr("krb")
        ldif = "".join(person(uid, f"objectClass: extensibleObject\nkrbPasswordExpiration: {value}\n")
                       for uid, value, _ in valid)
        ldif += "".join(person(uid, "objectClass: shadowAccount\nobjectClass: extensibleObject\n"
                               f"shadowExpire: {days}\n" + (f"krbPasswordExpiration: {value}\n" if value else ""))
                        for uid, days, value, _ in shadow)
        # the daemon tells the expiry that it gets from the back-end
        settings = '\tpassword expiry warning = 3d\n\tmessage PASSWORD_EXPIRES = "expires %s"\n'
        slapd, d = self.start(ldif=ldif, settings=settings, access=ACCESS + "\n" + krb_schema(),
                              module_config=self.FIXED_CHILDS, LDAP_CONNECT_TIMEOUT=LDAP_WAIT)
        with self.slapd_cpu(slapd, FAIL_CPU), cpu_bound_connection(d, budget=FAIL_CPU) as c:
            expired = c.pap("zed", "zedpw")
        # the result of an expired password; it does not depend on the format
        self.assertEqual((expired.status_name, expired.server_msg), ("FAIL", "Password has expired.\n"), expired)
        def login(user):
            uid, ascii_login, fail = user
            # off Linux, the wait for the reply is the bound
            with d.connect(timeout=REPLY_TIMEOUT if LINUX else budget(fail)) as c:
                # the expiry message comes only with an ASCII login
                return c.ascii_login(uid, uid + "pw") if ascii_login else c.pap(uid, uid + "pw")

        def budget(fail):
            return FAIL_CPU if fail else CPU_BUDGET

        users = [(uid, t >= now, t < now) for uid, _, t in valid] + [(uid, False, x) for uid, _, _, x in shadow]
        with self.slapd_cpu(slapd), cpu_bound(d, sum(budget(fail) for _, _, fail in users)):
            replies = concurrently(login, users)
        for (uid, value, t), r in zip(valid, replies):
            with self.subTest(uid=uid, value=value):
                if t < now:
                    self.assertEqual((r.status_name, r.server_msg), (expired.status_name, expired.server_msg), r)
                else:
                    told = self.TELLS_EXPIRY and t < now + 3 * DAY
                    self.assertEqual((r.status_name, r.server_msg), ("PASS", f"expires {t}\n" if told else ""), r)
        for (uid, _, _, is_expired), r in zip(shadow, replies[len(valid):]):
            with self.subTest(uid=uid):
                self.assertEqual((r.status_name, r.server_msg),
                                 (expired.status_name, expired.server_msg) if is_expired else ("PASS", ""), r)
        start = time.monotonic()
        self.assertEqual(self.wrong_password(slapd, d, "kurt").status_name, "FAIL")
        self.assert_no_fallback(d, start)
        with open(log, errors="replace") as f:
            self.assertNotIn("is not a GeneralizedTime", f.read())

        # values that slapd keeps only with another syntax (OCTET STRING); each one would be in the past
        malformed = (b"20000101000000", b"20000230000000Z", b"19000229000000Z", b"200001012400Z", b"2000010100.Z",
                     b"20000101000000+2400", b"20000101000000+0160", b"20000101000000Z0", b"2000-01-01T00:00:00Z",
                     b"not a time",
                     b"20000101000000Z\n", b"\xff", "2000010100Z\u00e9".encode(), b"20000101120060Z", b"2" * 10000,
                     b"20000101000000Z\x00x", "\u06620000101000000Z".encode())
        # a DN with a line feed in a value (RFC 4514 does not escape it), and a DN longer than a stderr line
        # in 12 OUs: slapd keeps an RDN of up to about 500 bytes
        ous = [f"ou=a\nb,{BASE}"] + [",".join(["ou=" + "\u00e9" * 100] * n + [BASE]) for n in range(1, 13)]
        ldif = "".join(f"\ndn:: {base64.b64encode(ou.encode()).decode()}\nobjectClass: organizationalUnit\n"
                       f"ou:: {base64.b64encode(ou[3:ou.index(',')].encode()).decode()}\n" for ou in ous)
        dns = []
        for i, value in enumerate(malformed):
            entry = person(f"bad{i}", "objectClass: extensibleObject\nkrbPasswordExpiration:: "
                                      f"{base64.b64encode(value).decode()}\n")
            dn = f"uid=bad{i},{(ous[0], ous[-1])[i] if i < 2 else 'ou=people,' + BASE}"
            ldif += entry.replace(f"dn: uid=bad{i},ou=people,{BASE}", f"dn:: {base64.b64encode(dn.encode()).decode()}")
            dns.append(dn)
        # with prefetch, a PAP login is an INFO and an AUTH request: one line for the AUTH request
        slapd, d = self.start(ldif=ldif, policy="\tpap backend = mavis prefetch\n",
                              access=ACCESS + "\n" + krb_schema("1.3.6.1.4.1.1466.115.121.1.40"),
                              module_config=self.FIXED_CHILDS, LDAP_CONNECT_TIMEOUT=LDAP_WAIT)
        with self.slapd_cpu(slapd):
            for i, value in enumerate(malformed):   # not in subTest(): a wrong reply ends the test at once
                with cpu_bound_connection(d) as c:
                    r = c.pap(f"bad{i}", f"bad{i}pw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", ""), "%r: %s" % (value, r))
        with open(log, errors="replace") as f:
            lines = [re.sub(r"^[0-9]+: ", "", line) for line in f.read().splitlines()]  # ldapmavis-mt: "line: "
        # the back-end writes a byte that is not printable ASCII as \xHH, and only the first 64 bytes of the value
        # and 1024 bytes of the DN: MAVIS reads stderr lines of up to 8191 bytes
        expected = [not_a_generalized_time(printable(value[:64]) + "..." * (len(value) > 64),
                                           printable(dn.encode()[:1024]) + "..." * (len(dn.encode()) > 1024))
                    for value, dn in zip(malformed, dns)]
        self.assertEqual(sorted(line for line in lines if line.startswith("krbPasswordExpiration ")), sorted(expected))
        start = time.monotonic()
        with self.slapd_cpu(slapd), cpu_bound(d, len(malformed) * FAIL_CPU):
            replies = concurrently(lambda i: self.wrong_password(slapd, d, f"bad{i}", batch=True),
                                   range(len(malformed)))
        for value, r in zip(malformed, replies):
            with self.subTest(value=value, password="wrong"):
                self.assertEqual(r.status_name, "FAIL")
        self.assert_no_fallback(d, start)


class LdapPosixTests:
    """Checks shared by the C and Perl LDAP back-ends."""

    def test_posix_groups(self):
        """kim: primary gid 1000, memberUid in ops (1002) and dev (1001); GIDS: 1000, then the server order."""
        ldif = person("kim", "objectClass: posixAccount\nuidNumber: 2000\ngidNumber: 1000\nhomeDirectory: /home/kim\n")
        for name, gid in (("ops", 1002), ("dev", 1001)):
            ldif += (f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\n"
                     "memberUid: kim\n")
        log = 'log gids { destination = "$tmp/gids.log" authentication format = "$${user} gids=$${gids}" }\n'
        _, d = self.start(ldif=ldif, policy="\t" + log + "\tauthentication log = gids\n")
        with d.connect() as c:
            r = c.ascii_login("kim", "kimpw")
        self.assertIn("kim gids=1000,1002,1001\n", d.wait_log("gids", "kim gids="))
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops and dev\n"), r)

    def test_posix_unique_primary_group(self):
        """The unique primary group contributes its name without a memberUid attribute."""
        ldif = person("pat", "objectClass: posixAccount\nuidNumber: 2002\ngidNumber: 1004\nhomeDirectory: /home/pat\n")
        ldif += f"""
dn: cn=ops,ou=groups,{BASE}
objectClass: posixGroup
cn: ops
gidNumber: 1004

dn: cn=dev,ou=groups,{BASE}
objectClass: posixGroup
cn: dev
gidNumber: 1001
memberUid: pat
"""
        _, d = self.start(ldif=ldif)
        with d.connect() as c:
            r = c.ascii_login("pat", "patpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops and dev\n"), r)

    def test_posix_member_uid_without_gid_number(self):
        """nora has no gidNumber, but she is in memberUid of ops and people."""
        # the second group has the name people only as its second cn
        ldif = person("nora") + "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\n{more}"
                                        f"gidNumber: {gid}\nmemberUid: nora\n"
                                        for name, more, gid in (("ops", "", 1010), ("nora2", "cn: people\n", 1011)))
        log = 'log gids { destination = "$tmp/gids.log" authentication format = "$${user} gids=$${gids}" }\n'
        _, d = self.start(ldif=ldif, policy="\t" + log + "\tauthentication log = gids\n")
        with d.connect() as c:
            r = c.ascii_login("nora", "norapw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)
        self.assertRegex(d.wait_log("gids", "nora gids="), r"nora gids=(1010,1011|1011,1010)\n")

    def test_posix_member_uid_of_the_entry(self):
        """The user logs in as KAI, the entry has the uid kai: memberUid (caseExactIA5Match) holds kai."""
        ldif = person("kai", "objectClass: posixAccount\nuidNumber: 2003\ngidNumber: 1012\nhomeDirectory: /home/kai\n")
        ldif += "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\n"
                        "memberUid: kai\n" for name, gid in (("ops", 1013), ("people", 1014)))
        for env in ({}, {"LDAP_TACMEMBER": "uid"}):
            with self.subTest(env=env):
                _, d = self.start(ldif=ldif, **env)
                with d.connect() as c:
                    r = c.ascii_login("KAI", "kaipw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)

    def test_posix_member_uid_of_the_login_only(self):
        """eve has the uid values eve and admin: only the uid of the login counts, so no group of admin."""
        ldif = person("eve", "uid: admin\n") + "".join(
            f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\nmemberUid: {uid}\n"
            for name, gid, uid in (("ops", 1021, "eve"), ("people", 1022, "eve"), ("admins", 1023, "admin")))
        log = 'log gids { destination = "$tmp/gids.log" authentication format = "$${user} gids=$${gids}" }\n'
        _, d = self.start(ldif=ldif, policy="\t" + log + "\tauthentication log = gids\n")
        with d.connect() as c:
            r = c.ascii_login("eve", "evepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)
        gids = d.wait_log("gids", "eve gids=")
        self.assertIn("eve gids=", gids)
        self.assertNotIn("1023", gids)
        # a login through the other uid value of the entry: that value, not the uid of the RDN
        with d.connect() as c:
            self.assertEqual(c.ascii_login("admin", "evepw").status_name, "PASS")
        self.assertIn("admin gids=1023\n", d.wait_log("gids", "admin gids="))

    def test_posix_member_uid_of_a_login_by_cn(self):
        """LDAP_FILTER finds the user by cn. zedx has the uid values zed1 and zed2 and the RDN cn=zedx: no memberUid
        group (none of the uid values is the login). amy has the RDN cn=amy+uid=A\\+B: the group of a+b only. quinn has
        no uid: no memberUid group, also if a group has memberUid quinn (the uid of another entry). pat has the only
        uid p123, which is not the login and not in the RDN: no memberUid group (an ACL could hide the real uid)."""
        ldif = (f"\ndn: cn=zedx,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: zedx\nsn: zedx\nuid: zed1\nuid: zed2\n"
                "userPassword: zedxpw\n"
                f"\ndn: cn=amy+uid=A\\+B,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: amy\nsn: amy\nuid: a+b\n"
                "uid: amy2\nuserPassword: amypw\n"
                f"\ndn: cn=quinn,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: quinn\nsn: quinn\n"
                "userPassword: quinnpw\n"
                f"\ndn: cn=pat,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: pat\nsn: pat\nuid: p123\n"
                "userPassword: patpw\n")
        ldif += "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\n"
                        f"memberUid: {uid}\n"
                        for name, gid, uid in (("g1", 1041, "zed1"), ("g2", 1042, "zed2"), ("g3", 1043, "a+b"),
                                               ("g4", 1044, "amy2"), ("g5", 1045, "quinn"), ("g6", 1046, "p123")))
        slapd = self.slapd(ldif)
        env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"}  # slapd without TLS
        module = self.module(slapd.url, setenv(env)).replace("(uid=%s)", "(cn=%s)")
        log = 'log gids { destination = "$tmp/gids.log" authentication format = "$${user} gids=$${gids}" }\n'
        d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1) + "\t" + log
                              + "\tauthentication log = gids\n")
        for user, gids in (("zedx", ""), ("amy", "1043"), ("quinn", ""), ("pat", "")):
            with d.connect() as c:
                self.assertEqual(c.ascii_login(user, user + "pw").status_name, "PASS")
            self.assertIn(f"{user} gids={gids}\n", d.wait_log("gids", f"{user} gids="))

    def test_posix_member_uid_of_an_rdn_by_oid_or_ber(self):
        """The RDN of alice (found by sAMAccountName) gives her uid by the OID or the name userid of uid, or as a BER
        hexstring of a character string (RFC 4514), decoded as the Python back-end does. A leading "\\#" stays a "#".
        A BER value that is not a character string, not valid in its type, cut short, too long, with a length field of
        more than 4 bytes, constructed, or with more bytes after it is no uid: no memberUid search. A NUL in the value counts. A
        backslash at the end of the DN is not part of the value.

        Each case: the DN (with ",cn=users,<base>" after it unless it ends with a backslash), the uid values of alice,
        the memberUid value of the search (None: no search). One daemon for all cases; case i logs in as alice<i>."""
        cases = (("OID", b"0.9.2342.19200300.100.1.1=a1", (b"a1",), b"a1"),
                 ("userid", b"UserID=a1", (b"a1",), b"a1"),
                 ("UTF8String", b"uid=#0C026131", (b"a1",), b"a1"),
                 ("BMPString", b"uid=#1e0400610031", (b"a1",), b"a1"),
                 ("escaped #", b"uid=\\#a1", (b"#a1",), b"#a1"),
                 ("INTEGER", b"uid=#020105", (b"5", b"\x05"), None),
                 ("cut short", b"uid=#0c0561", (b"a",), None),
                 ("length above sys.maxsize", b"uid=#0c88ffffffffffffffff61", (b"a",), None),
                 ("long length", b"uid=#0c81026131", (b"a1",), b"a1"),
                 ("length field of 5 bytes", b"uid=#0c8500000000026131", (b"a1",), None),
                 ("TeletexString", b"uid=#1402e931", ("\xe91".encode(),), "\xe91".encode()),
                 ("UniversalString", b"uid=#1c080000006100000031", (b"a1",), b"a1"),
                 ("BMPString surrogate pair", b"uid=#1e04d83dde00", ("\U0001f600".encode(),), "\U0001f600".encode()),
                 ("PrintableString 8 bit", b"uid=#1302e931", (b"\xe91", "\xe91".encode()), None),
                 ("BMPString lone surrogate", b"uid=#1e02d800", ("\ufffd".encode(), b"\xed\xa0\x80"), None),
                 ("bytes after it", b"uid=#0c0261310000", (b"a1",), None),
                 ("indefinite length", b"uid=#0c80", (b"",), None),
                 ("constructed", b"uid=#2c030c0161", (b"a",), None),
                 ("constructed, indefinite length", b"uid=#2c800c01610000", (b"a",), None),
                 ("NUL", b"uid=#0c03610062", (b"a\0b",), b"a\0b"),
                 ("NUL, differs after it", b"uid=#0c03610062", (b"a\0c",), None),
                 ("backslash at the end of the DN", b"uid=#0c0161\\", (b"a",), b"a"))
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        log = self.capture_stderr("rdn")
        env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1", "LDAP_SKIP_POSIXGROUP": "0"}
        module = self.module(peer.url, setenv(env)).replace("(uid=%s)", "(sAMAccountName=%s)")
        gids = 'log gids { destination = "$tmp/gids.log" authentication format = "$${user} gids=$${gids}" }\n'
        d = self.start_daemon(gids + "authentication log = gids\n"
                              + POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1))
        for i, (case, dn, uids, value) in enumerate(cases):
            with self.subTest(case=case):
                user = f"alice{i}"
                peer.users[user.encode()] = uid_entry(dn, user, uids)
                offset, first = d.log_end("gids"), len(peer.filters)
                with d.connect() as c:
                    self.assertEqual(c.ascii_login(user, "alicepw").status_name, "PASS")
                self.assertIn(f"{user} gids=\n", d.wait_log("gids", f"{user} gids=", offset=offset))
                searched = [f for f in peer.filters[first:] if b"memberUid" in f]
                if value is not None:
                    self.assertEqual(len(searched), 1, peer.filters[first:])
                    self.assertIn(ber(0xA3, ber(0x04, b"memberUid"), ber(0x04, value)), searched[0])
                else:
                    self.assertEqual(searched, [])
                    with open(log, errors="replace") as f:
                        self.assertIn(f"user {user}: no uid value of the entry", f.read())

    def test_posix_primary_gid_of_two_groups(self):
        """Two posixGroups have the primary gid of rex: both count with each name, as the system gives the gid all."""
        ldif = person("rex", "objectClass: posixAccount\nuidNumber: 2004\ngidNumber: 1015\nhomeDirectory: /home/rex\n")
        ldif += f"\ndn: cn=ops,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: ops\ngidNumber: 1015\n"
        ldif += f"\ndn: cn=staff2,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: staff2\ncn: people\ngidNumber: 1015\n"
        for env in ({}, {"LDAP_TACMEMBER": "gidNumber"}):
            with self.subTest(env=env):
                _, d = self.start(ldif=ldif, **env)
                with d.connect() as c:
                    r = c.ascii_login("rex", "rexpw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)

    def test_posix_primary_group_change(self):
        """A login after a change of the primary group (a new slapd on the same port) gets the new groups.

        rex has one primary group (people) and one memberUid group (ops). The second login, on the same daemon, does
        not get people: a cache of the primary group cannot give the old one."""
        ldif = person("rex", "objectClass: posixAccount\nuidNumber: 2004\ngidNumber: 1015\nhomeDirectory: /home/rex\n")
        ops = f"\ndn: cn=ops,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: ops\nmemberUid: rex\ngidNumber: 1002\n"
        people = f"\ndn: cn=people,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: people\ngidNumber: 1015\n"
        slapd, d = self.start(ldif=ldif + ops + people)
        with d.connect() as c:
            r = c.ascii_login("rex", "rexpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)
        slapd.stop()
        # people is gone: the rule "ops in people" does not match
        changed = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))), ldif + ops,
                        port=slapd.port)
        self.addCleanup(changed.stop)
        changed.start()
        with d.connect() as c:
            r = c.ascii_login("rex", "rexpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", ""), r)

    def assert_answer(self, d, user, fallback):
        """The login of user fails. fallback: the back-end answered with an error, so the fallback-only user can
        log in; else it answered FAIL, and the fallback-only user cannot."""
        with d.connect() as c:
            self.assertEqual(c.ascii_login(user, user + "pw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS" if fallback else "FAIL")

    def test_posix_member_uid_search_errors(self):
        """nora is in memberUid of two groups: a size limit of 1 gives FAIL; a missing base, a continuation reference
        (a referral object) and a reference with a size limit give a backend error. No groupOfNames search: it would
        get the reference too."""
        groups = "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\n"
                         f"gidNumber: {gid}\nmemberUid: nora\n" for name, gid in (("ops", 1010), ("people", 1011)))
        ldif = person("nora") + groups
        referral = (f"\ndn: ou=remote,ou=groups,{BASE}\nobjectClass: referral\nobjectClass: extensibleObject\nou: remote\n"
                    f"ref: ldap://127.0.0.1:9/ou=remote,ou=groups,{BASE}\n")
        skip = {"LDAP_SKIP_GROUPOFNAMES": "1"}
        # the referral before the groups: slapd sends the reference, then stops at the size limit
        for case, args, env, fallback in (("size limit", {"sizelimit": 1}, {}, False),
                                          ("missing base", {}, {"LDAP_BASE_POSIXGROUP": f"ou=nothing,{BASE}"}, True),
                                          ("reference", {"ldif": ldif + referral}, skip, True),
                                          ("reference and size limit",
                                           {"ldif": person("nora") + referral + groups, "sizelimit": 1}, skip, True)):
            with self.subTest(case=case):
                _, d = self.start(**{"ldif": ldif, **args}, **env)
                self.assert_answer(d, "nora", fallback)

    def test_group_search_error_after_a_posix_group_the_list_cannot_carry(self):
        """The primary group of alice has a cn that the list cannot carry, then a later group search fails (busy): the
        memberUid search, or the groupOfNames search after a complete posixGroup lookup. A backend error: the names of
        the posixGroup lookup do not make the answer a FAIL."""
        group = ber(0x64, ber(0x04, b"cn=lines,cn=users," + BASE.encode()),
                    ber(0x30, ber(0x30, ber(0x04, b"cn"), ber(0x31, ber(0x04, b"two\nlines")))))
        for failed, answers in ((b"memberUid", {b"memberUid": ((), b"\x33")}),
                                (b"groupOfNames", {b"memberUid": ((), b"\0"), b"groupOfNames": ((), b"\x33")})):
            with self.subTest(failed=failed):
                peer = AdPeer()
                self.addCleanup(peer.stop)
                peer.down = False
                peer.ALICE = ber(0x64, ber(0x04, b"uid=alice,cn=users," + BASE.encode()),
                                 ber(0x30, *(ber(0x30, ber(0x04, name), ber(0x31, ber(0x04, value)))
                                             for name, value in ((b"sAMAccountName", b"alice"), (b"uid", b"alice"),
                                                                 (b"gidNumber", b"1000")))))
                peer.answers = {b"gidNumber": ((group,), b"\0"), **answers}
                env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1",
                       "LDAP_SKIP_POSIXGROUP": "0", "LDAP_SKIP_GROUPOFNAMES": "1" if failed == b"memberUid" else "0"}
                module = self.module(peer.url, setenv(env)).replace("(uid=%s)", "(sAMAccountName=%s)")
                d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1))
                self.assert_answer(d, "alice", fallback=True)
                self.assertTrue(any(failed in f for f in peer.filters), peer.filters)

    def test_group_search_error_with_an_ssh_key_the_daemon_refuses(self):
        """alice has an SSH key of 64 KiB, which the profile parser of the daemon cannot take. A busy memberUid search
        is a backend error: the ERROR answer has no SSHKEY, so the key does not make it a FAIL. A complete lookup
        keeps the key, and the daemon refuses the answer."""
        key = b"ssh-ed25519 " + b"A" * 0x10000
        for member_uid, fallback in ((b"\x33", True), (b"\0", False)):
            with self.subTest(member_uid=member_uid):
                peer = AdPeer()
                self.addCleanup(peer.stop)
                peer.down = False
                peer.ALICE = ber(0x64, ber(0x04, b"uid=alice,cn=users," + BASE.encode()),
                                 ber(0x30, *(ber(0x30, ber(0x04, name), ber(0x31, ber(0x04, value)))
                                             for name, value in ((b"sAMAccountName", b"alice"), (b"uid", b"alice"),
                                                                 (b"sshPublicKey", key)))))
                peer.answers = {b"memberUid": ((), member_uid)}
                env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1",
                       "LDAP_SKIP_POSIXGROUP": "0", "LDAP_SKIP_GROUPOFNAMES": "1"}
                module = self.module(peer.url, setenv(env)).replace("(uid=%s)", "(sAMAccountName=%s)")
                d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1))
                self.assert_answer(d, "alice", fallback)
                self.assertTrue(any(b"memberUid" in f for f in peer.filters), peer.filters)

    def test_posix_gids_from_the_lookup_only(self):
        """GIDS of the request does not stay in the answer, also without a posixGroup search: pat has no gidNumber
        and no uid that fits, quinn has no gidNumber and no uid."""
        ldif = "".join(f"\ndn: cn={name},ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: {name}\nsn: {name}\n{more}"
                       f"userPassword: {name}pw\n" for name, more in (("pat", "uid: p123\n"), ("quinn", "")))
        slapd = self.slapd(ldif)
        requests = [{"4": user, "8": user + "pw", "49": "AUTH", "24": "999"} for user in ("pat", "quinn")]
        requests += [{"4": user, "49": "INFO", "24": "999"} for user in ("pat", "quinn")]
        for answer in self.ask(slapd, requests, LDAP_FILTER="(&(objectClass=inetOrgPerson)(cn=%s))"):
            self.assertEqual((answer.get("6"), answer.get("24")), ("ACK", None), answer)

    def test_posix_gids_not_in_an_error_answer(self):
        """nora has no gidNumber and is in memberUid of ops: GIDS 1010. The groupOfNames search after the posixGroup
        lookup fails (an LDAP_BASE_GROUP that the server does not have, or a continuation reference): the ERROR answer
        has no GIDS, TACMEMBER or MEMBEROF, also not the ones of the request."""
        ldif = person("nora") + (f"\ndn: cn=ops,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: ops\ngidNumber: 1010\n"
                                 "memberUid: nora\n")
        slapd = self.slapd(ldif)
        groups = {"24": "999", "47": '"old"', "1": f'"cn=old,ou=groups,{BASE}"'}
        requests = ({"4": "nora", "8": "norapw", "49": "AUTH", **groups}, {"4": "nora", "49": "INFO", **groups})
        for answer in self.ask(slapd, requests):
            self.assertEqual((answer.get("6"), answer.get("24")), ("ACK", "1010"), answer)
            self.assertIn('"ops"', answer.get("47", ""), answer)
        # the reference only below LDAP_BASE_GROUP: the user search and the posixGroup lookup do not get it
        referral = (f"\ndn: ou=remote,{BASE}\nobjectClass: referral\nobjectClass: extensibleObject\nou: remote\n"
                    f"ref: ldap://127.0.0.1:9/ou=remote,{BASE}\n")
        for server, env in ((slapd, {"LDAP_BASE_GROUP": f"ou=nothing,{BASE}"}),
                            (self.slapd(ldif + referral), {"LDAP_BASE": f"ou=people,{BASE}",
                                                           "LDAP_BASE_POSIXGROUP": f"ou=groups,{BASE}",
                                                           "LDAP_BASE_GROUP": BASE})):
            for answer in self.ask(server, requests, **env):
                self.assertEqual((answer.get("6"), answer.get("24"), answer.get("47"), answer.get("1")),
                                 ("ERR", None, None, None), (env, answer))

    def test_posix_gids_of_a_fail_after_a_size_limit(self):
        """lee: primary gid 1000, memberUid in ops and dev; the memberUid search stops at a size limit of 1: FAIL, and
        GIDS from the lookup (the primary gid), not the GIDS of the request."""
        ldif = person("lee", "objectClass: posixAccount\nuidNumber: 2001\ngidNumber: 1000\nhomeDirectory: /home/lee\n")
        ldif += "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\n"
                        "memberUid: lee\n" for name, gid in (("ops", 1002), ("dev", 1001)))
        slapd = self.slapd(ldif, sizelimit=1)
        requests = ({"4": "lee", "8": "leepw", "49": "AUTH", "24": "999"}, {"4": "lee", "49": "INFO", "24": "999"})
        for answer in self.ask(slapd, requests):
            self.assertEqual((answer.get("6"), answer.get("24")), ("NAK", "1000"), answer)

    def test_posix_no_bind_without_a_posixgroup_search(self):
        """pat (found by cn) has no gidNumber, and his only uid p123 is not the login and not in the RDN: no
        posixGroup search, and with no other group search no bind as LDAP_USER after the bind of pat."""
        ldif = (f"\ndn: cn=pat,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: pat\nsn: pat\nuid: p123\n"
                "userPassword: patpw\n")
        slapd = self.slapd(ldif)
        env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1",  # slapd without TLS
               "LDAP_SKIP_GROUPOFNAMES": "1"}
        module = self.module(slapd.url, setenv(env)).replace("(uid=%s)", "(cn=%s)")
        d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1))
        pat = f"cn=pat,ou=people,{BASE}".lower()
        for case, password, data in (("login", "patpw", ()), ("password change", "", ["patpw", "newpw", "newpw"])):
            with self.subTest(case=case):
                start = line_end(slapd.log)
                with d.connect() as c:
                    self.assertEqual(c.ascii_login("pat", password, data=data).statuses[-1], "PASS")
                binds = [dn.lower() for dn, _ in slapd.binds()]
                last = len(binds) - 1 - binds[::-1].index(pat)
                self.assertNotIn(READER.lower(), binds[last:], binds)
                # also no search on a connection that is bound already (as pat, or as LDAP_USER for the change)
                log = slapd.log_after(start)
                self.assertIsNone(re.search(r'filter="[^"]*posixgroup', log.lower()), log)

    def test_posix_primary_group_of_a_truncated_search(self):
        """lee: two groups ops have the primary gid 1003, slapd returns one with sizeLimitExceeded: FAIL.

        The number of groups of one user is no fault of the server: the fallback-only user cannot log in.
        """
        ldif = person("lee", "objectClass: posixAccount\nuidNumber: 2001\ngidNumber: 1003\nhomeDirectory: /home/lee\n")
        ldif += f"\ndn: ou=other,{BASE}\nobjectClass: organizationalUnit\nou: other\n"
        for ou in ("groups", "other"):
            ldif += f"\ndn: cn=ops,ou={ou},{BASE}\nobjectClass: posixGroup\ncn: ops\ngidNumber: 1003\n"
        ldif += f"\ndn: cn=dev,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: dev\ngidNumber: 1001\nmemberUid: lee\n"
        _, d = self.start(ldif=ldif, sizelimit=1)
        with d.connect() as c:
            self.assertEqual(c.ascii_login("lee", "leepw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")

    def test_posix_groups_after_the_password_check(self):
        """A wrong password (login or password change) causes no posixGroup search. With the right password, the
        searches run after the user bind, as LDAP_USER: only LDAP_USER can read the groups. A password change gets
        the groups too, before the server changes the password."""
        ldif = person("lee", "objectClass: posixAccount\nuidNumber: 2001\ngidNumber: 1003\nhomeDirectory: /home/lee\n")
        ldif += "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\n{more}"
                        for name, gid, more in (("ops", 1003, ""), ("people", 1004, "memberUid: lee\n")))
        slapd, d = self.start(ldif=ldif, acl=f'access to dn.subtree="ou=groups,{BASE}" by dn.exact="{READER}" read'
                                             ' by * none\n')
        posix_search = re.compile(r'filter="[^"]*posixgroup')
        with d.connect() as c:
            self.assertEqual(c.ascii_login("lee", "wrong").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.ascii_login("lee", "", data=["wrong", "newpw", "newpw"]).statuses[-1], "FAIL")
        with open(slapd.log, errors="replace") as f:
            self.assertIsNone(posix_search.search(f.read().lower()))
        with d.connect() as c:
            r = c.ascii_login("lee", "leepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)
        with open(slapd.log, errors="replace") as f:
            log = f.read().lower()
        self.assertLess(log.rindex(f'bind dn="uid=lee,ou=people,{BASE}"'.lower()), posix_search.search(log).start())
        with d.connect() as c:
            r = c.ascii_login("lee", "", data=["leepw", "newpw", "newpw"])
        # the message of the policy, then the one of the back-end
        self.assertEqual((r.statuses[-1], r.server_msg.split("\n")[0]), ("PASS", "ops in people"), r)
        with open(slapd.log, errors="replace") as f:
            log = f.read().lower()[len(log):]
        # both searches (primary gid, memberUid) after the user bind and before the change
        searches = [m.start() for m in posix_search.finditer(log)]
        self.assertEqual(len(searches), 2, log)
        self.assertLess(log.index(f'bind dn="uid=lee,ou=people,{BASE}"'.lower()), searches[0], log)
        self.assertLess(searches[-1], log.index("passmod"), log)


class LdapCompleteGroupTests:
    """Checks shared by the C and Perl LDAP back-ends."""

    def assert_answer(self, d, user, fallback):
        """The login of user fails. fallback: the back-end answered with an error, so the fallback-only user can
        log in; else it answered FAIL, and the fallback-only user cannot."""
        with d.connect() as c:
            self.assertEqual(c.ascii_login(user, user + "pw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS" if fallback else "FAIL")

    def test_group_error_answer_without_the_password_state(self):
        """AD: the password of alice is correct and must change (data 773), and the caller can change passwords; or the
        password is correct and expires in 30 days (shadowExpire). Then the bind as LDAP_USER or the memberUid search
        fails (busy): the ERROR answer has no PASSWORD_MUSTCHANGE and no PASSWORD_EXPIRY. With "action error =
        continue", a next module gets the attributes of the answer."""
        days = str(int(time.time() // 86400) + 30).encode()
        for case, password, attributes, answers, reader_binds in (
                ("must change, bind as LDAP_USER busy", "mustchange", (), {}, 2),
                ("must change, memberUid search busy", "mustchange", (), {b"memberUid": ((), b"\x33")}, None),
                ("expiry, memberUid search busy", "alicepw", ((b"shadowExpire", days),),
                 {b"memberUid": ((), b"\x33")}, None)):
            with self.subTest(case=case):
                peer = AdPeer()
                self.addCleanup(peer.stop)
                peer.down = False
                peer.ALICE = ber(0x64, ber(0x04, b"uid=alice,cn=users," + BASE.encode()),
                                 ber(0x30, *(ber(0x30, ber(0x04, name), ber(0x31, ber(0x04, value)))
                                             for name, value in ((b"sAMAccountName", b"alice"), (b"uid", b"alice"))
                                             + attributes)))
                peer.answers = answers
                # the two binds as LDAP_USER before the user bind succeed (connection, request)
                peer.reader_binds = reader_binds
                request = {"4": "alice", "8": password, "42": ":chpw:", "49": "AUTH"}
                (answer,) = self.ask(types.SimpleNamespace(url=peer.url), (request,),
                                     LDAP_FILTER="(sAMAccountName=%s)", LDAP_SKIP_POSIXGROUP="0")
                self.assertEqual((answer.get("6"), answer.get("53"), answer.get("35")), ("ERR", None, None), answer)
                # the busy bind comes before the memberUid search
                self.assertEqual(any(b"memberUid" in f for f in peer.filters), reader_binds is None, peer.filters)
                # the expiry case reaches the group searches: an answer without them proves nothing
                if password == "alicepw":
                    with self.subTest(check="expiry without a group error"):
                        peer.answers = {}
                        (ok,) = self.ask(types.SimpleNamespace(url=peer.url), (request,),
                                         LDAP_FILTER="(sAMAccountName=%s)", LDAP_SKIP_POSIXGROUP="0")
                        # ldapmavis-mt sends no PASSWORD_EXPIRY
                        expiry = str(int(days) * 86400) if isinstance(self, LdapPerl) else None
                        self.assertEqual((ok.get("6"), ok.get("35")), ("ACK", expiry), ok)

    def test_group_search_size_limit(self):
        """A groupOfNames search that stops at the size limit of the server fails the answer, not fewer groups.

        The number of groups of one user is no fault of the server: the fallback-only user cannot log in.
        """
        ldif = person("sam") + "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: {name}\n"
                                       f"member: uid=sam,ou=people,{BASE}\n" for name in ("sz-a", "sz-b"))
        _, d = self.start(ldif=ldif, database=f'limits dn.exact="{READER}" size=1')
        self.assert_answer(d, "sam", fallback=False)

    def test_group_search_error(self):
        """A groupOfNames search that the library refuses (LDAP_FILTER_GROUP) is a backend error, not fewer groups."""
        _, d = self.start(LDAP_FILTER_GROUP="(member=%s")
        self.assert_answer(d, "alice", fallback=True)

    def test_group_search_base_that_does_not_exist(self):
        """An LDAP_BASE_GROUP that the server does not have is a backend error, not an answer without groups."""
        _, d = self.start(LDAP_BASE_GROUP=f"ou=nothing,{BASE}")
        self.assert_answer(d, "alice", fallback=True)

    def test_memberof_of_a_group_that_does_not_exist(self):
        """A memberOf value of a group that the server does not have fails the answer, without a backend error."""
        ldif = person("vic", f"objectClass: extensibleObject\nmemberOf: cn=gone,ou=groups,{BASE}\nmemberOf: {STAFF}\n")
        _, d = self.start(ldif=ldif)
        self.assert_answer(d, "vic", fallback=False)
        # LDAP_NESTED_GROUP_DEPTH=1: no search for the parents of the direct groups, so no error
        _, d = self.start(ldif=ldif, LDAP_NESTED_GROUP_DEPTH="1")
        with d.connect() as c:
            r = c.ascii_login("vic", "vicpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "staff\n"), r)

    def test_group_search_continuation_reference(self):
        """A group search that gets a continuation reference (entries on another server) is a backend error."""
        ldif = (f"\ndn: ou=remote,ou=groups,{BASE}\nobjectClass: referral\nobjectClass: extensibleObject\nou: remote\n"
                f"ref: ldap://127.0.0.1:9/ou=remote,ou=groups,{BASE}\n")
        # no posixGroup search: its memberUid search for alice would get the reference first
        _, d = self.start(ldif=ldif, LDAP_SKIP_POSIXGROUP="1")
        self.assert_answer(d, "alice", fallback=True)

    def test_memberof_of_a_group_that_ldap_user_cannot_see(self):
        """LDAP_USER cannot match the objectClass of a memberOf group: its parent groups are not known, FAIL."""
        ldif = person("vic", f"objectClass: extensibleObject\nmemberOf: {STAFF}\n")
        _, d = self.start(ldif=ldif, database=f'access to dn.exact="{STAFF}" attrs=objectClass by * none\n')
        self.assert_answer(d, "vic", fallback=False)

    def test_password_change_with_a_group_size_limit(self):
        """A password change whose group search stops at the size limit: FAIL, and no password change."""
        ldif = person("sam") + "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: {name}\n"
                                       f"member: uid=sam,ou=people,{BASE}\n" for name in ("sz-a", "sz-b"))
        slapd, d = self.start(ldif=ldif, database=f'limits dn.exact="{READER}" size=1\nlimits users size=1')
        with d.connect() as c:
            r = c.ascii_login("sam", "", data=["sampw", "newpw", "newpw"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        with open(slapd.log, errors="replace") as f:
            self.assertNotIn("PASSMOD", f.read())

    @unittest.skipUnless(ppolicy_module(), "no ppolicy module for slapd")
    def test_password_change_with_a_password_policy(self):
        """ppolicy: the password of gail expired with one grace login left (the change binds as the user once); the
        password of rita was reset (pwdMustChange: the user connection permits only the change)."""
        policy = (f"\ndn: ou=policies,{BASE}\nobjectClass: organizationalUnit\nou: policies\n"
                  f"\ndn: cn=default,ou=policies,{BASE}\nobjectClass: device\nobjectClass: pwdPolicy\ncn: default\n"
                  "pwdAttribute: userPassword\npwdAllowUserChange: TRUE\n")
        for user, rules, extra_ldif in (("gail", "pwdMaxAge: 1\npwdGraceAuthNLimit: 1\n", "pwdChangedTime: 20000101000000Z\n"),
                                        ("rita", "pwdMustChange: TRUE\n", "pwdReset: TRUE\n")):
            with self.subTest(user=user):
                slapd = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))),
                              policy + rules + person(user, extra_ldif), modules_more=ppolicy_module(),
                              database=f'overlay ppolicy\nppolicy_default "cn=default,ou=policies,{BASE}"')
                self.addCleanup(slapd.stop)
                slapd.start()
                env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"}
                d = self.start_daemon(POLICY.substitute(module=self.module(slapd.url, setenv(env)), staff=STAFF, base=BASE,
                                                        last=WIDE - 1))
                with d.connect() as c:
                    r = c.ascii_login(user, "", data=[user + "pw", "newpw", "newpw"])
                self.assertEqual(r.statuses[-1], "PASS", r)
                with d.connect() as c:
                    self.assertEqual(c.pap(user, "newpw").status_name, "PASS")

    def test_group_searches_run_as_ldap_user(self):
        """Only LDAP_USER can read netadmins: AUTH, INFO and CHPW of alice give the same groups (LDAP_USER's view)."""
        netadmins = f"cn=netadmins,ou=groups,{BASE}"
        slapd = self.slapd(database=f'access to dn.exact="{netadmins}" by dn.exact="{READER}" read by * none\n')
        answers = self.ask(slapd, ({"4": "alice", "8": "alicepw", "49": "AUTH"}, {"4": "alice", "49": "INFO"},
                                   {"4": "alice", "8": "alicepw", "50": "Newpw123", "49": "CHPW"}))
        self.assertEqual([a.get("6") for a in answers], ["ACK"] * 3, answers)
        memberof = [a.get("1") for a in answers]
        self.assertIn(netadmins, memberof[0], answers)
        self.assertEqual(memberof, memberof[:1] * 3, answers)

    def test_empty_password(self):
        """An AUTH or a CHPW request with an empty password: FAIL (NAK), not a backend error."""
        answers = self.ask(self.slapd(), ({"4": "alice", "8": "", "49": "AUTH"},
                                          {"4": "alice", "8": "", "50": "Newpw123", "49": "CHPW"},
                                          {"4": "alice", "8": "alicepw", "50": "", "49": "CHPW"}))
        self.assertEqual([a.get("6") for a in answers], ["NAK", "NAK", "NAK"], answers)

    def test_password_change_without_a_group_search(self):
        """No memberOf, LDAP_SKIP_GROUPOFNAMES=1 and LDAP_SKIP_POSIXGROUP=1: no group search, so no LDAP_USER bind
        after the user bind, and the change runs as the user."""
        slapd, d = self.start(LDAP_SKIP_GROUPOFNAMES="1", LDAP_SKIP_POSIXGROUP="1")
        carol = f"uid=carol,ou=people,{BASE}"
        with d.connect() as c:
            r = c.ascii_login("carol", "", data=["carolpw", "newpw", "newpw"])
        self.assertEqual(r.statuses[-1], "PASS", r)
        self.assertEqual(slapd.binds()[-1][0], carol)
        with d.connect() as c:
            self.assertEqual(c.pap("carol", "newpw").status_name, "PASS")
        self.assertEqual(slapd.binds()[-1][0], carol)
        # LDAP_NESTED_GROUP_DEPTH=1: the direct memberOf values need no search either
        ldif = person("walt", f"objectClass: extensibleObject\nmemberOf: {STAFF}\n")
        slapd, d = self.start(ldif=ldif, LDAP_SKIP_GROUPOFNAMES="1", LDAP_SKIP_POSIXGROUP="1", LDAP_NESTED_GROUP_DEPTH="1")
        with d.connect() as c:
            r = c.ascii_login("walt", "", data=["waltpw", "newpw", "newpw"])
        self.assertEqual(r.statuses[-1], "PASS", r)
        self.assertEqual(slapd.binds()[-1][0], f"uid=walt,ou=people,{BASE}")

    def test_wrong_old_password_causes_no_group_search(self):
        """A password change with a wrong old password causes no group search and no password change."""
        slapd, d = self.start()
        with d.connect() as c:
            r = c.ascii_login("alice", "", data=["wrong", "newpw", "newpw"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        with open(slapd.log, errors="replace") as f:
            log = f.read()
        self.assertNotIn(f"(member=uid=alice,ou=people,{BASE})", log)
        self.assertNotIn("PASSMOD", log)

    def test_wrong_password_causes_no_group_search(self):
        """The back-end reads the groups only after the password check (groupOfNames: alice, memberOf: walt)."""
        ldif = person("walt", f"objectClass: extensibleObject\nmemberOf: {STAFF}\n")
        searches = (f"(member=uid=alice,ou=people,{BASE})", f'base="{STAFF}"')
        for password, found in (("wrong", False), (None, True)):
            with self.subTest(password=password):
                slapd, d = self.start(ldif=ldif)
                for user in ("alice", "walt"):  # the first user with memberOf stops the groupOfNames searches
                    with d.connect() as c:
                        c.ascii_login(user, password or user + "pw")
                with open(slapd.log, errors="replace") as f:
                    log = f.read()
                self.assertEqual([search in log for search in searches], [found, found])


def backend_env():
    """sanitizer_env() without the back-end settings of the test environment: a back-end gets only those of its test."""
    return {k: v for k, v in sanitizer_env().items() if not k.startswith(("LDAP_", "TLS_", "FLAG_"))}


class LdapPasswordStateTests:
    """The password state (PASSWORD_MUSTCHANGE, PASSWORD_EXPIRY) in the answers of a back-end with ask(slapd, requests,
    **env). The password of heidi expired, that of ivy expires in 30 days; both are in memberUid of two posixGroups. The
    caller can change passwords, and slapd offers password modify. A non-ACK answer has no password state: tac_plus-ng
    uses the user data of an ACK answer only (MAVIS manual), and a next module gets the attributes of the answer."""

    def password_state_slapd(self, **kwargs):
        """slapd with ivy; kwargs: see slapd()."""
        self.ivy_expiry = str((int(time.time() // 86400) + 30) * 86400)
        ivy = person("ivy", f"objectClass: shadowAccount\nshadowExpire: {int(self.ivy_expiry) // 86400}\n")
        groups = "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\n"
                         f"gidNumber: {gid}\nmemberUid: heidi\nmemberUid: ivy\n"
                         for name, gid in (("ops", 1010), ("people", 1011)))
        return self.slapd(ivy + groups, **kwargs)

    def assert_answers(self, slapd, cases, **env):
        """cases: (case, request, RESULT, PASSWORD_MUSTCHANGE, PASSWORD_EXPIRY) of an answer; env: of the back-end."""
        for case, request, result, mustchange, expiry in cases:
            with self.subTest(case=case):
                (answer,) = self.ask(slapd, ({"42": ":chpw:", **request},), **env)
                self.assertEqual((answer.get("6"), answer.get("53"), answer.get("35")), (result, mustchange, expiry),
                                 answer)

    def test_expired_password_answer_keeps_the_password_state(self):
        """A correct password: ACK with PASSWORD_MUSTCHANGE for heidi, and the expiry of ivy (not from ldapmavis-mt)."""
        slapd = self.password_state_slapd()
        self.assert_answers(slapd, (
            ("expired", {"4": "heidi", "8": "heidipw", "49": "AUTH"}, "ACK", "1", None),
            ("expires later", {"4": "ivy", "8": "ivypw", "49": "AUTH"}, "ACK", None,
             self.ivy_expiry if self.TELLS_EXPIRY else None)), LDAP_SKIP_GROUPOFNAMES="1")

    def test_failed_user_bind_answer_without_the_password_state(self):
        """A wrong password, also the old password of a password change: FAIL without the password state."""
        slapd = self.password_state_slapd()
        self.assert_answers(slapd, (
            ("expired", {"4": "heidi", "8": "wrong", "49": "AUTH"}, "NAK", None, None),
            ("expires later", {"4": "ivy", "8": "wrong", "49": "AUTH"}, "NAK", None, None),
            ("expired, password change", {"4": "heidi", "8": "wrong", "50": "Newpw123", "49": "CHPW"}, "NAK", None,
             None)), LDAP_SKIP_GROUPOFNAMES="1")

    def test_refused_password_change_answer_without_the_password_state(self):
        """slapd refuses the new password of heidi (heidi has no write access): FAIL without the password state, also
        without the state of the request (the Perl back-end sets none for CHPW). The old password stays."""
        dn = f"uid=heidi,ou=people,{BASE}"
        slapd = self.password_state_slapd(acl=f'access to dn.exact="{dn}" attrs=userPassword by self =x '
                                              'by anonymous auth by * none\n')
        self.assert_answers(slapd, (
            ("expired", {"4": "heidi", "8": "heidipw", "50": "Newpw123", "49": "CHPW", "53": "1", "35": "86400"}, "NAK",
             None, None),
            ("old password", {"4": "heidi", "8": "heidipw", "49": "AUTH"}, "ACK", "1", None)),
            LDAP_SKIP_GROUPOFNAMES="1")

    def test_group_fault_answer_without_the_password_state(self):
        """The memberUid search stops at the size limit of the server, a fault in the data of one user: FAIL without
        the password state, also without a PASSWORD_EXPIRY of the request (ldapmavis-mt sets none)."""
        slapd = self.password_state_slapd(sizelimit=1)
        self.assert_answers(slapd, (
            ("expired", {"4": "heidi", "8": "heidipw", "49": "AUTH", "35": "86400"}, "NAK", None, None),
            ("expires later", {"4": "ivy", "8": "ivypw", "49": "AUTH"}, "NAK", None, None)),
            LDAP_SKIP_GROUPOFNAMES="1")

    def test_answer_without_the_password_state_of_the_request(self):
        """A module before the back-end sent the password state: a non-ACK answer does not send it back (no password,
        an unknown user, a wrong password, a posixGroup base that does not exist)."""
        slapd = self.password_state_slapd()
        state = {"53": "1", "35": "86400"}
        self.assert_answers(slapd, (
            ("no password", {"4": "alice", "49": "AUTH", **state}, "NAK", None, None),
            ("unknown user", {"4": "nobody", "8": "nobodypw", "49": "AUTH", **state},
             "NAK" if isinstance(self, LdapMt) else "NFD", None, None),
            ("wrong password", {"4": "alice", "8": "wrong", "49": "AUTH", **state}, "NAK", None, None),
            ("wrong old password", {"4": "alice", "8": "wrong", "50": "Newpw123", "49": "CHPW", **state}, "NAK", None,
             None)), LDAP_SKIP_GROUPOFNAMES="1")
        self.assert_answers(slapd, (
            ("posixGroup base missing", {"4": "alice", "8": "alicepw", "49": "AUTH", **state}, "ERR", None, None),),
            LDAP_SKIP_GROUPOFNAMES="1", LDAP_BASE_POSIXGROUP=f"ou=nothing,{BASE}")

    def test_group_search_error_answer_without_the_password_state(self):
        """The base of the posixGroup searches does not exist: ERROR without the password state."""
        slapd = self.password_state_slapd()
        self.assert_answers(slapd, (
            ("expired", {"4": "heidi", "8": "heidipw", "49": "AUTH"}, "ERR", None, None),
            ("expires later", {"4": "ivy", "8": "ivypw", "49": "AUTH"}, "ERR", None, None)),
            LDAP_SKIP_GROUPOFNAMES="1", LDAP_BASE_POSIXGROUP=f"ou=nothing,{BASE}")


class SameServerPasswordChangeTests:
    """A password change uses one server and one address for the user bind and the group searches.

    The back-end opens a second connection after the first bind of SECOND_CONNECTION_AFTER: ldapmavis-mt for the group
    searches after the user bind, the Perl and the Python back-end for the user bind after the bind as LDAP_USER.
    localhost_client(port) connects to ldap://localhost:port as the back-end does.
    """

    def change_after_a_server_comes_back(self, first_addr="127.0.0.1", proxy_addr="127.0.0.1", localhost=False):
        """A password change of pia; the answer and the slapd logs of the first and the second server.

        The first server (at first_addr) is down when the back-end connects. The proxy to the second server (at
        proxy_addr) starts it before it sends on the first bind of SECOND_CONNECTION_AFTER, so it is up when the
        back-end opens its second connection. On the first server pia is in the posixGroup pia-first, on the second
        one in pia-second. LDAP_HOSTS: the first server, then the proxy; localhost: the URL ldap://localhost with the
        one port of the first server and the proxy.
        """
        def pia(group):
            return person("pia") + (f"\ndn: cn={group},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {group}\n"
                                    "gidNumber: 1020\nmemberUid: pia\n")
        second = self.slapd(pia("pia-second"))
        first = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))),
                      pia("pia-first"), addr=first_addr)
        self.addCleanup(first.stop)

        port = first.port   # no listener on it until first.start(): the back-end's first connection is refused
        proxy = BindProxy(second.port, self.SECOND_CONNECTION_AFTER, first.start, proxy_addr, port if localhost else 0)
        self.addCleanup(proxy.close)
        url = f"ldap://localhost:{port}" if localhost else f"ldap://127.0.0.1:{port} {proxy.url}"
        request = {"4": "pia", "8": "piapw", "50": "Newpw123", "49": "CHPW"}
        (answer,) = self.ask(types.SimpleNamespace(url=url), (request,), LDAP_SKIP_GROUPOFNAMES="1")
        logs = []
        for slapd in (first, second):
            with open(slapd.log, errors="replace") as f:
                logs.append(f.read())
        return answer, logs

    def assert_groups_of_the_server_of_the_user_bind(self, answer, logs):
        self.assertEqual((answer.get("6"), answer.get("47")), ("ACK", '"pia-second"'), answer)
        # the start of slapd checks the port with a connection without a request: count the binds
        self.assertEqual([(" BIND " in log, "PASSMOD" in log) for log in logs], [(False, False), (True, True)])

    def test_password_change_groups_of_the_server_of_the_user_bind(self):
        """A password change searches the groups on the server of the user bind, not on the first one of LDAP_HOSTS."""
        self.assert_groups_of_the_server_of_the_user_bind(*self.change_after_a_server_comes_back())

    def test_password_change_groups_of_the_address_of_the_user_bind(self):
        """LDAP_HOSTS names one host with two addresses: the group search of a password change uses the address of the
        user bind, not the first address that answers."""
        addresses = list(dict.fromkeys(a[4][0] for a in socket.getaddrinfo("localhost", None, type=socket.SOCK_STREAM)))
        if sorted(addresses) != ["127.0.0.1", "::1"] or not ipv6_available():
            self.skipTest(f"localhost is {addresses}, not 127.0.0.1 and ::1, or ::1 is not available")
        order = self.address_order(addresses)
        if order is None:
            self.skipTest(f"the back-end does not connect to both {addresses} of localhost")
        self.assert_groups_of_the_server_of_the_user_bind(*self.change_after_a_server_comes_back(*order, localhost=True))

    def address_order(self, addresses):
        """The first choice of the back-end of addresses, then the other one; None if it cannot connect to both.

        The library of the back-end selects the addresses, not the Python resolver: ldap3 asks getaddrinfo() with
        AI_ADDRCONFIG, which can drop ::1.
        """
        first = listener_address(addresses, self.localhost_client)
        other = next((a for a in addresses if a != first), None)
        return None if first is None or listener_address([other], self.localhost_client) != other else [first, other]

    def test_password_change_with_a_url_that_has_a_dn(self):
        """An LDAP_HOSTS URL with an escaped DN: the group search of a password change connects with it too."""
        slapd = self.slapd(person("pia") + f"\ndn: cn=pia-g,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: pia-g\n"
                           "gidNumber: 1020\nmemberUid: pia\n")
        request = {"4": "pia", "8": "piapw", "50": "Newpw123", "49": "CHPW"}
        (answer,) = self.ask(types.SimpleNamespace(url=slapd.url + "/" + BASE.replace(",", "%2C")), (request,),
                             LDAP_SKIP_GROUPOFNAMES="1")
        self.assertEqual((answer.get("6"), answer.get("47")), ("ACK", '"pia-g"'), answer)


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(os.path.exists(LDAPMAVIS), "the build has no ldapmavis-mt (OpenLDAP or pthreads missing)")
class LdapMt(LdapPasswordStateTests, SameServerPasswordChangeTests, LdapCompleteGroupTests, LdapPosixTests, LdapTests,
             DaemonTestCase):
    CONFIG = None
    SECOND_CONNECTION_AFTER = f"uid=pia,ou=people,{BASE}"
    TELLS_EXPIRY = False
    REFUSED_BIND_MESSAGE = "Permission denied (Invalid credentials).\n"
    LITERAL_STAR_USER = "PASS"
    NO_CHECK = (("LDAP_OPT_X_TLS_REQUIRE_CERT", "LDAP_OPT_X_TLS_NEVER"),)
    # StartTLS is mandatory by default; None keeps the LDAP_SKIP_STARTTLS=1 of start() away
    STARTTLS: ClassVar = {"LDAP_SKIP_STARTTLS": None}

    @staticmethod
    def TRUST(cafile):
        return {"LDAP_OPT_X_TLS_CACERTFILE": cafile}

    exe = LDAPMAVIS

    localhost_client = staticmethod(libldap_bind)

    def module(self, url, extra):
        return MODULE.substitute(module="external-mt", url=url, base=BASE, uid="%s", extra=extra,
                                 exec=f'{slapd_arg(self.exe)} "ldapmavis-mt"')

    def start(self, ldif="", policy="", tls="", starttls=False, **env):
        """As LdapTests.start; for a slapd without TLS the back-end gets LDAP_SKIP_STARTTLS=1, unless env sets it."""
        if not tls:
            env.setdefault("LDAP_SKIP_STARTTLS", "1")
        return super().start(ldif, policy, tls, starttls, **env)

    @unittest.skipUnless(LINUX, "prctl(PR_SET_DUMPABLE) and /proc are Linux only")
    def test_backend_core_files(self):
        """Without "coredump directory", ldapmavis-mt has a core file size limit of 0 and is not dumpable."""
        slapd = self.slapd()
        # the setenv lines replace the environment: the back-end gets the sanitizer settings here, with its own reports
        reports = os.path.dirname(self.scratch_file("reports", ""))
        self.addCleanup(lambda: self.assertFalse({p: n for p, n in detect.sanitizer_reports(reports).items() if n}))
        with known_limits(kw := {}):
            san = {k: v for k, v in sanitizer_env(reports).items() if k in ("ASAN_OPTIONS", "UBSAN_OPTIONS")}
            extra = setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1", **san})
            # the worker is not dumpable: its /proc/<pid>/fd is not readable
            d = self.start_daemon(POLICY.substitute(module=self.module(slapd.url, extra), staff=STAFF, base=BASE,
                                                    last=WIDE - 1), sockets=False, coredump=False, **kw)
        self.assertEqual(self.login(d), "PASS")
        check_backends(self, d, "ldapmavis-mt", False)

    @unittest.skipUnless(TAC_PLUS, "no tac_plus in the installation under test")
    @program("tac_plus")
    def test_legacy_password_change_with_an_expired_ldap_password(self):
        slapd = self.slapd()
        env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"}  # slapd without TLS, as in start()
        body = self.module(slapd.url, setenv(env)) + MAVIS_BACKEND
        d = self.start_daemon(body, program="tac_plus", template=config.TAC_PLUS)
        with d.connect() as c:
            self.assertEqual(c.pap("frank", "frankpw").status_name, "FAIL")
        with d.connect() as c:
            r = c.ascii_login("frank", "frankpw", data=["frankpw", "newpw", "newpw"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
        with d.connect() as c:
            session = c.session()
            r = session.dialog(session.start(user="frank", action=2),
                               {"GETDATA": ["newpw"], "GETPASS": ["nextpw", "nextpw"]})
        self.assertEqual(r.statuses, ["GETDATA", "GETPASS", "GETPASS", "PASS"], r)

    def capture_stderr(self, name):
        """The next start() runs ldapmavis-mt through a script that writes its stderr to the file name.

        MAVIS logs the stderr of the back-end to syslog only.
        """
        log = self.scratch_file(name + ".log", "")
        self.exe = self.scratch_file(name + ".sh", f'#!/bin/sh\nexec "{LDAPMAVIS}" 2>>"{log}"\n', mode=0o755)
        return log

    def assert_clear_text_warning(self, log, expected):
        with open(log, errors="replace") as f:
            text = f.read()
        (self.assertIn if expected else self.assertNotIn)(CLEAR_TEXT_WARNING, text)

    def test_krb_password_expiration_long_fraction(self):
        """All digits of a fraction count: a login in the second of the expiry passes.

        ldapmavis-mt does not tell the expiry, so only a login in that second shows the second.
        """
        first = int(time.time()) + 5
        seconds = [t for t in range(first, first + 60) if t % 3600 % 9]
        ldif = "".join(person(f"lf{i}", f"objectClass: extensibleObject\nkrbPasswordExpiration: {long_fraction(t)}\n")
                       for i, t in enumerate(seconds))
        _, d = self.start(ldif=ldif, access=ACCESS + "\n" + krb_schema())
        results = []
        for i, t in enumerate(seconds):
            if time.time() >= t + 0.5 or "PASS" in results:
                continue
            # time(NULL) of glibc can lag some milliseconds behind time.time()
            while time.time() < t + 0.05:
                time.sleep(max(0.0, t + 0.05 - time.time()))
            with d.connect() as c:
                results.append(c.pap(f"lf{i}", f"lf{i}pw").status_name)
        # one second early, the expiry fails each login from the start of its second; a slow login also fails
        self.assertIn("PASS", results)

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_offered(self):
        """ldap:// to a server that offers StartTLS: StartTLS before all binds, a failure is a backend error.

        LDAP_SKIP_STARTTLS=1 sends the binds in clear text.
        """
        ca = self.ca()
        refuse_clear = self.ldaps(ca, "security simple_bind=1\n")
        with self.subTest("CA not trusted"):
            slapd, d = self.start(tls=refuse_clear, starttls=True)
            self.assert_login(d, "FAIL")
            self.assertEqual(slapd.binds(), [])
        with self.subTest("CA trusted"):
            log = self.capture_stderr("trusted")
            slapd, d = self.start(tls=refuse_clear, starttls=True, LDAP_OPT_X_TLS_CACERTFILE=ca.cert)
            self.assert_login(d, "PASS")
            self.assertTrue(slapd.binds())
            self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])
            self.assert_clear_text_warning(log, False)
        with self.subTest("LDAP_SKIP_STARTTLS"):
            log = self.capture_stderr("skip")
            slapd, d = self.start(tls=self.ldaps(ca), starttls=True, LDAP_SKIP_STARTTLS="1")
            self.assert_login(d, "PASS")
            self.assertIn((READER, False), slapd.binds())
            self.assert_clear_text_warning(log, True)

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_unsupported(self):
        """A server that refuses StartTLS: a backend error, no bind; the back-end does not read the root DSE."""
        log = self.capture_stderr("unsupported")
        slapd, proxy, d = self.start_starttls_proxy(self.ca(), unsupported=True)
        self.assert_login(d, "FAIL")
        self.assert_starttls_first(proxy)
        self.assertNotIn(0x63, [op for ops in proxy.ops for op in ops])
        self.assertEqual(slapd.binds(), [])
        self.assert_clear_text_warning(log, False)
        self.assert_refusal_logged(log)

    def test_starttls_refused(self):
        """A refused StartTLS (as AD without a certificate): a backend error, also if the root DSE offers StartTLS."""
        for offer in (False, True):
            with self.subTest(offer=offer):
                log = self.capture_stderr(f"refused-{offer}")
                peer = AdPeer(offer=offer)
                peer.down = False
                self.addCleanup(peer.stop)
                extra = setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw"})
                d = self.start_daemon(POLICY.substitute(module=self.module(peer.url, extra), staff=STAFF, base=BASE,
                                                        last=WIDE - 1))
                self.assert_login(d, "FAIL")
                # StartTLS first; no root DSE and no bind
                self.assertEqual(peer.ops[0], 0x77)
                self.assertNotIn(0x63, peer.ops)
                self.assertNotIn(0x60, peer.ops)
                with open(log, errors="replace") as f:
                    self.assertIn("StartTLS: Server is unavailable: Error initializing SSL/TLS", f.read())
                self.assert_clear_text_warning(log, False)

    def assert_refusal_logged(self, log):
        with open(log, errors="replace") as f:
            self.assertIn("StartTLS: Protocol error: unsupported extended operation", f.read())

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_ldaps_root_dse_after_bind(self):
        """ldaps:// to a server that refuses the root DSE before a bind: TLS is in place, so the bind follows."""
        ca = self.ca()
        _, d = self.start(tls=self.ldaps(ca, "require authc\n"), LDAP_OPT_X_TLS_CACERTFILE=ca.cert)
        self.assert_login(d, "PASS")

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_without_root_dse(self):
        """StartTLS also when the server refuses the root DSE before a bind: the back-end does not read it first."""
        ca = self.ca()
        slapd, d = self.start(tls=self.ldaps(ca, "require authc\nsecurity simple_bind=1\n"), starttls=True,
                              LDAP_OPT_X_TLS_CACERTFILE=ca.cert)
        self.assert_login(d, "PASS")
        self.assertTrue(slapd.binds())
        self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_lost_tls_connection(self):
        """The server closes the TLS connection before the bind of the user: that bind does not go in clear text."""
        ca = self.ca()
        peer = DropPeer(ca)
        self.addCleanup(peer.stop)
        module = self.module(peer.url, setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", **self.TRUST(ca.cert)}))
        d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1))
        self.assertEqual(self.login(d), "FAIL")
        # the first bind of LDAP_USER is the one at the start of ldapmavis-mt
        self.assertEqual(peer.binds, [(READER, "readerpw", True)] * 2)

    def test_failed_service_bind(self):
        """A failed bind of LDAP_USER is a backend error, also in the request that reads the root DSE first.

        The peer is down at the start, so the first request after it reads the root DSE. The peer allows
        anonymous searches and finds alice. The test speaks the external-mt protocol to ldapmavis-mt itself.
        """
        peer = AdPeer()
        self.addCleanup(peer.stop)
        env = {**backend_env(), "LDAP_HOSTS": peer.url, "LDAP_BASE": BASE, "LDAP_USER": READER,
               "LDAP_PASSWD": "wrong", "LDAP_SKIP_STARTTLS": "1"}
        with subprocess.Popen([LDAPMAVIS], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              env=env) as p:
            watchdog = threading.Timer(60, p.kill)
            watchdog.start()
            try:
                for down in (True, False, False):
                    peer.down = down
                    body = b"4 alice\n8 alicepw\n21 serial\n49 AUTH\n\n"
                    p.stdin.write(struct.pack("!III", 0x4d610001, len(body), 0) + body)
                    p.stdin.flush()
                    header = p.stdout.read(12)
                    self.assertEqual(len(header), 12, "no reply, the backend exited")
                    reply = p.stdout.read(struct.unpack("!III", header)[1])
                    self.assertRegex(reply, rb"(?m)^6 ERR$", f"down={down}")
            finally:
                watchdog.cancel()
                p.kill()

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_url_list(self):
        """LDAP_HOSTS with ldaps:// and ldap://: the URL that answers decides if StartTLS runs."""
        ca = self.ca()
        closed = free_port("127.0.0.1")
        for scheme, starttls in (("ldaps", True), ("ldap", False)):
            with self.subTest(first=scheme):
                slapd = self.slapd(tls=self.ldaps(ca, "security simple_bind=1\n"), starttls=starttls)
                module = self.module(f"{scheme}://127.0.0.1:{closed} {slapd.url}", setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", **self.TRUST(ca.cert)}))
                d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1))
                self.assert_login(d, "PASS")
                self.assertTrue(slapd.binds())
                self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_clear_text_warning(self):
        """LDAP_SKIP_STARTTLS=1 binds in clear text and gives a warning on stderr before the bind; ldaps:// gives none."""
        log = self.capture_stderr("ldap")
        slapd, d = self.start(LDAP_SKIP_STARTTLS="1")
        self.assert_login(d, "PASS")
        self.assertIn((READER, False), slapd.binds())
        self.assert_clear_text_warning(log, True)
        ca = self.ca()
        log = self.capture_stderr("ldaps")
        _, d = self.start(tls=self.ldaps(ca), LDAP_OPT_X_TLS_CACERTFILE=ca.cert)
        self.assert_login(d, "PASS")
        self.assert_clear_text_warning(log, False)
        # LDAP_SKIP_STARTTLS=1 does not change ldaps://
        log = self.capture_stderr("ldaps-skip")
        slapd, d = self.start(tls=self.ldaps(ca), LDAP_OPT_X_TLS_CACERTFILE=ca.cert, LDAP_SKIP_STARTTLS="1")
        self.assert_login(d, "PASS")
        self.assertTrue(slapd.binds())
        self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])
        self.assert_clear_text_warning(log, False)

    @unittest.skipUnless(LINUX, "the open files of the back-end are found through /proc")
    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_failed_starttls_closes_the_connection(self):
        """slapd closes the connection after the failed handshake; the back-end must close its socket too."""
        ca = self.ca()
        _, d = self.start(tls=self.ldaps(ca), starttls=True)
        self.assertEqual(self.login(d), "FAIL")
        before = backend_fds(d, "ldapmavis-mt")
        for _ in range(10):
            self.assertEqual(self.login(d), "FAIL")
        self.assertEqual(backend_fds(d, "ldapmavis-mt"), before)

    @unittest.skipUnless(LINUX, "the environment of the back-end is read through /proc")
    def test_backend_gets_the_sanitizer_options(self):
        """The setenv lines of start() replace the environment of ldapmavis-mt: it still gets the sanitizer options,
        and writes its reports into the scratch directory of the daemon, where the crash detectors read them."""
        _, d = self.start()
        self.assertEqual(self.login(d), "PASS")
        with open(f"/proc/{backend_pid(d, 'ldapmavis-mt')}/environ", "rb") as f:
            env = dict(v.split(b"=", 1) for v in f.read().split(b"\0") if v)
        expected = sanitizer_env(d.tmp)
        for name in ("ASAN_OPTIONS", "UBSAN_OPTIONS"):
            self.assertEqual(env.get(name.encode(), b"").decode(), expected[name])

    @unittest.skipUnless(LINUX, "the environment of the back-end is read through /proc")
    def test_backend_sanitizer_options_with_a_dollar_and_of_the_test(self):
        """An inherited sanitizer option with a "$" reaches ldapmavis-mt as it is, and a setenv line of the test wins."""
        inherited = ":".join(filter(None, (os.environ.get("ASAN_OPTIONS"), "strip_path_prefix=/a$b/")))
        with unittest.mock.patch.dict(os.environ, ASAN_OPTIONS=inherited):
            _, d = self.start(UBSAN_OPTIONS="print_stacktrace=1")
            expected = sanitizer_env(d.tmp)["ASAN_OPTIONS"]
        self.assertEqual(self.login(d), "PASS")
        with open(f"/proc/{backend_pid(d, 'ldapmavis-mt')}/environ", "rb") as f:
            env = dict(v.decode().split("=", 1) for v in f.read().split(b"\0") if v)
        self.assertIn("strip_path_prefix=/a$b/", env["ASAN_OPTIONS"])
        self.assertEqual(env["ASAN_OPTIONS"], expected)
        self.assertEqual(env["UBSAN_OPTIONS"], "print_stacktrace=1")

    def test_group_search_timeout(self):
        """A group search that times out (LDAP_TIMEOUT) is a backend error, not an answer without that group.

        The direct groups are late-slow and late-direct, late-direct is in
        late-parent, late-parent in l3. The proxy does not give the answer
        for late-slow to the back-end.
        """
        def group(name, extra=""):
            return (f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: groupOfNames\nobjectClass: extensibleObject\n"
                    f"cn: {name}\nmember: cn=nobody,{BASE}\n{extra}")
        memberof = (person("late", f"objectClass: extensibleObject\nmemberOf: cn=late-slow,ou=groups,{BASE}\n"
                                   f"memberOf: cn=late-direct,ou=groups,{BASE}\n")
                    + group("late-slow") + group("late-direct", f"memberOf: cn=late-parent,ou=groups,{BASE}\n")
                    + group("late-parent", f"memberOf: cn=l3,ou=groups,{BASE}\n") + group("l3"))
        member = (person("late") + group("late-slow", f"member: uid=late,ou=people,{BASE}\n")
                  + group("late-direct", f"member: uid=late,ou=people,{BASE}\n")
                  + group("late-parent", f"member: cn=late-direct,ou=groups,{BASE}\n")
                  + group("l3", f"member: cn=late-parent,ou=groups,{BASE}\n"))
        for walk, ldif in (("memberOf", memberof), ("groupOfNames", member)):
            with self.subTest(walk=walk):
                slapd = self.slapd(ldif)
                proxy = HoldingProxy(slapd.port, f"cn=late-slow,ou=groups,{BASE}")
                self.addCleanup(proxy.close)
                module = self.module(proxy.url, setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw",
                                                        "LDAP_TIMEOUT": "1", "LDAP_SKIP_STARTTLS": "1"}))
                d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1))
                with d.connect(timeout=30.0) as c:
                    r = c.ascii_login("late", "latepw")
                self.assertEqual(r.status_name, "FAIL", r)
                self.assertTrue(proxy.abandoned.wait(10), "the walk did not abandon the search for late-slow")
                with d.connect() as c:
                    self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")

    def ask(self, slapd, requests, url=None, stderr=subprocess.DEVNULL, stack=None, **more):
        """The answers of ldapmavis-mt (external-mt protocol) to requests, each a dict of attribute number and value;
        url: instead of slapd; stderr: of the back-end; stack: the stack limit of the back-end; more: environment (None:
        not set). The peers have no TLS: LDAP_SKIP_STARTTLS=1."""
        env = {**backend_env(), "LDAP_HOSTS": url or slapd.url, "LDAP_BASE": BASE, "LDAP_USER": READER,
               "LDAP_PASSWD": "readerpw", "LDAP_FILTER": "(&(objectClass=inetOrgPerson)(uid=%s))",
               "LDAP_SKIP_STARTTLS": "1", **more}
        env = {k: v for k, v in env.items() if v is not None}
        answers = []
        argv = [LDAPMAVIS]
        if stack:
            hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
            soft = stack if hard == resource.RLIM_INFINITY else min(stack, hard)
            argv = ["/bin/sh", "-c", f'ulimit -S -s {soft // 1024} && exec "$0"', LDAPMAVIS]
        with subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr, env=env) as p:
            watchdog = threading.Timer(60, p.kill)
            watchdog.start()
            try:
                for request in requests:
                    body = "".join(f"{k} {v}\n" for k, v in {**request, "21": "serial"}.items()).encode() + b"\n"
                    p.stdin.write(struct.pack("!III", 0x4d610001, len(body), 0) + body)
                    p.stdin.flush()
                    header = p.stdout.read(12)
                    self.assertEqual(len(header), 12, "no reply, the backend exited")
                    reply = p.stdout.read(struct.unpack("!III", header)[1]).decode()
                    answers.append(dict(line.split(" ", 1) for line in reply.splitlines() if " " in line))
            finally:
                watchdog.cancel()
                p.kill()
        return answers

    def assert_walk_error(self, ldif, user, fault):
        """Check the answer of ldapmavis-mt to an AUTH of user, through a proxy that holds the answer for late-slow, so
        that search times out (LDAP_TIMEOUT): ERROR, no group in the answer, and the search for late-slow abandoned.
        fault: the stderr text of the fault of the user, which the walk must read before the time-out."""
        slapd = self.slapd(ldif)
        proxy = HoldingProxy(slapd.port, f"cn=late-slow,ou=groups,{BASE}")
        self.addCleanup(proxy.close)
        log = self.scratch_file("stderr.log", "")
        with open(log, "w") as stderr:
            (answer,) = self.ask(None, ({"4": user, "8": user + "pw", "49": "AUTH"},), url=proxy.url, stderr=stderr,
                                 LDAP_TIMEOUT="1", LDAP_SIZELIMIT="2")
        self.assertEqual((answer.get("6"), answer.get("1"), answer.get("47")), ("ERR", None, None), answer)
        self.assertTrue(proxy.abandoned.wait(10), "the walk did not abandon the search for late-slow")
        with open(log) as f:
            text = f.read()
        self.assertRegex(text, rf"(?s)group search: {fault}\n.*group search: Timed out\n")

    def test_memberof_walk_error_after_a_missing_group(self):
        """The memberOf walk: a memberOf value of a group that the server does not have does not hide a time-out of
        the search for the next group, which is in flight at the same time."""
        ldif = (person("late", f"objectClass: extensibleObject\nmemberOf: cn=gone,ou=groups,{BASE}\n"
                               f"memberOf: cn=late-slow,ou=groups,{BASE}\n")
                + f"\ndn: cn=late-slow,ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: late-slow\n"
                  f"member: uid=late,ou=people,{BASE}\n")
        self.assert_walk_error(ldif, "late", "No such object")

    def test_groupofnames_walk_error_after_a_size_limit(self):
        """The groupOfNames walk: a search at the size limit (LDAP_SIZELIMIT=2, three parents of lim-wide) does not
        hide a time-out of the search for the parents of late-slow, which is in flight at the same time."""
        def group(name, member):
            return f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: {name}\nmember: {member}\n"
        # lim-wide before late-slow: the walk reads the results in the order of the entries
        ldif = (person("lim") + group("lim-wide", f"uid=lim,ou=people,{BASE}")
                + group("late-slow", f"uid=lim,ou=people,{BASE}")
                + "".join(group(f"lim-p{i}", f"cn=lim-wide,ou=groups,{BASE}") for i in range(3)))
        self.assert_walk_error(ldif, "lim", "Size limit exceeded")

    def test_ad_must_change_without_a_group_search(self):
        """AD: a correct password that must change (bind error data 773) gives ACK with PASSWORD_MUSTCHANGE for a
        caller that can change passwords, also when no group search follows (AD skips the groupOfNames walk)."""
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        answers = self.ask(None, ({"4": "alice", "8": "mustchange", "42": ":chpw:", "49": "AUTH"},), url=peer.url,
                           LDAP_FILTER=None)
        self.assertEqual((answers[0].get("6"), answers[0].get("53")), ("ACK", "1"), answers)

    def test_group_error_answer_without_group_data(self):
        """An ERROR answer after a failed group search or a failed bind as LDAP_USER: no GIDS or MEMBEROF of the request,
        and no group name that the list cannot carry, which would make the answer a FAIL. A FAIL after a size limit of
        the memberUid search, also of both searches: no name of the primary group, and GIDS from the lookup (the primary
        gid). A size limit of the primary gid search does not hide an error of the memberUid search: ERROR."""
        def entry(*attributes):
            return ber(0x64, ber(0x04, b"uid=alice,cn=users," + BASE.encode()),
                       ber(0x30, *(ber(0x30, ber(0x04, name), ber(0x31, ber(0x04, value))) for name, value in
                                   ((b"sAMAccountName", b"alice"), (b"uid", b"alice")) + attributes)))
        ops = ber(0x64, ber(0x04, b"cn=ops,cn=users," + BASE.encode()),
                  ber(0x30, ber(0x30, ber(0x04, b"cn"), ber(0x31, ber(0x04, b"ops")))))
        memberof = '"cn=old,cn=users,dc=example,dc=com"'
        for case, attributes, answers, reader_binds, result, gids, kept in (
                ("memberUid search busy", (), {b"memberUid": ((), b"\x33")}, None, "ERR", None, None),
                ("bind as LDAP_USER busy", ((b"tacacsMember", b"two\nlines"),), {}, 2, "ERR", None, None),
                ("memberUid search at a size limit", ((b"gidNumber", b"1000"),),
                 {b"gidNumber": ((ops,), b"\0"), b"memberUid": ((), b"\x04")}, None, "NAK", "1000", memberof),
                ("primary gid search at a size limit, memberUid search busy", ((b"gidNumber", b"1000"),),
                 {b"gidNumber": ((ops,), b"\x04"), b"memberUid": ((), b"\x33")}, None, "ERR", None, None),
                ("both posixGroup searches at a size limit", ((b"gidNumber", b"1000"),),
                 {b"gidNumber": ((ops,), b"\x04"), b"memberUid": ((), b"\x04")}, None, "NAK", "1000", memberof)):
            with self.subTest(case=case):
                peer = AdPeer()
                self.addCleanup(peer.stop)
                peer.down = False
                peer.ALICE = entry(*attributes)
                peer.answers = answers
                peer.reader_binds = reader_binds
                request = {"4": "alice", "8": "alicepw", "49": "AUTH", "24": "999", "1": memberof}
                (answer,) = self.ask(None, (request,), url=peer.url, LDAP_FILTER=None, LDAP_SKIP_POSIXGROUP="0",
                                     LDAP_TACMEMBER="tacacsMember")
                self.assertEqual((answer.get("6"), answer.get("24"), answer.get("47"), answer.get("1")),
                                 (result, gids, None, kept), answer)

    def test_ad_password_change_keeps_the_groups_with_a_result_in_the_request(self):
        """AD: a password change after "must change" with RESULT ERR in the request (from a module before): the groups
        stay in the answer. Only an error of this back-end removes them."""
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        peer.ALICE = ber(0x64, ber(0x04, b"cn=alice,cn=users," + BASE.encode()),
                         ber(0x30, *(ber(0x30, ber(0x04, name), ber(0x31, ber(0x04, value)))
                                     for name, value in ((b"sAMAccountName", b"alice"), (b"tacacsMember", b"ops")))))
        request = {"4": "alice", "8": "mustchange", "50": "Newpass1", "42": ":chpw:", "49": "CHPW", "6": "ERR"}
        (answer,) = self.ask(None, (request,), url=peer.url, LDAP_FILTER=None, LDAP_TACMEMBER="tacacsMember")
        self.assertEqual((answer.get("6"), answer.get("47")), ("ACK", '"ops"'), answer)

    def test_ad_password_change_utf16(self):
        """AD: unicodePwd is the quoted password in UTF-16LE, with a surrogate pair above U+FFFF. A new password that
        is not valid UTF-8 (RFC 3629) gets FAIL, and no modify goes to the DC."""
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        log = self.capture_stderr("ad-utf16")
        env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"}
        module = self.module(peer.url, setenv(env)).replace("(uid=%s)", "(sAMAccountName=%s)")
        d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1))
        new = "Neu-\u00e4\u20ac\U0001f600"
        with self.subTest(case="valid"):
            with d.connect() as c:
                r = c.ascii_login("alice", "", data=["alicepw", new, new])
            self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
            (modify,) = peer.modifies
            for password in ("alicepw", new):
                self.assertIn(ber(0x04, f'"{password}"'.encode("utf-16-le")), modify)
        for case, password in (("byte 0xFF", b"\xffabc"), ("surrogate U+D800", b"abc\xed\xa0\x80"),
                               ("above U+10FFFF", b"abc\xf4\x90\x80\x80"),
                               ("3 bytes of a 4-byte sequence", b"abc\xf0\x9f\x98"),
                               ("4-byte sequence cut at the end", b"abc\xf0"), ("overlong", b"abc\xc0\xaf"),
                               ("continuation byte without a lead byte", b"abc\x80")):
            with self.subTest(case=case):
                peer.modifies.clear()
                with d.connect() as c:
                    r = c.ascii_login("alice", "", data=["alicepw", password, password])
                self.assertEqual((r.statuses[-1], r.server_msg), ("FAIL", "The password is not valid UTF-8.\n"), r)
                self.assertEqual(peer.modifies, [])
        with open(log, errors="replace") as f:
            self.assertNotIn("ERROR: AddressSanitizer", f.read())

    def test_large_values_of_the_request_and_the_directory(self):
        """A user name of the request and a gidNumber of the directory of several MB: no stack buffer of the worker
        thread holds the search filter with the value. The searches find the entries only with the whole value."""
        name, gid = "u" * LARGE, "1" * LARGE
        ldif = (f"\ndn: cn=long,ou=people,{BASE}\nobjectClass: inetOrgPerson\nuid: {name}\ncn: long\nsn: long\n"
                "userPassword: longpw\n"
                + person("gina", f"objectClass: posixAccount\nuidNumber: 2003\ngidNumber: {gid}\nhomeDirectory: /g\n")
                + f"\ndn: cn=wide,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: wide\ngidNumber: {gid}\n")
        # the default database size of slapd (10 MB) and its limit of a request (4 MB) are too small
        slapd = self.slapd(ldif, access=f"{ACCESS}\nsockbuf_max_incoming_auth {4 * LARGE}",
                           database=f"maxsize {16 * LARGE}")
        with self.subTest(case="user name"):
            (answer,) = self.ask(slapd, ({"4": name, "8": "longpw", "49": "AUTH"},), stack=STACK)
            self.assertEqual(answer.get("6"), "ACK")
        with self.subTest(case="gidNumber"):
            (answer,) = self.ask(slapd, ({"4": "gina", "8": "ginapw", "49": "AUTH"},), stack=STACK)
            self.assertEqual((answer.get("6"), answer.get("10") == gid, answer.get("47")), ("ACK", True, '"wide"'))

    def test_large_dn_in_the_groupofnames_walk(self):
        """A user DN of several MB: no stack buffer of the worker thread holds the filter of the groupOfNames walk."""
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        dn = b"cn=" + b"a" * LARGE + b",cn=users," + BASE.encode()
        peer.ALICE = ber(0x64, ber(0x04, dn), ber(0x30, ber(0x30, ber(0x04, b"sAMAccountName"),
                                                           ber(0x31, ber(0x04, b"alice")))))
        (answer,) = self.ask(None, ({"4": "alice", "8": "alicepw", "49": "AUTH"},), url=peer.url, stack=STACK,
                             LDAP_FILTER=None, LDAP_SKIP_GROUPOFNAMES="0")
        self.assertEqual((answer.get("6"), any(dn in f for f in peer.filters)), ("ACK", True))

    def test_large_diagnostic_message(self):
        """A diagnostic message of several MB in the result of the user bind, also with an AD data code of that size:
        no stack buffer of the worker thread holds the message or the code."""
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        # the code starts with 775, a known code: only the whole code counts
        code = f"80090308: LdapErr: comment: AcceptSecurityContext error, data 775{'7' * LARGE}, v4563"
        for case, diag in (("text", "x" * LARGE), ("AD data code", code)):
            with self.subTest(case=case):
                peer.bind_errors = {b"wrong": diag.encode()}
                (answer,) = self.ask(None, ({"4": "alice", "8": "wrong", "49": "AUTH"},), url=peer.url, stack=STACK,
                                     LDAP_FILTER=None)
                response = f"Permission denied (Invalid credentials: {diag})."
                self.assertEqual((answer.get("6"), answer.get("32") == response), ("NAK", True))

    def test_ad_password_change_with_large_passwords(self):
        """AD: an old or a new password of several MB: no stack buffer of the worker thread holds the quoted
        password."""
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        large = "p" * LARGE
        peer.passwords.add(large.encode())
        for case, old, new in (("old", large, "Newpass1"), ("new", "alicepw", large)):
            with self.subTest(case=case):
                peer.modifies.clear()
                (answer,) = self.ask(None, ({"4": "alice", "8": old, "50": new, "49": "CHPW"},), url=peer.url,
                                     stack=STACK, LDAP_FILTER=None)
                self.assertEqual(answer.get("6"), "ACK")
                (modify,) = peer.modifies
                # the delete of the old password (operation 1), then the add of the new one (operation 0)
                parts = (b"\x0a\x01\x01", ber(0x04, f'"{old}"'.encode("utf-16-le")), b"\x0a\x01\x00",
                         ber(0x04, f'"{new}"'.encode("utf-16-le")))
                offsets = [modify.find(part) for part in parts]
                self.assertTrue(-1 < offsets[0] < offsets[1] < offsets[2] < offsets[3], offsets)

    def test_refused_password_change_is_final(self):
        """A password change with a wrong old password: NAK and MAVIS_FINAL, so no next module gets the request."""
        slapd = self.slapd()
        env = {**backend_env(), "LDAP_HOSTS": slapd.url, "LDAP_BASE": BASE, "LDAP_USER": READER,
               "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"}
        with subprocess.Popen([LDAPMAVIS], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              env=env) as p:
            watchdog = threading.Timer(60, p.kill)
            watchdog.start()
            try:
                body = b"4 alice\n8 wrong\n50 newpw\n21 serial\n49 CHPW\n\n"
                p.stdin.write(struct.pack("!III", 0x4d610001, len(body), 0) + body)
                p.stdin.flush()
                header = p.stdout.read(12)
                self.assertEqual(len(header), 12, "no reply, the backend exited")
                _, size, result = struct.unpack("!III", header)
                reply = p.stdout.read(size)
                self.assertRegex(reply, rb"(?m)^6 NAK$")
                self.assertEqual(result, 0, reply)  # MAVIS_FINAL
            finally:
                watchdog.cancel()
                p.kill()

    def leak_checked_backend(self):
        """The next start() runs ldapmavis-mt through a script; with ASan, the back-end runs with LeakSanitizer.

        Start the daemon with settings="retire limit = 1\n" and check=False: a worker retires after one
        connection and closes the pipes, and its back-end exits on EOF (the script ignores the SIGTERM of
        the worker for it). Returns the stderr log and leaks(): it waits until each back-end has exited and
        returns the LeakSanitizer reports, one block for each leak.
        """
        # absolute: the script changes to the directory before it opens the log
        log = os.path.abspath(self.scratch_file("stderr.log", ""))
        workdir = os.path.dirname(log)
        # the back-end gets only the setenv variables: the sanitizer options of the harness (symbolizer) come here
        # fast_unwind_on_malloc=0: the stack of a malloc() in libpcre2 or libldap then shows its caller. The start of the
        # back-end then takes about 2 s of CPU time: connect with cpu_bound_connection()
        # a relative log_path keeps the scratch path outside the ASan option parser
        options = sanitizer_env()["ASAN_OPTIONS"] + ":detect_leaks=1:leak_check_at_exit=1:exitcode=1:abort_on_error=0"
        options += ":fast_unwind_on_malloc=0"
        self.exe = self.scratch_file("ldapmavis-mt.sh", f"""#!/bin/sh
trap '' TERM
cd {shlex.quote(workdir)} || exit 1
: >started.$$
ASAN_OPTIONS={shlex.quote(options)}:log_path=lsan.$$ {shlex.quote(LDAPMAVIS)} 2>>{shlex.quote(log)}
echo $? >status.$$ && mv status.$$ exited.$$
""", mode=0o755)

        def exited():
            pids = [p.rsplit(".", 1)[1] for p in glob.glob(os.path.join(glob.escape(workdir), "started.*"))]
            return pids and all(os.path.exists(os.path.join(workdir, "exited." + p)) for p in pids)

        def leaks():
            deadline = time.monotonic() + 20
            while not exited() and time.monotonic() < deadline:
                select.select([], [], [], 0.1)
            self.assertTrue(exited(), "a back-end did not exit after its worker retired")
            text = ""
            for pid in [p.rsplit(".", 1)[1] for p in glob.glob(os.path.join(glob.escape(workdir), "started.*"))]:
                own = ""
                # log_path=lsan.<script pid>: ASan adds the pid of the back-end
                for name in glob.glob(os.path.join(glob.escape(workdir), f"lsan.{pid}.*")):
                    with open(name, errors="replace") as f:
                        own += f.read()
                with open(os.path.join(workdir, "exited." + pid)) as f:
                    status = f.read().strip()
                # 255: exit(-1) at EOF; 1: the ASan exit code after a leak report; else a crash can hide reports
                self.assertIn(status, ("255", "1") if "ERROR: LeakSanitizer" in own else ("255",), own)
                text += own
            if "address" not in sanitizers("ldapmavis-mt"):
                return []
            self.assertNotIn("LeakSanitizer has encountered a fatal error", text)
            self.assertNotIn("ERROR: AddressSanitizer", text)
            reports = [b for b in text.split("\n\n") if " leak of " in b]
            # a report without file names would let a leak through the filters of the tests
            self.assertEqual([b for b in reports if "ldapmavis-mt.c:" not in b], [])
            return reports

        return log, leaks

    def test_memberof_regex_match_error(self):
        """A PCRE2 error of LDAP_MEMBEROF_REGEX skips the group; dnhash_match() must free its match data.

        (*LIMIT_MATCH=1) makes pcre2_match() fail with PCRE2_ERROR_MATCHLIMIT (-47).
        """
        log, leaks = self.leak_checked_backend()
        # check=False: the worker retires on purpose
        _, d = self.start(settings="retire limit = 1\n", check=False,
                          LDAP_MEMBEROF_REGEX="(*LIMIT_MATCH=1)^cn=([^,]+),.*")
        with cpu_bound_connection(d) as c:
            r = c.ascii_login("alice", "alicepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", ""), r)
        reports = leaks()
        with open(log, errors="replace") as f:
            text = f.read()
        self.assertIn(match_error("LDAP_MEMBEROF_REGEX", NETADMINS), text)
        # the walk stops at the skipped group
        self.assertNotIn(STAFF, text)
        self.assertEqual([b for b in reports if "pcre2_match_data_create" in b and "dnhash_match" in b], [])

    def test_attribute_names_freed(self):
        """Each loop over the attributes of an entry frees the attribute names: root DSE, user, posixGroup.

        ivan is a posixAccount in ou=people, and the posixGroup ops has the gidNumber of ivan and ivan as
        memberUid. The banner shows that the posixGroup lookup found ops. The login must leave no leak.
        """
        _, leaks = self.leak_checked_backend()
        # check=False: the worker retires on purpose
        _, d = self.start(POSIX_LDIF, settings="retire limit = 1\n", check=False, LDAP_TACMEMBER_MAP_OU="1")
        with cpu_bound_connection(d) as c:
            r = c.ascii_login("ivan", "ivanpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)
        # function:line in ldapmavis-mt.c of each leak, else the whole report
        found = [(m and ":".join(m.groups())) or b
                 for b in leaks() for m in [re.search(r" in (\w+) .*ldapmavis-mt\.c:(\d+)", b)]]
        self.assertEqual(found, [])

    def test_memberof_filter_match_error(self):
        """A PCRE2 error of LDAP_MEMBEROF_FILTER skips the group, and stderr names the group and the error."""
        log = self.capture_stderr("ldap")
        _, d = self.start(LDAP_MEMBEROF_FILTER="(*LIMIT_MATCH=1)^cn=([^,]+),.*")
        with d.connect() as c:
            r = c.ascii_login("alice", "alicepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", ""), r)
        with open(log, errors="replace") as f:
            text = f.read()
        self.assertIn(match_error("LDAP_MEMBEROF_FILTER", NETADMINS), text)
        # the walk stops at the skipped group
        self.assertNotIn(STAFF, text)

    def test_memberof_regex_unset_group(self):
        """A match of LDAP_MEMBEROF_REGEX that leaves group 1 unset gives an empty name, not an offset of PCRE2_UNSET.

        netadmins matches the first alternative, which has no group; UBSan reports the old pointer overflow.
        """
        log = self.capture_stderr("ldap")
        _, d = self.start(LDAP_MEMBEROF_REGEX="^(?:cn=netadmins|cn=([^,]+)),.*")
        with d.connect() as c:
            r = c.ascii_login("alice", "alicepw")
        # the walk goes on from netadmins to staff; netadmins has an empty name, so "netadmins in staff" does not apply
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "staff\n"), r)
        with open(log, errors="replace") as f:
            self.assertNotIn("runtime error", f.read())

    def test_request_without_a_user_name(self):
        """No or an empty user name: FAIL, and the backend answers the next request.

        tac_plus-ng sends no such request (see test_empty_user_name), so the
        test speaks the external-mt protocol to ldapmavis-mt itself.
        """
        slapd = self.slapd()
        env = {**backend_env(), "LDAP_HOSTS": slapd.url, "LDAP_BASE": BASE, "LDAP_USER": READER,
               "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"}
        with subprocess.Popen([LDAPMAVIS], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              env=env) as p:
            watchdog = threading.Timer(60, p.kill)
            watchdog.start()
            try:
                for user, result in ((None, b"NAK"), (b"", b"NAK"), (b"alice", b"ACK")):
                    body = (b"" if user is None else b"4 " + user + b"\n") + b"8 alicepw\n21 serial\n49 AUTH\n\n"
                    p.stdin.write(struct.pack("!III", 0x4d610001, len(body), 0) + body)
                    p.stdin.flush()
                    header = p.stdout.read(12)
                    self.assertEqual(len(header), 12, f"no reply for user {user!r}, the backend exited")
                    reply = p.stdout.read(struct.unpack("!III", header)[1])
                    self.assertRegex(reply, rb"(?m)^6 " + result + rb"$", user)
            finally:
                watchdog.cancel()
                p.kill()

    def test_wide_memberof_tree(self):
        """memberOf: the direct group of the user has WIDE parents, and only the last parent is in cn=wide-<last>."""
        last = f"cn=wide-{WIDE - 1},ou=groups,{BASE}"
        ldif = person("mowide", f"objectClass: extensibleObject\nmemberOf: cn=mo-direct,ou=groups,{BASE}\n")
        ldif += f"\ndn: cn=mo-direct,ou=groups,{BASE}\nobjectClass: groupOfNames\nobjectClass: extensibleObject\n"
        ldif += f"cn: mo-direct\nmember: cn=nobody,{BASE}\n"
        ldif += "".join(f"memberOf: cn=mo-{i},ou=groups,{BASE}\n" for i in range(WIDE))
        for i in range(WIDE):
            ldif += f"\ndn: cn=mo-{i},ou=groups,{BASE}\nobjectClass: groupOfNames\nobjectClass: extensibleObject\n"
            ldif += f"cn: mo-{i}\nmember: cn=nobody,{BASE}\n" + (f"memberOf: {last}\n" if i == WIDE - 1 else "")
        # a memberOf value of a group that the server does not have fails the answer
        ldif += f"\ndn: {last}\nobjectClass: groupOfNames\ncn: wide-{WIDE - 1}\nmember: cn=nobody,{BASE}\n"
        _, d = self.start(ldif=ldif)
        with d.connect(timeout=30.0) as c:
            r = c.ascii_login("mowide", "mowidepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "wide\n"), r)


    def test_memberof_depth_order(self):
        """Depth 10, direct groups ord-a and ord-b: ord-a reaches ord-b at level 10, ord-b is in l3.

        l3 is two levels from the direct group ord-b, so both orders of the
        memberOf values must give l3.
        """
        chain = ["ord-a"] + [f"ord-{i}" for i in range(1, 9)] + ["ord-b", "l3"]
        ldif = ""
        for name, parent in zip(chain, chain[1:] + [None]):
            ldif += f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: groupOfNames\nobjectClass: extensibleObject\n"
            ldif += f"cn: {name}\nmember: cn=nobody,{BASE}\n"
            ldif += f"memberOf: cn={parent},ou=groups,{BASE}\n" if parent else ""
        for user, first, second in (("ordab", "ord-a", "ord-b"), ("ordba", "ord-b", "ord-a")):
            ldif += person(user, f"objectClass: extensibleObject\nmemberOf: cn={first},ou=groups,{BASE}\n"
                                 f"memberOf: cn={second},ou=groups,{BASE}\n")
        _, d = self.start(ldif=ldif, LDAP_NESTED_GROUP_DEPTH="10")
        for user in ("ordab", "ordba"):
            with self.subTest(user=user), d.connect() as c:
                r = c.ascii_login(user, user + "pw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", "l3\n"), r)

    def test_ad_filter_after_a_failed_start(self):
        """The server is down at the start: the AD default filter comes with the first root DSE, LDAP_FILTER stays."""
        for env, status in (("", "PASS"), ('\t\tsetenv LDAP_FILTER = "(uid=%s)"\n', "FAIL")):
            with self.subTest(env=env):
                peer = AdPeer()
                self.addCleanup(peer.stop)
                module = (f'\tmavis module = external-mt {{\n\t\tsetenv LDAP_HOSTS = "{peer.url}"\n'
                          f'\t\tsetenv LDAP_BASE = "{BASE}"\n\t\tsetenv LDAP_USER = "{READER}"\n'
                          f'\t\tsetenv LDAP_PASSWD = "readerpw"\n\t\tsetenv LDAP_SKIP_STARTTLS = "1"\n'
                          f'{backend_sanitizer()}{env}\t\texec = "{LDAPMAVIS}" "ldapmavis-mt"\n\t}}\n')
                # no authentication fallback: the backend error is an ERROR, and the next login asks the backend again
                d = self.start_daemon(module + "\tuser backend = mavis\n\tpap backend = mavis\n"
                                               "\truleset { rule everyone { script { permit } } }\n")
                self.assertEqual(self.login(d), "ERROR")
                peer.down = False
                self.assertEqual(self.login(d), status)

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_tls_client_certificate(self):
        """slapd demands a client certificate: LDAP_OPT_X_TLS_CERTFILE and LDAP_OPT_X_TLS_KEYFILE give it."""
        ca = self.ca()
        conf = self.ldaps(ca, "TLSVerifyClient demand\n")
        client = {"LDAP_OPT_X_TLS_CERTFILE": ca.client[0], "LDAP_OPT_X_TLS_KEYFILE": ca.client[1]}
        for env, status in (({}, "FAIL"), (client, "PASS")):
            with self.subTest(env=sorted(env)):
                _, d = self.start(tls=conf, LDAP_OPT_X_TLS_CACERTFILE=ca.cert, **env)
                self.assertEqual(self.login(d), status)

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_tls_protocol_max(self):
        """slapd takes TLS 1.3 only: LDAP_OPT_X_TLS_PROTOCOL_MAX = TLS 1.2 (0x303) cannot connect."""
        ca = self.ca()
        conf = self.ldaps(ca, "TLSProtocolMin 3.4\n")
        for env, status in (({}, "PASS"), ({"LDAP_OPT_X_TLS_PROTOCOL_MAX": "0x303"}, "FAIL")):
            with self.subTest(env=env):
                if env and libldap_tls_package() == "GnuTLS":
                    self.skipTest("libldap with GnuTLS ignores LDAP_OPT_X_TLS_PROTOCOL_MAX")
                slapd, d = self.start(tls=conf, LDAP_OPT_X_TLS_CACERTFILE=ca.cert, **env)
                # TACTEST_PREFIX can give ldapmavis-mt another libldap than slapd
                if env and accepts_tls12(slapd.port):
                    self.skipTest("slapd accepts TLS 1.2: its libldap (GnuTLS) ignores TLSProtocolMin")
                self.assertEqual(self.login(d), status)

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_tls_peerkey_hash(self):
        """LDAP_OPT_X_TLS_PEERKEY_HASH pins the key of the server: the right hash connects, another one does not."""
        ca = self.ca()
        der = subprocess.run(["openssl", "pkey", "-in", ca.server[1], "-pubout", "-outform", "DER"],
                             stdout=subprocess.PIPE, check=True).stdout
        right = "sha256:" + base64.b64encode(hashlib.sha256(der).digest()).decode()
        wrong = "sha256:" + base64.b64encode(hashlib.sha256(b"another key").digest()).decode()
        for pin, status in ((right, "PASS"), (wrong, "FAIL")):
            with self.subTest(pin=pin):
                _, d = self.start(tls=self.ldaps(ca), LDAP_OPT_X_TLS_CACERTFILE=ca.cert,
                                  LDAP_OPT_X_TLS_PEERKEY_HASH=pin)
                self.assertEqual(self.login(d), status)

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_tls_context_error(self):
        """A TLS setting that libldap cannot load is a backend error: the global TLS context of libldap is not used."""
        ca = self.ca()
        # LDAPTLS_CACERT: the global TLS context of libldap trusts the server
        _, d = self.start(tls=self.ldaps(ca), LDAPTLS_CACERT=ca.cert,
                          LDAP_OPT_X_TLS_CACERTFILE=os.path.join(os.path.dirname(ca.cert), "no such ca.pem"))
        self.assertEqual(self.login(d), "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")

    def test_errors_close_the_connection(self):
        """A failed search (no such base) and a failed bind of LDAP_USER leave no connection to slapd open."""
        slapd, _ = self.start()
        for name, base, reader in (("search", "ou=missing," + BASE, READER), ("bind", BASE, "cn=nobody," + BASE)):
            with self.subTest(name):
                module = MODULE.substitute(module="external-mt", url=slapd.url, base=base, uid="%s",
                                           extra=setenv({"LDAP_USER": reader, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"}),
                                           exec=f'"{LDAPMAVIS}" "ldapmavis-mt"')
                d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1),
                                      name=self.id().split(".")[-1] + "-" + name)
                self.assert_connections_closed(slapd, d)

    def test_filter_format_is_checked(self):
        """LDAP_FILTER and LDAP_FILTER_GROUP take one %s and no other conversion, else ldapmavis-mt does not start.

        %% is a percent sign.
        """
        slapd = Slapd(os.path.dirname(self.scratch_file("slapd.conf", "")))
        self.addCleanup(slapd.stop)
        slapd.start()
        good = 'setenv LDAP_FILTER = "(&(objectClass=inetOrgPerson)(uid=%s))"'
        cases = (("LDAP_FILTER", "(&(objectClass=inetOrgPerson)(uid=%s)(!(cn=100%%)))", True),
                 ("LDAP_FILTER", "(&(uid=%s)(cn=%s))", False),
                 ("LDAP_FILTER", "(uid=%d)", False),
                 ("LDAP_FILTER_GROUP", "(member=%s)%n", False))
        for i, (name, value, ok) in enumerate(cases):
            with self.subTest(name=name, value=value):
                # MAVIS logs the stderr of the back-end to syslog only
                log = self.scratch_file(f"ldapmavis-mt-{i}.log", "")
                wrapper = self.scratch_file(f"ldapmavis-mt-{i}.sh",
                                            f'#!/bin/sh\nexec "{LDAPMAVIS}" 2>>"{log}"\n', mode=0o755)
                module = MODULE.substitute(module="external-mt", url=slapd.url, base=BASE, uid="%s",
                                           extra=setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw",
                                                     "LDAP_SKIP_STARTTLS": "1"}),
                                           exec=f'"{wrapper}" "ldapmavis-mt"')
                line = f'setenv {name} = "{value}"'
                module = module.replace(good, line if name == "LDAP_FILTER" else good + "\n\t\t" + line)
                # the worker starts the back-end when it starts; check=False: the back-end exits on purpose
                d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1),
                                      check=ok, name=f"{self.id().split('.')[-1]}-{i}")
                if ok:
                    with d.connect() as c:
                        self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
                    continue
                message = f'{name} "{value}": the filter must have %s exactly once'
                deadline = time.monotonic() + START_TIMEOUT
                while time.monotonic() < deadline:
                    with open(log, errors="replace") as f:
                        text = f.read()
                    if message in text:
                        break
                    select.select([], [], [], 0.05)
                # the module starts the back-end again after each exit: the daemon must not load the next cases
                self.assertEqual(d.stop(remove=False), [])
                self.assertIn(message, text)


@unittest.skipUnless(os.path.exists(LDAPMAVIS), "the build has no ldapmavis-mt (OpenLDAP or pthreads missing)")
@unittest.skipUnless(shutil.which("ldd"), "no ldd")
class Libldap(unittest.TestCase):
    def test_without_development_files(self):
        """Without the development files of libldap, ctypes.util.find_library finds no libldap."""
        with unittest.mock.patch("ctypes.util.find_library", return_value=None):
            self.assertTrue(libldap_tls_package())

    def test_not_found(self):
        """Without a libldap, each helper that loads it fails with "cannot find libldap"."""
        calls = {"libldap_tls_package": libldap_tls_package, "libldap_bind": lambda: libldap_bind(1),
                 "libldap_set_password": lambda: libldap_set_password("ldap://127.0.0.1:1", ALICE, "a", "b")}
        with unittest.mock.patch.object(sys.modules[__name__], "LDAPMAVIS", os.devnull), \
                unittest.mock.patch("ctypes.util.find_library", return_value=None):
            for name, call in calls.items():
                with self.subTest(name), self.assertRaisesRegex(AssertionError, "^cannot find libldap$"):
                    call()


# slapd for Slapd.start(): the TCP listener at once, the Unix socket 1 s later; slapadd (-T) is the real one
LATE_LDAPI_SLAPD = """\
import os, socket, sys, time, urllib.parse
if "-T" in sys.argv:
    os.execv(REAL, [REAL] + sys.argv[1:])
tcp, ldapi = (urllib.parse.urlsplit(u) for u in sys.argv[sys.argv.index("-h") + 1].split())
listener = socket.create_server((tcp.hostname, tcp.port))
print("slapd starting", flush=True)
time.sleep(1)
unix = socket.socket(socket.AF_UNIX)
unix.bind(urllib.parse.unquote(ldapi.netloc))
unix.listen()
time.sleep(60)
"""


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
class SlapdStart(unittest.TestCase):
    def test_start_waits_for_the_ldapi_socket(self):
        """start() returns only when the ldapi:// socket accepts a connection, also if slapd opens it last."""
        directory = tempfile.mkdtemp(prefix="slapd-start-")
        self.addCleanup(shutil.rmtree, directory, ignore_errors=True)
        fake = os.path.join(directory, "slapd")
        with open(fake, "w") as f:
            f.write(f"#!{sys.executable}\nREAL = {SLAPD!r}\n" + LATE_LDAPI_SLAPD)
        os.chmod(fake, 0o755)
        slapd = Slapd(directory, ldapi=True, program=fake)
        self.addCleanup(slapd.stop)
        slapd.start()
        with socket.socket(socket.AF_UNIX) as s:
            self.assertEqual(s.connect_ex(os.path.join(slapd.ldapi_dir, "s")), 0)


    def test_start_on_a_given_port_fails_when_it_is_taken(self):
        """start() cannot change the port that the clients know: a taken port fails at once, with the slapd log."""
        directory = tempfile.mkdtemp(prefix="slapd-start-")
        self.addCleanup(shutil.rmtree, directory, ignore_errors=True)
        holder = socket.create_server(("127.0.0.1", 0))
        self.addCleanup(holder.close)
        slapd = Slapd(directory, port=holder.getsockname()[1])
        self.addCleanup(slapd.stop)
        # the errno number, not the strerror() text: musl says "Address in use", glibc "Address already in use"
        with self.assertRaisesRegex(AssertionError, r"slapd did not start(.|\n)*daemon: bind\(\d+\) failed errno=%d "
                                    % errno.EADDRINUSE):
            slapd.start()
        self.assertEqual(slapd.port, holder.getsockname()[1])

    def test_start_fails_at_once_when_another_socket_takes_its_port(self):
        """Another socket binds the port of free_port() before slapd: start() fails after one start, with the slapd log."""
        directory = tempfile.mkdtemp(prefix="slapd-start-")
        self.addCleanup(shutil.rmtree, directory, ignore_errors=True)
        slapd = Slapd(directory)
        self.addCleanup(slapd.stop)
        port = slapd.port
        holder = socket.socket()
        self.addCleanup(holder.close)
        holder.bind(("127.0.0.1", port))
        bind_failed = r"daemon: bind\(\d+\) failed errno=%d " % errno.EADDRINUSE
        with self.assertRaisesRegex(AssertionError, r"slapd did not start(.|\n)*" + bind_failed):
            slapd.start()
        self.assertEqual(slapd.port, port)
        self.assertEqual(len(re.findall(bind_failed, slapd.log_after(0))), 1, "more than one start")

    def test_start_failure_has_the_log(self):
        """slapd that stops at its start: start() fails with the slapd log."""
        directory = tempfile.mkdtemp(prefix="slapd-start-")
        self.addCleanup(shutil.rmtree, directory, ignore_errors=True)
        slapd = Slapd(directory)
        self.addCleanup(slapd.stop)
        with open(slapd.conf, "a") as f:
            f.write("no-such-directive\n")
        with self.assertRaisesRegex(AssertionError, "slapd did not start(.|\n)*no-such-directive"):
            slapd.start()


class ListenerStop(unittest.TestCase):
    def setUp(self):
        fail_on_thread_exceptions(self)

    def test_accept_thread_ends_before_the_listener_closes(self):
        """stop() of a peer or proxy closes its listening socket only after its accept() thread ended. Else that thread
        can accept on a new listener with the same descriptor number, and serve its connections as the old peer."""
        upstream = socket.create_server(("127.0.0.1", 0))
        self.addCleanup(upstream.close)
        port = upstream.getsockname()[1]
        ldapi_dir = tempfile.mkdtemp(prefix="ldapi-")
        self.addCleanup(shutil.rmtree, ldapi_dir)
        cases = (("StartTlsPeer", StartTlsPeer, "stop"), ("DropPeer", DropPeer, "stop"),
                 ("DropPeer ldapi", lambda: DropPeer(path=os.path.join(ldapi_dir, "s")), "stop"),
                 ("AdPeer", AdPeer, "stop"), ("HoldingProxy", lambda: HoldingProxy(port, "x"), "close"),
                 ("BindProxy", lambda: BindProxy(port, READER, None), "close"),
                 ("StartTlsProxy", lambda: StartTlsProxy(port), "close"), ("DropProxy", DropProxy, "stop"),
                 ("SecondBoundaryProxy", lambda: SecondBoundaryProxy(port, 1), "stop"))
        for name, make, stop in cases:
            with self.subTest(name):
                before = set(threading.enumerate())
                listener = make()
                (thread,) = [t for t in set(threading.enumerate()) - before if t.name.endswith("(accept)")]
                alive_at_close = []

                class Recording(socket.socket):
                    """The listener itself, with a close() that records if its accept() thread still runs."""
                    __slots__ = ()

                    def close(self, thread=thread, alive_at_close=alive_at_close):
                        alive_at_close.append(thread.is_alive())
                        super().close()
                listener.sock.__class__ = Recording
                getattr(listener, stop)()
                self.assertEqual(alive_at_close[:1], [False])
                self.assertEqual(listener.sock.fileno(), -1)



class ProxyConnectionEnd(unittest.TestCase):
    """A thread of a proxy closed a socket while the other thread of the connection still waited in recv() on it.

    The kernel keeps such a socket open until that recv() returns: the peer got no end of the stream, and the next
    recv() of the thread failed with EBADF.
    """

    def setUp(self):
        fail_on_thread_exceptions(self)

    def upstream(self, keep):
        """A server on a free port of 127.0.0.1 that closes each connection at once, or with keep holds it in self.held;
        its port."""
        server = socket.create_server(("127.0.0.1", 0))
        held = self.held = []

        def accept():
            while True:
                try:
                    conn, _ = server.accept()
                except OSError:
                    return
                held.append(conn) if keep else conn.close()
        thread = accept_thread(accept)
        self.addCleanup(lambda: [conn.close() for conn in held])
        self.addCleanup(stop_listener, server, thread)
        return server.getsockname()[1]

    @staticmethod
    def threads(before):
        """The threads that started after before, without the accept() threads."""
        return [t for t in set(threading.enumerate()) - before if not t.name.endswith("(accept)")]

    def test_end_from_the_server(self):
        """The server closes: the client gets the end of the stream, and the threads end after the client closes."""
        from test_ldapmavis_ou import DnProxy
        port = self.upstream(keep=False)
        for name, make in (("HoldingProxy", lambda: HoldingProxy(port, "x")),
                           ("BindProxy", lambda: BindProxy(port, READER, None)),
                           ("StartTlsProxy", lambda: StartTlsProxy(port)), ("DnProxy", lambda: DnProxy(port))):
            with self.subTest(name):
                before = set(threading.enumerate())
                proxy = make()
                self.addCleanup(proxy.close)
                with socket.create_connection(proxy.sock.getsockname(), timeout=5) as c:
                    self.assertEqual(c.recv(1), b"", "data from the proxy")
                deadline = time.monotonic() + 10
                while any(t.is_alive() for t in self.threads(before)):
                    self.assertLess(time.monotonic(), deadline, "a thread of the connection did not end")
                    time.sleep(0.01)

    def test_reset_from_the_client(self):
        """A reset of the client ends the connection to the server too: a recv() error in one thread of the relay shuts
        the sockets of the other thread down."""
        from test_ldapmavis_ou import DnProxy
        port = self.upstream(keep=True)

        def drop_proxy():
            proxy = DropProxy()
            proxy.port = port
            return proxy
        for name, make in (("HoldingProxy", lambda: HoldingProxy(port, "x")),
                           ("BindProxy", lambda: BindProxy(port, READER, None)),
                           ("StartTlsProxy", lambda: StartTlsProxy(port)), ("DnProxy", lambda: DnProxy(port)),
                           ("DropProxy", drop_proxy), ("SecondBoundaryProxy", lambda: SecondBoundaryProxy(port, 1))):
            with self.subTest(name):
                before = set(threading.enumerate())
                proxy = make()
                self.addCleanup(proxy.stop if hasattr(proxy, "stop") else proxy.close)
                held = len(self.held)
                c = socket.create_connection(proxy.sock.getsockname(), timeout=5)
                deadline = time.monotonic() + 10
                while len(self.held) == held or len(self.threads(before)) < 2:
                    self.assertLess(time.monotonic(), deadline, "the proxy did not connect to the server")
                    time.sleep(0.01)
                c.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                c.close()
                server = self.held[held]
                server.settimeout(10)
                self.assertEqual(server.recv(1), b"", "data from the proxy")
                while any(t.is_alive() for t in self.threads(before)):
                    self.assertLess(time.monotonic(), deadline, "a thread of the connection did not end")
                    time.sleep(0.01)

    def test_reset_from_the_server(self):
        """A reset of the server ends the connection to the client too."""
        from test_ldapmavis_ou import DnProxy
        port = self.upstream(keep=True)

        def drop_proxy():
            proxy = DropProxy()
            proxy.port = port
            return proxy
        for name, make in (("HoldingProxy", lambda: HoldingProxy(port, "x")),
                           ("BindProxy", lambda: BindProxy(port, READER, None)),
                           ("StartTlsProxy", lambda: StartTlsProxy(port)), ("DnProxy", lambda: DnProxy(port)),
                           ("DropProxy", drop_proxy), ("SecondBoundaryProxy", lambda: SecondBoundaryProxy(port, 1))):
            with self.subTest(name):
                before = set(threading.enumerate())
                proxy = make()
                self.addCleanup(proxy.stop if hasattr(proxy, "stop") else proxy.close)
                held = len(self.held)
                with socket.create_connection(proxy.sock.getsockname(), timeout=10) as c:
                    deadline = time.monotonic() + 10
                    # a reset before connect() of the proxy returns can make connect() fail
                    while len(self.held) == held or len(self.threads(before)) < 2:
                        self.assertLess(time.monotonic(), deadline, "the proxy did not connect to the server")
                        time.sleep(0.01)
                    self.held[held].setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))
                    self.held[held].close()
                    self.assertEqual(c.recv(1), b"", "data from the proxy")
                while any(t.is_alive() for t in self.threads(before)):
                    self.assertLess(time.monotonic(), deadline, "a thread of the connection did not end")
                    time.sleep(0.01)

    def test_message_cut_by_the_end_of_the_stream(self):
        """A client that ends its stream in an LDAP message: the proxy ends the stream to the server too."""
        port = self.upstream(keep=True)
        for name, make in (("HoldingProxy", lambda: HoldingProxy(port, "x")),
                           ("BindProxy", lambda: BindProxy(port, READER, None)),
                           ("StartTlsProxy", lambda: StartTlsProxy(port))):
            with self.subTest(name):
                before = set(threading.enumerate())
                proxy = make()
                self.addCleanup(proxy.close)
                held = len(self.held)
                with socket.create_connection(proxy.sock.getsockname(), timeout=10) as c:
                    c.sendall(b"\x30\x0c\x02\x01")  # 4 of 14 bytes
                    c.shutdown(socket.SHUT_WR)
                    deadline = time.monotonic() + 10
                    while len(self.held) == held:
                        self.assertLess(time.monotonic(), deadline, "the proxy did not connect to the server")
                        time.sleep(0.01)
                    server = self.held[held]
                    server.settimeout(10)
                    self.assertEqual(server.recv(1), b"", "data from the proxy")
                    server.close()
                    self.assertEqual(c.recv(1), b"", "data from the proxy")
                while any(t.is_alive() for t in self.threads(before)):
                    self.assertLess(time.monotonic(), deadline, "a thread of the connection did not end")
                    time.sleep(0.01)

    def test_stop_ends_the_connections(self):
        """stop() ends each connection: its threads end before stop() returns, and the client gets the end of the
        stream."""
        port = self.upstream(keep=True)

        def drop_proxy():
            proxy = DropProxy()
            proxy.port = port
            return proxy
        for name, make in (("DropProxy", drop_proxy), ("SecondBoundaryProxy", lambda: SecondBoundaryProxy(port, 1))):
            with self.subTest(name):
                before = set(threading.enumerate())
                proxy = make()
                with socket.create_connection(proxy.sock.getsockname(), timeout=5) as c:
                    deadline = time.monotonic() + 10
                    while len(self.threads(before)) < 2:
                        self.assertLess(time.monotonic(), deadline, "the proxy did not accept the connection")
                        time.sleep(0.01)
                    threads = self.threads(before)
                    proxy.stop()
                    self.assertEqual([t for t in threads if t.is_alive()], [])
                    self.assertEqual(c.recv(1), b"", "data from the proxy")


class ExternalAsk:
    """ask() for a back-end of the external protocol; a subclass sets COMMAND and USER_FILTER. ask() keeps the stderr of
    the back-end in self.stderr."""

    def ask_env(self, url, **options):
        """The environment of the back-end, with LDAP_HOSTS url."""
        return {**backend_env(), "LDAP_HOSTS": url, "LDAP_BASE": BASE, "LDAP_USER": READER, "LDAP_PASSWD": "readerpw",
                "LDAP_FILTER": self.USER_FILTER, "LDAP_SKIP_STARTTLS": "1", **options}

    def localhost_client(self, port):
        """A login with the back-end and LDAP_HOSTS ldap://localhost:port."""
        subprocess.run(self.COMMAND, input=b"0 TACPLUS\n4 pia\n8 piapw\n49 AUTH\n=\n", capture_output=True,
                       env=self.ask_env(f"ldap://localhost:{port}"), timeout=60, check=False)

    def ask(self, slapd, requests, **options):
        """The answers of the back-end to requests, each a dict of attribute number and value."""
        data = "".join("".join(f"{k} {v}\n" for k, v in {"0": "TACPLUS", **r}.items()) + "=\n" for r in requests)
        p = subprocess.run(self.COMMAND, input=data.encode(), capture_output=True,
                           env=self.ask_env(slapd.url, **options), timeout=60, check=False)
        self.stderr = p.stderr.decode("utf-8", "replace")
        answers, current = [], {}
        for line in p.stdout.decode("utf-8", "replace").splitlines():
            if line.startswith("="):
                answers.append(current)
                current = {}
            elif " " in line:
                k, v = line.split(" ", 1)
                current[k] = v
        self.assertEqual(len(answers), len(requests), p)
        return answers


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(perl_ldap(), "no Net::LDAP or IO::Socket::SSL for Perl")
class LdapPerl(ExternalAsk, LdapPasswordStateTests, SameServerPasswordChangeTests, LdapCompleteGroupTests,
               LdapPosixTests, LdapTests, DaemonTestCase):
    COMMAND = (PERL, LDAP_PERL)
    USER_FILTER = "(&(objectClass=inetOrgPerson)(uid=%s))"
    SECOND_CONNECTION_AFTER = READER
    REFUSED_BIND_MESSAGE = "Invalid credentials\n"
    FIXED_CHILDS = FIXED_CHILDS

    def test_password_change_after_the_server_refuses_new_connections(self):
        """The server of the first connection refuses the user connection of a password change: ERROR, and the next
        request connects again, to the next server of LDAP_HOSTS."""
        first, second = self.slapd(person("pia")), self.slapd(person("pia"))
        # the proxy stops listening on the first bind as LDAP_USER and keeps that connection
        proxy = BindProxy(first.port, READER, lambda: proxy.close(), listen=free_port("127.0.0.1"))
        self.addCleanup(proxy.close)
        request = {"4": "pia", "8": "piapw", "50": "Newpw123", "49": "CHPW"}
        answers = self.ask(types.SimpleNamespace(url=f"{proxy.url} {second.url}"), (request, request),
                           LDAP_SKIP_GROUPOFNAMES="1", LDAP_SKIP_POSIXGROUP="1")
        self.assertEqual([answer.get("6") for answer in answers], ["ERR", "ACK"], self.stderr)
        # the socket of a refused connection has no raddr; the sockets of the two connections stay open until the exit
        self.assertNotRegex(self.stderr, r"ResourceWarning: unclosed <socket\.socket (?:(?!raddr=)[^>])*>")

    def test_password_change_user_connection_ignores_the_port_of_tls_options(self):
        """A port in TLS_OPTIONS does not move the user connection of a password change away from the port of the URL,
        which the first connection uses."""
        first, other = self.slapd(person("pia")), self.slapd(person("pia"))
        request = {"4": "pia", "8": "piapw", "50": "Newpw123", "49": "CHPW"}
        (answer,) = self.ask(first, (request,), TLS_OPTIONS=f"port => {other.port}", LDAP_SKIP_GROUPOFNAMES="1",
                             LDAP_SKIP_POSIXGROUP="1")
        self.assertEqual(answer.get("6"), "ACK", self.stderr)
        logs = []
        for slapd in (first, other):
            with open(slapd.log, errors="replace") as f:
                logs.append("PASSMOD" in f.read())
        self.assertEqual(logs, [True, False])

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_password_change_user_connection_checks_the_host_name(self):
        """The user connection of a password change goes to the address of the first connection, but the certificate
        check uses the host name of the URL (a certificate with DNS:localhost only), also with an empty or undefined
        sslserver in TLS_OPTIONS."""
        ca = self.ca()
        cert, key = ca.issue("dns-only", "/O=tactest/CN=localhost", server=True, san="DNS:localhost")
        cafile = f"cafile => {perl_string(ca.cert)}"
        for starttls in (False, True):
            slapd = self.slapd(person("pia"), tls=self.ldaps(ca, server=(cert, key)), starttls=starttls)
            request = {"4": "pia", "8": "piapw", "50": "Newpw123", "49": "CHPW"}
            for options in (cafile, f"{cafile}, sslserver => ''", f"{cafile}, sslserver => undef"):
                with self.subTest(starttls=starttls, options=options):
                    (answer,) = self.ask(types.SimpleNamespace(url=slapd.url.replace("127.0.0.1", "localhost")),
                                         (request,), TLS_OPTIONS=options, LDAP_SKIP_STARTTLS="0",
                                         LDAP_SKIP_GROUPOFNAMES="1", LDAP_SKIP_POSIXGROUP="1")
                    self.assertEqual(answer.get("6"), "ACK", self.stderr)
                    # the next change sets the old password again
                    request = {**request, "8": request["50"], "50": request["8"]}

    def test_password_change_after_the_server_closed_the_connection(self):
        """The server closes the connection after the entry of the user search, before its result: a password change
        gets ERROR, and the back-end does not exit (it answers the next request too). Over TCP and over ldapi://."""
        # a short directory: the path of a Unix socket has a limit of about 100 bytes
        ldapi_dir = tempfile.mkdtemp(prefix="ldapi-")
        self.addCleanup(shutil.rmtree, ldapi_dir)
        for path in (None, os.path.join(ldapi_dir, "s")):
            with self.subTest(ldapi=bool(path)):
                peer = DropPeer(done=False, path=path)
                self.addCleanup(peer.stop)
                request = {"4": "alice", "8": "alicepw", "50": "Newpw123", "49": "CHPW"}
                answers = self.ask(peer, (request, request))
                self.assertEqual([answer.get("6") for answer in answers], ["ERR", "ERR"], self.stderr)

    def test_authorize_only_passes_empty_credentials_to_the_next_backend(self):
        slapd = self.slapd()
        requests = ({"4": "alice", "8": "", "49": "AUTH"},
                    {"4": "alice", "8": "", "50": "newpw", "49": "CHPW"},
                    {"4": "alice", "8": "alicepw", "50": "", "49": "CHPW"})
        for answer in self.ask(slapd, requests, FLAG_AUTHORIZE_ONLY="1"):
            self.assertEqual(answer.get("6"), "NFD", answer)
            self.assertIn("netadmins", answer.get("47", ""), answer)
        self.assertEqual({dn for dn, _ in slapd.binds()}, {READER})

    def test_reader_bind_error_answer_without_group_data(self):
        """As the C case "bind as LDAP_USER busy": the bind as LDAP_USER before the group searches fails, so the
        ERROR answer has no GIDS, TACMEMBER or MEMBEROF of the request."""
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        peer.ALICE = ber(0x64, ber(0x04, b"uid=alice,cn=users," + BASE.encode()),
                         ber(0x30, *(ber(0x30, ber(0x04, name), ber(0x31, ber(0x04, value)))
                                     for name, value in ((b"sAMAccountName", b"alice"), (b"uid", b"alice")))))
        # the two binds as LDAP_USER before the user bind succeed (connection, request), the one after it is busy
        peer.reader_binds = 2
        request = {"4": "alice", "8": "alicepw", "49": "AUTH", "24": "999", "47": '"old"',
                   "1": '"cn=old,cn=users,dc=example,dc=com"'}
        (answer,) = self.ask(types.SimpleNamespace(url=peer.url), (request,), LDAP_FILTER="(sAMAccountName=%s)",
                             LDAP_SKIP_POSIXGROUP="0")
        self.assertEqual((answer.get("6"), answer.get("24"), answer.get("47"), answer.get("1")),
                         ("ERR", None, None, None), answer)
        self.assertEqual(peer.ops.count(0x60), 4, peer.ops)

    def test_user_bind_error_answer_without_the_password_expiry(self):
        """The password of alice expires in 30 days (shadowExpire), and the user bind is busy: the ERROR answer has no
        PASSWORD_EXPIRY for a next module ("action error = continue"). ldapmavis-mt answers FAIL there."""
        days = str(int(time.time() // 86400) + 30).encode()
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        peer.ALICE = ber(0x64, ber(0x04, b"uid=alice,cn=users," + BASE.encode()),
                         ber(0x30, *(ber(0x30, ber(0x04, name), ber(0x31, ber(0x04, value)))
                                     for name, value in ((b"sAMAccountName", b"alice"), (b"shadowExpire", days)))))
        request = {"4": "alice", "8": "busypw", "42": ":chpw:", "49": "AUTH"}
        (answer,) = self.ask(types.SimpleNamespace(url=peer.url), (request,), LDAP_FILTER="(sAMAccountName=%s)")
        self.assertEqual((answer.get("6"), answer.get("35")), ("ERR", None), answer)

    def test_primary_gid_size_limit_does_not_hide_a_member_uid_error(self):
        """As the C cases of test_group_error_answer_without_group_data: a size limit of the primary gid search and a
        busy memberUid search give ERROR without GIDS, TACMEMBER or MEMBEROF. The size limit alone, also of both
        searches, gives FAIL, and GIDS is the primary gid. A busy primary gid search gives ERROR at once, without the
        memberUid search."""
        ops = ber(0x64, ber(0x04, b"cn=ops,cn=users," + BASE.encode()),
                  ber(0x30, ber(0x30, ber(0x04, b"cn"), ber(0x31, ber(0x04, b"ops")))))
        for primary, member_uid, expected in ((b"\x04", b"\x33", ("ERR", None)), (b"\x04", b"\0", ("NAK", "1000")),
                                              (b"\x04", b"\x04", ("NAK", "1000")), (b"\x33", b"\0", ("ERR", None))):
            with self.subTest(primary=primary, member_uid=member_uid):
                peer = AdPeer()
                self.addCleanup(peer.stop)
                peer.down = False
                peer.ALICE = ber(0x64, ber(0x04, b"uid=alice,cn=users," + BASE.encode()),
                                 ber(0x30, *(ber(0x30, ber(0x04, name), ber(0x31, ber(0x04, value)))
                                             for name, value in ((b"sAMAccountName", b"alice"), (b"uid", b"alice"),
                                                                 (b"gidNumber", b"1000")))))
                peer.answers = {b"gidNumber": ((ops,), primary), b"memberUid": ((), member_uid)}
                request = {"4": "alice", "8": "alicepw", "49": "AUTH", "24": "999", "47": '"old"',
                           "1": '"cn=old,cn=users,dc=example,dc=com"'}
                (answer,) = self.ask(types.SimpleNamespace(url=peer.url), (request,),
                                     LDAP_FILTER="(sAMAccountName=%s)", LDAP_SKIP_POSIXGROUP="0")
                self.assertEqual((answer.get("6"), answer.get("24")), expected, answer)
                if expected[0] == "ERR":
                    self.assertEqual((answer.get("47"), answer.get("1")), (None, None), answer)
                self.assertEqual(any(b"memberUid" in f for f in peer.filters), primary == b"\x04", peer.filters)

    def test_authorize_only_reads_the_posix_groups_without_a_password_check(self):
        """FLAG_AUTHORIZE_ONLY: a login with a wrong password gets the posixGroup groups, and no bind as the user."""
        ldif = person("lee", "objectClass: posixAccount\nuidNumber: 2001\ngidNumber: 1003\nhomeDirectory: /home/lee\n")
        ldif += "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\n{more}"
                        for name, gid, more in (("ops", 1003, ""), ("people", 1004, "memberUid: lee\n")))
        slapd = self.slapd(ldif)
        (answer,) = self.ask(slapd, ({"4": "lee", "8": "wrong", "49": "AUTH"},), FLAG_AUTHORIZE_ONLY="1")
        self.assertEqual(answer.get("6"), "NFD", answer)
        self.assertEqual((answer.get("47"), answer.get("24")), ('"ops","people"', "1003,1004"), answer)
        self.assertEqual({dn for dn, _ in slapd.binds()}, {READER})

    CONFIG = None
    LITERAL_STAR_USER = "FAIL"      # the Perl back-end refuses a user name with "*" before the search
    NO_CHECK = (("TLS_OPTIONS", "verify => 'none'"),)
    # StartTLS is mandatory by default; None keeps the LDAP_SKIP_STARTTLS=1 of start() away
    STARTTLS: ClassVar = {"LDAP_SKIP_STARTTLS": None}

    @staticmethod
    def TRUST(cafile):
        return {"TLS_OPTIONS": f"cafile => {perl_string(cafile)}"}

    def module(self, url, extra):
        return MODULE.substitute(module="external", url=url, base=BASE, uid="%s", extra=extra,
                                 exec=perl_exec(self, LDAP_PERL, self.stderr_log))

    def start(self, ldif="", policy="", tls="", starttls=False, root_dse="by * read", acl="", access=ACCESS, *,
              sizelimit="unlimited", database="", module_config="", **env):
        """LdapTests.start(); a slapd without TLS gets LDAP_SKIP_STARTTLS=1, unless env sets it (None: not set)."""
        if not tls:
            env.setdefault("LDAP_SKIP_STARTTLS", "1")
        return super().start(ldif, policy, tls, starttls, root_dse, access, acl=acl, sizelimit=sizelimit,
                             database=database, module_config=module_config, **env)

    def capture_stderr(self, name):
        """The next start() writes the stderr of the back-end to the file name; returns its path."""
        self.stderr_log = self.scratch_file(name + ".log", "")
        return self.stderr_log

    def test_krb_password_expiration_long_fraction(self):
        """A fraction of two million digits: the back-end reads it with an address space of 200 MB."""
        now = int(time.time())
        t = now + DAY + (now % 3600 % 9 == 0)
        value = long_fraction(t)[:-1] + "0" * 2000000 + "Z"
        wrapper = self.scratch_file("limit.sh",
                                    f'#!/bin/sh\nulimit -v 200000\nexec "{PERL}" "{LDAP_PERL}"\n', mode=0o755)
        self.module = lambda url, extra: MODULE.substitute(module="external", url=url, base=BASE, uid="%s",
                                                           extra=extra, exec=f'"{wrapper}" "limit.sh"')
        _, d = self.start(ldif=person("lisa", f"objectClass: extensibleObject\nkrbPasswordExpiration: {value}\n"),
                          settings='\tpassword expiry warning = 3d\n\tmessage PASSWORD_EXPIRES = "expires %s"\n',
                          access=ACCESS + "\n" + krb_schema())
        with d.connect(timeout=30.0) as c:
            r = c.ascii_login("lisa", "lisapw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", f"expires {t}\n"), r)

    def test_authorize_only_passes_credentials_to_the_next_backend(self):
        slapd, d = self.start(policy=Stub.module(childs=(1, 1)), FLAG_AUTHORIZE_ONLY="1")
        stub = Stub(d)
        stub.set(users={"alice": {"password": "otherpw"}, "carol": {"password": "otherpw", "new_password": "Newpass1"}})
        for password, status in (("otherpw", "PASS"), ("alicepw", "FAIL"), ("wrong", "FAIL")):
            with self.subTest(password=password), d.connect() as c:
                r = c.pap("alice", password)
                self.assertEqual(r.status_name, status, r)
        with d.connect() as c:
            r = c.ascii_login("alice", "otherpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "netadmins in staff\n"), r)
        with d.connect() as c:
            r = c.ascii_login("carol", "", data=["otherpw", "Newpass1", "Newpass1"])
        self.assertEqual(r.status_name, "PASS", r)
        self.assertEqual([entry["result"] for entry in stub.requests("CHPW", "carol")], ["ACK"])
        self.assertEqual({dn for dn, _ in slapd.binds()}, {READER})

    def test_authorize_only_gives_other_requests_on_with_the_groups(self):
        """FLAG_AUTHORIZE_ONLY: CHAP and MFA go to the next module with the LDAP groups and without a result."""
        module = self.module(self.slapd().url, setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw",
                                                       "LDAP_SKIP_STARTTLS": "1", "FLAG_AUTHORIZE_ONLY": "1"}))
        d = self.start_daemon(module + Stub.module(childs=(1, 1)) + "\tuser alice {\n\t\tpassword chap = mavis\n"
                              "\t\tpassword pap = clear alicepw\n\t\tmfa = yes\n\t}\n"
                              "\truleset { rule { script { permit } } }\n")
        Stub(d).set(result={"CHAP": "ACK", "MFA": "ACK"})
        for tactype, login in (("CHAP", lambda c: c.chap("alice", "alicepw")), ("MFA", lambda c: c.pap("alice", "alicepw"))):
            with self.subTest(tactype), d.connect() as c:
                self.assertEqual(login(c).status_name, "PASS")
                entries = Stub(d).requests(tactype, "alice")
                self.assertEqual({(e["in_result"], e["in_member"]) for e in entries}, {(None, '"netadmins","staff"')})

    def test_authorize_only_requires_an_authenticating_backend(self):
        slapd, d = self.start(FLAG_AUTHORIZE_ONLY="1")
        self.assertEqual(self.login(d), "FAIL")
        self.assertEqual({dn for dn, _ in slapd.binds()}, {READER})

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_by_default(self):
        """ldap://: StartTLS before all binds, also if the root DSE does not show StartTLS.

        A failed StartTLS is a backend error, and no bind follows (no StartTLS: see test_starttls_required).
        """
        ca = self.ca()
        refuse_clear = self.ldaps(ca, "security simple_bind=1\n")  # slapd refuses simple binds without TLS
        for root_dse in ("by * read", "by * none"):
            with self.subTest(root_dse=root_dse):
                slapd, d = self.start(tls=refuse_clear, starttls=True, root_dse=root_dse, **self.TRUST(ca.cert))
                self.assert_login(d, "PASS")
                self.assertTrue(slapd.binds())
                self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])
        with self.subTest("CA not trusted"):
            slapd, d = self.start(tls=refuse_clear, starttls=True)
            for _ in range(2):  # the second request does not bind on the connection of the first one
                self.assert_login(d, "FAIL")
            self.assertEqual(slapd.binds(), [])

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_skip_starttls(self):
        """LDAP_SKIP_STARTTLS=1: the binds in clear text and a warning on stderr; ldaps:// keeps TLS, no warning."""
        self.stderr_log = self.scratch_file("skip.log", "")
        slapd, d = self.start(LDAP_SKIP_STARTTLS="1")
        self.assert_login(d, "PASS")
        self.assertIn((READER, False), slapd.binds())
        with open(self.stderr_log, errors="replace") as f:
            self.assertIn(CLEAR_TEXT_WARNING, f.read())
        ca = self.ca()
        self.stderr_log = self.scratch_file("ldaps.log", "")
        slapd, d = self.start(tls=self.ldaps(ca), LDAP_SKIP_STARTTLS="1", **self.TRUST(ca.cert))
        self.assert_login(d, "PASS")
        self.assertTrue(slapd.binds())
        self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])
        with open(self.stderr_log, errors="replace") as f:
            self.assertNotIn(CLEAR_TEXT_WARNING, f.read())

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_after_a_reconnect(self):
        """slapd closes the idle connection: the new connection of the back-end starts TLS before its bind."""
        ca = self.ca()
        self.stderr_log = self.scratch_file("reconnect.log", "")
        slapd = self.slapd(tls=self.ldaps(ca, "security simple_bind=1\nidletimeout 1\n"), starttls=True)
        extra = setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", **self.TRUST(ca.cert)})
        d = self.start_daemon(POLICY.substitute(module=self.module(slapd.url, extra + "\t\tchilds min = 1\n"
                                                                   "\t\tchilds max = 1\n"),
                                                staff=STAFF, base=BASE, last=WIDE - 1))
        self.assertEqual(self.login(d), "PASS")
        wait_for_idle_close(slapd)
        self.assertEqual(self.login(d), "PASS")
        with open(self.stderr_log, errors="replace") as f:  # one of the two reconnect paths
            self.assertRegex(f.read(), "ldap connection detected dead|ldap retry, due to bind failure")
        self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_server_certificate_name_is_checked(self):
        """ldaps:// and StartTLS: the back-end checks the CA and the name of the server certificate, with a line on
        stderr for a failed check; cafile and capath name the CA."""
        cases = []
        for starttls in (False, True):
            for case, slapd, options, passes, text in self.certificate_cases(starttls):
                self.stderr_log = self.scratch_file(f"verify-{starttls}-{case}.log", "")
                env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "TLS_OPTIONS": options}
                module = self.module(slapd.url, setenv(env))
                d = self.start_daemon(POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1))
                cases.append((starttls, case, d, self.stderr_log, passes, text))
        for (starttls, case, _, log, passes, text), statuses in zip(
                cases, concurrently(lambda case: self.logins(case[2]), cases)):
            with self.subTest(starttls=starttls, case=case):
                self.stderr_log = log
                self.assert_logins(statuses, "PASS" if passes else "FAIL")
                with open(self.stderr_log, errors="replace") as f:
                    if text:
                        self.assertIn(text, f.read())

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_tls_handshake_over_a_second_boundary(self):
        """ldaps:// and StartTLS: a TLS handshake that takes less than 0.6 s but has a full second in it passes with the
        default LDAP_CONNECT_TIMEOUT of 1 s (IO::Socket::SSL counts the handshake time in whole seconds)."""
        ca = self.ca()
        for starttls in (False, True):
            with self.subTest(starttls=starttls):
                slapd = self.slapd(tls=self.ldaps(ca), starttls=starttls)
                proxy = SecondBoundaryProxy(slapd.port, limit=0.45)
                self.addCleanup(proxy.stop)
                self.stderr_log = self.scratch_file(f"boundary-{starttls}.log", "")
                url = f"{slapd.scheme}://127.0.0.1:{proxy.port}"
                options = f"cafile => {perl_string(ca.cert)}, sslversion => 'tlsv1_2'"
                extra = setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "TLS_OPTIONS": options})
                d = self.start_daemon(POLICY.substitute(module=self.module(url, extra + "\t\tchilds min = 1\n"
                                                                           "\t\tchilds max = 1\n"),
                                                        staff=STAFF, base=BASE, last=WIDE - 1))
                for _ in range(5):
                    # a new connection of the back-end; its ClientHello comes about 0.3 s before a full second
                    proxy.drop()
                    select.select([], [], [], (0.7 - time.time()) % 1)
                    self.assert_login(d, "PASS")
                    if proxy.forced:
                        break
                self.assertTrue(proxy.forced, "the proxy held no TLS handshake answer")

    def test_ldapi_without_tls(self):
        """ldapi:// (a Unix socket): no StartTLS, also by default, and no clear text warning."""
        slapd = self.ldapi_slapd()
        self.stderr_log = self.scratch_file("ldapi.log", "")
        extra = setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw"})
        d = self.start_daemon(POLICY.substitute(module=self.module(slapd.ldapi_url, extra), staff=STAFF, base=BASE,
                                                last=WIDE - 1))
        self.assert_login(d, "PASS")
        with open(self.stderr_log, errors="replace") as f:
            self.assert_ldapi_binds(slapd, f.read())

    def test_ad_root_dse(self):
        """The root DSE of AD: the server type is microsoft, and its default filter (sAMAccountName) finds alice."""
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        module = (f'\tmavis module = external {{\n\t\tsetenv LDAP_HOSTS = "{peer.url}"\n'
                  f'\t\tsetenv LDAP_BASE = "{BASE}"\n\t\tsetenv LDAP_USER = "{READER}"\n'
                  f'\t\tsetenv LDAP_PASSWD = "readerpw"\n\t\tsetenv LDAP_SKIP_STARTTLS = "1"\n'
                  f'\t\texec = "{PERL}" "perl" "{LDAP_PERL}"\n\t}}\n')
        d = self.start_daemon(module + "\tuser backend = mavis\n\tpap backend = mavis\n"
                                       "\truleset { rule everyone { script { permit } } }\n")
        self.assertEqual(self.login(d), "PASS")

    def test_no_root_dse_message(self):
        """Without the root DSE the back-end writes one line to stderr."""
        self.stderr_log = self.scratch_file("perl-ldap.log", "")
        _, d = self.start(root_dse=f'by dn.exact="{READER}" none by * read')
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        with open(self.stderr_log, errors="replace") as f:
            self.assertIn("no root DSE: the LDAP server type is generic", f.read())

    def test_password_change_without_extension(self):
        """A server that does not offer the password modify extension: FAIL for the password change, no change."""
        _, d = self.start(acl=NO_PASSWORD_MODIFY)
        with d.connect() as c:
            r = c.ascii_login("carol", "", data=["carolpw", "newpw", "newpw"])
        self.assertEqual((r.statuses[-1], r.server_msg), ("FAIL", "Password change is unsupported.\n"), r)
        for password, status in (("carolpw", "PASS"), ("newpw", "FAIL")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.pap("carol", password).status_name, status)


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(perl_ldap(), "no Net::LDAP or IO::Socket::SSL for Perl")
class LdapPerlOldCase(LdapHarness, DaemonTestCase):
    """mavis_tacplus_ldap.pl (or SCRIPT) in the daemon; a subclass sets SERVER_TYPE (LDAP_SERVER_TYPE) and has the
    tests."""

    CONFIG = None
    SERVER_TYPE = "generic"
    SCRIPT = LDAP_PERL_OLD

    def start(self, url, stderr_log=None, stub=False, settings="", **env):
        """The daemon with mavis_tacplus_ldap.pl on url; stderr_log: see perl_exec(), stub: the stub back-end is the
        next MAVIS module, settings: lines of the realm, env: for the back-end."""
        # one child, so a change of its state shows in its next request
        module = f"""
	mavis module ldap = external {{
		setenv LDAP_SERVER_TYPE = "{self.SERVER_TYPE}"
		setenv LDAP_HOSTS = "{url}"
		setenv LDAP_BASE = "{BASE}"
		setenv LDAP_USER = "{READER}"
		setenv LDAP_PASSWD = "readerpw"
		setenv FLAG_CHPW = "1"
{setenv(env)}		childs min = 1
		childs max = 1
		exec = {perl_exec(self, self.SCRIPT, stderr_log)}
	}}
"""
        return self.start_daemon(settings + module + (Stub.module(childs=(1, 1)) if stub else "") + """
	user backend = mavis
	login backend = mavis chpass
	pap backend = mavis
	authentication fallback = permit
	user rescue {
		fallback-only
		password pap = clear rescuepw
	}
	ruleset { rule { script { permit } } }
""")


class PasswordInTheDirectory:
    """The daemon keeps no password of a user of LdapPerlOldCase: a password that changes in the directory applies at
    once. The daemon keeps the user for 120 s; the logins are in that period. env(): for the back-end."""

    def env(self):
        return {"LDAP_SKIP_STARTTLS": "1"}

    def test_new_password_in_the_directory(self):
        slapd = self.slapd()
        d = self.start(slapd.url, settings="\tmavis cache timeout = 120\n", **self.env())
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        libldap_set_password(slapd.url, ALICE, "alicepw", "alicenew")
        for password, status in (("alicepw", "FAIL"), ("alicenew", "PASS")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.pap("alice", password).status_name, status)


class LdapPerlNoRootDse(LdapPerlOldCase):
    """mavis_tacplus_ldap.pl with LDAP_SERVER_TYPE = generic, and a root DSE that the user cannot read."""

    def test_no_root_dse_password_change(self):
        """A server that does not give the root DSE to the user: the password change with the extension.

        Without the root DSE the back-end does not know if the server has the password modify extension. It must not
        write a crypt() hash: with a two-character salt only the first eight characters of the password count.
        """
        slapd = self.slapd(root_dse=f'by dn.exact="uid=carol,ou=people,{BASE}" none by * read')
        d = self.start(slapd.url, LDAP_SKIP_STARTTLS="1")
        with d.connect() as c:
            r = c.ascii_login("carol", "", data=["carolpw", "Abcdef12suffix", "Abcdef12suffix"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
        for password, status in (("Abcdef12suffix", "PASS"), ("Abcdef12", "FAIL"), ("carolpw", "FAIL")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.pap("carol", password).status_name, status)


class LdapPerlTacacsSchema(LdapPerlOldCase):
    """mavis_tacplus_ldap.pl with LDAP_SERVER_TYPE = tacacs_schema; its default filter needs the tacacsAccount class."""

    SERVER_TYPE = "tacacs_schema"

    def test_tacacs_client_without_quotes(self):
        """tacacsClient goes to TACCLIENT without quotes: tac_plus reads "deny" before an address only outside quotes."""
        gina = person("gina", "objectClass: tacacsAccount\ntacacsClient: deny 192.0.2.0/24\ntacacsClient: 10.0.0.0/8\n")
        slapd = self.slapd(gina)
        env = dict(sanitizer_env(), LDAP_SERVER_TYPE="tacacs_schema", LDAP_HOSTS=slapd.url, LDAP_BASE=BASE,
                   LDAP_USER=READER, LDAP_PASSWD="readerpw", LDAP_SKIP_STARTTLS="1")
        p = subprocess.run([PERL, LDAP_PERL_OLD], input=b"0 TACPLUS\n4 gina\n8 ginapw\n49 AUTH\n=\n",
                           capture_output=True, env=env, timeout=30, check=False)
        lines = p.stdout.decode("utf-8", "replace").splitlines()
        self.assertTrue(lines and lines[-1].startswith("="), p)
        pairs = dict(line.split(" ", 1) for line in lines[:-1] if line)
        self.assertEqual(pairs.get("46"), "deny 192.0.2.0/24,10.0.0.0/8", p)

    def test_authorize_only_with_a_group_the_list_cannot_carry(self):
        """FLAG_AUTHORIZE_ONLY: a tacacsMember that the list cannot carry fails the answer, not passes it on."""
        hugo = person("hugo", "objectClass: tacacsAccount\ntacacsMember: ops\ntacacsMember: x\\\n")
        slapd = self.slapd(hugo)
        env = dict(sanitizer_env(), LDAP_SERVER_TYPE="tacacs_schema", LDAP_HOSTS=slapd.url, LDAP_BASE=BASE,
                   LDAP_USER=READER, LDAP_PASSWD="readerpw", LDAP_SKIP_STARTTLS="1", FLAG_AUTHORIZE_ONLY="1")
        p = subprocess.run([PERL, LDAP_PERL_OLD], input=b"0 TACPLUS\n4 hugo\n8 hugopw\n49 AUTH\n=\n",
                           capture_output=True, env=env, timeout=30, check=False)
        lines = p.stdout.decode("utf-8", "replace").splitlines()
        self.assertTrue(lines and lines[-1].startswith("="), p)
        pairs = dict(line.split(" ", 1) for line in lines[:-1] if line)
        # MAVIS_FINAL (0): the next module does not get the request
        self.assertEqual((pairs.get("6"), lines[-1]), ("NAK", "=0"), p)

    def test_expired_password(self):
        """The password of frank expired (shadowExpire); alice has no tacacsAccount class."""
        d = self.start(self.slapd().url, LDAP_SKIP_STARTTLS="1")
        for user, password, status in (("erin", "erinpw", "PASS"), ("erin", "wrong", "FAIL"),
                                       ("frank", "frankpw", "FAIL"), ("alice", "alicepw", "FAIL")):
            with self.subTest(user=user, password=password), d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, status)

    def test_authorize_only(self):
        """FLAG_AUTHORIZE_ONLY: the back-end does not check the password, the next module does, in every request."""
        d = self.start(self.slapd().url, stub=True, LDAP_SKIP_STARTTLS="1", FLAG_AUTHORIZE_ONLY="1")
        Stub(d).set(users={"erin": {"password": "stubpw"}, "frank": {"password": "stubpw"}})
        for user, password, status in (("erin", "wrong", "FAIL"), ("erin", "erinpw", "FAIL"),
                                       ("erin", "stubpw", "PASS"), ("frank", "stubpw", "PASS")):
            with self.subTest(user=user, password=password), d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, status)


class LdapPerlGeneric(PasswordInTheDirectory, LdapPerlOldCase):
    """mavis_tacplus_ldap.pl with LDAP_SERVER_TYPE = generic."""

    def test_user_name_with_filter_escapes(self):
        """The user name is one value in the filter: "\\69" in it does not find alice, a lone "\\" is no back-end
        error."""
        assert_user_name_is_a_filter_value(self, self.start(self.slapd().url, LDAP_SKIP_STARTTLS="1"))

    def test_new_password_in_the_directory_after_a_password_change(self):
        """The password of the change dialog: the daemon keeps no hash of it."""
        slapd = self.slapd()
        d = self.start(slapd.url, settings="\tmavis cache timeout = 120\n", **self.env())
        with d.connect() as c:
            r = c.ascii_login("alice", "", data=["alicepw", "Abcdef12", "Abcdef12"])
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
        libldap_set_password(slapd.url, ALICE, "Abcdef12", "alicenew")
        # ASCII logins: the password of the change dialog is the login password
        for password, status in (("Abcdef12", "FAIL"), ("alicenew", "PASS")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.ascii_login("alice", password).status_name, status)

    def test_shadow_expire(self):
        """shadowExpire -1 does not expire (shadow(5)), shadowExpire 1 expired in 1970."""
        d = self.start(self.slapd().url, LDAP_SKIP_STARTTLS="1")
        for user, password, status in (("grace", "gracepw", "PASS"), ("grace", "wrong", "FAIL"),
                                       ("heidi", "heidipw", "FAIL")):
            with self.subTest(user=user, password=password), d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, status)

    def test_memberof_after_the_groups_of_an_earlier_module(self):
        """USE_MEMBEROF: the groups of the request (from an earlier module) stay, the LDAP groups come after them."""
        ldif = person("quinn", f"objectClass: extensibleObject\nmemberOf: cn=tacacsops,ou=groups,{BASE}\n")
        ldif += person("rita", f"objectClass: extensibleObject\nmemberOf: cn=tacacsx\\,y,ou=groups,{BASE}\n")
        slapd = self.slapd(ldif)
        env = dict(sanitizer_env(), LDAP_SERVER_TYPE="generic", LDAP_HOSTS=slapd.url, LDAP_BASE=BASE,
                   LDAP_USER=READER, LDAP_PASSWD="readerpw", LDAP_SKIP_STARTTLS="1", USE_MEMBEROF="1")

        def answer(user):
            request = f'0 TACPLUS\n4 {user}\n8 {user}pw\n49 AUTH\n47 "staff"\n1 "cn=staff"\n=\n'
            p = subprocess.run([PERL, LDAP_PERL_OLD], input=request.encode(), capture_output=True, env=env,
                               timeout=30, check=False)
            lines = p.stdout.decode("utf-8", "replace").splitlines()
            self.assertTrue(lines and lines[-1].startswith("="), p)
            return dict(line.split(" ", 1) for line in lines[:-1] if " " in line), p

        pairs, p = answer("quinn")
        self.assertEqual((pairs.get("6"), pairs.get("47"), pairs.get("1")),
                         ("ACK", '"staff","ops"', f'"cn=staff","cn=tacacsops,ou=groups,{BASE}"'), p)
        # the earlier groups do not hide a group that the list cannot carry
        pairs, p = answer("rita")
        self.assertEqual(pairs.get("6"), "NAK", p)

    def test_user_name_with_a_backslash(self):
        """The search filter has the user name with its escapes (RFC 4515): the user ab\\cd logs in."""
        user = (f"\ndn: uid=ab\\5Ccd,ou=people,{BASE}\nobjectClass: inetOrgPerson\nuid: ab\\cd\ncn: ab\nsn: ab\n"
                "userPassword: abpw\n")
        d = self.start(self.slapd(user).url, LDAP_SKIP_STARTTLS="1")
        with d.connect() as c:
            self.assertEqual(c.pap("ab\\cd", "abpw").status_name, "PASS")

    @unittest.skipUnless(ppolicy_module(), "no ppolicy module for slapd")
    def test_password_change_that_the_password_policy_refuses(self):
        """ppolicy refuses the new password (too short): FAIL with the message of the server, not a backend error."""
        policy = (f"\ndn: ou=policies,{BASE}\nobjectClass: organizationalUnit\nou: policies\n"
                  f"\ndn: cn=default,ou=policies,{BASE}\nobjectClass: device\nobjectClass: pwdPolicy\ncn: default\n"
                  "pwdAttribute: userPassword\npwdAllowUserChange: TRUE\npwdCheckQuality: 2\npwdMinLength: 20\n")
        slapd = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))),
                      policy + person("rita"), modules_more=ppolicy_module(),
                      database=f'overlay ppolicy\nppolicy_default "cn=default,ou=policies,{BASE}"')
        self.addCleanup(slapd.stop)
        slapd.start()
        d = self.start(slapd.url, LDAP_SKIP_STARTTLS="1")
        with d.connect() as c:
            r = c.ascii_login("rita", "", data=["ritapw", "Newpw123", "Newpw123"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        self.assertIn("quality", r.server_msg, r)
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        dn = f"uid=rita,ou=people,{BASE}"
        self.assertEqual((ldap_bind(slapd.url, dn, "ritapw"), ldap_bind(slapd.url, dn, "Newpw123")), (True, False))

    def test_authorize_only_password_change_attributes(self):
        """FLAG_AUTHORIZE_ONLY: the password change goes to the next module with the attributes of the server type.
        tacacs_schema: tacacsClient, tacacsMember and tacacsProfile, also with FLAG_USE_MEMBEROF; another type with
        memberOf (FLAG_USE_MEMBEROF or USE_MEMBEROF, implied by microsoft): the memberOf groups only; generic without
        memberOf: no groups and no profile. The DN shows that the back-end found tina in each case."""
        tina = person("tina", "objectClass: tacacsAccount\nobjectClass: extensibleObject\ntacacsClient: 10.0.0.0/8\n"
                      f"tacacsMember: ops\ntacacsProfile: {{ x = y }}\nmemberOf: cn=tacacsnet,ou=groups,{BASE}\n")
        slapd = self.slapd(tina)
        base = dict(sanitizer_env(), LDAP_SERVER_TYPE="generic", LDAP_HOSTS=slapd.url, LDAP_BASE=BASE, LDAP_USER=READER,
                    LDAP_PASSWD="readerpw", LDAP_SKIP_STARTTLS="1", FLAG_AUTHORIZE_ONLY="1")
        tacacs = {"46": "10.0.0.0/8", "47": '"ops"', "48": "{ x = y }"}
        memberof = {"47": '"net"', "1": f'"cn=tacacsnet,ou=groups,{BASE}"'}
        microsoft = {"LDAP_SERVER_TYPE": "microsoft", "LDAP_FILTER": "(uid=%s)", "LDAP_FILTER_CHPW": "(uid=%s)"}
        request = b"0 TACPLUS\n4 tina\n8 tinapw\n49 CHPW\n50 Newpw123\n=\n"
        for env, expected in (({"LDAP_SERVER_TYPE": "tacacs_schema"}, tacacs),
                              ({"LDAP_SERVER_TYPE": "tacacs_schema", "FLAG_USE_MEMBEROF": "1"}, tacacs),
                              ({"FLAG_USE_MEMBEROF": "1"}, memberof), ({"USE_MEMBEROF": "1"}, memberof),
                              (microsoft, memberof), ({}, {})):
            with self.subTest(**env):
                p = subprocess.run([PERL, LDAP_PERL_OLD], input=request, capture_output=True, env={**base, **env},
                                   timeout=30, check=False)
                lines = p.stdout.decode("utf-8", "replace").splitlines()
                self.assertTrue(lines and lines[-1].startswith("="), p)
                pairs = dict(line.split(" ", 1) for line in lines[:-1] if " " in line)
                # MAVIS_DOWN (16): the next module gets the request
                self.assertEqual((pairs.get("6"), lines[-1]), ("NFD", "=16"), p)
                self.assertEqual(pairs.get("5"), f"uid=tina,ou=people,{BASE}", p)
                self.assertEqual({k: pairs[k] for k in ("46", "47", "48", "1") if k in pairs}, expected, p)


class LdapPerlAds(PasswordInTheDirectory, LdapPerlOldCase):
    """mavis_tacplus_ads.pl (mavis_tacplus_ldap.pl with LDAP_SERVER_TYPE = microsoft) against slapd: the filters find
    users by uid. Only the binds and searches of AUTH run; the password change of AD needs a DC (test_ldapmavis_ad.py)."""

    SERVER_TYPE = "microsoft"
    SCRIPT = LDAP_PERL_ADS

    def env(self):
        return {"LDAP_SKIP_STARTTLS": "1", "LDAP_FILTER": "(uid=%s)", "LDAP_FILTER_CHPW": "(uid=%s)"}


class PasswordChangeFlag(LdapHarness):
    """mavis_tacplus_ldap.pl changes passwords only with FLAG_CHPW; without it, it refuses the change request."""

    CONFIG = None

    def start(self, flag_chpw, stub=False, ldif="", **env):
        """stub: the stub back-end is the next MAVIS module; ldif: more entries; env: for the back-end. self.ldap is
        the slapd."""
        self.ldap = self.slapd(ldif)
        return self.start_daemon(f"""
	mavis module = external {{
		setenv LDAP_HOSTS = "{self.ldap.url}"
		setenv LDAP_BASE = "{BASE}"
		setenv LDAP_USER = "{READER}"
		setenv LDAP_PASSWD = "readerpw"
		setenv LDAP_SKIP_STARTTLS = "1"
{setenv({"LDAP_SERVER_TYPE": "generic", **env, "FLAG_CHPW": "1" if flag_chpw else None})}		exec = "{PERL}" "perl" "{LDAP_PERL_OLD}"
	}}
{Stub.module(childs=(1, 1)) if stub else ""}
	user backend = mavis
	login backend = mavis chpass
	pap backend = mavis
{self.POLICY}""")

    def change(self, d, old, action, user="carol"):
        """The password change of user from old to Newpw123: an ASCII login with an empty password, or CHPASS."""
        with d.connect() as c:
            if action == "login":
                return c.ascii_login(user, "", data=[old, "Newpw123", "Newpw123"])
            s = c.session()
            return s.dialog(s.start(user=user, action=2), {"GETDATA": [old], "GETPASS": ["Newpw123", "Newpw123"]})

    def assert_password(self, d, password, user):
        """user logs in with password only: not with Newpw123 or <user>pw, whichever password is not."""
        for pw, status in ((password, "PASS"), ({f"{user}pw": "Newpw123"}.get(password, f"{user}pw"), "FAIL")):
            with d.connect() as c:
                self.assertEqual(c.pap(user, pw).status_name, status, pw)

    def test_without_flag_chpw(self):
        """The change request fails with a message, also with the right old password, and the password stays.

        One daemon for all cases; case i changes the password of carol<i> (carolpw in a label is carol<i>pw)."""
        cases = [(action, old) for action in ("login", "chpass") for old in ("wrongpw", "carolpw")]
        users = [f"carol{i}" for i in range(len(cases))]
        d = self.start(flag_chpw=False, ldif="".join(map(person, users)))
        for user, (action, old) in zip(users, cases):
            with self.subTest(action=action, old=old):
                r = self.change(d, old.replace("carol", user), action, user=user)
                self.assertEqual(r.status_name, "FAIL", r)
                self.assertIn("Password change is not supported.", r.server_msg)
                self.assert_password(d, f"{user}pw", user)

    def test_with_flag_chpw(self):
        """FLAG_CHPW = 1: a wrong old password fails, the right one changes the password.

        One daemon for all cases; case i changes the password of carol<i> (carolpw in a label is carol<i>pw)."""
        cases = [(action, *case) for action in ("login", "chpass")
                 for case in (("wrongpw", "FAIL", "carolpw"), ("carolpw", "PASS", "Newpw123"))]
        users = [f"carol{i}" for i in range(len(cases))]
        d = self.start(flag_chpw=True, ldif="".join(map(person, users)))
        for user, (action, old, status, password) in zip(users, cases):
            with self.subTest(action=action, old=old):
                self.assertEqual(self.change(d, old.replace("carol", user), action, user=user).status_name, status)
                self.assert_password(d, password.replace("carol", user), user)

    def next_module(self, d, user, action):
        """The stub changes the password of user: the change request goes to the stub and the LDAP password stays.
        The old password is that of the stub, not that of LDAP."""
        Stub(d).set(users={user: {"password": "stubpw", "new_password": "Newpw123"}})
        before = Stub(d).count(type="CHPW", user=user)
        r = self.change(d, "stubpw", action, user=user)
        self.assertEqual(r.status_name, "PASS", r)
        self.assertEqual(Stub(d).count(type="CHPW", user=user) - before, 1)
        self.assertTrue(ldap_bind(self.ldap.url, f"uid={user},ou=people,{BASE}", f"{user}pw"))

    def test_user_that_the_filter_does_not_find(self):
        """FLAG_CHPW and FLAG_AUTHORIZE_ONLY unset: LDAP_FILTER_CHPW does not find carol, so the next module gets the
        password change."""
        d = self.start(flag_chpw=False, stub=True, LDAP_FILTER_CHPW="(&(uid=%s)(description=nochpw))")
        for action in ("login", "chpass"):
            with self.subTest(action=action):
                self.next_module(d, "carol", action)

    def test_authorize_only(self):
        """FLAG_AUTHORIZE_ONLY: the next module gets the password change, also with FLAG_CHPW, and also for heidi and
        frank, whose password expired in LDAP (shadowExpire). REQUIRE_AD_GROUP_PREFIX checks only the memberOf groups
        (FLAG_USE_MEMBEROF, implied by microsoft) and not for tacacs_schema; carol is in no group. A group that the list
        cannot carry (hugo) refuses the change."""
        prefix = {"FLAG_USE_MEMBEROF": "1", "REQUIRE_AD_GROUP_PREFIX": "1"}
        for flag_chpw, env, users in ((False, {}, ("carol", "heidi")), (True, {}, ("carol", "heidi")),
                                      (False, {"REQUIRE_AD_GROUP_PREFIX": "1"}, ("carol",)),
                                      (False, dict(prefix, LDAP_SERVER_TYPE="tacacs_schema"), ("frank",))):
            d = self.start(flag_chpw=flag_chpw, stub=True, FLAG_AUTHORIZE_ONLY="1", **env)
            for user in users:
                with self.subTest(flag_chpw=flag_chpw, user=user, **env):
                    self.next_module(d, user, "chpass")
        hugo = person("hugo", "objectClass: tacacsAccount\ntacacsMember: ops\ntacacsMember: x\\\n")
        microsoft = {"LDAP_SERVER_TYPE": "microsoft", "LDAP_FILTER": "(uid=%s)", "LDAP_FILTER_CHPW": "(uid=%s)",
                     "REQUIRE_AD_GROUP_PREFIX": "1"}
        for user, env in (("carol", prefix), ("carol", microsoft), ("hugo", {"LDAP_SERVER_TYPE": "tacacs_schema"})):
            with self.subTest("refused", user=user, **env):
                d = self.start(flag_chpw=False, stub=True, ldif=hugo, FLAG_AUTHORIZE_ONLY="1", **env)
                self.assertEqual(self.change(d, f"{user}pw", "chpass", user=user).status_name, "FAIL")
                self.assertEqual(Stub(d).count(type="CHPW"), 0)
        with self.subTest("without FLAG_AUTHORIZE_ONLY"):
            d = self.start(flag_chpw=True, stub=True)
            r = self.change(d, "heidipw", "chpass", user="heidi")
            self.assertEqual(r.status_name, "FAIL", r)
            self.assertIn("Password has expired.", r.server_msg)
            self.assertEqual(Stub(d).count(type="CHPW"), 0)


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(perl_ldap(), "no Net::LDAP or IO::Socket::SSL for Perl")
class LdapPerlPasswordChangeFlag(PasswordChangeFlag, DaemonTestCase):
    POLICY = "\truleset { rule { script { permit } } }\n"


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(perl_ldap(), "no Net::LDAP or IO::Socket::SSL for Perl")
@unittest.skipUnless(os.access(os.path.join(prefix(), "sbin", "tac_plus"), os.X_OK), "no tac_plus")
class LdapPerlPasswordChangeFlagTacPlus(PasswordChangeFlag, DaemonTestCase):
    """The same for tac_plus, the daemon this back-end is for."""

    PROGRAM = "tac_plus"
    TEMPLATE = config.TAC_PLUS
    # each password check asks the back-end; the banner keeps subst_magic() away from an empty format (a separate fix)
    POLICY = ("\tmavis cache timeout = 0\n"
              "\thost = banner {\n\t\taddress = 127.0.0.1/32\n\t\tkey = $key\n\t\twelcome banner = \"Welcome\\n\"\n\t}\n")


def ldap_bind(url, dn, password):
    """True if a simple bind as dn with password succeeds (Net::LDAP)."""
    script = "my $l = Net::LDAP->new($ARGV[0]) or exit 2; exit($l->bind($ARGV[1], password => $ARGV[2])->code ? 1 : 0)"
    rc = subprocess.run([PERL, "-MNet::LDAP", "-e", script, url, dn, password], timeout=30, check=False).returncode
    if rc not in (0, 1):
        raise AssertionError(f"no connection to {url}")
    return rc == 0


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(perl_ldap(), "no Net::LDAP or IO::Socket::SSL for Perl")
class LdapPerlOldChangeOrder(LdapHarness, DaemonTestCase):
    """mavis_tacplus_ldap.pl with FLAG_CHPW: the checks of the answer come before the password change."""

    CONFIG = None

    def start(self, slapd, hosts=None, stub=False, **env):
        """The daemon with mavis_tacplus_ldap.pl and FLAG_CHPW on slapd (hosts: LDAP_HOSTS); stub: the stub back-end
        is the next MAVIS module; env: for the back-end."""
        return self.start_daemon(f"""
	mavis module = external {{
		setenv LDAP_HOSTS = "{hosts or slapd.url}"
		setenv LDAP_BASE = "{BASE}"
		setenv LDAP_USER = "{READER}"
		setenv LDAP_PASSWD = "readerpw"
		setenv LDAP_SKIP_STARTTLS = "1"
		setenv FLAG_CHPW = "1"
{setenv(env)}		childs min = 1
		childs max = 1
		exec = "{PERL}" "perl" "{LDAP_PERL_OLD}"
	}}
{Stub.module(childs=(1, 1)) if stub else ""}
	user backend = mavis
	login backend = mavis chpass
	pap backend = mavis
	ruleset {{ rule {{ script {{ permit }} }} }}
""")

    @unittest.skipUnless(ppolicy_module(), "no ppolicy module for slapd")
    def test_password_change_after_a_reset(self):
        """ppolicy with pwdMustChange: after a reset the user can change the password, but not search.

        The back-end cannot read the attributes for the checks as the user. The answer is FAIL (not a backend error),
        and the password does not change.
        """
        policy = (f"\ndn: ou=policies,{BASE}\nobjectClass: organizationalUnit\nou: policies\n"
                  f"\ndn: cn=default,ou=policies,{BASE}\nobjectClass: device\nobjectClass: pwdPolicy\ncn: default\n"
                  "pwdAttribute: userPassword\npwdMustChange: TRUE\npwdAllowUserChange: TRUE\n")
        slapd = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))),
                      policy + person("rita", "pwdReset: TRUE\n"), modules_more=ppolicy_module(),
                      database=f'overlay ppolicy\nppolicy_default "cn=default,ou=policies,{BASE}"')
        self.addCleanup(slapd.stop)
        slapd.start()
        d = self.start(slapd, LDAP_SERVER_TYPE="generic")
        with d.connect() as c:
            r = c.ascii_login("rita", "", data=["ritapw", "Newpw123", "Newpw123"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        dn = f"uid=rita,ou=people,{BASE}"
        self.assertEqual((ldap_bind(slapd.url, dn, "ritapw"), ldap_bind(slapd.url, dn, "Newpw123")), (True, False))

    def test_entry_that_the_user_cannot_read(self):
        """A password change finds no entry in the attribute search: a backend error, no change, and the back-end
        answers again."""
        dn = f"uid=heidi,ou=people,{BASE}"
        slapd = self.slapd(acl=f'access to dn.exact="{dn}" attrs=objectClass by * none\n')
        d = self.start(slapd, LDAP_SERVER_TYPE="generic")
        for _ in range(2):
            with d.connect() as c:
                r = c.ascii_login("heidi", "", data=["heidipw", "Newpw123", "Newpw123"])
            self.assertEqual(r.statuses[-1], "ERROR", r)
        self.assertEqual((ldap_bind(slapd.url, dn, "heidipw"), ldap_bind(slapd.url, dn, "Newpw123")), (True, False))
        # FLAG_AUTHORIZE_ONLY: a login (no password change) still goes to the next module
        d = self.start(slapd, stub=True, LDAP_SERVER_TYPE="generic", FLAG_AUTHORIZE_ONLY="1")
        Stub(d).set(users={"heidi": {"password": "stubpw"}})
        with d.connect() as c:
            self.assertEqual(c.pap("heidi", "stubpw").status_name, "PASS")

    def test_wrong_old_password_of_an_expired_account(self):
        """A wrong old password gets FAIL before the back-end tells that the account expired."""
        for server_type, user in (("tacacs_schema", "frank"), ("generic", "heidi")):
            with self.subTest(user=user):
                d = self.start(self.slapd(), LDAP_SERVER_TYPE=server_type)
                with d.connect() as c:
                    r = c.ascii_login(user, "", data=["wrong", "Newpw123", "Newpw123"])
                self.assertEqual(r.statuses[-1], "FAIL", r)
                self.assertNotIn("expired", r.server_msg, r)

    def test_shadow_expire_that_only_the_user_reads(self):
        """The back-end reads the attributes as the user, as for a login: LDAP_USER cannot read shadowExpire."""
        slapd = self.slapd(acl="access to attrs=shadowExpire by self read by * none\n")
        d = self.start(slapd, LDAP_SERVER_TYPE="generic")
        with d.connect() as c:
            r = c.ascii_login("heidi", "", data=["heidipw", "Newpw123", "Newpw123"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        dn = f"uid=heidi,ou=people,{BASE}"
        self.assertEqual((ldap_bind(slapd.url, dn, "heidipw"), ldap_bind(slapd.url, dn, "Newpw123")), (True, False))

    def test_groups_of_the_server_that_changes_the_password(self):
        """FLAG_CACHE_CONNECTION keeps a connection to a second server; the groups come from the first one.

        The first server of LDAP_HOSTS changes the password. It is down at the first login, so the back-end keeps
        a connection to the second one. On the second server lou is in tacacsops, on the first one he is not.
        """
        def lou(group):
            return person("lou", f"objectClass: extensibleObject\nmemberOf: cn={group},ou=groups,{BASE}\n")
        second = self.slapd(lou("tacacsops"))
        first = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))),
                      lou("staff"))
        self.addCleanup(first.stop)
        # no listener on the port of first until first.start(): the daemon's connections are refused
        d = self.start(second, f"{first.url} {second.url}", LDAP_SERVER_TYPE="generic", USE_MEMBEROF="1",
                       REQUIRE_AD_GROUP_PREFIX="1", FLAG_CACHE_CONNECTION="1")
        with d.connect() as c:
            self.assertEqual(c.pap("lou", "loupw").status_name, "PASS")
        first.start()
        with d.connect() as c:
            r = c.ascii_login("lou", "", data=["loupw", "Newpw123", "Newpw123"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        dn = f"uid=lou,ou=people,{BASE}"
        self.assertEqual((ldap_bind(first.url, dn, "loupw"), ldap_bind(first.url, dn, "Newpw123")), (True, False))

    def test_password_change_filter_of_the_server_that_changes_the_password(self):
        """FLAG_CACHE_CONNECTION keeps a connection to a second server; LDAP_FILTER_CHPW applies on the first one.

        The first server of LDAP_HOSTS changes the password. It is down at the first login, so the back-end keeps
        a connection to the second one. On the first server lou has tacacsFlag staticpasswd, which the default
        LDAP_FILTER_CHPW of tacacs_schema excludes: the change goes to the next module, here none. kim has no flag.
        """
        for user, flag, status in (("lou", "tacacsFlag: staticpasswd\n", "FAIL"), ("kim", "", "PASS")):
            with self.subTest(user=user):
                second = self.slapd(person(user, "objectClass: tacacsAccount\n"))
                first = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))),
                              person(user, f"objectClass: tacacsAccount\n{flag}"))
                self.addCleanup(first.stop)
                # no listener on first.url before first.start(): connections to it are refused
                d = self.start(second, f"{first.url} {second.url}", LDAP_SERVER_TYPE="tacacs_schema",
                               FLAG_CACHE_CONNECTION="1")
                with d.connect() as c:
                    self.assertEqual(c.pap(user, f"{user}pw").status_name, "PASS")
                first.start()
                with d.connect() as c:
                    r = c.ascii_login(user, "", data=[f"{user}pw", "Newpw123", "Newpw123"])
                self.assertEqual(r.statuses[-1], status, r)
                dn = f"uid={user},ou=people,{BASE}"
                changed = status == "PASS"
                self.assertEqual((ldap_bind(first.url, dn, f"{user}pw"), ldap_bind(first.url, dn, "Newpw123")),
                                 (not changed, changed))
                self.assertTrue(ldap_bind(second.url, dn, f"{user}pw"))
                # no LDAP_FILTER_CHPW search on the cached connection to the second server
                with open(second.log, errors="replace") as f:
                    self.assertNotIn("tacacsFlag=staticpasswd", f.read())

    def test_refused_password_change_microsoft(self):
        """LDAP_SERVER_TYPE microsoft: a refused answer sends no modify of unicodePwd (slapd would refuse it)."""
        slapd = self.slapd()
        d = self.start(slapd, LDAP_SERVER_TYPE="microsoft", LDAP_FILTER="(uid=%s)", LDAP_FILTER_CHPW="(uid=%s)",
                       REQUIRE_AD_GROUP_PREFIX="1")
        with d.connect() as c:
            r = c.ascii_login("tess", "", data=["tesspw", "Newpw123", "Newpw123"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        with open(slapd.log, errors="replace") as f:
            self.assertNotIn(" MOD ", f.read())

    def test_refused_password_change(self):
        """hugo has a tacacsMember that the list cannot carry, frank and heidi expired, tess has no tacacs group.

        ivan is in tacacsx\\,y: the group name before the escaped comma ends with a backslash, and the list cannot
        carry it.
        """
        hugo = person("hugo", "objectClass: tacacsAccount\ntacacsMember: ops\ntacacsMember: x\\\n")
        hugo += person("ivan", f"objectClass: extensibleObject\nmemberOf: cn=tacacsx\\,y,ou=groups,{BASE}\n")
        cases = (("tacacs_schema", "hugo", {}), ("tacacs_schema", "frank", {}), ("generic", "heidi", {}),
                 ("generic", "tess", {"USE_MEMBEROF": "1", "REQUIRE_AD_GROUP_PREFIX": "1"}),
                 ("generic", "ivan", {"USE_MEMBEROF": "1"}))
        # without the password modify extension in the root DSE the back-end refuses the change
        no_extension = NO_PASSWORD_MODIFY
        for (server_type, user, env), acl in [(case, "") for case in cases] + [(cases[2], no_extension)]:
            with self.subTest(user=user, acl=acl):
                slapd = self.slapd(hugo, acl=acl)
                d = self.start(slapd, LDAP_SERVER_TYPE=server_type, **env)
                with d.connect() as c:
                    r = c.ascii_login(user, "", data=[f"{user}pw", "Newpw123", "Newpw123"])
                self.assertEqual(r.statuses[-1], "FAIL", r)
                dn = f"uid={user},ou=people,{BASE}"
                self.assertEqual((ldap_bind(slapd.url, dn, f"{user}pw"), ldap_bind(slapd.url, dn, "Newpw123")),
                                 (True, False))


class LdapPerlOldStartTls(LdapPerlOldCase):
    """mavis_tacplus_ldap.pl with LDAP_SERVER_TYPE = generic: StartTLS on ldap:// URLs."""

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_by_default(self):
        """StartTLS before all binds, also on the new connection of a password change; no StartTLS: backend error."""
        ca = self.ca()
        with self.subTest("StartTLS"):
            slapd = self.slapd(tls=self.ldaps(ca, "security simple_bind=1\n"), starttls=True)
            d = self.start(slapd.url, TLS_OPTIONS=f"cafile => {perl_string(ca.cert)}")
            self.assert_login(d, "PASS")
            with d.connect() as c:
                r = c.ascii_login("carol", "", data=["carolpw", "newpw", "newpw"])
            self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
            with d.connect() as c:
                self.assertEqual(c.pap("carol", "newpw").status_name, "PASS")
            self.assertIn(("uid=carol,ou=people," + BASE, True), slapd.binds())
            self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])
        with self.subTest("no StartTLS"):
            slapd = self.slapd()
            self.assert_login(self.start(slapd.url), "FAIL")
            self.assertEqual(slapd.binds(), [])

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_after_a_reconnect(self):
        """FLAG_CACHE_CONNECTION, slapd closes the idle connection: the new connection starts TLS before its bind."""
        ca = self.ca()
        slapd = self.slapd(tls=self.ldaps(ca, "security simple_bind=1\nidletimeout 1\n"), starttls=True)
        d = self.start(slapd.url, FLAG_CACHE_CONNECTION="1", TLS_OPTIONS=f"cafile => {perl_string(ca.cert)}")
        self.assert_login(d, "PASS")
        wait_for_idle_close(slapd)
        self.assert_login(d, "PASS")
        self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])

    def test_skip_starttls(self):
        """LDAP_SKIP_STARTTLS=1: the binds in clear text, and a warning on stderr."""
        log = self.scratch_file("perl-ldap-old.log", "")
        slapd = self.slapd()
        self.assert_login(self.start(slapd.url, log, LDAP_SKIP_STARTTLS="1"), "PASS")
        self.assertIn((READER, False), slapd.binds())
        with open(log, errors="replace") as f:
            self.assertIn(CLEAR_TEXT_WARNING, f.read())

    def test_failed_starttls_stops_the_connection(self):
        """After a failed StartTLS the next request makes a new connection, also with FLAG_CACHE_CONNECTION."""
        peer = StartTlsPeer()
        self.addCleanup(peer.stop)
        d = self.start(peer.url, FLAG_CACHE_CONNECTION="1")
        for _ in range(2):
            self.assert_login(d, "FAIL")
        self.assertGreaterEqual(peer.hellos, 2)
        self.assertEqual(peer.after_failure, [])

    def test_ldapi_without_tls(self):
        """ldapi:// (a Unix socket): no StartTLS, also by default and for a password change, and no clear text
        warning."""
        slapd = self.ldapi_slapd()
        log = self.scratch_file("ldapi.log", "")
        d = self.start(slapd.ldapi_url, log)
        self.assert_login(d, "PASS")
        with d.connect() as c:
            r = c.ascii_login("carol", "", data=["carolpw", "newpw", "newpw"])
        self.assertEqual(r.statuses[-1], "PASS", r)
        with d.connect() as c:
            self.assertEqual(c.pap("carol", "newpw").status_name, "PASS")
        with open(log, errors="replace") as f:
            self.assert_ldapi_binds(slapd, f.read())

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_server_certificate_is_checked(self):
        """ldaps:// and StartTLS: by default the back-end checks the CA and the name of the server certificate.

        A failed check is a backend error with a line on stderr; "verify => 'none'" in TLS_OPTIONS turns it off.
        """
        cases = []
        for starttls in (False, True):
            for case, slapd, options, passes, text in self.certificate_cases(starttls):
                log = self.scratch_file(f"verify-{starttls}-{case}.log", "")
                cases.append((starttls, case, self.start(slapd.url, log, TLS_OPTIONS=options), log, passes, text))
        for (starttls, case, _, log, passes, text), statuses in zip(
                cases, concurrently(lambda case: self.logins(case[2]), cases)):
            with self.subTest(starttls=starttls, case=case):
                self.assert_logins(statuses, "PASS" if passes else "FAIL")
                with open(log, errors="replace") as f:
                    if text:
                        self.assertIn(text, f.read())

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_password_change_server_certificate(self):
        """A password change connects to the first server of LDAP_HOSTS: the back-end checks its certificate too.

        The login gets the second server, because the back-end does not trust the CA of the first one.
        """
        trusted, untrusted = self.ca(), self.ca()
        first, second = self.slapd(tls=self.ldaps(untrusted)), self.slapd(tls=self.ldaps(trusted))
        log = self.scratch_file("chpw-verify.log", "")
        d = self.start(f"{first.url} {second.url}", log, TLS_OPTIONS=f"cafile => {perl_string(trusted.cert)}")
        self.assert_login(d, "PASS")
        with d.connect() as c:
            r = c.ascii_login("carol", "", data=["carolpw", "newpw", "newpw"])
        self.assertNotEqual(r.statuses[-1], "PASS", r)
        self.assertEqual(first.binds(), [])
        with open(log, errors="replace") as f:
            self.assertIn("no connection to the LDAP server: SSL connect attempt failed", f.read())


class LdapPerlOldPasswordChange(LdapPerlOldCase):
    """mavis_tacplus_ldap.pl with LDAP_SERVER_TYPE = generic: the password change and the password modify extension."""

    def test_password_modify_extension(self):
        """The back-end changes the password only with the extension; without it, FAIL and no change.

        A crypt() hash with a two-character salt would count only the first eight characters of the new password.
        """
        for acl, status in (("", "PASS"), (NO_PASSWORD_MODIFY, "FAIL")):
            with self.subTest(acl=acl):
                d = self.start(self.slapd(acl=acl).url, LDAP_SKIP_STARTTLS="1")
                with d.connect() as c:
                    r = c.ascii_login("carol", "", data=["carolpw", "Abcdef12suffix", "Abcdef12suffix"])
                self.assertEqual(r.statuses[-1], status, r)
                if status == "FAIL":
                    self.assertEqual(r.server_msg, "Password change is unsupported.\n", r)
                changed = status == "PASS"
                for password, ok in (("Abcdef12suffix", changed), ("Abcdef12", False), ("carolpw", not changed)):
                    with self.subTest(password=password), d.connect() as c:
                        self.assertEqual(c.pap("carol", password).status_name, "PASS" if ok else "FAIL")


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(perl_ldap(), "no Net::LDAP or IO::Socket::SSL for Perl")
class LdapPerlAuthOnly(LdapHarness, DaemonTestCase):
    """mavis_ldap_authonly.pl: StartTLS on ldap:// URLs (through its standard input and output), and the user cache of the
    daemon."""

    CONFIG = None

    def results(self, url, count=1, **env):
        """The AV_A_RESULT of count logins of alice in one back-end process, and its stderr; env: for the back-end."""
        # not from the caller: the TLS settings of the tests
        inherited = {k: v for k, v in os.environ.items() if k not in ("TLS_OPTIONS", "LDAP_SKIP_STARTTLS")}
        env = {**inherited, "LDAP_HOSTS": url, "LDAP_BASE": BASE, "LDAP_USER": READER, "LDAP_PASSWD": "readerpw",
               **env}
        p = subprocess.run([PERL, LDAP_PERL_AUTHONLY], input=b"4 alice\n8 alicepw\n49 AUTH\n=\n" * count,
                           capture_output=True, env=env, timeout=60, check=False)
        replies = p.stdout.decode().split("\n=")[:-1]
        return [dict(re.findall(r"(?m)^(\d+) (.*)$", r)).get("6") for r in replies], p.stderr.decode()

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_by_default(self):
        """StartTLS before all binds; a server without StartTLS is a backend error, and no bind follows."""
        ca = self.ca()
        slapd = self.slapd(tls=self.ldaps(ca, "security simple_bind=1\n"), starttls=True)
        self.assertEqual(self.results(slapd.url, TLS_OPTIONS=f"cafile => {perl_string(ca.cert)}")[0], ["ACK"])
        self.assertTrue(slapd.binds())
        self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])
        slapd = self.slapd()
        self.assertEqual(self.results(slapd.url)[0], ["ERR"])
        self.assertEqual(slapd.binds(), [])

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_after_a_reconnect(self):
        """FLAG_CACHE_CONNECTION, slapd closes the idle connection: the new connection starts TLS before its bind."""
        ca = self.ca()
        slapd = self.slapd(tls=self.ldaps(ca, "security simple_bind=1\nidletimeout 1\n"), starttls=True)
        env = {**os.environ, "LDAP_HOSTS": slapd.url, "LDAP_BASE": BASE, "LDAP_USER": READER,
               "LDAP_PASSWD": "readerpw", "FLAG_CACHE_CONNECTION": "1",
               "TLS_OPTIONS": f"cafile => {perl_string(ca.cert)}"}
        with subprocess.Popen([PERL, LDAP_PERL_AUTHONLY], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL, env=env) as p:
            watchdog = threading.Timer(60, p.kill)
            watchdog.start()
            try:
                for i in range(2):
                    if i:
                        wait_for_idle_close(slapd)
                    p.stdin.write(b"4 alice\n8 alicepw\n49 AUTH\n=\n")
                    p.stdin.flush()
                    reply = b""
                    while not re.search(rb"(?m)^=\d+\n", reply):
                        line = p.stdout.readline()
                        self.assertTrue(line, "the back-end exited")
                        reply += line
                    self.assertRegex(reply, rb"(?m)^6 ACK$")
            finally:
                watchdog.cancel()
                p.kill()
        self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])

    def test_user_name_with_filter_escapes(self):
        """The user name is one value in the filter: "\\69" in it does not find alice (NFD for the next module), a
        lone "\\" is no back-end error."""
        slapd = self.slapd()
        env = {**os.environ, "LDAP_HOSTS": slapd.url, "LDAP_BASE": BASE, "LDAP_USER": READER,
               "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"}
        for user, expected in (("al\\69ce", "NFD"), ("alice\\", "NFD"), ("alice", "ACK")):
            with self.subTest(user=user):
                p = subprocess.run([PERL, LDAP_PERL_AUTHONLY], input=f"4 {user}\n8 alicepw\n49 AUTH\n=\n".encode(),
                                   capture_output=True, env=env, timeout=60, check=False)
                self.assertEqual(dict(re.findall(r"(?m)^(\d+) (.*)$", p.stdout.decode())).get("6"), expected, p)

    def test_skip_starttls(self):
        """LDAP_SKIP_STARTTLS=1: the binds in clear text, and a warning on stderr."""
        slapd = self.slapd()
        results, stderr = self.results(slapd.url, LDAP_SKIP_STARTTLS="1")
        self.assertEqual(results, ["ACK"])
        self.assertIn((READER, False), slapd.binds())
        self.assertIn(CLEAR_TEXT_WARNING, stderr)

    def test_failed_starttls_stops_the_connection(self):
        """After a failed StartTLS the next request makes a new connection, also with FLAG_CACHE_CONNECTION."""
        peer = StartTlsPeer()
        self.addCleanup(peer.stop)
        self.assertEqual(self.results(peer.url, 2, FLAG_CACHE_CONNECTION="1")[0], ["ERR", "ERR"])
        self.assertGreaterEqual(peer.hellos, 2)
        self.assertEqual(peer.after_failure, [])

    def test_ldapi_without_tls(self):
        """ldapi:// (a Unix socket): no StartTLS, also by default, and no clear text warning."""
        slapd = self.ldapi_slapd()
        results, stderr = self.results(slapd.ldapi_url)
        self.assertEqual(results, ["ACK"], stderr)
        self.assert_ldapi_binds(slapd, stderr)

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_server_certificate_is_checked(self):
        """ldaps:// and StartTLS: by default the back-end checks the CA and the name of the server certificate.

        A failed check is a backend error (ERR) with a line on stderr; "verify => 'none'" in TLS_OPTIONS turns it off.
        """
        for starttls in (False, True):
            for case, slapd, options, passes, text in self.certificate_cases(starttls):
                with self.subTest(starttls=starttls, case=case):
                    env = {} if options is None else {"TLS_OPTIONS": options}
                    results, stderr = self.results(slapd.url, **env)
                    self.assertEqual(results, ["ACK" if passes else "ERR"], stderr)
                    if text:
                        self.assertIn(text, stderr)

    def test_new_password_in_the_directory(self):
        """In the daemon: it keeps no password of the user, a password that changes in the directory applies at once.

        The daemon keeps the user for 120 s; the logins are in that period.
        """
        slapd = self.slapd()
        d = self.start_daemon(f"""
	mavis cache timeout = 120
	mavis module = external {{
{setenv({"LDAP_HOSTS": slapd.url, "LDAP_BASE": BASE, "LDAP_USER": READER, "LDAP_PASSWD": "readerpw",
         "LDAP_SKIP_STARTTLS": "1"})}		exec = {perl_exec(self, LDAP_PERL_AUTHONLY)}
	}}
	user backend = mavis
	login backend = mavis
	pap backend = mavis
	ruleset {{ rule {{ script {{ permit }} }} }}
""")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")
        libldap_set_password(slapd.url, ALICE, "alicepw", "alicenew")
        for password, status in (("alicepw", "FAIL"), ("alicenew", "PASS")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.pap("alice", password).status_name, status)


@unittest.skipUnless(perl_ldap(), "no Net::LDAP or IO::Socket::SSL for Perl")
class PerlSkipStartTlsValue(unittest.TestCase):
    def test_invalid_value(self):
        """LDAP_SKIP_STARTTLS other than 0 or 1: the Perl back-ends do not start."""
        for script in (LDAP_PERL, LDAP_PERL_OLD, LDAP_PERL_AUTHONLY):
            for value in ("", "yes", "2"):
                with self.subTest(script=os.path.basename(script), value=value):
                    env = {**os.environ, "LDAP_HOSTS": "ldap://127.0.0.1:1", "LDAP_SKIP_STARTTLS": value}
                    p = subprocess.run([PERL, script], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                       stderr=subprocess.PIPE, env=env, timeout=60, check=False)
                    self.assertNotEqual(p.returncode, 0)
                    self.assertIn(f"invalid LDAP_SKIP_STARTTLS: '{value}' (0 or 1)", p.stderr.decode())


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(python_ldap3(), f"no ldap3 module for {PYTHON}")
class LdapPythonServerName(LdapHarness, DaemonTestCase):
    """mavis_tacplus_ldap.py, through its standard input and output: the certificate check for an IP address URL."""

    CONFIG = None
    ENTRY = ("\ndn: uid=ivan,ou=people,$base\nobjectClass: inetOrgPerson\nobjectClass: posixAccount\nuid: ivan\n"
             "cn: Ivan\nsn: Ivan\nuidNumber: 1005\ngidNumber: 1005\nhomeDirectory: /home/ivan\nuserPassword: ivanpw\n")

    def result(self, url, tls_options):
        """The AV_A_RESULT of a login of ivan, and the stderr of the back-end."""
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LDAP_", "TLS_", "FLAG_"))}
        env.update(LDAP_HOSTS=url, LDAP_BASE=BASE, LDAP_USER=READER, LDAP_PASSWD="readerpw", TLS_OPTIONS=tls_options)
        p = subprocess.run([PYTHON, LDAP_PYTHON], input=b"0 TACPLUS\n4 ivan\n8 ivanpw\n49 AUTH\n=\n",
                           capture_output=True, env=env, timeout=60, check=False)
        return dict(re.findall(r"(?m)^(\d+) (.*)$", p.stdout.decode())).get("6"), p.stderr.decode()

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_valid_names_for_an_ip_address_url(self):
        """An ldaps://127.0.0.1 URL: valid_names adds a DNS name of the certificate, and the CA check stays."""
        ca = self.ca()
        entries = string.Template(self.ENTRY).substitute(base=BASE)
        trusted = f"ca_certs_file={ca.cert!r}"
        # the default certificate has IP:127.0.0.1 and DNS:localhost
        slapd = self.slapd(tls=self.ldaps(ca), ldif=entries)
        self.assertTrue(slapd.url.startswith("ldaps://127.0.0.1:"), slapd.url)
        status, stderr = self.result(slapd.url, trusted)
        self.assertEqual(status, "ACK" if ldap3_matches_ip() else "ERR", stderr)
        cert, key = ca.issue("dns-only", "/O=tactest/CN=localhost", server=True, san="DNS:localhost")
        conf = (f"TLSCACertificateFile {slapd_arg(ca.cert)}\nTLSCertificateFile {slapd_arg(cert)}\n"
                f"TLSCertificateKeyFile {slapd_arg(key)}\n")
        slapd = self.slapd(tls=conf, ldif=entries)
        cases = ((trusted, "ERR"),
                 (f"{trusted}, valid_names=['localhost']", "ACK"),
                 (f"{trusted}, valid_names=['ldap.example.org']", "ERR"),
                 ("valid_names=['localhost']", "ERR"))
        for options, status in cases:
            with self.subTest(options=options):
                result, stderr = self.result(slapd.url, options)
                self.assertEqual(result, status, stderr)


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(python_ldap3(), f"no ldap3 module for {PYTHON}")
class LdapPython(ExternalAsk, LdapPasswordStateTests, SameServerPasswordChangeTests, LdapTests, DaemonTestCase):
    """mavis_tacplus_ldap.py; slapd with "security simple_bind=1" refuses simple binds without TLS."""
    CONFIG = None
    # ResourceWarning: a socket that the back-end did not close
    COMMAND = (PYTHON, "-W", "always::ResourceWarning", LDAP_PYTHON)
    USER_FILTER = "(&(objectClass=inetOrgPerson)(uid={}))"
    REFUSED_BIND_MESSAGE = "Permission denied.\n"
    FIXED_CHILDS = FIXED_CHILDS
    SECOND_CONNECTION_AFTER = READER
    NO_CHECK = (("TLS_OPTIONS", "validate=ssl.CERT_NONE"),)
    # StartTLS is mandatory by default; None keeps the LDAP_SKIP_STARTTLS=1 of start() away
    STARTTLS = {"LDAP_SKIP_STARTTLS": None}
    exe = None
    SCOPES = ("SUBTREE", "LEVEL", "BASE")
    LITERAL_STAR_USER = "PASS"

    def module(self, url, extra):
        command = f'"{self.exe}" "python3"' if self.exe else f'"{PYTHON}" "python3" "{LDAP_PYTHON}"'
        return MODULE.substitute(module="external", url=url, base=BASE, uid="{}", extra=extra,
                                 exec=command)

    @staticmethod
    def TRUST(cafile):
        # ldap3 compares only the DNS names of the certificate with the host
        return {"TLS_OPTIONS": f"ca_certs_file={cafile!r}, valid_names=['localhost']"}

    def start(self, ldif="", policy="", tls="", *, starttls_default=False, **kwargs):
        """See LdapTests.start(); a slapd without TLS gets LDAP_SKIP_STARTTLS=1, unless starttls_default is set."""
        if not tls and not starttls_default:
            kwargs.setdefault("LDAP_SKIP_STARTTLS", "1")
        return super().start(ldif, policy, tls, **kwargs)

    # the memberOf walk of the Python back-end reaches each group at its shallowest depth too
    test_memberof_depth_order = LdapMt.test_memberof_depth_order

    def test_resolve_gids_without_gid(self):
        """alice has no gidNumber: the answer has no GIDS, so "resolve gids" of the groups module keeps her TACMEMBER."""
        _, d = self.start(settings="\tmavis module = groups {\n\t\tresolve gids = yes\n"
                                   "\t\tresolve gids attribute = TACMEMBER\n\t}\n")
        with d.connect() as c:
            r = c.ascii_login("alice", "alicepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "netadmins in staff\n"), r)

    def test_new_password_with_a_control_character(self):
        """A password change to a password with a TAB (SASLprep refuses it): FAIL, not a backend error, no change."""
        slapd, d = self.start()
        with d.connect() as c:
            r = c.ascii_login("carol", "", data=["carolpw", "tab\tpw", "tab\tpw"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("carol", "carolpw").status_name, "PASS")
        with open(slapd.log, errors="replace") as f:
            self.assertNotIn("PASSMOD", f.read())

    def test_utf8_with_a_latin1_stream_encoding(self):
        """PYTHONIOENCODING=latin-1: the back-end reads UTF-8. zoë logs in with päss; the name qz 0xff gets no search."""
        user, password = "zoë", "päss"
        b64 = {k: base64.b64encode(v.encode()).decode() for k, v in (("user", user), ("password", password))}
        zoe = (f"\ndn: uid=zoe,ou=people,{BASE}\nobjectClass: inetOrgPerson\nuid: zoe\nuid:: {b64['user']}\n"
               f"cn: zoe\nsn: zoe\nuserPassword:: {b64['password']}\n")
        slapd, d = self.start(ldif=zoe, PYTHONIOENCODING="latin-1")
        with d.connect() as c:
            self.assertEqual(c.pap(user, password).status_name, "PASS")
        with d.connect() as c:
            self.assertEqual(c.pap(b"qz\xff", "x").status_name, "FAIL")
        with open(slapd.log, errors="replace") as f:
            self.assertNotIn("uid=qz", f.read())

    @unittest.skip("ldap3 takes no DN in an LDAP_HOSTS URL: the back-end exits at the start")
    def test_password_change_with_a_url_that_has_a_dn(self):
        pass

    test_password_change_after_the_server_refuses_new_connections = (
        LdapPerl.test_password_change_after_the_server_refuses_new_connections)

    def test_memberof_depth_limit_searches(self):
        """memberOf: the walk gives the groups of the last level it may give, but does not search their parents.

        Depth 1: nora is in l3, l3 is in zz. Depth 2: nora is in cyc-a, cyc-a in cyc-b, cyc-b in zz.
        """
        for depth, chain, motd in (("1", ("l3", "zz"), "l3\n"), ("2", ("cyc-a", "cyc-b", "zz"), "cycle\n")):
            ldif = person("nora", f"objectClass: extensibleObject\nmemberOf: cn={chain[0]},ou=groups,{BASE}\n")
            for name, parent in zip(chain, chain[1:] + (None,)):
                ldif += f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: groupOfNames\nobjectClass: extensibleObject\n"
                ldif += f"cn: {name}\nmember: cn=nobody,{BASE}\n"
                ldif += f"memberOf: cn={parent},ou=groups,{BASE}\n" if parent else ""
            with self.subTest(depth=depth):
                slapd, d = self.start(ldif=ldif, LDAP_NESTED_GROUP_DEPTH=depth)
                with d.connect() as c:
                    r = c.ascii_login("nora", "norapw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", motd), r)
                with open(slapd.log, errors="replace") as f:
                    log = f.read()
                bases = [n for n in chain if re.search(rf'SRCH base="cn={n},ou=groups,{BASE}" scope=0 ', log, re.I)]
                self.assertEqual(bases, list(chain[:int(depth) - 1]))

    def test_group_depth_overlapping_paths(self):
        """Depth 2, una is in ga and gb, ga is in gb, gb is in l3: l3 is two levels from una, in both search orders."""
        groups = {"ga": "uid=una,ou=people,{base}", "gb": "uid=una,ou=people,{base}\nmember: cn=ga,ou=groups,{base}",
                  "l3": "cn=gb,ou=groups,{base}"}
        for order in (("ga", "gb", "l3"), ("gb", "ga", "l3")):
            ldif = person("una") + "".join(f"\ndn: cn={g},ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: {g}\n"
                                           f"member: {groups[g].format(base=BASE)}\n" for g in order)
            with self.subTest(order=order):
                _, d = self.start(ldif=ldif, LDAP_NESTED_GROUP_DEPTH="2")
                with d.connect() as c:
                    r = c.ascii_login("una", "unapw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", "l3\n"), r)

    def capture_stderr(self, name):
        """The next start() runs the back-end through a script that writes its stderr to the file name.

        MAVIS logs the stderr of the back-end to syslog only.
        """
        log = self.scratch_file(name + ".log", "")
        self.exe = self.scratch_file(name + ".sh",
                                     f'#!/bin/sh\nexec "{PYTHON}" "{LDAP_PYTHON}" 2>>"{log}"\n', mode=0o755)
        return log

    def count_connections(self, name):
        """The next start() runs the back-end through COUNT_CONNECTIONS; returns count(d).

        count(d) is the number of ldap3.Connection objects in the back-end of daemon d.
        """
        out = self.scratch_file(name + ".count", "")
        os.remove(out)
        script = self.scratch_file(name + ".py", COUNT_CONNECTIONS)
        self.exe = self.scratch_file(name + ".sh",
                                     f'#!/bin/sh\nexec "{PYTHON}" "{script}" "{LDAP_PYTHON}" "{out}"\n', mode=0o755)

        def count(d):
            os.kill(backend_pid(d, LDAP_PYTHON), signal.SIGUSR1)
            deadline = time.monotonic() + 10
            while not os.path.exists(out):
                if time.monotonic() > deadline:
                    raise AssertionError("the back-end did not count its connections")
                time.sleep(0.1)
            with open(out) as f:
                n = int(f.read())
            os.remove(out)
            return n
        return count

    def stderr(self, log, text=None):
        """The stderr of the back-end; with text, wait up to 10 s until it shows text."""
        deadline = time.monotonic() + 10
        while True:
            with open(log, errors="replace") as f:
                content = f.read()
            if text is None or text in content or time.monotonic() > deadline:
                return content
            time.sleep(0.1)

    def test_list_values(self):
        """A quote, a comma or a line break in a directory value stays in that one value of TACMEMBER or SSHKEY.

        milo is in the posixGroup x","admins, nina has a quote in the
        comment of her SSH key, pete has a line break in his. None of them
        is a member of admins, and all can log in. The back-end logs the
        value it cannot send.
        """
        log = self.capture_stderr("list")
        _, d = self.start()
        # without OpenSSL the daemon has no ssh-key, so the SSH keys fail the profile
        for user in ("milo", "nina", "pete") if "openssl" in features() else ("milo",):
            with self.subTest(user=user), d.connect() as c:
                r = c.ascii_login(user, user + "pw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", ""), r)
        if "openssl" in features():
            message = "user pete: SSHKEY value skipped: the list cannot carry it"
            self.assertIn(message, self.stderr(log, message))

    def test_memberof_with_an_escaped_comma(self):
        """A group DN with an escaped comma is one MEMBEROF value, as the server sent it.

        The default LDAP_MEMBEROF_REGEX gives the TACMEMBER value e\\ (up
        to the escaped comma), which the list cannot carry: the answer fails,
        with a message. The other regex gives e, which the motd shows.
        """
        message = "user kiri: TACMEMBER value refused: the list cannot carry it"
        for i, regex in enumerate((None, "^cn=([a-z]+).*")):
            with self.subTest(regex=regex):
                log = self.capture_stderr(f"comma-{i}")
                _, d = self.start(**({"LDAP_MEMBEROF_REGEX": regex} if regex else {}))
                with d.connect() as c:
                    r = c.ascii_login("kiri", "kiripw")
                if regex:
                    self.assertEqual((r.status_name, r.server_msg), ("PASS", "escaped, member e\n"), r)
                    self.assertNotIn(message, self.stderr(log))
                else:
                    self.assertEqual(r.status_name, "FAIL", r)
                    self.assertIn(message, self.stderr(log, message))

    def test_list_value_refused(self):
        """A TACMEMBER or MEMBEROF value that the list cannot carry, quoted or not, makes the answer a FAIL.

        The back-end does not drop the group: a rule that denies by it
        cannot miss it. uma is in a posixGroup with a line break in a cn,
        una has a memberOf with a line break, uta is in a posixGroup with a
        cn that has a comma and ends with a backslash.
        """
        lines = base64.b64encode(b"two\nlines").decode()
        dn = base64.b64encode(f"cn=two\nlines,ou=groups,{BASE}".encode()).decode()
        ldif = (f"\ndn: uid=uma,ou=people,{BASE}\nobjectClass: inetOrgPerson\nobjectClass: posixAccount\n"
                "uid: uma\ncn: uma\nsn: uma\nuidNumber: 5002\ngidNumber: 5000\nhomeDirectory: /home/uma\n"
                f"userPassword: umapw\n\ndn: cn=two-lines,ou=groups,{BASE}\nobjectClass: posixGroup\n"
                f"cn: two-lines\ncn:: {lines}\ngidNumber: 5003\nmemberUid: uma\n"
                + person("una", f"objectClass: extensibleObject\nmemberOf:: {dn}\n")
                + f"\ndn:: {dn}\nobjectClass: organizationalRole\ncn:: {lines}\n"
                + f"\ndn: uid=uta,ou=people,{BASE}\nobjectClass: inetOrgPerson\nobjectClass: posixAccount\n"
                "uid: uta\ncn: uta\nsn: uta\nuidNumber: 5004\ngidNumber: 5000\nhomeDirectory: /home/uta\n"
                f"userPassword: utapw\n\ndn: cn=comma-backslash,ou=groups,{BASE}\nobjectClass: posixGroup\n"
                "cn: comma-backslash\ncn: b,c\\\ngidNumber: 5004\nmemberUid: uta\n")
        log = self.capture_stderr("refused")
        # an unknown user gets PASS_ADD on this device, a user with a malformed list does not
        trusting = ("\tdevice trusting {\n\t\taddress = 127.0.11.5\n\t\tkey = tactest\n"
                    "\t\tpermit if-authenticated = yes\n\t}\n")
        _, d = self.start(ldif=ldif, settings=trusting if LINUX else "")
        for user, attribute in (("uma", "TACMEMBER"), ("una", "MEMBEROF"), ("uta", "TACMEMBER")):
            with self.subTest(user=user), d.connect() as c:
                self.assertEqual(c.ascii_login(user, user + "pw").status_name, "FAIL")
                message = f"user {user}: {attribute} value refused: the list cannot carry it"
                self.assertIn(message, self.stderr(log, message))
            if LINUX:
                with self.subTest(user=user, request="authorization"), d.connect(source="127.0.11.5") as c:
                    self.assertEqual(c.author(user, ["service=shell", "cmd="]).status_name, "FAIL")

    def test_ssh_key_not_utf8(self):
        """A sshPublicKey that is not UTF-8 is skipped with a message; as TACMEMBER (LDAP_TACMEMBER) it is refused."""
        key = base64.b64encode(b"ssh-ed25519 \xff\xfe").decode()
        ldif = person("vic", f"objectClass: extensibleObject\nsshPublicKey:: {key}\n")
        # LDAP_SKIP_GROUPOFNAMES=0: TACMEMBER comes from the LDAP_TACMEMBER attribute
        for i, (env, status, message) in enumerate((
                ({}, "PASS", "user vic: SSHKEY value skipped: the list cannot carry it"),
                ({"LDAP_TACMEMBER": "sshPublicKey", "LDAP_SKIP_GROUPOFNAMES": "0"}, "FAIL",
                 "user vic: TACMEMBER value refused: the list cannot carry it"))):
            with self.subTest(env=env):
                log = self.capture_stderr(f"not-utf8-{i}")
                _, d = self.start(ldif=ldif, **env)
                with d.connect() as c:
                    self.assertEqual(c.ascii_login("vic", "vicpw").status_name, status)
                self.assertIn(message, self.stderr(log, message))

    def test_no_memberof_without_groups(self):
        """A memberOf that LDAP_MEMBEROF_FILTER takes away completely gives no MEMBEROF, not one empty value."""
        _, d = self.start(LDAP_MEMBEROF_FILTER="^cn=nothing,")
        with d.connect() as c:
            r = c.ascii_login("kiri", "kiripw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", ""), r)

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_starttls_default(self):
        """ldap://: StartTLS before all binds, also if the root DSE does not offer it; a failure is a backend error."""
        ca = self.ca()
        refuse_clear = self.ldaps(ca, "security simple_bind=1\n")
        # anonymous clients do not see the root DSE, so it does not offer StartTLS to them
        hidden = self.ldaps(ca, 'security simple_bind=1\naccess to dn.base="" by users read by * none\n')
        cases = (("CA not trusted", refuse_clear, {}, "FAIL"),
                 ("CA trusted", refuse_clear, self.TRUST(ca.cert), "PASS"),
                 ("root DSE hidden, CA not trusted", hidden, {}, "FAIL"),
                 ("root DSE hidden", hidden, self.TRUST(ca.cert), "PASS"))
        for i, (name, slapd_tls, env, status) in enumerate(cases):
            with self.subTest(name):
                log = self.capture_stderr(f"default-{i}")
                slapd, d = self.start(tls=slapd_tls, starttls=True, **env)
                self.assert_login(d, status)
                if status == "FAIL":
                    self.assertEqual(slapd.binds(), [])
                    self.assertIn("StartTLS: ", self.stderr(log))
                else:
                    self.assertTrue(slapd.binds())
                    self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])
                self.assertNotIn(CLEAR_TEXT_WARNING, self.stderr(log))
        for name, env in (("no StartTLS on the server", {}), ("LDAP_SKIP_STARTTLS=0", {"LDAP_SKIP_STARTTLS": "0"})):
            with self.subTest(name):
                log = self.capture_stderr("plain" + "-0" * bool(env))
                slapd, d = self.start(starttls_default=True, **env)
                self.assert_login(d, "FAIL")
                self.assertEqual(slapd.binds(), [])
                self.assertIn("StartTLS: ", self.stderr(log))

    @unittest.skip("this back-end does not read USE_STARTTLS: see test_starttls_default and test_skip_starttls")
    def test_starttls_required(self):
        pass

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_skip_starttls(self):
        """LDAP_SKIP_STARTTLS=1 sends the binds in clear text, with a warning; USE_STARTTLS does not change that."""
        ca = self.ca()
        for name, env in (("LDAP_SKIP_STARTTLS", {}), ("USE_STARTTLS", {"USE_STARTTLS": "1"})):
            with self.subTest(name):
                log = self.capture_stderr(name)
                slapd, d = self.start(tls=self.ldaps(ca), starttls=True, LDAP_SKIP_STARTTLS="1", **env)
                self.assert_login(d, "PASS")
                self.assertIn((READER, False), slapd.binds())
                self.assertIn(CLEAR_TEXT_WARNING, self.stderr(log, CLEAR_TEXT_WARNING))

    def test_starttls_without_offer(self):
        """A failed StartTLS also without an offer in the root DSE: StartTLS is the only operation.

        LDAP_HOSTS without a URL scheme is ldap:// too.
        """
        for scheme in ("ldap://", ""):
            with self.subTest(scheme=scheme):
                peer = StartTlsPeer(offer=False)
                self.addCleanup(peer.stop)
                url = scheme + peer.url[len("ldap://"):]
                # with LDAP_USER: a bind as LDAP_USER before StartTLS would show in peer.ops
                extra = setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw"})
                d = self.start_daemon(POLICY.substitute(module=self.module(url, extra), staff=STAFF, base=BASE,
                                                        last=WIDE - 1))
                for _ in range(2):
                    self.assert_login(d, "FAIL")
                self.assertGreaterEqual(peer.hellos, 2)
                # no bind, search or other extended request before or after StartTLS; 0x42 is unbind
                self.assertEqual(set(peer.ops) - {0x42}, {"1.3.6.1.4.1.1466.20037"})
                self.assertEqual(peer.after_failure, [])

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_ca_path_with_quotes(self):
        """ca_certs_file keeps a CA path with quotes and a backslash: TLS_OPTIONS is Python source."""
        ca = tls.CA("it's \"a\" \\t")
        self.addCleanup(ca.remove)
        _, d = self.start(tls=self.ldaps(ca), **self.TRUST(ca.cert))
        self.assert_login(d, "PASS")

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_clear_text_warning(self):
        """A connection without TLS gives a warning on stderr before the bind; ldaps:// gives none."""
        log = self.capture_stderr("ldap")
        _, d = self.start()
        self.assert_login(d, "PASS")
        self.assertIn(CLEAR_TEXT_WARNING, self.stderr(log, CLEAR_TEXT_WARNING))
        ca = self.ca()
        log = self.capture_stderr("ldaps")
        slapd, d = self.start(tls=self.ldaps(ca), **self.TRUST(ca.cert))
        self.assert_login(d, "PASS")
        self.assertEqual(slapd.url[:8], "ldaps://")
        self.assertNotIn(CLEAR_TEXT_WARNING, self.stderr(log))

    @unittest.skipUnless(LINUX, "the open files of the back-end are found through /proc")
    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_failed_starttls_closes_the_connection(self):
        """Each login after a failed StartTLS tries a new connection; the back-end has no socket at the FAIL reply.

        The ssl module closes the socket after a failed handshake. After a refused StartTLS, the garbage collector of
        Python also closes it, but later: a count of the open files after more logins does not see the difference.
        Limit: tac_plus-ng sends a FAIL 1 s late, so a close in that second also passes.
        """
        for case in ("failed handshake", "no StartTLS on the server"):
            with self.subTest(case):
                log = self.capture_stderr(case.replace(" ", "-"))
                if case == "failed handshake":
                    _, d = self.start(tls=self.ldaps(self.ca()), starttls=True)
                else:
                    _, d = self.start(starttls_default=True)
                for i in range(10):
                    self.assertEqual(self.login(d), "FAIL")
                    self.assertEqual(self.stderr(log).count("StartTLS: "), i + 1, "StartTLS errors of the back-end")
                    pids = backend_pids(d, LDAP_PYTHON)
                    self.assertTrue(pids, "no back-end process")
                    # also a socket after shutdown(): a closed TCP connection leaves /proc/net/tcp
                    self.assertEqual({pid: socket_inodes(pid) for pid in pids}, dict.fromkeys(pids, set()),
                                     "sockets of the back-end")

    @unittest.skipUnless(LINUX, "the back-end process is found through /proc")
    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_failed_starttls_frees_the_connection(self):
        """Each login after a failed StartTLS makes a new connection; the back-end must not keep the old ones."""
        count = self.count_connections("count")
        ca = self.ca()
        _, d = self.start(tls=self.ldaps(ca), starttls=True)
        self.assertEqual(self.login(d), "FAIL")
        before = count(d)
        for _ in range(10):
            self.assertEqual(self.login(d), "FAIL")
        self.assertEqual(count(d), before)

    @unittest.skipUnless(LINUX, "the open files of the back-end are found through /proc")
    def test_failed_server_detection_closes_the_connection(self):
        """A failure after the first connect (the server closes it at the root DSE search) is a backend error."""
        log = self.capture_stderr("detection")
        # slapd closes a bound connection at a larger request: the bind passes, the root DSE search does not
        _, d = self.start(access=ACCESS + "\nsockbuf_max_incoming_auth 100", LDAP_SKIP_STARTTLS="1")
        self.assert_login(d, "FAIL")
        before = backend_fds(d, LDAP_PYTHON)
        for _ in range(10):
            self.assertEqual(self.login(d), "FAIL")
        self.assertEqual(backend_fds(d, LDAP_PYTHON), before)
        self.assertIn("session terminated by server", self.stderr(log, "session terminated by server"))

    @unittest.skipUnless(tls.openssl_available(), "the certificates need the openssl command")
    def test_reconnect_starts_tls(self):
        """After slapd restarts, the back-end opens a new connection: StartTLS comes before its bind too."""
        ca = self.ca()
        log = self.capture_stderr("reconnect")
        # after a backend error, only fallback-only users can log in for this period
        slapd, d = self.start(tls=self.ldaps(ca, "security simple_bind=1\n"), starttls=True,
                              settings="authentication fallback period = 1\n", **self.TRUST(ca.cert))
        self.assert_login(d, "PASS")
        slapd.stop()
        before = len(slapd.binds())
        slapd.start()
        # the old connection is closed: a backend error, then a new connection
        self.assertEqual(self.login(d), "FAIL")
        self.assertIn("session terminated by server", self.stderr(log))
        select.select([], [], [], 2.5)
        self.assertEqual(self.login(d), "PASS", self.stderr(log))
        self.assertIn((READER, True), slapd.binds()[before:])
        self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])

    def test_failed_login_without_ldap_user(self):
        """Without LDAP_USER the back-end searches anonymously; a failed or a good login must not change that."""
        slapd, d = self.start(access=ANONYMOUS_ONLY, LDAP_USER=None, LDAP_PASSWD=None)
        logins = (("alice", "wrong", "FAIL"), ("bob", "bobpw", "PASS"), ("dave", "davepw", "PASS"))
        for user, password, status in logins:
            with self.subTest(user=user), d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, status)
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        self.assertEqual([dn for dn, _ in slapd.binds()], [ALICE, BOB, DAVE])

    def test_ldap_user_bind_each_request(self):
        """Each request binds as LDAP_USER once, then as the user; a wrong password goes to the server once."""
        slapd, d = self.start()
        logins = (("alice", "wrong", "FAIL"), ("bob", "bobpw", "PASS"), ("dave", "davepw", "PASS"))
        for user, password, status in logins:
            with self.subTest(user=user), d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, status)
        self.assertEqual([dn for dn, _ in slapd.binds()], [READER, ALICE, READER, BOB, READER, DAVE])

    def test_no_root_dse(self):
        """A server that does not give the root DSE to LDAP_USER: the generic server type, not a backend error."""
        # the first rule denies only LDAP_USER: the back-end must not read the root DSE anonymously instead
        cases = (("LDAP_USER denied", f'by dn.exact="{READER}" none by * read', False),
                 ("no client, StartTLS", "by * none", True))
        for i, (name, root_dse, starttls) in enumerate(cases):
            with self.subTest(name):
                if starttls and not tls.openssl_available():
                    self.skipTest("the certificates need the openssl command")
                log = self.capture_stderr(f"no-root-dse-{i}")
                if starttls:
                    ca = self.ca()
                    slapd, d = self.start(tls=self.ldaps(ca, "security simple_bind=1\n"), starttls=True,
                                          root_dse=root_dse, **self.TRUST(ca.cert))
                else:
                    slapd, d = self.start(root_dse=root_dse)
                with d.connect() as c:
                    r = c.ascii_login("alice", "alicepw")
                    self.assertEqual((r.status_name, r.server_msg), ("PASS", "netadmins in staff\n"), r)
                with d.connect() as c:
                    self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
                self.assertIn("no root DSE: the LDAP server type is generic", self.stderr(log))
                if starttls:
                    self.assertEqual([dn for dn, over_tls in slapd.binds() if not over_tls], [])

    def test_root_dse_per_connection(self):
        """The back-end reads the root DSE on a new connection only, not after each bind."""
        slapd, d = self.start()
        counts = []
        for user, password, status in (("alice", "alicepw", "PASS"), ("bob", "wrong", "FAIL"),
                                       ("dave", "davepw", "PASS")):
            with d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, status, user)
            with open(slapd.log, errors="replace") as f:
                counts.append(f.read().count('SRCH base="" '))
        # the first connection read the root DSE; the binds after it read it no more
        self.assertGreater(counts[0], 0)
        self.assertEqual(counts, counts[:1] * 3)

    def test_searches_as_ldap_user(self):
        """Only LDAP_USER can read the directory: the searches and the group walk of each request run as LDAP_USER."""
        _, d = self.start(access=READER_ONLY)
        for user, motd in (("alice", "netadmins in staff\n"), ("dave", "staff\n")):
            with self.subTest(user=user), d.connect() as c:
                r = c.ascii_login(user, user + "pw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", motd), r)

    def test_skip_group_lookups(self):
        """LDAP_SKIP_MEMBEROF, LDAP_SKIP_GROUPOFNAMES, LDAP_SKIP_POSIXGROUP: 1 skips the lookup, other values do it.

        eve has memberOf staff, and is a member of a second netadmins group (groupOfNames); alice has no memberOf.
        kim is a posixAccount in the posixGroup netadmins. The Perl back-end reads the values the same way.
        """
        ldif = (f"\ndn: ou=lab,{BASE}\nobjectClass: organizationalUnit\nou: lab\n"
                + person("eve", f"objectClass: extensibleObject\nmemberOf: {STAFF}\n")
                + f"\ndn: cn=netadmins,ou=lab,{BASE}\nobjectClass: groupOfNames\ncn: netadmins\n"
                f"member: uid=eve,ou=people,{BASE}\n"
                + person("kim", "objectClass: posixAccount\nuidNumber: 2000\ngidNumber: 1001\n"
                         "homeDirectory: /home/kim\n")
                + f"\ndn: ou=posix,{BASE}\nobjectClass: organizationalUnit\nou: posix\n"
                f"\ndn: cn=netadmins,ou=posix,{BASE}\nobjectClass: posixGroup\ncn: netadmins\n"
                f"gidNumber: 1001\n")
        # a user with memberOf does not stop the groupOfNames lookups of the next users
        cases = (({}, (("eve", "staff\n"), ("alice", "netadmins in staff\n"), ("kim", "netadmins only\n"))),
                 ({"LDAP_SKIP_MEMBEROF": "0"}, (("eve", "staff\n"),)),
                 ({"LDAP_SKIP_MEMBEROF": "1"}, (("eve", "netadmins only\n"),)),
                 ({"LDAP_SKIP_MEMBEROF": "yes"}, (("eve", "staff\n"),)),
                 ({"LDAP_SKIP_GROUPOFNAMES": "0"}, (("alice", "netadmins in staff\n"),)),
                 ({"LDAP_SKIP_GROUPOFNAMES": "1"}, (("alice", ""),)),
                 ({"LDAP_SKIP_GROUPOFNAMES": "yes"}, (("alice", "netadmins in staff\n"),)),
                 # an empty value does the lookups, as an unset one
                 ({"LDAP_SKIP_GROUPOFNAMES": ""}, (("eve", "staff\n"), ("alice", "netadmins in staff\n"))),
                 ({"LDAP_SKIP_POSIXGROUP": "0"}, (("kim", "netadmins only\n"),)),
                 ({"LDAP_SKIP_POSIXGROUP": "1"}, (("kim", ""),)),
                 ({"LDAP_SKIP_POSIXGROUP": "yes"}, (("kim", "netadmins only\n"),)))
        for env, logins in cases:
            _, d = self.start(ldif=ldif, **env)
            for user, motd in logins:
                with self.subTest(env=env, user=user), d.connect() as c:
                    r = c.ascii_login(user, user + "pw")
                    self.assertEqual((r.status_name, r.server_msg), ("PASS", motd), r)

    def test_wrong_password_before_group_walk(self):
        """A wrong password is a FAIL before the group walk: a group search that fails does not change the answer."""
        # ldap3 refuses this filter (no closing parenthesis) with an exception, and sends no search
        _, d = self.start(LDAP_FILTER_GROUP="(member={}")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "wrong").status_name, "FAIL")
        # no backend error: the fallback-only user cannot log in
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")

    def test_group_search_error(self):
        """A group search that fails after a good password is a backend error; the next request gets an answer."""
        log = self.capture_stderr("group-search")
        # after a backend error, only fallback-only users can log in for this period; the FAIL reply comes 1 s late
        slapd, d = self.start(settings="authentication fallback period = 3\n", LDAP_FILTER_GROUP="(member={}")
        self.assert_login(d, "FAIL")
        self.assertIn("invalid filter", self.stderr(log, "invalid filter"))
        before = len(slapd.binds())
        select.select([], [], [], 4)
        # not a backend error: the back-end binds as LDAP_USER again, finds bob and checks the password
        for user, password in (("bob", "wrong"), ("rescue", "rescuepw")):
            with self.subTest(user=user), d.connect() as c:
                self.assertEqual(c.pap(user, password).status_name, "FAIL")
        self.assertEqual([dn for dn, _ in slapd.binds()[before:]], [READER, BOB])

    def assert_answer(self, d, user, fallback):
        """The login of user fails. fallback: the back-end answered with an error, so the fallback-only user can
        log in; else it answered FAIL, and the fallback-only user cannot."""
        with d.connect() as c:
            self.assertEqual(c.ascii_login(user, user + "pw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS" if fallback else "FAIL")

    def assert_user_fault(self, log, user):
        """The back-end wrote the FAIL line for an incomplete group list of user to stderr."""
        line = f"user {user}: the group list is not complete, the answer fails"
        self.assertIn(line, self.stderr(log, line))

    def test_search_result_error(self):
        """A user search that the server answers with an error is a backend error."""
        log = self.capture_stderr("user-search")
        _, d = self.start(access=ACCESS + "\nsizelimit size.unchecked=5")
        self.assert_login(d, "FAIL")
        self.assertIn("adminLimitExceeded", self.stderr(log, "adminLimitExceeded"))

    def test_group_search_size_limit(self):
        """A group search that stops at the size limit fails the answer, not fewer groups.

        The number of groups of one user is no fault of the server: the fallback-only user cannot log in. One daemon
        for all users.
        """
        ldif = person("sam") + "".join(f"\ndn: cn={g},ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: {g}\n"
                                       f"member: uid=sam,ou=people,{BASE}\n" for g in ("sz-a", "sz-b"))
        # two posixGroups have the gidNumber of pia, two others have her memberUid
        ldif += person("pia", "objectClass: posixAccount\nuidNumber: 2002\ngidNumber: 1000\nhomeDirectory: /home/pia\n")
        ldif += "".join(f"\ndn: cn={g},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {g}\ngidNumber: 1000\n"
                        for g in ("pg-a", "pg-b"))
        ldif += person("max", "objectClass: posixAccount\nuidNumber: 2003\ngidNumber: 1100\nhomeDirectory: /home/max\n")
        ldif += "".join(f"\ndn: cn={g},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {g}\ngidNumber: {n}\n"
                        f"memberUid: max\n" for g, n in (("pm-a", 1101), ("pm-b", 1102)))
        log = self.capture_stderr("size-limit")
        _, d = self.start(ldif=ldif, access=ACCESS + "\nsizelimit 1")
        for name, user in (("groupOfNames", "sam"), ("primary posixGroup", "pia"), ("memberUid posixGroup", "max")):
            with self.subTest(name):
                self.assert_answer(d, user, fallback=False)
                self.assert_user_fault(log, user)

    def test_password_change_with_a_group_size_limit(self):
        """A password change whose group search stops at the size limit: FAIL, and no password change."""
        ldif = person("sam") + "".join(f"\ndn: cn={g},ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: {g}\n"
                                       f"member: uid=sam,ou=people,{BASE}\n" for g in ("sz-a", "sz-b"))
        log = self.capture_stderr("chpw")
        slapd, d = self.start(ldif=ldif, access=ACCESS + "\nsizelimit 1")
        with d.connect() as c:
            r = c.ascii_login("sam", "", data=["sampw", "newpw", "newpw"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        self.assert_user_fault(log, "sam")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        with open(slapd.log, errors="replace") as f:
            self.assertNotIn("oid=1.3.6.1.4.1.4203.1.11.1", f.read())

    def test_group_search_base_that_does_not_exist(self):
        """An LDAP_BASE_GROUP that the server does not have is a backend error, not an answer without groups."""
        _, d = self.start(LDAP_BASE_GROUP=f"ou=nothing,{BASE}")
        self.assert_answer(d, "alice", fallback=True)

    def test_group_search_continuation_reference(self):
        """A group search that gets a continuation reference (entries on another server) is a backend error."""
        ldif = (f"\ndn: ou=remote,ou=groups,{BASE}\nobjectClass: referral\nobjectClass: extensibleObject\nou: remote\n"
                f"ref: ldap://127.0.0.1:9/ou=remote,ou=groups,{BASE}\n")
        sam = person("sam") + "".join(f"\ndn: cn={g},ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: {g}\n"
                                      f"member: uid=sam,ou=people,{BASE}\n" for g in ("sz-a", "sz-b"))
        # sam: the reference comes with sizeLimitExceeded
        for user, access in (("alice", ACCESS), ("sam", ACCESS + "\nsizelimit 1")):
            with self.subTest(user=user):
                log = self.capture_stderr(user)
                _, d = self.start(ldif=ldif + sam, access=access)
                self.assert_answer(d, user, fallback=True)
                self.assertIn("continuation reference", self.stderr(log, "continuation reference"))

    GIDS_LOG = 'log gids { destination = "$tmp/gids.log" authentication format = "$${user} gids=$${gids}" }\n'

    def test_posix_member_uid_without_gid_number(self):
        """nora has no gidNumber, but she is in memberUid of ops and people."""
        # the second group has the name people only as its second cn
        ldif = person("nora") + "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\n{more}"
                                        f"gidNumber: {gid}\nmemberUid: nora\n"
                                        for name, more, gid in (("ops", "", 1010), ("nora2", "cn: people\n", 1011)))
        _, d = self.start(ldif=ldif, settings=self.GIDS_LOG + "authentication log = gids\n")
        with d.connect() as c:
            r = c.ascii_login("nora", "norapw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)
        self.assertRegex(d.wait_log("gids", "nora gids="), r"nora gids=(1010,1011|1011,1010)\n")

    def test_posix_member_uid_of_the_entry(self):
        """The user logs in as KAI, the entry has the uid kai: memberUid (caseExactIA5Match) holds kai."""
        ldif = person("kai", "objectClass: posixAccount\nuidNumber: 2003\ngidNumber: 1012\nhomeDirectory: /home/kai\n")
        ldif += "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\n"
                        "memberUid: kai\n" for name, gid in (("ops", 1013), ("people", 1014)))
        for env in ({}, {"LDAP_TACMEMBER": "uid"}):
            with self.subTest(env=env):
                _, d = self.start(ldif=ldif, settings=self.GIDS_LOG + "authentication log = gids\n", **env)
                with d.connect() as c:
                    r = c.ascii_login("KAI", "kaipw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)
                # the primary gid first
                self.assertRegex(d.wait_log("gids", "KAI gids="), r"KAI gids=1012,(1013,1014|1014,1013)\n")

    def test_posix_member_uid_of_the_login_only(self):
        """eve has the uid values eve and admin: only the uid of the login counts, so no group of admin."""
        ldif = person("eve", "uid: admin\n") + "".join(
            f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\nmemberUid: {uid}\n"
            for name, gid, uid in (("ops", 1021, "eve"), ("people", 1022, "eve"), ("admins", 1023, "admin")))
        _, d = self.start(ldif=ldif, settings=self.GIDS_LOG + "authentication log = gids\n")
        with d.connect() as c:
            r = c.ascii_login("eve", "evepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)
        self.assertRegex(d.wait_log("gids", "eve gids="), r"eve gids=(1021,1022|1022,1021)\n")
        # a login through the other uid value of the entry: that value, not the uid of the RDN
        with d.connect() as c:
            self.assertEqual(c.ascii_login("admin", "evepw").status_name, "PASS")
        self.assertIn("admin gids=1023\n", d.wait_log("gids", "admin gids="))

    def start_by_cn(self, ldif):
        """slapd with ldif and the daemon, LDAP_FILTER by cn and the gids log; returns (daemon, stderr log, slapd)."""
        slapd = self.slapd(ldif)
        log = self.capture_stderr("by-cn")
        env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"}
        module = self.module(slapd.url, setenv(env)).replace("(uid={})", "(cn={})")
        return self.start_daemon(self.GIDS_LOG + "authentication log = gids\n"
                                 + POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1)), log, slapd

    def assert_gids(self, d, user, gids):
        """The login of user (password <user>pw) passes with gids."""
        offset = d.log_end("gids")
        with d.connect() as c:
            self.assertEqual(c.ascii_login(user, user + "pw").status_name, "PASS")
        self.assertIn(f"{user} gids={gids}\n", d.wait_log("gids", f"{user} gids=", offset=offset))

    def test_posix_member_uid_of_a_login_by_cn(self):
        """LDAP_FILTER finds the user by cn. zedx has the uid values zed1 and zed2 and the RDN cn=zedx: no memberUid
        group (none of the uid values is the login). amy has the RDN cn=amy+uid=A\\+B: the group of a+b only. quinn has
        no uid: no memberUid group, also if a group has memberUid quinn (the uid of another entry). pat has the only
        uid p123, which is not the login and not in the RDN: no memberUid group (an ACL could hide the real uid)."""
        ldif = (f"\ndn: cn=zedx,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: zedx\nsn: zedx\nuid: zed1\nuid: zed2\n"
                "userPassword: zedxpw\n"
                f"\ndn: cn=amy+uid=A\\+B,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: amy\nsn: amy\nuid: a+b\n"
                "uid: amy2\nuserPassword: amypw\n"
                f"\ndn: cn=quinn,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: quinn\nsn: quinn\n"
                "userPassword: quinnpw\n"
                f"\ndn: cn=pat,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: pat\nsn: pat\nuid: p123\n"
                "userPassword: patpw\n")
        ldif += "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: {gid}\n"
                        f"memberUid: {uid}\n"
                        for name, gid, uid in (("g1", 1041, "zed1"), ("g2", 1042, "zed2"), ("g3", 1043, "a+b"),
                                               ("g4", 1044, "amy2"), ("g5", 1045, "quinn"), ("g6", 1046, "p123")))
        d, log, _ = self.start_by_cn(ldif)
        for user, gids in (("zedx", ""), ("amy", "1043"), ("quinn", ""), ("pat", "")):
            self.assert_gids(d, user, gids)
        stderr = self.stderr(log, "user pat: ")
        for user in ("zedx", "pat"):
            self.assertIn(f"user {user}: no uid value of the entry is the login or the uid of the RDN: no memberUid "
                          "search\n", stderr)
        self.assertNotIn("user quinn: ", stderr)

    def test_posix_member_uid_of_an_rdn_with_a_hash(self):
        """hana (found by cn) has the RDN uid=h#1: the uid of the RDN, also with "#" (no escape in RFC 4514)."""
        ldif = (f"\ndn: uid=h#1,ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: hana\nsn: hana\nuid: h#1\n"
                "userPassword: hanapw\n"
                f"\ndn: cn=hgrp,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: hgrp\ngidNumber: 1048\nmemberUid: h#1\n")
        d, _, _ = self.start_by_cn(ldif)
        self.assert_gids(d, "hana", "1048")

    def test_posix_member_uid_case_of_the_login(self):
        """Upper and lower case of ASCII only, as the other back-ends: the login STRASSE is not the uid straße, the
        login KELV is not the uid U+212A + "elv" (Kelvin sign). Both get the group of the uid of the RDN."""
        ldif = ""
        for login, rdn, other, gid in (("STRASSE", "prim", "straße", 1050), ("KELV", "kprim", "\u212aelv", 1051)):
            uid = base64.b64encode(other.encode()).decode()
            ldif += (f"\ndn: uid={rdn},ou=people,{BASE}\nobjectClass: inetOrgPerson\ncn: {login}\nsn: s\nuid: {rdn}\n"
                     f"uid:: {uid}\nuserPassword: {login}pw\n"
                     f"\ndn: cn=g{rdn},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: g{rdn}\ngidNumber: {gid}\n"
                     f"memberUid: {rdn}\n")
        d, _, _ = self.start_by_cn(ldif)
        self.assert_gids(d, "STRASSE", "1050")
        self.assert_gids(d, "KELV", "1051")

    def test_posix_member_uid_with_a_unicode_space(self):
        """The uid of the RDN of nbx ends with U+00A0: the memberUid filter keeps it, so no group of the uid nb."""
        dn = base64.b64encode(f"uid=nb\u00a0,ou=people,{BASE}".encode()).decode()
        uid = base64.b64encode("nb\u00a0".encode()).decode()
        ldif = (f"\ndn:: {dn}\nobjectClass: inetOrgPerson\ncn: nbx\nsn: nbx\nuid:: {uid}\nuserPassword: nbxpw\n"
                f"\ndn: cn=nbgrp,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: nbgrp\ngidNumber: 1049\nmemberUid: nb\n")
        d, _, slapd = self.start_by_cn(ldif)
        self.assert_gids(d, "nbx", "")
        # the search was done, with the U+00A0 (UTF-8 C2 A0)
        with open(slapd.log, errors="replace") as f:
            self.assertRegex(f.read(), r"(?i)memberUid=nb\\c2\\a0\)")

    def start_peer(self, name, rdn=None, uids=()):
        """An AdPeer with alice at rdn (see uid_entry(); None: the ALICE of AdPeer), with the uid values uids, and the
        daemon; returns (peer, daemon, log)."""
        peer = AdPeer()
        self.addCleanup(peer.stop)
        peer.down = False
        if rdn is not None:
            peer.ALICE = uid_entry(rdn, "alice", uids)
        log = self.capture_stderr(name)
        env = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1", "LDAP_SKIP_POSIXGROUP": "0"}
        module = self.module(peer.url, setenv(env)).replace("(uid={})", "(sAMAccountName={})")
        return peer, self.start_daemon(self.GIDS_LOG + "authentication log = gids\n"
                                       + POLICY.substitute(module=module, staff=STAFF, base=BASE, last=WIDE - 1)), log

    def test_posix_member_uid_not_utf8(self):
        """alice has a uid value that is not UTF-8 (slapd refuses it, so a peer gives it): no memberUid search, and
        the back-end continues. Also with the RDN uid=\\FF and the uid value U+FFFD (not the same value)."""
        for case, dn, uids in (("uid", b"cn=alice", (b"\xff",)),
                               ("RDN", b"uid=\\FF", (b"\xff", "\ufffd".encode()))):
            with self.subTest(case=case):
                peer, d, log = self.start_peer("not-utf8-" + case, dn, uids)
                for _ in range(2):
                    self.assert_gids(d, "alice", "")
                self.assertIn("user alice: no uid value of the entry", self.stderr(log, "user alice: "))
                self.assertTrue(peer.filters)
                self.assertEqual([f for f in peer.filters if b"memberUid" in f], [])

    def test_posix_member_uid_of_an_rdn_by_oid_or_ber(self):
        """The RDN of alice (found by sAMAccountName) gives her uid by the OID or the name userid of uid (ASCII case
        only), or as a BER hexstring of a character string (RFC 4514), as ldapmavis-mt and the Perl back-end read it.
        A leading "\\#" stays a "#". A BER value that is not a primitive character string with a one-byte tag, not
        valid in its type, cut short, too long, with an indefinite length, a length field of more than 4 bytes or
        bytes after it is no uid: no memberUid search, and the back-end continues. A NUL in the value counts. A
        backslash at the end of the DN is not part of the value. Each case: the RDN, the uid values of alice, the
        memberUid value (None: no search). One daemon for all cases; case i logs in as alice<i>."""
        peer, d, log = self.start_peer("rdn")
        for i, (case, rdn, uids, value) in enumerate((
                ("OID", b"0.9.2342.19200300.100.1.1=a1", (b"a1",), b"a1"),
                ("userid", b"UserID=a1", (b"a1",), b"a1"),
                ("dotless i", "u\u0131d=a1".encode(), (b"a1",), None),
                ("UTF8String", b"uid=#0C026131", (b"a1",), b"a1"),
                ("BMPString", b"uid=#1e0400610031", (b"a1",), b"a1"),
                ("escaped #", b"uid=\\#a1", (b"#a1",), b"#a1"),
                ("INTEGER", b"uid=#020105", (b"5", b"\x05"), None),
                ("cut short", b"uid=#0c0561", (b"a",), None),
                ("tag only", b"uid=#0c", (b"",), None),
                ("odd number of hex digits", b"uid=#0c0", (b"",), None),
                ("length above sys.maxsize", b"uid=#0c88ffffffffffffffff61", (b"a",), None),
                ("long length", b"uid=#0c81026131", (b"a1",), b"a1"),
                ("IA5String, length field of 4 bytes", b"uid=#1684000000026131", (b"a1",), b"a1"),
                ("length field of 5 bytes", b"uid=#0c8500000000026131", (b"a1",), None),
                ("not hex", b"uid=#0c01 61", (b"a", b"#0c01 61"), None),
                ("long-form tag", b"uid=#1f0c026131", (b"a1",), None),
                ("TeletexString", b"uid=#1402e931", ("\xe91".encode(),), "\xe91".encode()),
                ("UniversalString", b"uid=#1c080000006100000031", (b"a1",), b"a1"),
                ("BMPString surrogate pair", b"uid=#1e04d83dde00", ("\U0001f600".encode(),), "\U0001f600".encode()),
                ("PrintableString 8 bit", b"uid=#1302e931", (b"\xe91", "\xe91".encode()), None),
                ("BMPString lone surrogate", b"uid=#1e02d800", ("\ufffd".encode(), b"\xed\xa0\x80"), None),
                ("UTF8String overlong", b"uid=#0c02c080", (b"\0", b"\xc0\x80"), None),
                ("UTF8String not UTF-8", b"uid=#0c0261ff", (b"a", "a\ufffd".encode()), None),
                ("bytes after it", b"uid=#0c0261310000", (b"a1",), None),
                ("indefinite length", b"uid=#0c80", (b"",), None),
                ("NUL", b"uid=#0c03610062", (b"a\0b",), b"a\0b"),
                ("NUL, differs after it", b"uid=#0c03610062", (b"a\0c",), None),
                ("constructed", b"uid=#2c030c0161", (b"a", b"\x0c\x01a"), None),
                ("constructed, indefinite length", b"uid=#2c800c01610000", (b"a",), None),
                ("empty, indefinite length", b"uid=#0c800000", (b"",), None),
                ("SET, length field of 5 bytes", b"uid=#31850000000006310011000080", (b"a",), None),
                ("constructed BIT STRING", b"uid=#2330e90000d8", (b"a",), None),
                ("backslash at the end of the DN", b"uid=#0c0161\\", (b"a",), b"a"))):
            with self.subTest(case=case):
                user = f"alice{i}"
                peer.users[user.encode()] = uid_entry(rdn, user, uids)
                peer.passwords.add(f"{user}pw".encode())
                first = len(peer.filters)
                self.assert_gids(d, user, "")
                searched = [f for f in peer.filters[first:] if b"memberUid" in f]
                if value is None:
                    self.assertEqual(searched, [])
                    self.assertIn(f"user {user}: no uid value of the entry", self.stderr(log, f"user {user}: "))
                else:
                    self.assertEqual(len(searched), 1, peer.filters[first:])
                    self.assertIn(ber(0xA3, ber(0x04, b"memberUid"), ber(0x04, value)), searched[0])

    def test_posix_primary_gid_of_two_groups(self):
        """Two posixGroups have the primary gid of rex: both count with each name, as the system gives the gid all."""
        ldif = person("rex", "objectClass: posixAccount\nuidNumber: 2004\ngidNumber: 1015\nhomeDirectory: /home/rex\n")
        ldif += f"\ndn: cn=ops,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: ops\ngidNumber: 1015\n"
        ldif += f"\ndn: cn=staff2,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: staff2\ncn: people\ngidNumber: 1015\n"
        for env in ({}, {"LDAP_TACMEMBER": "gidNumber"}):
            with self.subTest(env=env):
                _, d = self.start(ldif=ldif, **env)
                with d.connect() as c:
                    r = c.ascii_login("rex", "rexpw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", "ops in people\n"), r)

    def test_posix_member_uid_search_errors(self):
        """nora has no gidNumber and is in memberUid of two groups: a size limit of 1 gives FAIL; a continuation
        reference (a referral object) gives a backend error."""
        ldif = person("nora") + "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\n"
                                        f"gidNumber: {gid}\nmemberUid: nora\n" for name, gid in (("ops", 1010), ("people", 1011)))
        referral = (f"\ndn: ou=remote,ou=groups,{BASE}\nobjectClass: referral\nobjectClass: extensibleObject\nou: remote\n"
                    f"ref: ldap://127.0.0.1:9/ou=remote,ou=groups,{BASE}\n")
        # LDAP_BASE_GROUP: the groupOfNames walk does not see the referral
        for case, args, fallback in (("size limit", {"access": ACCESS + "\nsizelimit 1"}, False),
                                     ("reference", {"ldif": ldif + referral}, True)):
            with self.subTest(case=case):
                _, d = self.start(**{"ldif": ldif, **args}, LDAP_BASE_GROUP=f"ou=people,{BASE}")
                self.assert_answer(d, "nora", fallback)

    def test_posix_primary_gid_size_limit_without_a_member_uid_search(self):
        """lee: two posixGroups have the primary gid 1003, and dev has memberUid lee; a size limit of 1 gives FAIL at
        the primary gid search, without the memberUid search (the manual names this difference to the other back-ends)."""
        ldif = person("lee", "objectClass: posixAccount\nuidNumber: 2001\ngidNumber: 1003\nhomeDirectory: /home/lee\n")
        ldif += "".join(f"\ndn: cn={name},ou=groups,{BASE}\nobjectClass: posixGroup\ncn: {name}\ngidNumber: 1003\n"
                        for name in ("ops", "ops2"))
        ldif += f"\ndn: cn=dev,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: dev\ngidNumber: 1001\nmemberUid: lee\n"
        slapd, d = self.start(ldif=ldif, access=ACCESS + "\nsizelimit 1")
        self.assert_answer(d, "lee", False)
        with open(slapd.log, errors="replace") as f:
            log = f.read()
        self.assertRegex(log, r"(?i)\(gidNumber=1003\)")
        self.assertNotRegex(log, r"(?i)\(memberUid=")

    def test_posix_gid_number_filter_characters(self):
        """The gidNumber of gil is "*" or "1016 " (slapadd does not check the INTEGER syntax): the filter keeps the
        value (no presence filter, no space removed), so no group."""
        group = f"\ndn: cn=pnet,ou=groups,{BASE}\nobjectClass: posixGroup\ncn: pnet\ncn: netadmins\ngidNumber: 1016\n"
        for gid in ("*", "1016 "):
            with self.subTest(gid=gid):
                value = base64.b64encode(gid.encode()).decode()
                ldif = person("gil", f"objectClass: posixAccount\nuidNumber: 2005\ngidNumber:: {value}\n"
                                     "homeDirectory: /home/gil\n")
                _, d = self.start(ldif=ldif + group)
                with d.connect() as c:
                    r = c.ascii_login("gil", "gilpw")
                self.assertEqual((r.status_name, r.server_msg), ("PASS", ""), r)

    def test_memberof_of_a_group_that_does_not_exist(self):
        """A memberOf value of a group that the server does not have fails the answer, without a backend error."""
        ldif = person("vic", f"objectClass: extensibleObject\nmemberOf: cn=gone,ou=groups,{BASE}\nmemberOf: {STAFF}\n")
        log = self.capture_stderr("gone")
        _, d = self.start(ldif=ldif)
        self.assert_answer(d, "vic", fallback=False)
        self.assert_user_fault(log, "vic")
        # LDAP_NESTED_GROUP_DEPTH=1: no search for the parents of the direct groups, so no error
        _, d = self.start(ldif=ldif, LDAP_NESTED_GROUP_DEPTH="1")
        with d.connect() as c:
            r = c.ascii_login("vic", "vicpw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "staff\n"), r)

    def test_memberof_of_a_group_that_does_not_exist_at_the_depth_limit(self):
        """A group that is a direct group and also a parent of another direct group gets its search.

        LDAP_NESTED_GROUP_DEPTH=2: gone is a direct group and the parent of mo-a.
        LDAP_NESTED_GROUP_DEPTH=3: mo-b is a direct group and the parent of mo-a; gone is the parent of mo-b.
        The order of the memberOf values does not change the answer: FAIL. One daemon for each depth.
        """
        mo_a, mo_b, gone = (f"cn={g},ou=groups,{BASE}" for g in ("mo-a", "mo-b", "gone"))

        def group(dn, parent):
            return (f"\ndn: {dn}\nobjectClass: groupOfNames\nobjectClass: extensibleObject\n"
                    f"cn: {dn[3:].split(',')[0]}\nmember: cn=nobody,{BASE}\nmemberOf: {parent}\n")
        for depth, parent, other in (("2", gone, gone), ("3", mo_b, mo_b)):
            ldif = group(mo_a, parent) + group(mo_b, gone)
            ldif += person("via", f"objectClass: extensibleObject\nmemberOf: {mo_a}\nmemberOf: {other}\n")
            ldif += person("vib", f"objectClass: extensibleObject\nmemberOf: {other}\nmemberOf: {mo_a}\n")
            log = self.capture_stderr(f"depth-{depth}")
            _, d = self.start(ldif=ldif, LDAP_NESTED_GROUP_DEPTH=depth)
            for user in ("via", "vib"):
                with self.subTest(depth=depth, user=user):
                    self.assert_answer(d, user, fallback=False)
                    self.assert_user_fault(log, user)

    def test_memberof_of_a_group_that_ldap_user_cannot_see(self):
        """LDAP_USER cannot match the objectClass of a memberOf group: its parent groups are not known, FAIL."""
        ldif = person("vic", f"objectClass: extensibleObject\nmemberOf: {STAFF}\n")
        log = self.capture_stderr("hidden")
        _, d = self.start(ldif=ldif, access=f'access to dn.exact="{STAFF}" attrs=objectClass by * none\n' + ACCESS)
        self.assert_answer(d, "vic", fallback=False)
        self.assert_user_fault(log, "vic")

    def test_password_change_after_group_walk(self):
        """The password change comes after the group walk: if a group search fails, the password does not change."""
        slapd, d = self.start(LDAP_FILTER_GROUP="(member={}")
        with d.connect() as c:
            r = c.ascii_login("carol", "", data=["carolpw", "newpw", "newpw"])
        self.assertEqual(r.statuses[-1], "FAIL", r)
        # a backend error: the fallback-only user can log in
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")
        # slapd -d 256 logs each extended operation with its OID: this one is the password modify (RFC 3062)
        with open(slapd.log, errors="replace") as f:
            self.assertNotIn("oid=1.3.6.1.4.1.4203.1.11.1", f.read())

    def test_password_change_after_server_close(self):
        """The server closes the user connection during the group walk: the password change binds on a new one."""
        proxy = DropProxy()
        self.addCleanup(proxy.stop)
        slapd, d = self.start(LDAP_HOSTS=proxy.url)
        proxy.port = slapd.port
        with d.connect(timeout=15.0) as c:
            r = c.ascii_login("carol", "", data=["carolpw", "newpw", "newpw"])
        self.assertTrue(proxy.dropped)
        self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
        for password, status in (("newpw", "PASS"), ("carolpw", "FAIL")):
            with self.subTest(password=password), d.connect() as c:
                self.assertEqual(c.pap("carol", password).status_name, status)

    def test_password_change_binds_the_user_once(self):
        """A password change on a good connection binds as the user once: with ppolicy, each bind can use a grace login.

        Also if the root DSE does not list the "Who am I?" extension: ldap3 then refuses its own extend method.
        """
        hide_whoami = ('attrs=supportedExtension val.regex="^1.3.6.1.4.1.4203.1.11.3$" by * none\n'
                       'access to dn.base="" by * read')
        for name, root_dse in (("Who am I? listed", "by * read"), ("Who am I? not listed", hide_whoami)):
            with self.subTest(name):
                slapd, d = self.start(root_dse=root_dse)
                with d.connect() as c:
                    r = c.ascii_login("carol", "", data=["carolpw", "newpw", "newpw"])
                self.assertEqual(r.statuses, ["GETPASS", "GETDATA", "GETDATA", "GETDATA", "PASS"], r)
                self.assertEqual([dn for dn, _ in slapd.binds()].count(f"uid=carol,ou=people,{BASE}"), 1)

    def test_no_referrals(self):
        """The back-end does not follow a referral: ldap3 binds to the referral host with the credentials it has.

        A referral as the result of a group search is a backend error.
        """
        with socket.socket() as host:
            host.bind(("127.0.0.1", 0))
            host.listen()
            # slapd answers a search base outside its suffix with this referral
            referral = f"\nreferral ldap://127.0.0.1:{host.getsockname()[1]}/"
            _, d = self.start(access=ACCESS + referral, LDAP_BASE_GROUP="dc=elsewhere,dc=org")
            for password in ("wrong", "alicepw"):
                with self.subTest(password=password), d.connect() as c:
                    self.assertEqual(c.pap("alice", password).status_name, "FAIL")
            # the referral of the group search is a backend error: the fallback-only user can log in
            with d.connect() as c:
                self.assertEqual(c.pap("rescue", "rescuepw").status_name, "PASS")
            if select.select([host], [], [], 0)[0]:
                peer, _ = host.accept()
                with peer:
                    peer.settimeout(1)
                    self.fail(f"the back-end followed the referral and sent: {peer.recv(4096)!r}")

    def test_group_dn_filter_characters(self):
        """The groupOfNames walk escapes the group DN in its search filter: a CN with "(", ")" and "*" works."""
        ldif = person("otto")
        ldif += (f"\ndn: cn=ops (a*b),ou=groups,{BASE}\nobjectClass: groupOfNames\ncn: ops (a*b)\n"
                 f"member: uid=otto,ou=people,{BASE}\n"
                 f"\ndn: ou=lab,{BASE}\nobjectClass: organizationalUnit\nou: lab\n"
                 f"\ndn: cn=netadmins,ou=lab,{BASE}\nobjectClass: groupOfNames\ncn: netadmins\n"
                 f"member: cn=ops (a*b),ou=groups,{BASE}\n")
        _, d = self.start(ldif=ldif)
        with d.connect(timeout=15.0) as c:
            r = c.ascii_login("otto", "ottopw")
            self.assertEqual((r.status_name, r.server_msg), ("PASS", "netadmins only\n"), r)

    def test_empty_password(self):
        """An empty password is a FAIL without a bind, not a backend error.

        This slapd accepts a bind with a DN and no password ("allow bind_anon_dn").
        """
        slapd, d = self.start(access=ACCESS + "\nallow bind_anon_dn")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        self.assertNotIn(ALICE, [dn for dn, _ in slapd.binds()])

    def test_invalid_user_name(self):
        """A user name with a filter character: FAIL, not a back-end error, so no fallback for the next logins."""
        _, d = self.start()
        # the daemon refuses "(", "*" and others before MAVIS; valid() checks the first character only
        for user in ("x,y", "x&y", ",x", "&x"):
            with self.subTest(user=user), d.connect() as c:
                self.assertEqual(c.pap(user, "alicepw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("rescue", "rescuepw").status_name, "FAIL")
        with d.connect() as c:
            self.assertEqual(c.pap("alice", "alicepw").status_name, "PASS")

    def test_nested_group_depth_unset(self):
        """Without LDAP_NESTED_GROUP_DEPTH the nested group lookups have no limit."""
        _, d = self.start(LDAP_NESTED_GROUP_DEPTH=None)
        with d.connect() as c:
            r = c.ascii_login("alice", "alicepw")
        self.assertEqual((r.status_name, r.server_msg), ("PASS", "netadmins in staff\n"), r)

    def test_connect_timeout(self):
        """LDAP_CONNECT_TIMEOUT from the configuration reaches ldap3 as a number of seconds."""
        _, d = self.start(LDAP_CONNECT_TIMEOUT="5")
        self.assert_login(d, "PASS")

    def test_servers_down(self):
        """All servers of LDAP_HOSTS down: a backend error at once; a later request finds the second server up."""
        down = free_port("127.0.0.1")
        slapd = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))))
        self.addCleanup(slapd.stop)
        # no listener on the port of slapd until slapd.start(): the connections are refused
        extra = setenv({"LDAP_USER": READER, "LDAP_PASSWD": "readerpw", "LDAP_SKIP_STARTTLS": "1"})
        hosts = f"ldap://127.0.0.1:{down} {slapd.url}"
        d = self.start_daemon("authentication fallback period = 3\n" +
                              POLICY.substitute(module=self.module(hosts, extra), staff=STAFF, base=BASE, last=WIDE - 1))
        start = time.monotonic()
        # a backend error: the fallback-only user can log in
        self.assert_login(d, "FAIL")
        self.assertLess(time.monotonic() - start, 5)
        slapd.start()
        # just after the fallback period: each new pool tries a failed address again at once
        select.select([], [], [], 4)
        self.assert_login(d, "PASS")

    def test_settings_invalid(self):
        """An invalid setting stops the back-end with a message on stderr."""
        cases = tuple(({"LDAP_SKIP_STARTTLS": value}, f"invalid LDAP_SKIP_STARTTLS: {value!r}")
                      for value in ("yes", "", "2", "-1", " 1"))
        cases += tuple(({"LDAP_CONNECT_TIMEOUT": value}, f"invalid LDAP_CONNECT_TIMEOUT: {value!r}")
                       for value in ("5s", "0", "2.5", ""))
        cases += tuple(({"LDAP_NESTED_GROUP_DEPTH": value}, f"invalid LDAP_NESTED_GROUP_DEPTH: {value!r}")
                       for value in ("two", "-1", ""))
        for i, (env, message) in enumerate(cases):
            with self.subTest(env=env):
                log = self.capture_stderr(f"invalid-{i}")
                # check=False: the back-end exits on purpose
                _, d = self.start(check=False, **env)
                text = self.stderr(log, message)
                # the module starts the back-end again after each exit: the daemon must not load the next cases
                self.assertEqual(d.stop(remove=False), [])
                self.assertIn(message, text)
                # the exit status, not only the message: the back-end must not go on
                clean = {k: v for k, v in os.environ.items() if not k.startswith(("LDAP_", "TLS_", "FLAG_"))}
                p = subprocess.run([PYTHON, LDAP_PYTHON], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                   stderr=subprocess.PIPE, env={**clean, "LDAP_HOSTS": "ldap://127.0.0.1:1", **env},
                                   timeout=60, check=False)
                self.assertNotEqual(p.returncode, 0, p.stderr.decode())
                self.assertIn(message, p.stderr.decode())

    def test_printf_filters(self):
        """%s filters as for the other back-ends (%% is a %, a brace is text); {} filters as before."""
        ldif = person("pat", "description: 100%\n") + person("brace", "".join(
            f"description: {value}\n" for value in ("{x}", "{{}}", "{}}", "{!q}")))
        group = "(&(objectclass=groupOfNames)(member=%s))"
        user = "(&(objectClass=inetOrgPerson)(uid=%s){})"
        cases = (("alice", user.format(""), group, "PASS", "netadmins in staff\n"),
                 ("pat", user.format("(description=100%%)"), group, "PASS", ""),
                 ("alice", user.format("(description=100%%)"), group, "FAIL", None),
                 ("alice", user.format(""), group[:-1] + "(!(cn=netadmins)))", "PASS", ""),
                 ("brace", user.format("(description={x})"), group, "PASS", ""),
                 ("brace", user.format("(description={{}})"), group, "PASS", ""),
                 ("brace", user.format("(description={}})"), group, "PASS", ""),
                 ("brace", user.format("(description={!q})"), group, "PASS", ""),
                 ("alice", "(&(objectClass=inetOrgPerson)(|(uid={0})(mail={0})))", "(member={})", "PASS",
                  "netadmins in staff\n"),
                 ("alice", "(&(objectClass=inetOrgPerson)(uid={0:s}))", group, "PASS", "netadmins in staff\n"))
        for name, user_filter, group_filter, status, motd in cases:
            with self.subTest(user_filter=user_filter, group_filter=group_filter):
                _, d = self.start(ldif=ldif, LDAP_FILTER=user_filter, LDAP_FILTER_GROUP=group_filter)
                with d.connect() as c:
                    r = c.ascii_login(name, name + "pw")
                self.assertEqual(r.status_name, status, r)
                if motd is not None:
                    self.assertEqual(r.server_msg, motd, r)

    def test_printf_filter_invalid(self):
        """A filter with %s must have %s exactly once and no other % conversion, or the back-end stops."""
        clean = {k: v for k, v in os.environ.items() if not k.startswith(("LDAP_", "TLS_", "FLAG_"))}
        for name in ("LDAP_FILTER", "LDAP_FILTER_GROUP"):
            for value in ("(&(uid=%s)(cn=%s))", "(&(uid=%s)(cn=%d))", "(uid=%s)(cn=100%)"):
                with self.subTest(name=name, value=value):
                    p = subprocess.run([PYTHON, LDAP_PYTHON], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                       stderr=subprocess.PIPE,
                                       env={**clean, "LDAP_HOSTS": "ldap://127.0.0.1:1", name: value},
                                       timeout=60, check=False)
                    self.assertNotEqual(p.returncode, 0, p.stderr.decode())
                    self.assertIn(f"invalid {name}: {value!r}", p.stderr.decode())


@unittest.skipUnless(perl_ldap(), "no Net::LDAP or IO::Socket::SSL for Perl")
class PerlTlsOptionsValue(unittest.TestCase):
    def test_invalid_value(self):
        """A TLS_OPTIONS that is not a list of pairs, or a verify that Net::LDAP does not know: the Perl back-ends do
        not start. Net::LDAP takes an unknown verify value as "none"."""
        for script in (LDAP_PERL, LDAP_PERL_OLD, LDAP_PERL_AUTHONLY):
            verify = "invalid TLS_OPTIONS: verify is not none, optional or require"
            pairs = "invalid TLS_OPTIONS: not a list of Perl key-value pairs"
            for value, message in (("verify => 'never'", verify), ("verify => undef", verify), ("cafile => ", pairs),
                                   ("-verify => 'never'", verify), ("verify => 'none', -verify => 'x'", verify),
                                   ("cafile => 'x', verify", pairs), ("cafile => 'secret'xyz'", pairs)):
                with self.subTest(script=os.path.basename(script), value=value):
                    env = {**os.environ, "LDAP_HOSTS": "ldap://127.0.0.1:1", "TLS_OPTIONS": value}
                    p = subprocess.run([PERL, script], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                       stderr=subprocess.PIPE, env=env, timeout=60, check=False)
                    self.assertNotEqual(p.returncode, 0)
                    self.assertIn(message, p.stderr.decode())
                    self.assertNotIn("secret", p.stderr.decode())  # no values in the messages, also no Perl warning

    def test_valid_value(self):
        """verify in any case of letters, as Net::LDAP takes it: the back-ends start (and stop at the end of input)."""
        for script in (LDAP_PERL, LDAP_PERL_OLD, LDAP_PERL_AUTHONLY):
            for value in ("verify => 'none'", "'-verify' => 'none'", "verify => 'Optional'",
                          "verify => 'REQUIRE', cafile => '/x'", "verify => undef, '--verify' => 'require'", ""):
                with self.subTest(script=os.path.basename(script), value=value):
                    env = {**os.environ, "LDAP_HOSTS": "ldap://127.0.0.1:1", "TLS_OPTIONS": value}
                    p = subprocess.run([PERL, script], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                                       stderr=subprocess.PIPE, env=env, timeout=60, check=False)
                    self.assertEqual(p.returncode, 0, p.stderr.decode())


if __name__ == "__main__":
    unittest.main()

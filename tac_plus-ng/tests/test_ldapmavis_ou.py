"""OU membership from LDAP parent RDNs (LDAP_TACMEMBER_MAP_OU) through ldapmavis-mt and mavis_tacplus-ng_ldap.pl."""

import os
import socket
import tempfile
import unittest

from tactest import DaemonTestCase
from test_ldapmavis import (BASE, LDAP_PERL, LDAPMAVIS, MODULE, READER, SLAPD, Relay, Slapd, accept_thread, ber,
                            ber_split, fail_on_thread_exceptions, perl_exec, perl_ldap, setenv, shut, slapd_arg,
                            stop_listener)

READER_ENV = {"LDAP_USER": READER, "LDAP_PASSWD": "readerpw"}


class DnProxy:
    """A TCP proxy to slapd that writes the DN of each search entry with \\, and \\+ instead of \\2C and \\2B.

    slapd sends the hex form, other servers (for example Active Directory) send the backslash and the character.
    """

    def __init__(self, port):
        self.upstream = ("127.0.0.1", port)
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
            Relay(client, server, lambda c=client, s=server: self.copy(c, s, False),
                  lambda c=client, s=server: self.copy(s, c, True))

    @staticmethod
    def rewrite(message):
        """message with the changed DN if it is a SearchResultEntry (tag 0x64)."""
        _, body, _ = ber_split(message)
        msgid_tag, msgid, rest = ber_split(body)
        tag, op, controls = ber_split(rest)
        if tag != 0x64:
            return message
        _, dn, attributes = ber_split(op)
        dn = dn.replace(b"\\2C", b"\\,").replace(b"\\2B", b"\\+")
        return ber(0x30, ber(msgid_tag, msgid), ber(tag, ber(0x04, dn) + attributes) + controls)

    def copy(self, src, dst, from_server):
        try:
            self.forward(src, dst, from_server)
        finally:
            shut(src, dst)      # the other direction blocks in recv() until its socket shuts down

    def forward(self, src, dst, from_server):
        data = b""
        while True:
            element = ber_split(data)
            if element is None:
                try:
                    chunk = src.recv(65536)
                except OSError:
                    return
                if not chunk:
                    return
                data += chunk
                continue
            size = len(data) - len(element[2])
            message, data = data[:size], data[size:]
            try:
                dst.sendall(self.rewrite(message) if from_server else message)
            except OSError:
                return


# vera: OUs in multi-valued RDNs; wes: an OU value with a comma
ENTRIES = rf"""
dn: cn=lab+ou=qa\+lab,ou=people,{BASE}
objectClass: organizationalUnit
objectClass: extensibleObject
ou: qa+lab
cn: lab

dn: ou=ops+uid=west,cn=lab+ou=qa\+lab,ou=people,{BASE}
objectClass: organizationalUnit
objectClass: extensibleObject
ou: ops
uid: west

dn: uid=vera+ou=leaf,ou=ops+uid=west,cn=lab+ou=qa\+lab,ou=people,{BASE}
objectClass: inetOrgPerson
objectClass: extensibleObject
uid: vera
ou: leaf
cn: Vera
sn: Vera
userPassword: verapw

dn: ou=a\,b,ou=people,{BASE}
objectClass: organizationalUnit
ou: a,b

dn: uid=wes,ou=a\,b,ou=people,{BASE}
objectClass: inetOrgPerson
uid: wes
cn: Wes
sn: Wes
userPassword: wespw
"""


class OuMappingTests:
    """The tests for both back-ends; a subclass sets module(url) to its "mavis module" block."""

    def setUp(self):
        super().setUp()
        fail_on_thread_exceptions(self)

    def start(self, url, groups, condition):
        """The daemon with the back-end on url; groups: the names of the groups, condition: the rule that permits."""
        decl = "".join(f"    group {slapd_arg(g)} {{ }}\n" for g in groups)
        return self.start_daemon(self.module(url) + f"""
    user backend = mavis
    login backend = mavis
{decl}    ruleset {{
        rule {{
            script {{
                if ({condition}) {{
                    permit
                }}
                deny
            }}
        }}
    }}
""")

    def slapd(self):
        slapd = Slapd(tempfile.mkdtemp(prefix="slapd-", dir=os.path.dirname(self.scratch_file("slapd", ""))), ENTRIES)
        self.addCleanup(slapd.stop)
        slapd.start()
        return slapd

    def login(self, d, user):
        with d.connect() as c:
            return c.ascii_login(user, user + "pw")

    def test_map_ou_in_multivalued_rdn(self):
        """Map each OU in a parent RDN and keep the DN spelling of its escaped values; not the RDN of the user."""
        slapd = self.slapd()
        proxy = DnProxy(slapd.port)
        self.addCleanup(proxy.close)
        # slapd sends the plus sign as a hex escape in the DN, the proxy as "\+"
        for url, escaped in ((slapd.url, r"qa\2Blab"), (proxy.url, r"qa\+lab")):
            with self.subTest(escaped=escaped):
                d = self.start(url, ("ops", "people", "leaf", escaped, "ops+uid=west", "qa\\", "lab"),
                               f'member == ops && member == people && member == {slapd_arg(escaped)} && member != leaf'
                               f' && member != "ops+uid=west" && member != "qa\\\\" && member != lab')
                r = self.login(d, "vera")
                self.assertEqual(r.status_name, "PASS", r)

    def test_map_ou_with_an_escaped_comma(self):
        """An OU value with "\\," in the DN (as Active Directory sends it) is one value, not two."""
        slapd = self.slapd()
        proxy = DnProxy(slapd.port)
        self.addCleanup(proxy.close)
        comma_ou = slapd_arg(r"a\,b")
        d = self.start(proxy.url, (r"a\,b", "a\\", "b", "people"),
                       f'member == {comma_ou} && member == people && member != "a\\\\" && member != b')
        r = self.login(d, "wes")
        self.assertEqual(r.status_name, "PASS", r)


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(os.path.exists(LDAPMAVIS), "the build has no ldapmavis-mt (OpenLDAP or pthreads missing)")
class LdapOuMapping(OuMappingTests, DaemonTestCase):
    CONFIG = None

    def module(self, url):
        return MODULE.substitute(module="external-mt", url=url, base=BASE, uid="%s",
                                 extra=setenv({**READER_ENV, "LDAP_TACMEMBER_MAP_OU": "1", "LDAP_SKIP_STARTTLS": "1"}),
                                 exec=f'"{LDAPMAVIS}" "ldapmavis-mt"')


@unittest.skipUnless(os.access(SLAPD, os.X_OK), "no OpenLDAP slapd")
@unittest.skipUnless(perl_ldap(), "no Net::LDAP or IO::Socket::SSL for Perl")
class LdapPerlOuMapping(OuMappingTests, DaemonTestCase):
    CONFIG = None

    def module(self, url):
        return MODULE.substitute(module="external", url=url, base=BASE, uid="%s",
                                 extra=setenv({**READER_ENV, "LDAP_TACMEMBER_MAP_OU": "1", "LDAP_SKIP_STARTTLS": "1"}),
                                 exec=perl_exec(self, LDAP_PERL))

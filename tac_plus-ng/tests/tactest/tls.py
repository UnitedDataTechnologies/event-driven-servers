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


"""TLS for the tests: a throw-away CA made with the openssl command, client
contexts, a TLS 1.3 PSK client and a DTLS client.

Nothing is kept in the tree: CA() creates keys and certificates in a
scratch directory, the way tac_plus-ng/sample/democa does it with make
(root CA -> server and client certificates). EC P-256 keys, because RSA key
generation is slow on a loaded host.

The standard library ssl module has no TLS-PSK client before Python 3.13,
so PskSocket runs "openssl s_client -psk" and talks through its pipes; it
has the few socket methods tacacs.Connection uses. The ssl module has no
DTLS at all, so DtlsSocket does the same with "openssl s_client -dtls"
for radius.Client.

RecordVersionRelay changes the record version of a ClientHello on its way
to the daemon.

openssl_available() and dtls_client_available() let a test skip when the
command or its DTLS client is missing.
"""

import ctypes
import os
import re
import select
import shutil
import signal
import socket
import ssl
import subprocess
import tempfile
import threading
import time
import unittest

from .daemon import free_udp_port, scratch_dir


class _Str(ctypes.Structure):
    _fields_ = [("txt", ctypes.c_char_p), ("len", ctypes.c_size_t)]


# sizeof(struct tls_data) (headers.h): 15 str_t, the SAN array and its count, the fingerprint list
TLS_DATA_SIZE = 15 * ctypes.sizeof(_Str) + 2 * ctypes.sizeof(ctypes.c_void_p) + ctypes.sizeof(ctypes.c_size_t)


# CA.issue() default for eku: tells "no eku argument" from an explicit
# "clientAuth", which a server fixture may ask for.
_EKU_DEFAULT = object()


def openssl_available():
    return shutil.which("openssl") is not None


def dtls_client_available(option="-dtls1_2"):
    """An OpenSSL built with "no-dtls" (or "no-dtls1" for option "-dtls1") has no such option in s_client.

    SClientSocket also needs -bind for DTLS (OpenSSL 3.0 and later).
    """
    if not openssl_available():
        return False
    p = subprocess.run(["openssl", "s_client", "-help"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       stdin=subprocess.DEVNULL, timeout=60)
    return all(re.search(rb"^\s*%s\s" % re.escape(o.encode()), p.stdout, re.M) for o in (option, "-bind"))


def client_has_group(name):
    """openssl s_client knows the TLS group name ("openssl list -tls-groups": OpenSSL 3.5 and later)."""
    if not openssl_available():
        return False
    p = subprocess.run(["openssl", "list", "-tls-groups"], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                       stdin=subprocess.DEVNULL, timeout=60)
    return not p.returncode and name.encode() in p.stdout.strip().split(b":")


def _openssl(*args, cwd=None):
    p = subprocess.run(["openssl"] + list(args), cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       stdin=subprocess.DEVNULL, timeout=60)
    if p.returncode:
        raise RuntimeError("openssl %s failed:\n%s" % (" ".join(args), p.stdout.decode("utf-8", "replace")))
    return p.stdout


# a cipher list at OpenSSL level 0 ("@SECLEVEL=0"): a client context with it takes a SHA-1 or RSA 1024 certificate
SECLEVEL_0 = "DEFAULT:@SECLEVEL=0"
# an OPENSSL_CONF that sets level 0 at SSL_CTX_new(): only an explicit level of the daemon refuses a weak certificate
SECLEVEL_0_CNF = ("openssl_conf = init\n[init]\nssl_conf = ssl\n[ssl]\nsystem_default = system\n"
                  "[system]\nCipherString = %s\n" % SECLEVEL_0)


def issue_sha1(ca, name, subject):
    """ca.issue() with a SHA-1 signature; SkipTest where the crypto policy of the host refuses SHA-1 signatures."""
    try:
        return ca.issue(name, subject, digest="sha1")
    except RuntimeError as e:
        if "invalid digest" not in str(e):
            raise
        raise unittest.SkipTest("the OpenSSL of the host refuses SHA-1 signatures") from e


class CA:
    """A root CA in its own scratch directory; issue() makes certificates signed by it.

    The server certificate names 127.0.0.1, ::1 and localhost, so a client
    context can check the host name.
    """

    def __init__(self, name="ca", subject="/O=tactest/CN=tactest root"):
        self.dir = scratch_dir(name)
        self.cert = self.path("root.crt")
        self.key = self.path("root.key")
        self._newkey(self.key)
        self._ext("root.ext", "basicConstraints = critical, CA:true\n"
                              "keyUsage = critical, keyCertSign, cRLSign\n"
                              "subjectKeyIdentifier = hash\n")
        _openssl("req", "-batch", "-new", "-x509", "-key", self.key, "-subj", subject,
                 "-days", "2", "-sha256", "-config", self._config(), "-extensions", "v3", "-out", self.cert)
        self.server = self.issue("server", "/O=tactest/CN=localhost", server=True,
                                 san="IP:127.0.0.1, IP:::1, DNS:localhost")

    def path(self, name):
        return os.path.join(self.dir, name)

    def _newkey(self, path, rsa_bits=None):
        if rsa_bits:
            _openssl("genpkey", "-algorithm", "RSA", "-pkeyopt", "rsa_keygen_bits:%d" % rsa_bits, "-out", path)
        else:
            _openssl("genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-out", path)

    def _ext(self, name, text):
        with open(self.path(name), "w") as f:
            f.write(text)
        return self.path(name)

    def _config(self):
        """A minimal openssl.cnf: req needs one, and the system one may be missing or odd."""
        return self._ext("req.cnf", "[req]\ndistinguished_name = dn\n[dn]\n[v3]\n"
                                    "basicConstraints = critical, CA:true\n"
                                    "keyUsage = critical, keyCertSign, cRLSign\n"
                                    "subjectKeyIdentifier = hash\n")

    def issue(self, name, subject, server=False, san=None, days=2, expired=False, aki="keyid",
              issuer=None, ca=False, rsa_bits=None, eku=_EKU_DEFAULT, string_mask=None, digest="sha256"):
        """(certificate, key) for subject, e.g. "/CN=nas1"; san e.g. "DNS:nas1, IP:127.0.0.5".

        expired: valid for one day in 2020. "openssl x509 -req" takes no
        dates in the past before OpenSSL 3.4, "openssl ca" does.

        aki chooses the authorityKeyIdentifier extension: "keyid" (the
        default) a keyIdentifier, "issuer:always" the issuer name and
        serial without a keyIdentifier, None no AuthorityKeyIdentifier at
        all. The last two are how a certificate reaches the daemon with
        aki->keyid == NULL or no AKI.

        issuer: (certificate, key) of an intermediate CA to sign with
        instead of the root. ca: make an intermediate CA certificate.
        rsa_bits: an RSA key of this size instead of EC P-256, e.g. 1024.
        digest: the digest of the signature, e.g. "sha1".

        eku is the extendedKeyUsage value. When it is not given, it is
        "clientAuth" for a client certificate and "serverAuth" for
        server=True; an explicit value is used unchanged, so a server
        fixture can have "clientAuth" only. None omits the extension,
        producing a certificate with no EKU at all.

        string_mask is the openssl "string_mask" for the subject, read as
        UTF-8: "MASK:0x800", for example, encodes every subject attribute
        as a BMPString. None keeps openssl's default.
        """
        key, csr, crt = self.path(name + ".key"), self.path(name + ".csr"), self.path(name + ".crt")
        self._newkey(key, rsa_bits)
        req = ["req", "-batch", "-new", "-key", key, "-subj", subject]
        cnf = self._config()
        if string_mask:
            req.append("-utf8")
            cnf = self._ext(name + ".req.cnf", "[req]\ndistinguished_name = dn\nstring_mask = %s\n[dn]\n"
                                               % string_mask)
        _openssl(*req, "-config", cnf, "-out", csr)
        if eku is _EKU_DEFAULT:
            eku = "serverAuth" if server else "clientAuth"
        if ca:
            ext = "basicConstraints = critical, CA:true\nkeyUsage = critical, keyCertSign, cRLSign\n"
            ext += "subjectKeyIdentifier = hash\n"
        else:
            ext = "basicConstraints = CA:false\nkeyUsage = critical, digitalSignature\n"
            if eku is not None:
                ext += "extendedKeyUsage = %s\n" % eku
        ext += "authorityKeyIdentifier = %s\n" % (aki if aki else "none")
        if san:
            ext += "subjectAltName = %s\n" % san
        ext = self._ext(name + ".ext", ext)
        ca_cert, ca_key = issuer or (self.cert, self.key)
        if expired:
            db = self.path(name + ".db")
            os.mkdir(db)
            open(os.path.join(db, "index.txt"), "w").close()
            with open(os.path.join(db, "serial"), "w") as f:
                f.write("01\n")
            cnf = self._ext(name + ".ca.cnf", "[ca]\ndefault_ca = c\n[c]\ndatabase = %s/index.txt\nserial = %s/serial\n"
                                              "new_certs_dir = %s\ndefault_md = %s\npolicy = p\n"
                                              "unique_subject = no\n[p]\ncommonName = optional\n"
                                              % (db, db, db, digest))
            _openssl("ca", "-batch", "-notext", "-config", cnf, "-cert", ca_cert, "-keyfile", ca_key,
                     "-in", csr, "-extfile", ext, "-startdate", "20200101000000Z", "-enddate", "20200102000000Z",
                     "-out", crt)
        else:
            _openssl("x509", "-req", "-in", csr, "-CA", ca_cert, "-CAkey", ca_key, "-CAcreateserial",
                     "-days", str(days), "-" + digest, "-extfile", ext, "-out", crt)
        return crt, key

    def context(self, cert=None, minimum=ssl.TLSVersion.TLSv1_3, maximum=None, ciphers=None):
        """A client context that trusts this CA; cert = (certificate, key) to present.

        ciphers: the TLS 1.2 cipher list, set before the certificate, so "@SECLEVEL=0" lets in a weak one.
        """
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        ctx.minimum_version = minimum
        if maximum is not None:
            ctx.maximum_version = maximum
        if ciphers is not None:
            ctx.set_ciphers(ciphers)
        ctx.load_verify_locations(self.cert)
        if cert:
            ctx.load_cert_chain(*cert)
        return ctx

    def remove(self):
        if not os.environ.get("TACTEST_KEEP"):
            shutil.rmtree(self.dir, ignore_errors=True)


def self_signed(directory, name, subject):
    """(certificate, key) of a self-signed certificate in directory, as tls-fingerprint-demo/mkcert.sh makes them."""
    key, crt, cnf = (os.path.join(directory, name + ext) for ext in (".key", ".crt", ".cnf"))
    with open(cnf, "w") as f:
        f.write("[req]\ndistinguished_name = dn\n[dn]\n")
    _openssl("req", "-batch", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-sha256",
             "-days", "2", "-subj", subject, "-config", cnf, "-keyout", key, "-out", crt)
    return crt, key


def _recv_exact(sock, n):
    data = b""
    while len(data) < n:
        chunk = sock.recv(n - len(data))
        if not chunk:
            raise ConnectionError("peer closed after %d of %d bytes" % (len(data), n))
        data += chunk
    return data


class RecordVersionRelay:
    """A TCP relay for one connection that sets the record version of the first TLS record the client sends.

    The record header is not part of the handshake transcript, so the
    handshake still completes. The relay forwards the first record in one
    piece, or in TCP segments that end at the offsets in split, with a
    pause after each segment. Connect to addr.
    """

    def __init__(self, target, version, timeout=10.0, split=()):
        family = socket.AF_INET6 if ":" in target[0] else socket.AF_INET
        self.listener = socket.socket(family, socket.SOCK_STREAM)
        self.listener.bind((target[0], 0))
        self.listener.listen(1)
        self.listener.settimeout(timeout)
        self.addr = self.listener.getsockname()[:2]
        self.thread = threading.Thread(target=self._run, args=(target, version.to_bytes(2, "big"), timeout, split),
                                       daemon=True)
        self.thread.start()

    def _run(self, target, version, timeout, split):
        with self.listener, self.listener.accept()[0] as client, \
                socket.create_connection(target, timeout=timeout) as server:
            header = _recv_exact(client, 5)
            if header[0] != 0x16:
                raise ValueError("the first record is no TLS handshake: %r" % header)
            record = header[:1] + version + header[3:] + _recv_exact(client, int.from_bytes(header[3:], "big"))
            server.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            for start, end in zip((0,) + tuple(split), tuple(split)):
                server.sendall(record[start:end])
                time.sleep(0.3)
            server.sendall(record[split[-1] if split else 0:])
            peer = {client: server, server: client}
            try:
                while True:
                    readable, _, _ = select.select(list(peer), [], [], timeout)
                    if not readable:
                        return
                    for s in readable:
                        data = s.recv(65536)
                        if not data:
                            return
                        peer[s].sendall(data)
            except ConnectionResetError:
                pass    # the client sees the relay close the connection

    def close(self):
        self.thread.join(15)


class SClientSocket:
    """A connection through "openssl s_client", for a client that takes a socket-like object.

    -quiet: no session information on stdout, only what the server sends;
    -nocommands: no command letters in what we send. If the handshake fails,
    s_client exits and the reader sees EOF. MSG_PEEK is emulated with a
    buffer.

    DTLS: s_client binds source_port, by default the next one of the test
    ports. close() ends s_client without a close_notify, and the daemon
    ignores a new handshake from the address and port of a session it still
    has (RFC 7360 5.1.1): a port of the ephemeral range can come again.
    """

    def __init__(self, addr, options, timeout=5.0, source_port=None):
        host, port = addr[0], addr[1]

        def address(port):
            return "[%s]:%d" % (host, port) if ":" in host else "%s:%d" % (host, port)
        options = list(options)
        if any(o.startswith("-dtls") for o in options):
            self.source_port = source_port or free_udp_port(host)
            options += ["-bind", address(self.source_port)]
        self.timeout = timeout
        self.peeked = b""
        self.err = tempfile.TemporaryFile()
        self.proc = subprocess.Popen(["openssl", "s_client", "-connect", address(port)] + options
                                     + ["-quiet", "-nocommands"],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.err,
                                     start_new_session=True)
        self.out = self.proc.stdout.fileno()

    def settimeout(self, timeout):
        self.timeout = timeout

    def setsockopt(self, *args):
        pass

    def sendall(self, data):
        try:
            self.proc.stdin.write(data)
            self.proc.stdin.flush()
        except BrokenPipeError:
            raise ConnectionResetError("openssl s_client exited:\n%s" % self.stderr()) from None

    def recv(self, n, flags=0):
        if not self.peeked:
            r, _, _ = select.select([self.out], [], [], self.timeout)
            if not r:
                raise TimeoutError("timed out")
            self.peeked = os.read(self.out, 65536)
        data = self.peeked[:n]
        if not flags & socket.MSG_PEEK:
            self.peeked = self.peeked[n:]
        return data

    def stderr(self):
        self.err.seek(0)
        return self.err.read().decode("utf-8", "replace")

    def close(self):
        if self.proc.poll() is None:
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except OSError:
                pass
        self.proc.wait()
        for f in (self.proc.stdin, self.proc.stdout):
            try:
                f.close()
            except OSError:
                pass
        self.err.close()


class PskSocket(SClientSocket):
    """TLS 1.3 with a pre-shared key, for tacacs.Connection(sock=...). groups: the key exchange groups ("-groups")."""

    def __init__(self, addr, identity, key_hex, timeout=5.0, cipher="TLS_AES_128_GCM_SHA256", groups=None):
        super().__init__(addr, ["-tls1_3", "-ciphersuites", cipher, "-psk_identity", identity, "-psk", key_hex]
                         + (["-groups", groups] if groups else []), timeout)


class DtlsSocket(SClientSocket):
    """DTLS 1.2 (or version, an s_client option) with a client certificate, for radius.Client(sock=...).

    options: more s_client options.

    s_client sends what one read of its stdin returns as one DTLS record,
    and writes each record it receives to stdout: one RADIUS packet per
    record (RFC 7360 2.2), as long as the test sends one packet at a time.
    -timeout lets s_client send a lost handshake message again.
    """

    def __init__(self, addr, ca, cert, timeout=5.0, version="-dtls1_2", cipher=None, options=(), source_port=None):
        super().__init__(addr, [version, "-timeout", "-CAfile", ca, "-verify_return_error",
                                "-cert", cert[0], "-key", cert[1]] + (["-cipher", cipher] if cipher else [])
                         + list(options), timeout, source_port)

    def recv(self, n, flags=0):
        data = super().recv(n, flags)
        if not data:
            raise ConnectionError("openssl s_client exited:\n%s" % self.stderr())
        return data

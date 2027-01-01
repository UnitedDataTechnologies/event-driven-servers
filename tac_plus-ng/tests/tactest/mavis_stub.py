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


"""A MAVIS backend for the tests, driven by a JSON file.

The stub side runs as an "external" MAVIS module on top of the installed
mavis.py (the copy users get):

    python3 -u mavis_stub.py <directory of mavis.py>

with TACTEST_STUB_STATE and TACTEST_STUB_LOG in its environment (set by
the "setenv" lines of Stub.module(), which so are tested all the time).
The state file is read again for every request, because MAVIS children
live long and restarting the daemon to change a scenario would make the
tests slow and different from production. A missing file means an empty
scenario. The test side (class Stub) writes it to a temporary file and
renames it, so a child never reads half of it.

State, all keys optional:

  users         {name: {"password": str,
                        "member": [groups] or a string as it is,
                        "memberof": [LDAP group DNs] or a string as it is,
                        "client": TACCLIENT as it is (tac_plus only),
                        "sshkey": str, "gid": str, "gids": str, "mustchange": bool,
                        "new_password": str, "challenge": str,
                        "profile": the user profile (AV_A_TACPROFILE) as it is,
                        "non_ack": {"member", "memberof", "sshkey": the list
                                    as it is, for a NAK or ERROR answer},
                        "expiry": the password expiry, seconds since the epoch}}
  realm_users   {realm: user table as in "users"}. Select the table by AV_A_REALM.
                Use "users" if the realm has no table.
  hosts         {address: the host profile (AV_A_TACPROFILE) as it is}
  result        {key: "ACK" | "NAK" | "NOTFOUND" | "ERROR" | "ACK_DOWN" | "DOWN"}; the first of
                "<user>:<TYPE>", "<user>", "<TYPE>", "*" decides, TYPE
                being the MAVIS request type (AUTH, INFO, CHPW, ...);
                ACK_DOWN answers ACK and gives the request to the next
                module (MAVIS_DOWN); DOWN gives the request to the next
                module with the result it had, as radmavis does for INFO
  dacls         {name: profile (AV_A_TACPROFILE)}: a DACL request for name
                is ACK with that profile
  message       the user response (AV_A_USER_RESPONSE) of every answer
  exit          exit without an answer on the n-th request of a child
  quit          exit after answering the n-th request of a child, once the
                test released that request (see release)
  double_write  answer every request a second time, once the test released
                it, and journal that as result "again" (#228)
  hold          answer the n-th request of a child (or each n of a list)
                only once the test released that request (see release)
  hold_type     the same for each request of this type, in every child
  release       the number of the request (n in the journal) up to which a
                child may go on with "hold", "quit" or "double_write"; Stub.release()
                sets it. Until then the child waits, so the test decides when
                the child acts -- after the client got the first answer --
                instead of a pause that a loaded host may stretch.
  answered      journal each answer again once it is written, with result
                "answered": the daemon can then read it
  env           names of environment variables that the stub writes into
                each journal entry as "env": {name: value or null}; for
                test-only variables (Stub.module(setenv=...)), never a password
  dumpable      true: the stub writes its PR_GET_DUMPABLE value (Linux) into
                each journal entry as "dumpable"

Without a forced result: an unknown user is NOTFOUND; INFO is ACK with
the user's attributes; CHAL is ACK with them and the user's "challenge"
(AV_A_CHALLENGE); AUTH and CHPW are ACK if the password matches,
else NAK; CHAP verifies the response against the user's password;
HOST is ACK with the profile of a known address; DACL is ACK
for a name in "dacls"; other request types are NOTFOUND. A CHPW for a
user with "new_password" is ACK only if the new password is that one
too, and its journal entry has "new_password": true or false (never the
password).

Every request becomes one JSON line in the journal, written before the
answer with a single write() to a file opened with O_APPEND (all
children share it): pid, n (number of the request in this child), type,
user, realm, result, caller_cap (null when absent), in_result (the result
that the request had from an earlier module, or null), in_member (the
TACMEMBER that it had, or null), custom (the values of CUSTOM_0 to
CUSTOM_3, each null when absent), certdata (the certificate data,
AV_A_CERTDATA, or null). Never the password.
"""

import hashlib
import json
import os
import sys
import time

RESULTS = ("ACK", "NAK", "NOTFOUND", "ERROR", "ACK_DOWN", "DOWN")
RELEASE_TIMEOUT = 60

HERE = os.path.abspath(__file__)


# --- test side --------------------------------------------------------------

class Stub:
    """The scenario and the journal of the stub of one daemon (its scratch directory)."""

    def __init__(self, daemon):
        self.state_path = os.path.join(daemon.tmp, "stub.json")
        self.log_path = os.path.join(daemon.tmp, "stub.log")

    @staticmethod
    def module(childs=None, script="", setenv=None):
        """A "mavis module = external" block running the stub, for a policy body.

        childs: (min, max) of MAVIS children; scenarios that count per
        child or kill a child need (1, 1). script: "script in/out" lines
        as they go into the body (a literal "$" written "$$"). setenv:
        {name: value as written in the configuration}, more "setenv" lines.
        """
        from .daemon import prefix
        lines = ["\tmavis module = external {",
                 '\t\texec = "%s" "%s" "-u" "%s" "%s"' % (sys.executable, sys.executable, HERE,
                                                         os.path.join(prefix(), "lib", "mavis")),
                 '\t\tsetenv TACTEST_STUB_STATE = "$tmp/stub.json"',
                 '\t\tsetenv TACTEST_STUB_LOG = "$tmp/stub.log"']
        lines += ["\t\tsetenv %s = %s" % item for item in (setenv or {}).items()]
        if childs:
            lines.append("\t\tchilds min = %d\n\t\tchilds max = %d" % childs)
        if script:
            lines.append(script)
        lines.append("\t}\n")
        return "\n".join(lines)

    def set(self, **state):
        """Replace the scenario; the next request sees it."""
        tmp = self.state_path + ".new"
        with open(tmp, "w") as f:
            json.dump(state, f)
        os.replace(tmp, self.state_path)

    def release(self, n):
        """Let a child go on with "hold", "quit" or "double_write" after its request n."""
        state = _load(self.state_path)
        state["release"] = n
        self.set(**state)

    def requests(self, type=None, user=None):
        """Journal entries so far, optionally only of one request type and/or user."""
        from .daemon import complete_lines
        try:
            with open(self.log_path) as f:
                entries = [json.loads(line) for line in complete_lines(f.read()).splitlines() if line.strip()]
        except FileNotFoundError:
            return []
        return [e for e in entries if (type is None or e["type"] == type) and (user is None or e["user"] == user)]

    def count(self, type=None, user=None):
        return len(self.requests(type, user))


# --- stub side --------------------------------------------------------------

def _load(path):
    try:
        with open(path) as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def _wait_release(path, n, timeout=RELEASE_TIMEOUT):
    """Wait until the test released request n; go on anyway after timeout."""
    deadline = time.monotonic() + timeout
    while (_load(path).get("release") or 0) < n and time.monotonic() < deadline:
        time.sleep(0.02)


def _forced(state, user, tactype):
    table = state.get("result") or {}
    for key in ("%s:%s" % (user, tactype), user, tactype, "*"):
        if key in table:
            if table[key] not in RESULTS:
                raise SystemExit("mavis_stub: unknown result %r" % table[key])
            return table[key]
    return None


def _chap_result(challenge_response, password):
    try:
        ppp_id, challenge, response = (bytes.fromhex(part) for part in (challenge_response or "").split())
    except ValueError:
        return "ERROR"
    if len(ppp_id) != 1 or len(response) != 16:
        return "ERROR"
    digest = hashlib.md5(ppp_id + password.encode() + challenge).digest()
    return "ACK" if digest == response else "NAK"


def serve(libdir):
    sys.path.insert(0, libdir)
    import mavis as M

    state_path = os.environ["TACTEST_STUB_STATE"]
    journal = os.open(os.environ["TACTEST_STUB_LOG"], os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
    answers = {
        "ACK": (M.MAVIS_FINAL, M.AV_V_RESULT_OK),
        "NAK": (M.MAVIS_FINAL, M.AV_V_RESULT_FAIL),
        "ERROR": (M.MAVIS_FINAL, M.AV_V_RESULT_ERROR),
        "NOTFOUND": (M.MAVIS_DOWN, M.AV_V_RESULT_NOTFOUND),
        "ACK_DOWN": (M.MAVIS_DOWN, M.AV_V_RESULT_OK),
        "DOWN": (M.MAVIS_DOWN, None),
    }
    n = 0
    while True:
        d = M.Mavis()           # exits when the daemon closes stdin
        n += 1
        state = _load(state_path)
        av = d.av_pairs
        user, tactype = av.get(M.AV_A_USER, ""), av.get(M.AV_A_TACTYPE, "")
        realm = av.get(M.AV_A_REALM, "")
        users = state.get("realm_users", {}).get(realm, state.get("users", {}))
        known = users.get(user)
        host = state.get("hosts", {}).get(user) if tactype == "HOST" else None
        result = _forced(state, user, tactype)
        dacl = state.get("dacls", {}).get(user) if tactype == "DACL" else None
        if result is None:
            if host is not None or dacl is not None:
                result = "ACK"
            elif known is not None and tactype == "CHAP" and "password" in known:
                result = _chap_result(av.get(M.AV_A_CHALLENGE), known["password"])
            elif known is None or tactype not in ("INFO", "CHAL", "AUTH", "CHPW"):
                result = "NOTFOUND"
            elif tactype in ("INFO", "CHAL") or av.get(M.AV_A_PASSWORD) == known.get("password"):
                result = "ACK"
            else:
                result = "NAK"
        new_ok = None
        if tactype == "CHPW" and known and "new_password" in known:
            new_ok = av.get(M.AV_A_PASSWORD_NEW) == known["new_password"]
            if result in ("ACK", "ACK_DOWN") and not new_ok:
                result = "NAK"
        dying = state.get("exit") == n
        entry = {"pid": os.getpid(), "n": n, "type": tactype, "user": user, "realm": realm, "result": "exit" if dying else result,
                 "caller_cap": av.get(M.AV_A_CALLER_CAP), "in_result": av.get(M.AV_A_RESULT),
                 "in_member": av.get(M.AV_A_TACMEMBER),
                 "custom": [av.get(a) for a in (M.AV_A_CUSTOM_0, M.AV_A_CUSTOM_1, M.AV_A_CUSTOM_2, M.AV_A_CUSTOM_3)],
                 "certdata": av.get(M.AV_A_CERTDATA)}
        if new_ok is not None:
            entry["new_password"] = new_ok
        if state.get("env"):
            entry["env"] = {name: os.environ.get(name) for name in state["env"]}
        if state.get("dumpable"):
            import ctypes
            entry["dumpable"] = ctypes.CDLL(None).prctl(3, 0, 0, 0, 0)  # PR_GET_DUMPABLE
        os.write(journal, (json.dumps(entry) + "\n").encode())
        if dying:
            os._exit(0)
        ack = result in ("ACK", "ACK_DOWN")
        if ack and host is not None:
            d.set_tacprofile(host)
        if ack and dacl is not None:
            d.set_tacprofile(dacl)
        if ack and known and tactype != "CRL":  # a CRL answer has no user data
            member = known.get("member")
            if member:
                d.set_tacmember(member if isinstance(member, str) else ",".join('"%s"' % m for m in member))
            if known.get("client"):
                d.av_pairs[M.AV_A_TACCLIENT] = known["client"]
            memberof = known.get("memberof")
            if memberof:
                d.set_memberof(memberof if isinstance(memberof, str) else ",".join('"%s"' % m for m in memberof))
            if known.get("sshkey"):
                d.set_sshpubkey(known["sshkey"])
            if known.get("profile"):
                d.set_tacprofile(known["profile"])
            if known.get("gid"):
                d.set_gid(known["gid"])
            if known.get("gids"):
                d.set_gids(known["gids"])
            if tactype == "CHAL" and known.get("challenge"):
                d.av_pairs[M.AV_A_CHALLENGE] = known["challenge"]
            d.password_mustchange(bool(known.get("mustchange")))
            if "expiry" in known:
                d.set_expiry(known["expiry"])
        non_ack = known.get("non_ack", {}) if known and result in ("NAK", "ERROR") else {}
        for key, attribute in (("member", M.AV_A_TACMEMBER), ("memberof", M.AV_A_MEMBEROF), ("sshkey", M.AV_A_SSHKEY)):
            if key in non_ack:
                d.av_pairs[attribute] = non_ack[key]
        verdict, code = answers[result]
        if result == "DOWN":
            code = av.get(M.AV_A_RESULT)
        hold = state.get("hold")
        if hold == n or (isinstance(hold, list) and n in hold) or state.get("hold_type") == tactype:
            _wait_release(state_path, n)
        d.write(verdict, code, state.get("message"))
        if state.get("answered"):
            os.write(journal, (json.dumps(dict(entry, result="answered")) + "\n").encode())
        if state.get("double_write"):
            _wait_release(state_path, n)
            d.write(verdict, code, state.get("message"))
            entry["result"] = "again"
            os.write(journal, (json.dumps(entry) + "\n").encode())
        if state.get("quit") == n:
            _wait_release(state_path, n)
            os._exit(0)


if __name__ == "__main__":
    serve(sys.argv[1])

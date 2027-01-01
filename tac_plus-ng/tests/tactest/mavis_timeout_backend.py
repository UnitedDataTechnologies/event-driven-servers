"""A MAVIS back-end for the timeout tests of the external and external-mt modules (test_mavis_backend_timeout.py).

    python3 -I mavis_timeout_backend.py plain|mt users|silent|stall <journal>

"plain" speaks the protocol of the external module, "mt" the protocol of external-mt (a thread for each request).
Each request becomes one JSON line in <journal>: pid, and av, the attributes but the password ({number: value}).

"silent": no request gets an answer. "stall" ("mt" only, Linux): the stdin pipe gets the size of one page (then
<journal>.ready exists), and the back-end reads nothing until <journal>.go exists (<journal>.level has the bytes in
the pipe); then as "users".
"users": the user name decides. User "hang" gets no answer, "slow" gets ACK after
SLOW seconds, "late" gets NAK after LATE seconds (then <journal>.late exists), "bob" gets ACK (with "mt" only after
<journal>.late exists), "deaf" ("plain" only) ignores SIGTERM and gets no answer (the process blocks for DEAF seconds),
each other user gets ACK.
"""

import fcntl
import json
import os
import signal
import struct
import sys
import termios
import threading
import time

SLOW = 1
LATE = 3
DEAF = 60
MT_MAGIC = 0x4d610001       # MAVIS_EXT_MAGIC_V1, mavis/mavis.h
F_SETPIPE_SZ = 1031


def main(mode, behaviour, journal):
    lock = threading.Lock()
    late = journal + ".late"

    def reply(av, result):
        av = {k: v for k, v in av.items() if k not in (b"8", b"50")}
        av[b"6"] = result
        out = b"".join(b"%s %s\n" % kv for kv in av.items())
        with lock:
            if mode == "mt":
                os.write(1, struct.pack("!III", MT_MAGIC, len(out), 0) + out)
            else:
                sys.stdout.buffer.write(out + b"=0\n")
                sys.stdout.buffer.flush()

    def handle(av):
        user = av.get(b"4", b"").decode()
        attributes = {k.decode(): v.decode(errors="replace") for k, v in av.items() if k != b"8"}
        entry = json.dumps({"pid": os.getpid(), "av": attributes}) + "\n"
        with lock:
            with open(journal, "a") as f:
                f.write(entry)
        if behaviour == "silent" or user == "hang":
            return
        if user == "deaf":
            signal.signal(signal.SIGTERM, signal.SIG_IGN)
            time.sleep(DEAF)
            return
        if user == "slow":
            time.sleep(SLOW)
        if user == "late":
            time.sleep(LATE)
            reply(av, b"NAK")
            open(late, "w").close()
            return
        if user == "bob":
            deadline = time.monotonic() + 10
            while mode == "mt" and not os.path.exists(late) and time.monotonic() < deadline:
                time.sleep(0.02)
            reply(av, b"ACK")
            return
        reply(av, b"ACK")

    def exact(n):
        buf = b""
        while len(buf) < n:
            part = os.read(0, n - len(buf))
            if not part:
                os._exit(0)
            buf += part
        return buf

    def parse(lines):
        return dict(line.split(b" ", 1) for line in lines if b" " in line)

    if behaviour == "stall":
        fcntl.fcntl(0, F_SETPIPE_SZ, os.sysconf("SC_PAGE_SIZE"))
        open(journal + ".ready", "w").close()
        while not os.path.exists(journal + ".go"):
            level = struct.unpack("i", fcntl.ioctl(0, termios.FIONREAD, b"\0" * 4))[0]
            with open(journal + ".level.tmp", "w") as f:
                f.write(str(level))
            os.replace(journal + ".level.tmp", journal + ".level")
            time.sleep(0.02)
    if mode == "mt":
        while True:
            _, length, _ = struct.unpack("!III", exact(12))
            threading.Thread(target=handle, args=(parse(exact(length).split(b"\n")),), daemon=True).start()
    lines = []
    for line in sys.stdin.buffer:
        if line == b"=\n":
            handle(parse(lines))
            lines = []
        else:
            lines.append(line.rstrip(b"\n"))


if __name__ == "__main__":
    main(*sys.argv[1:4])

"""pytest plugin of a collision scenario (enclosure.py): one target per row, armed once per node, in the test body only.

TACTEST_COLLIDE_ROW (JSON) names the target:
  {"kind": "pick", "qualname": q, "code": c, "proto": "tcp"|"udp"|null, "observe": o}: the first pick (free_port(),
      free_udp_port()) below a frame with co_qualname q whose line contains c; the squatter takes the number on the
      picked address (with "observe", nothing takes it).
  {"kind": "call", "call": "Class.method", "when": "before"|"after", "port": paths, "proto": p, "reuse": r,
      "caller": {"qualname": q, "code": c}}: the first such call (below that caller); the squatter takes the ports
      of paths (see ports_of()).
  {"kind": "takenudp"}, {"kind": "listenpause"}: see the functions of these names.
  {"kind": "none"}: no target (nodes that check the port space themselves).
"watch_recv": true records whether s_client runs when a read through it times out.
Records (TACTEST_COLLIDE_STATUS, one line each): setup, target, inject, pick, picks, node, and the row's observations.
TACTEST_COLLIDE_STATUS.reports (JSON lines): the report of each failed node, the exception of a call target (also in a
thread of the test), and the reason of each skip.
"""

import errno
import functools
import json
import linecache
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time

import pytest

from tactest import daemon

ROW = json.loads(os.environ["TACTEST_COLLIDE_ROW"])
STATUS = os.environ["TACTEST_COLLIDE_STATUS"]
state = {"node": "-", "call": False, "fired": False, "picks": 0, "launches": {}, "undo": [], "cleanup": []}
DAEMONS = ("tac_plus-ng", "slapd")     # launches in the test method: "launches" records
TOOL_MODES = ("-T", "-P")   # slapd -T add (slapadd), tac_plus-ng -P (parse only): no daemon


def count_launches():
    init = subprocess.Popen.__init__

    def counted(self, args, *rest, **kwargs):
        argv = [str(a) for a in args] if isinstance(args, (list, tuple)) else [str(args)]
        name = os.path.basename(argv[0])
        if state["call"] and name in DAEMONS and not set(TOOL_MODES) & set(argv[1:]):
            state["launches"][name] = state["launches"].get(name, 0) + 1
        init(self, args, *rest, **kwargs)
    subprocess.Popen.__init__ = counted


count_launches()


def record(*words):
    with open(STATUS, "a") as f:
        f.write(" ".join(str(w).replace(" ", "_") for w in words) + "\n")


def add_report(node, **entry):
    """An entry for TACTEST_COLLIDE_STATUS.reports: the text of a failure, or the reason of a skip."""
    with open(STATUS + ".reports", "a") as f:
        f.write(json.dumps(dict(entry, node=node)) + "\n")


def squat(proto, address, port, reuse=False, listen=True):
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as c:
        c.connect(os.environ["TACTEST_COLLIDE_SQUATTER"])
        c.sendall((json.dumps(dict(proto=proto, address=address, port=port, reuse=reuse, listen=listen)) + "\n").encode())
        return c.makefile().readline().strip()


def fire(name, proto, address, ports, **kw):
    state["fired"] = True
    record("target", state["node"], name, *ports)
    answers = [squat(proto, address, port, **kw) for port in ports]
    record("inject", state["node"], "ok" if all(a == "ok" for a in answers) else ",".join(answers))


def caller_matches(selector, depth):
    """A frame from depth up has co_qualname selector["qualname"], and its line contains selector["code"]."""
    f = sys._getframe(depth)
    while f:
        if f.f_code.co_qualname == selector["qualname"]:
            return selector.get("code", "") in linecache.getline(f.f_code.co_filename, f.f_lineno)
        f = f.f_back
    return False


def armed():
    return state["call"] and not state["fired"]


def wrap_picks(cls):
    take = cls.take

    def wrapped(self, address, kind, *args):
        port = take(self, address, kind, *args)
        proto = "tcp" if kind == socket.SOCK_STREAM else "udp"
        if state["call"] and ROW["kind"] == "pick" and ROW.get("proto") in (None, proto) and caller_matches(ROW, 2):
            state["picks"] += 1
            record("pick", state["node"], port)
            if not state["fired"] and not ROW.get("observe"):
                fire("pick", proto, address, [port])
        return port
    cls.take = wrapped


for _name in ("PortCounter", "PortAllocator"):     # the fixed tree, the 569 head
    if hasattr(daemon, _name):
        wrap_picks(getattr(daemon, _name))


def find_class(item, name):
    from tactest import tls
    for space in (vars(item.module), vars(daemon), vars(tls), vars(sys.modules["tactest"])):
        if isinstance(space.get(name), type):
            return space[name]
    raise LookupError("no class %s for %s" % (name, item.nodeid))


def patch(cls, name, make):
    original = getattr(cls, name)
    setattr(cls, name, make(original))
    state["undo"].append((cls, name, original))


def ports_of(paths, scope):
    """The ports of paths such as "self.port|self.ports[old]|args[0]": attributes and keys from self, args, result."""
    ports = []
    for path in paths.split("|"):
        name, rest = re.match(r"(\w+)(.*)", path).groups()
        value = scope[name]
        for attr, key in re.findall(r"\.(\w+)|\[(\w+)\]", rest):
            value = getattr(value, attr) if attr else value[int(key) if key.isdigit() else key]
        ports.append(value)
    return ports


def call_target(item):
    class_name, method = ROW["call"].split(".")

    def make(original):
        def wrapped(self, *args, **kwargs):
            hit = armed() and (not ROW.get("caller") or caller_matches(ROW["caller"], 2))
            if hit and ROW["when"] == "before":
                fire(ROW["call"], ROW["proto"], ROW.get("address", "127.0.0.1"),
                     ports_of(ROW["port"], dict(self=self, args=args)), reuse=ROW.get("reuse", False))
            try:
                result = original(self, *args, **kwargs)
            except Exception as e:  # also in a thread of the test (a proxy), where the node fails in another way
                if hit:
                    add_report(state["node"], text="%s: %s" % (type(e).__name__, e))
                raise
            if hit and ROW["when"] == "after":
                fire(ROW["call"], ROW["proto"], ROW.get("address", "127.0.0.1"),
                     ports_of(ROW["port"], dict(self=self, args=args, result=result)), reuse=ROW.get("reuse", False))
            return result
        return wrapped
    patch(find_class(item, class_name), method, make)


def takenudp(item):
    """A window W of 32 ports for bind(0); after the close of the SO_REUSEPORT UDP socket, a competitor takes all of W."""
    path = "/proc/sys/net/ipv4/ip_local_port_range"
    with open(path) as f:
        old = f.read()
    first = int(old.split()[0])
    with open(path, "w") as f:
        f.write("%d %d" % (first, first + 31))

    def restore():
        with open(path, "w") as f:
            f.write(old)
    state["cleanup"].append(restore)

    def make(original):
        def close(self):
            port = None
            if armed() and self.fileno() != -1 and self.type == socket.SOCK_DGRAM \
                    and self.getsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT):
                port = self.getsockname()[1]
            original(self)
            if port is not None:
                state["fired"] = True
                record("target", state["node"], "takenudp", port)
                end, numbers = compete()
                record("inject", state["node"], "ok" if end == "full" else "competitor-" + end)
                if end == "full":
                    record("competitor", state["node"], len(numbers), int(port in numbers))
        return close
    patch(socket.socket, "close", make)


def compete():
    """A child binds UDP port 0 until bind() fails with EADDRINUSE (all free numbers of the window); it keeps its
    sockets until the node ends. Returns (end, numbers): end "full" after EADDRINUSE, else why the child stopped."""
    r, w = os.pipe()
    hold_r, hold_w = os.pipe()
    pid = os.fork()
    if pid == 0:
        try:
            os.close(r)
            os.close(hold_w)
            held, end = [], "error"
            while True:
                try:
                    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                    s.bind(("127.0.0.1", 0))
                except OSError as e:
                    end = "full" if e.errno == errno.EADDRINUSE else "errno-%d" % e.errno
                    break
                held.append(s)
            os.write(w, (" ".join([end] + [str(s.getsockname()[1]) for s in held]) + "\n").encode())
            os.close(w)
            os.read(hold_r, 1)
        finally:
            os._exit(0)
    os.close(w)
    os.close(hold_r)
    with os.fdopen(r) as f:
        end, *numbers = f.read().split() or ["no-answer"]

    def stop():
        os.close(hold_w)
        os.waitpid(pid, 0)
    state["cleanup"].append(stop)
    return end, [int(n) for n in numbers]


LISTEN_PAUSE = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <netinet/in.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <unistd.h>

static void put(const char *dir, const char *name, int value)
{
    char path[4096], final[4096];
    FILE *f;
    snprintf(path, sizeof(path), "%s/%s.tmp", dir, name);
    snprintf(final, sizeof(final), "%s/%s", dir, name);
    if ((f = fopen(path, "w"))) {
        fprintf(f, "%d\n", value);
        fclose(f);
        rename(path, final);
    }
}

int listen(int fd, int backlog)
{
    static int done;
    const char *dir = getenv("LISTEN_PAUSE");
    struct sockaddr_storage ss;
    socklen_t len = sizeof(ss);
    int paused = 0, rc, e;
    if (dir && !done && !getsockname(fd, (struct sockaddr *) &ss, &len) && (ss.ss_family == AF_INET || ss.ss_family == AF_INET6)) {
        char path[4096];
        int port = ntohs(ss.ss_family == AF_INET ? ((struct sockaddr_in *) &ss)->sin_port : ((struct sockaddr_in6 *) &ss)->sin6_port);
        done = paused = 1;
        put(dir, "port", port);
        snprintf(path, sizeof(path), "%s/go", dir);
        for (int i = 0; i < 1000 && access(path, F_OK); i++)
            usleep(10000);
    }
    rc = ((int (*)(int, int)) dlsym(RTLD_NEXT, "listen"))(fd, backlog);
    e = errno;
    if (paused)
        put(dir, "result", rc ? e : 0);     /* the errno of the paused listen() */
    errno = e;
    return rc;
}
"""


def listenpause(item):
    """The first listen() of the node's first Slapd.start() pauses; in the pause the squatter binds the port and listens.

    Records "listen" with the errno of that listen() (0: it worked)."""
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc is None:
        pytest.skip("no C compiler for the listen() wrapper")
    work = tempfile.mkdtemp(prefix="listenpause-")  # in TMPDIR, as the preload libraries of the harness
    lib = os.path.join(work, "listen_pause.so")
    with open(lib[:-3] + ".c", "w") as f:
        f.write(LISTEN_PAUSE)
    subprocess.run([cc, "-shared", "-fPIC", "-o", lib, lib[:-3] + ".c", "-ldl"], check=True)
    link = os.path.join(os.path.dirname(os.environ["TACTEST_COLLIDE_SQUATTER"]), "listen_pause.so")
    os.symlink(lib, link)   # LD_PRELOAD splits at a space: a path in the short directory of the squatter

    def make(original):
        def start(self, *args, **kwargs):
            if not armed():
                return original(self, *args, **kwargs)
            state["fired"] = True
            pause = tempfile.mkdtemp(dir=work)

            def take():
                deadline = time.monotonic() + 10
                while not os.path.exists(os.path.join(pause, "port")) and time.monotonic() < deadline:
                    time.sleep(0.005)
                try:
                    with open(os.path.join(pause, "port")) as f:
                        port = int(f.read())
                except FileNotFoundError:
                    record("target", state["node"], "listenpause", "none")
                    record("inject", state["node"], "no-listen")
                    return
                record("target", state["node"], "listenpause", port)
                record("inject", state["node"], squat("tcp", self.addr, port, reuse=True))
                open(os.path.join(pause, "go"), "w").close()
            thread = threading.Thread(target=take)
            thread.start()
            saved = {k: os.environ.get(k) for k in ("LD_PRELOAD", "LISTEN_PAUSE")}
            os.environ.update(LD_PRELOAD=link, LISTEN_PAUSE=pause)
            try:
                return original(self, *args, **kwargs)
            finally:
                for k, v in saved.items():
                    if v is None:
                        os.environ.pop(k)
                    else:
                        os.environ[k] = v
                open(os.path.join(pause, "go"), "w").close()
                thread.join()
                # start() can return before the paused listen() (the squatter accepts): wait for its result
                result = os.path.join(pause, "result")
                deadline = time.monotonic() + 10
                while not os.path.exists(result) and time.monotonic() < deadline:
                    time.sleep(0.005)
                if os.path.exists(result):
                    with open(result) as f:
                        record("listen", state["node"], f.read().strip())
        return start
    patch(find_class(item, "Slapd"), "start", make)


def watch_recv(item):
    from tactest import tls

    def make(original):
        def recv(self, *args, **kwargs):
            try:
                return original(self, *args, **kwargs)
            except TimeoutError:
                if state["call"]:
                    record("timeout", state["node"], "alive" if self.proc.poll() is None else "exited")
                raise
        return recv
    patch(tls.SClientSocket, "recv", make)


TARGETS = {"pick": None, "none": None, "call": call_target, "takenudp": takenudp, "listenpause": listenpause}


def pytest_sessionstart(session):
    try:
        from tactest import portspace
    except ImportError:     # the 569 head
        record("setup", "base")
        return
    record("setup", portspace.describe())


def pytest_runtest_setup(item):
    state.update(node=item.nodeid, fired=False, picks=0, launches={})
    if TARGETS[ROW["kind"]]:
        TARGETS[ROW["kind"]](item)
    if ROW.get("watch_recv"):
        watch_recv(item)


def arm_in_the_body(item):
    """The call phase also runs setUp(), tearDown() and the cleanups: only the test method may fire the target."""
    body = item.obj     # pytest gives the unittest case this method

    @functools.wraps(getattr(body, "__func__", body))   # also __unittest_skip__ and expectedFailure
    def wrapped(*args, **kwargs):
        state["call"] = True
        try:
            return body(*args, **kwargs)
        finally:
            state["call"] = False
    item.obj = wrapped


@pytest.hookimpl(hookwrapper=True)
def pytest_runtest_call(item):
    arm_in_the_body(item)
    try:
        yield
    finally:
        state["call"] = False


def pytest_runtest_teardown(item):
    while state["undo"]:
        cls, name, original = state["undo"].pop()
        setattr(cls, name, original)
    while state["cleanup"]:
        state["cleanup"].pop()()
    record("picks", item.nodeid, state["picks"])
    for name, n in sorted(state["launches"].items()):
        record("launches", item.nodeid, name, n)


def pytest_runtest_logreport(report):
    if report.when == "call" or report.outcome != "passed":
        outcome = report.outcome if report.when == "call" or report.outcome == "skipped" else "error"
        record("node", report.nodeid, report.when, outcome)
    if report.failed:   # the exception, not the source lines of the traceback; a crashed worker has only a text
        crash = getattr(report.longrepr, "reprcrash", None)
        add_report(report.nodeid, text=crash.message if crash else str(report.longrepr))
    elif report.skipped and isinstance(report.longrepr, tuple):
        add_report(report.nodeid, skipped=report.longrepr[2])

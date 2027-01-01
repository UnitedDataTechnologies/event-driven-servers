"""The port space of a test run: a user and network namespace of its own (Linux), and the run's port numbers.

enter() runs at the import of tactest. Where the system refuses the namespaces, the run stays in the
namespace of the host ("host mode"). Both modes publish the candidates and the counter for free_port().
"""

import atexit
import ctypes
import errno
import fcntl
import os
import re
import socket
import struct
import subprocess
import sys
import tempfile
import time
import uuid

SPACE = "TACTEST_PORT_SPACE"        # "private" or "host: <reason>"; the children inherit it
COUNTER = "TACTEST_PORT_COUNTER"    # the counter file of the run
RANGES = "TACTEST_PORT_RANGES"      # the candidate port numbers, for example "1024-32767,61000-65534"
RELAY_LOG = "TACTEST_PORT_RELAY_LOG"    # the stderr file of the relay, for the diagnostics of the workers
MUTEX_OWNER = "TACTEST_PORT_MUTEX"  # host mode: "<inode of the mutex> <inode of the network namespace>"
LINUX = sys.platform.startswith("linux")
HERE = os.path.dirname(os.path.abspath(__file__))
EPHEMERAL = "/proc/sys/net/ipv4/ip_local_port_range"
EPHEMERAL_SYSCTL = {"freebsd": ("net.inet.ip.portrange.first", "net.inet.ip.portrange.last"),
                    "openbsd": ("net.inet.ip.portfirst", "net.inet.ip.portlast"),
                    "darwin": ("net.inet.ip.portrange.first", "net.inet.ip.portrange.last")}
UNPRIVILEGED = "/proc/sys/net/ipv4/ip_unprivileged_port_start"
RESERVED = "/proc/sys/net/ipv4/ip_local_reserved_ports"
QLEN = "/proc/sys/net/unix/max_dgram_qlen"
FALLBACK_PORTS = (2000, 9999)       # only when sysctl fails: below the ephemeral ranges of FreeBSD and macOS
LAST_PORT = 65534                   # not 65535: ldap3 2.9 refuses it (check_port() takes range(0, 65535))
MUTEX = "\0tactest-port-space"      # abstract Unix name: one per network namespace
WORKER_MUTEX = MUTEX + "/"          # + "<pid>.<random>": a process of the run (a pid namespace repeats pids)
CLONE_NEWUSER, CLONE_NEWNET = 0x10000000, 0x40000000
SIOCGIFFLAGS, SIOCSIFFLAGS, SIOCSIFADDR = 0x8913, 0x8914, 0x8916
IFF_UP = 0x1
# unshare() errors that mean "the system gives no namespaces here"
UNSHARE_UNAVAILABLE = {errno.EPERM, errno.EINVAL, errno.ENOSPC, errno.EUSERS, errno.ENOSYS}
RELAY_WAIT = 5.0
FREE_WAIT = 30.0    # the kernel frees the namespaces of the ended probe child later; at the limit, unshare() waits

_keep = []          # host mode: the mutex socket of the controller, or the socket with the name of a process of the run
_relay = None       # the relay of the Samba DC: (Popen, control socket, pid of the owner, path of its stderr)
_changing = []      # enter() began to change the namespaces: after a failure, the process cannot enter again


def ephemeral_range():
    """(first, last) of the ports that bind(0) and connect() take, or None if the kernel does not tell."""
    try:
        with open(EPHEMERAL) as f:
            return tuple(map(int, f.read().split()))
    except FileNotFoundError:
        pass
    names = EPHEMERAL_SYSCTL.get(re.sub(r"\d+$", "", sys.platform))
    if names is None:
        return None
    try:
        out = subprocess.run(["sysctl", "-n", *names], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                             check=True, text=True).stdout
    except (FileNotFoundError, subprocess.CalledProcessError):
        return None
    return tuple(map(int, out.split()))


def candidate_ranges(exclude=()):
    """The port numbers outside the ephemeral range and without exclude, as a list of (first, last)."""
    ephemeral = ephemeral_range()
    if ephemeral is None:
        ranges = [FALLBACK_PORTS]
    else:
        first, last = sorted(ephemeral)     # FreeBSD keeps first > last as written
        try:
            with open(UNPRIVILEGED) as f:
                low = max(1024, int(f.read()))
        except FileNotFoundError:   # the BSDs (1024 by default)
            low = 1024
        ranges = [(low, first - 1), (max(low, last + 1), LAST_PORT)]
    for port in exclude:
        ranges = [part for a, b in ranges for part in (((a, port - 1), (port + 1, b)) if a <= port <= b else ((a, b),))]
    ranges = [(a, b) for a, b in ranges if a <= b]
    if not ranges:
        raise RuntimeError("no port numbers for the tests outside the ephemeral range %s" % (ephemeral,))
    return ranges


def _write(path, text):
    with open(path, "w") as f:
        f.write(text)


def _ipv6_aliases():
    try:
        socket.socket(socket.AF_INET6, socket.SOCK_DGRAM).close()
    except OSError as e:
        if e.errno != errno.EAFNOSUPPORT:
            raise
        return []   # a kernel without IPv6: the IPv6 tests skip
    out = subprocess.run(["sh", os.path.join(os.path.dirname(HERE), "loopback-aliases"), "--list6"],
                         stdout=subprocess.PIPE, text=True, check=True).stdout
    return out.split()


def _lo_up():
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        flags = struct.unpack("16sh14x", fcntl.ioctl(s, SIOCGIFFLAGS, struct.pack("16sh14x", b"lo", 0)))[1]
        fcntl.ioctl(s, SIOCSIFFLAGS, struct.pack("16sh14x", b"lo", flags | IFF_UP))


def _add6(address):
    with socket.socket(socket.AF_INET6, socket.SOCK_DGRAM) as s:
        request = socket.inet_pton(socket.AF_INET6, address) + struct.pack("Ii", 128, socket.if_nametoindex("lo"))
        fcntl.ioctl(s, SIOCSIFADDR, request)


class Unavailable(Exception):
    """The system refuses a step of the namespace setup."""


def _setup(qlen, aliases, reserved, wait=0.0):
    """unshare() and the network of the new namespace; Unavailable if the system refuses a step.

    wait: the seconds that unshare() tries again after ENOSPC (the limit of user namespaces).
    """
    uid, gid = os.geteuid(), os.getegid()
    libc = ctypes.CDLL(None, use_errno=True)
    deadline = time.monotonic() + wait
    while libc.unshare(CLONE_NEWUSER | CLONE_NEWNET):
        e = ctypes.get_errno()
        if e == errno.ENOSPC and time.monotonic() < deadline:
            time.sleep(0.01)
            continue
        if e in UNSHARE_UNAVAILABLE:
            raise Unavailable("unshare(): %s%s" % (os.strerror(e), " (also after %.0f s)" % wait if wait else ""))
        raise OSError(e, "unshare()")
    steps = [("setgroups", lambda: _write("/proc/self/setgroups", "deny")),
             ("uid_map", lambda: _write("/proc/self/uid_map", "%d %d 1" % (uid, uid))),
             ("gid_map", lambda: _write("/proc/self/gid_map", "%d %d 1" % (gid, gid))),
             ("lo up", _lo_up),
             *(("address %s" % a, lambda a=a: _add6(a)) for a in aliases),
             ("max_dgram_qlen", lambda: _write(QLEN, qlen))]
    if reserved:
        steps.append(("reserved ports", lambda: _write(RESERVED, ",".join(map(str, reserved)))))
    for name, step in steps:
        try:
            step()
        except PermissionError as e:   # EPERM, EACCES: a policy refuses it
            raise Unavailable("%s: %s" % (name, e.strerror)) from None


def _probe(qlen, aliases, reserved):
    """Run _setup() in a child: None if it works there, the reason if the system refuses it; raise for other ends."""
    r, w = os.pipe()
    try:
        pid = os.fork()
    except OSError:
        os.close(r)
        os.close(w)
        raise
    if pid == 0:
        status = 1
        try:
            os.close(r)
            try:
                _setup(qlen, aliases, reserved)
                answer = "ok"
            except Unavailable as e:
                answer = "unavailable %s" % e
            except BaseException as e:  # the parent raises it
                answer = "error %s: %s" % (type(e).__name__, e)
            os.write(w, answer.encode())
            status = 0
        finally:
            os._exit(status)    # never back into the code of the caller
    os.close(w)
    try:
        with os.fdopen(r, "rb") as f:
            answer = f.read().decode("utf-8", "replace")
    finally:
        _, status = os.waitpid(pid, 0)
    if status == 0 and answer == "ok":
        return None
    if status == 0 and answer.startswith("unavailable "):
        return answer[len("unavailable "):]
    raise RuntimeError("the probe of the network namespace ended with status %#x: %r" % (status, answer))


def _relay_target():
    """(address, port) of the Samba DC that the relay serves in the namespace, or None."""
    url = os.environ.get("TACTEST_SAMBA_DC")
    if not url:
        return None
    m = re.fullmatch(r"ldaps://127\.0\.0\.1:([0-9]{1,5})", url)     # the form of samba-dc/start, and nothing else
    if not m or not 0 < int(m[1]) < 65536:
        raise RuntimeError("TACTEST_SAMBA_DC=%s: the tests take only ldaps://127.0.0.1:PORT with PORT 1-65535, the "
                           "form that samba-dc/start writes" % url)
    return "127.0.0.1", int(m[1])


def _start_relay():
    global _relay
    control, child = socket.socketpair(socket.AF_UNIX, socket.SOCK_STREAM)
    fd, log = tempfile.mkstemp(prefix="tactest-relay-", suffix=".log")   # pytest can capture fd 2 of the controller
    try:
        proc = subprocess.Popen([sys.executable, "-I", os.path.join(HERE, "relay.py"), str(child.fileno())],
                                pass_fds=(child.fileno(),), stderr=fd)
    except BaseException:
        control.close()
        os.unlink(log)
        raise
    finally:
        os.close(fd)
        child.close()
    _relay = (proc, control, os.getpid(), log)
    atexit.register(stop_relay)


def _hand_over(address, port):
    """Give the relay a listener on address:port in the new namespace; it answers "ok"."""
    proc, control, _, log = _relay
    family = socket.AF_INET6 if ":" in address else socket.AF_INET
    with socket.create_server((address, port), family=family) as listener:
        socket.send_fds(control, [b"%s %d\n" % (address.encode(), port)], [listener.fileno()])
    control.settimeout(RELAY_WAIT)
    answer = control.makefile("rb").readline().strip()
    control.settimeout(None)
    if answer != b"ok":
        try:
            status = proc.wait(RELAY_WAIT)
        except subprocess.TimeoutExpired:
            status = None
        raise RuntimeError("the relay of %s:%d answered %r (exit status %s); its stderr: %s"
                           % (address, port, answer, status, log))


def relay_status():
    """None while the relay runs (or without a relay), else its exit status."""
    return None if _relay is None else _relay[0].poll()


def relay_log():
    """The path of the stderr of the relay, or None without a relay."""
    return None if _relay is None else _relay[3]


def stop_relay():
    """End the relay (idempotent). Report an exit before this call or an exit status other than 0 on stderr, and keep
    the stderr file of the relay then."""
    global _relay
    if _relay is None or _relay[2] != os.getpid():   # a forked child does not own the relay
        return
    proc, control, _, log = _relay
    _relay = None
    atexit.unregister(stop_relay)
    early = proc.poll()
    control.close()
    try:
        status = proc.wait(RELAY_WAIT)
    except subprocess.TimeoutExpired:
        proc.kill()
        status = proc.wait()
    if early is None and status == 0:
        os.unlink(log)
    else:
        sys.stderr.write("tactest: the relay of the Samba DC exited with status %d%s; its stderr: %s\n"
                         % (status, " during the run" if early is not None else "", log))


def _drop_caps():
    class Header(ctypes.Structure):
        _fields_ = (("version", ctypes.c_uint32), ("pid", ctypes.c_int))

    class Data(ctypes.Structure):
        _fields_ = (("effective", ctypes.c_uint32), ("permitted", ctypes.c_uint32), ("inheritable", ctypes.c_uint32))
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.capset(ctypes.byref(Header(0x20080522, 0)), (Data * 2)()):     # _LINUX_CAPABILITY_VERSION_3
        raise OSError(ctypes.get_errno(), "capset()")


def _private(target):
    """None after the process entered a network namespace of its own; the reason if the system refuses it."""
    if not os.path.exists("/proc/self/uid_map"):
        return "the kernel has no user namespaces"
    threads = len(os.listdir("/proc/self/task"))
    if threads != 1:
        raise RuntimeError("%d threads: unshare() of a user namespace needs a process with one thread" % threads)
    with open(QLEN) as f:
        qlen = f.read()
    aliases = _ipv6_aliases()
    reserved = [target[1]] if target else []
    reason = _probe(qlen, aliases, reserved)
    if reason:
        return reason
    root = os.geteuid() == 0    # a root run keeps its capabilities
    _changing.append(os.getpid())
    if target:
        _start_relay()
    try:
        _setup(qlen, aliases, reserved, FREE_WAIT)
        if target:
            _hand_over(*target)
    finally:
        if not root:    # also after a failure: the new user namespace gave the process all capabilities
            _drop_caps()
    return None


def _abstract_names():
    """{name: inode} of the abstract Unix socket names of this network namespace, as bytes ("@" for the NUL byte)."""
    with open("/proc/net/unix", "rb") as f:     # a name can have any bytes
        next(f)
        rows = [line.split() for line in f]
    return {row[7]: int(row[6]) for row in rows if len(row) == 8 and row[7].startswith(b"@")}


def _abstract(name):
    """The form of the abstract name in /proc/net/unix."""
    return b"@" + name[1:].encode()


def _netns():
    return os.stat("/proc/self/ns/net").st_ino


def _own(reason):
    """The abstract name of the host-mode mutex: a second run in this network namespace fails at once.

    Also while a process of a run lives whose controller ended: each process holds a name of its own (_hold()).
    """
    busy = "another test run uses the ports of this network namespace (host mode: %s)" % reason
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        s.bind(MUTEX)
    except OSError as e:
        s.close()
        if e.errno != errno.EADDRINUSE:
            raise
        raise RuntimeError(busy) from None
    prefix = _abstract(WORKER_MUTEX)
    pids = sorted(name[len(prefix):].split(b".")[0].decode("ascii", "replace") for name in _abstract_names()
                  if name.startswith(prefix))
    if pids:
        s.close()
        raise RuntimeError("%s; its processes: %s" % (busy, ", ".join(pids)))
    os.environ[MUTEX_OWNER] = "%d %d" % (os.fstat(s.fileno()).st_ino, _netns())
    return s


def _hold():
    """In a process of a host-mode run (a worker, or a child that imports tactest) in the network namespace of the
    controller: bind the name of the process, then make sure that the mutex of the controller still exists. A new run
    binds the mutex first and then looks for these names."""
    owner = os.environ.get(MUTEX_OWNER)
    if not owner or _keep:
        return
    inode, netns = map(int, owner.split())
    if _netns() != netns:   # another port space
        return
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.bind(WORKER_MUTEX + "%d.%s" % (os.getpid(), uuid.uuid4().hex))
    if _abstract_names().get(_abstract(MUTEX)) != inode:
        s.close()
        raise RuntimeError("the controller of this test run ended: its host-mode mutex is gone")
    _keep.append(s)


def _counter():
    base = os.environ.get("TACTEST_WORKDIR")
    if base:
        os.makedirs(base, exist_ok=True)
    fd, path = tempfile.mkstemp(prefix="tactest-ports-", dir=base or None)
    os.close(fd)
    atexit.register(_remove, path, os.getpid())
    return path


def _remove(path, owner):
    if os.getpid() == owner:    # not in a forked child that exits through sys.exit()
        os.unlink(path)


def enter():
    """Enter the port space of the run, once per run: a child that inherits SPACE does not enter again, and a process
    of a host-mode run binds its name (_hold())."""
    if SPACE in os.environ:
        _hold()
        return
    if os.environ.get("PYTEST_XDIST_WORKER"):  # its controller did not import tactest, so each worker has its own counter
        raise RuntimeError("an xdist worker without the port space of its controller: the controller did not load "
                           "conftest.py; run pytest in %s or name that directory" % os.path.dirname(HERE))
    if _changing:
        raise RuntimeError("an earlier enter() failed after it changed the namespaces of this process: start a new "
                           "process")
    mutex = None
    try:    # one cleanup path for each failure, also of _private() after it started the relay
        target = _relay_target()    # also in host mode: one rule for TACTEST_SAMBA_DC
        reason = _private(target) if LINUX else "no user and network namespaces on %s" % sys.platform
        if reason is not None and LINUX:     # host mode: the tests connect to the DC directly
            mutex = _own(reason)
        os.environ[RANGES] = ",".join("%d-%d" % r for r in candidate_ranges([target[1]] if target else ()))
        os.environ.pop(RELAY_LOG, None)
        if relay_log() is not None:
            os.environ[RELAY_LOG] = relay_log()
        os.environ[COUNTER] = _counter()
        os.environ[SPACE] = "private" if reason is None else "host: " + reason     # last: SPACE marks a complete setup
    except BaseException:
        for name in (SPACE, COUNTER, RANGES, RELAY_LOG, MUTEX_OWNER):
            os.environ.pop(name, None)
        if mutex is not None:
            mutex.close()
        stop_relay()
        raise
    if mutex is not None:
        _keep.append(mutex)


def in_host_mode():
    return os.environ.get(SPACE, "").startswith("host")


def describe():
    """One line for the pytest header and for errors."""
    return "port space: " + os.environ.get(SPACE, "not entered")

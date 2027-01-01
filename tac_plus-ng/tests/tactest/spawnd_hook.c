/* LD_PRELOAD for spawnd: holds or fails connect() of a UDP reply socket (bound before connect()), holds sendmsg(), or fails sendto().
 *
 * TACTEST_SPAWND_HOOK names a directory. The test creates one of these files in it:
 *   pause-before, pause-after: the next such connect() creates "paused" before (or after) the connect and waits up
 *       to 60 s for "go"; then it removes "paused". "paused" has the inode of the socket. If it cannot create
 *       "paused", it does not wait.
 *   fail: each such connect() fails with EACCES, as for a route of type "prohibit", and creates "failed"
 *   pause-send-N: the next sendmsg() on a Unix socket of a message of type N (enum scm_token) waits as above
 *   full-send-N: while it exists, sendmsg() of type N fails with EAGAIN, as on a full socket (also in the workers);
 *       the hook writes the pid of the process to "full-sent-N"
 *   fail-send-N: as full-send-N, but with EPIPE, as after the end of spawnd; the pid goes to "fail-sent-N"
 *   nomem-send-N: as full-send-N, but with ENOMEM, a temporary error; the pid goes to "nomem-sent-N"
 *   full-write-udp: while it exists, write() on a UDP socket fails with EAGAIN, as on a full socket (the DTLS records
 *       of a worker); the hook writes the pid of the process and the CLOCK_MONOTONIC time of the first such write
 *       to "full-written-udp"
 *   fail-write-cache: while it exists, write() to the temporary file of a cache or taint file write
 *       ("xx/<hash>[.t]-<32 or 8 hex digits>") writes only half of the data, as on a full file system
 *   fail-close-cache: while it exists, close() of the temporary file of a cache or taint file write closes the file
 *       and then fails with EIO, as after a failed write-back on NFS
 *   monotonic-offset: while it exists, clock_gettime(CLOCK_MONOTONIC) adds the seconds in it (the DTLS cookie key)
 *   monotonic-at: while it exists, clock_gettime(CLOCK_MONOTONIC) gives the time in it (seconds with up to 9
 *       decimals), and monotonic-offset does not apply
 *   realtime-at: while it exists, gettimeofday() gives the time in it (microseconds since the epoch): the clock of the
 *       timers and of io_now stands still
 *   fail-sendto-N: each sendto() to IP port N fails with EACCES and creates "sendto-failed"
 *   fail-rename-taint: while it exists, renameat() to a name that ends in ".t" (a tacinfo_cache taint file) fails with
 *       ENOSPC; if the file holds a directory path, only for a directory descriptor of that path; the hook writes the
 *       pid to "rename-failed"
 *   pause-rename-cache: the next renameat() to a cache file name "xx/<32 hex digits>" waits as above; "paused" has
 *       the pid and the new name
 *   fail-rename-cache: while it exists, renameat() to a cache file name fails with ENOSPC; the hook writes the pid and
 *       the new name to "rename-failed"
 *   pause-unlink-cache: the next unlinkat() of a cache file name "xx/<32 hex digits>" waits as above; "paused" has
 *       the pid and the name
 *   fail-unlink-probe: while it exists, unlinkat() of a name of 32 characters without "/" (the write probe of a
 *       cache module) fails with EPERM, as in a directory with the append-only attribute
 *   fail-unlink-cache-tmp: while it exists, unlinkat() of the temporary file of a cache or taint file write
 *       ("xx/<hash>[.t]-<32 hex digits>") fails with EPERM, as in a subdirectory with the append-only attribute; if
 *       the file holds a directory path, only for a directory descriptor of that path
 *   fail-entropy: while it exists, getentropy() fails with ENOSYS (no getrandom() in the kernel) and open() of
 *       /dev/urandom fails with ENOENT (no /dev, as in a chroot); the hook writes the pid to "entropy-failed"
 *   fail-setegid: while it exists, setegid() fails with EIO (not a missing permission: mavis_ids_switch() refuses);
 *       if the file holds "K F", the next K calls pass and only the F calls after them fail; the hook writes the pid
 *       to "setegid-failed"
 *   drain-poll: while it exists, the first poll() with no descriptor (the log drain of a worker that exits) creates
 *       "drain-timeout" with the pid and the timeout of that poll() (ms), then "in-drain" with the pid and the
 *       CLOCK_MONOTONIC time; the first text with "not written at exit" on stderr
 *       creates "report-at" with the pid and the CLOCK_MONOTONIC time, and each such text replaces "report-last"
 *   pause-drain: (with drain-poll) that first poll() creates "drain-paused" after "in-drain" and waits up to 60 s for
 *       "drain-go"; then it removes "drain-paused" and calls poll()
 *   short-write-log: the next write() to a regular file named connection.log writes at most 10 bytes; then the hook
 *       moves the text of "short-write-log" (seconds) to "monotonic-offset": the deadline of the drain is over
 *   enospc-log: the next write() to a regular file named connection.log fails with ENOSPC; the hook removes
 *       "enospc-log"
 *   again-log: the next write() of more than 10 bytes to a regular file named connection.log writes 10 bytes and
 *       creates "again-next"; the next write() to that file after it fails with EAGAIN, removes "again-next" and
 *       creates "again-failed"
 *   enospc-next-log: the next write() of more than 10 bytes to a regular file named connection.log writes 10 bytes
 *       and creates "enospc-log": the next write() to that file after it fails with ENOSPC
 *   late-seek: the hook creates it when lseek() on a regular file named connection2.log comes while
 *       "monotonic-offset" exists (after the deadline of the drain)
 *   slow-write-log: while it exists, each write() of more than 10 bytes to a regular file named connection.log or
 *       connection2.log writes 10 bytes and then waits 300 ms
 *   pause-report: the next text with "not written at exit" on stderr creates "report-paused" and waits up to 60 s
 *       for "report-go" (stdio does not call write() through the PLT: the hook takes the fprintf() family; it reads
 *       the text only while "drain-poll" exists)
 *   fail-read-count: while it exists, read() of a cache file "xx/<32 hex digits>" fails with EIO
 *   fail-read-count-once: the next read() of such a file fails with EIO
 *   go-on-lock-busy: the next lock request that fails because another process holds the lock creates "go"
 * Without a file of the test, a lock request (F_SETLK, F_OFD_SETLK) that fails because another process holds the lock
 * writes the pid to "lock-busy"; the next write lock of that process on the same byte writes the pid to
 * "lock-after-busy".
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <poll.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

static int take(const char *dir, const char *name)
{
    char path[4096];
    snprintf(path, sizeof(path), "%s/%s", dir, name);
    return !unlink(path);
}

// Each process writes its own file, so no other writer truncates it; keep: link(), so the file of the first writer stays.
// Returns 1 if the file has the whole text.
static int create(const char *dir, const char *name, const char *text, int keep)
{
    char path[4096];
    snprintf(path, sizeof(path), "%s/%s.%d.new", dir, name, (int) getpid());
    int fd = open(path, O_CREAT | O_TRUNC | O_WRONLY, 0600);
    if (fd < 0)
	return 0;
    size_t len = strlen(text);
    int complete = write(fd, text, len) == (ssize_t) len;
    if (close(fd) || !complete) {	// a later call publishes the whole text
	unlink(path);
	return 0;
    }
    char final[4096];
    snprintf(final, sizeof(final), "%s/%s", dir, name);
    int published;
    if (keep) {
	published = !link(path, final);
	unlink(path);
    } else {
	published = !rename(path, final);
	if (!published)		// e.g. "final" is a directory
	    unlink(path);
    }
    return published;
}

static void wait_for_go(const char *dir, const char *paused, const char *go)
{
    if (!create(dir, paused, "", 0))
	return;
    struct timespec ms = {.tv_nsec = 1000000 };
    for (int i = 0; i < 60000 && !take(dir, go); i++)
	nanosleep(&ms, NULL);
    take(dir, paused);
}

static void hold_text(const char *dir, const char *text)
{
    if (!create(dir, "paused", text, 0))	// the test waits for "paused" before it sends "go"
	return;
    struct timespec ms = {.tv_nsec = 1000000 };
    for (int i = 0; i < 60000 && !take(dir, "go"); i++)
	nanosleep(&ms, NULL);
    take(dir, "paused");
}

static void hold(const char *dir, int fd)
{
    struct stat st = { 0 };
    char text[64];
    fstat(fd, &st);
    snprintf(text, sizeof(text), "%lu\n", (unsigned long) st.st_ino);
    hold_text(dir, text);
}

static int family(int fd)
{
    struct sockaddr_storage local;
    socklen_t local_len = sizeof(local);
    if (getsockname(fd, (struct sockaddr *) &local, &local_len) || local_len < sizeof(sa_family_t))
	return -1;
    return ((struct sockaddr *) &local)->sa_family;
}

int connect(int fd, const struct sockaddr *sa, socklen_t len)
{
    static int (*real)(int, const struct sockaddr *, socklen_t);
    int caller_errno = errno;	// the probes below must not change it
    if (!real)
	real = (int (*)(int, const struct sockaddr *, socklen_t)) dlsym(RTLD_NEXT, "connect");
    const char *dir = getenv("TACTEST_SPAWND_HOOK");
    struct sockaddr_storage local;
    socklen_t local_len = sizeof(local);
    int type = 0;
    socklen_t type_len = sizeof(type);
    if (!dir || getsockopt(fd, SOL_SOCKET, SO_TYPE, &type, &type_len) || type != SOCK_DGRAM
	|| getsockname(fd, (struct sockaddr *) &local, &local_len) || local_len < sizeof(sa_family_t)
	|| !(((struct sockaddr *) &local)->sa_family == AF_INET ? ((struct sockaddr_in *) &local)->sin_port
	     : ((struct sockaddr_in6 *) &local)->sin6_port)) {
	errno = caller_errno;
	return real(fd, sa, len);
    }
    char path[4096];
    snprintf(path, sizeof(path), "%s/fail", dir);
    if (!access(path, F_OK)) {
	create(dir, "failed", "", 0);
	errno = EACCES;
	return -1;
    }
    if (take(dir, "pause-before"))
	hold(dir, fd);
    errno = caller_errno;
    int result = real(fd, sa, len);
    int e = errno;
    if (take(dir, "pause-after"))
	hold(dir, fd);
    errno = e;
    return result;
}

ssize_t sendmsg(int fd, const struct msghdr *msg, int flags)
{
    static ssize_t (*real)(int, const struct msghdr *, int);
    int caller_errno = errno;
    if (!real)
	real = (ssize_t (*)(int, const struct msghdr *, int)) dlsym(RTLD_NEXT, "sendmsg");
    const char *dir = getenv("TACTEST_SPAWND_HOOK");
    int type;
    if (dir && msg->msg_iovlen > 0 && msg->msg_iov[0].iov_len >= sizeof(type) && family(fd) == AF_UNIX) {
	char name[64];
	memcpy(&type, msg->msg_iov[0].iov_base, sizeof(type));
	snprintf(name, sizeof(name), "pause-send-%d", type);
	if (take(dir, name))
	    hold(dir, fd);
	static const struct {
	    const char *send, *sent;
	    int error;
	} modes[] = { { "full-send", "full-sent", EAGAIN }, { "fail-send", "fail-sent", EPIPE }, { "nomem-send", "nomem-sent", ENOMEM } };
	for (size_t i = 0; i < sizeof(modes) / sizeof(modes[0]); i++) {
	    char path[4096];
	    snprintf(path, sizeof(path), "%s/%s-%d", dir, modes[i].send, type);
	    if (!access(path, F_OK)) {
		char pid[32];
		snprintf(pid, sizeof(pid), "%d", (int) getpid());
		snprintf(name, sizeof(name), "%s-%d", modes[i].sent, type);
		create(dir, name, pid, 0);
		errno = modes[i].error;
		return -1;
	    }
	}
    }
    errno = caller_errno;
    return real(fd, msg, flags);
}

// write() runs in signal handlers (catchterm() of spawnd): resolve and format before, and keep that path async-signal-safe
static ssize_t (*real_write)(int, const void *, size_t);
static int (*real_close)(int);
static char write_dir[4000], offset_path[4096], close_path[4096], at_path[4096], realtime_path[4096];

__attribute__((constructor)) static void write_hook_init(void)
{
    real_write = (ssize_t (*)(int, const void *, size_t)) dlsym(RTLD_NEXT, "write");
    real_close = (int (*)(int)) dlsym(RTLD_NEXT, "close");
    const char *dir = getenv("TACTEST_SPAWND_HOOK");
    if (dir && strlen(dir) < sizeof(write_dir)) {
	strcpy(write_dir, dir);
	snprintf(offset_path, sizeof(offset_path), "%s/monotonic-offset", dir);
	snprintf(close_path, sizeof(close_path), "%s/fail-close-cache", dir);
	snprintf(at_path, sizeof(at_path), "%s/monotonic-at", dir);
	snprintf(realtime_path, sizeof(realtime_path), "%s/realtime-at", dir);
    }
}

static int udp_socket(int fd)
{
    int type = 0, protocol = 0, f = family(fd);
    socklen_t len = sizeof(type);
    if ((f != AF_INET && f != AF_INET6) || getsockopt(fd, SOL_SOCKET, SO_TYPE, &type, &len) || type != SOCK_DGRAM)
	return 0;
    len = sizeof(protocol);
    return !getsockopt(fd, SOL_SOCKET, SO_PROTOCOL, &protocol, &len) && protocol == IPPROTO_UDP;
}

// fd is a temporary file "xx/<32 hex digits>[.t]-<32 or 8 hex digits>" of a cache or taint file write
// (8: the old pid name); async-signal-safe
static int cache_tmp_file(int fd)
{
    char fd_path[32] = "/proc/self/fd/", digits[16], name[4096];
    int n = 0;
    do
	digits[n++] = (char) ('0' + fd % 10);
    while ((fd /= 10) && n < (int) sizeof(digits));
    size_t len = strlen(fd_path);
    while (n)
	fd_path[len++] = digits[--n];
    fd_path[len] = 0;
    ssize_t l = readlink(fd_path, name, sizeof(name) - 1);
    if (l < 0)
	return 0;
    name[l] = 0;
    const char *hex = "0123456789abcdef", *dash = strrchr(name, '-'), *slash = strrchr(name, '/');
    size_t suffix = dash ? strlen(dash + 1) : 0;
    return dash && slash && slash - name >= 3 && slash[-3] == '/' && strspn(slash + 1, hex) == 32
	&& (dash - slash == 33 || (dash - slash == 35 && !strncmp(slash + 33, ".t", 2)))
	&& (suffix == 32 || suffix == 8) && strspn(dash + 1, hex) == suffix;
}

// A regular file whose name ends with suffix; no snprintf(): write() calls it in signal handlers
static int log_file(int fd, const char *suffix)
{
    struct stat st;
    char link[32] = "/proc/self/fd/", digits[16], target[4096];
    if (fd < 0 || fstat(fd, &st) || !S_ISREG(st.st_mode))
	return 0;
    int n = 0, i = 14;
    for (int v = fd; !n || v; v /= 10)
	digits[n++] = (char) ('0' + v % 10);
    while (n)
	link[i++] = digits[--n];
    link[i] = 0;
    ssize_t len = readlink(link, target, sizeof(target) - 1), n_suffix = (ssize_t) strlen(suffix);
    return len > n_suffix && !memcmp(target + len - n_suffix, suffix, (size_t) n_suffix);
}

static int connection_log(int fd)
{
    return log_file(fd, "/connection.log");
}

ssize_t write(int fd, const void *buf, size_t len)
{
    int caller_errno = errno;
    if (!real_write)		// a write before the constructor ran
	write_hook_init();
    if (!real_write) {
	errno = ENOSYS;
	return -1;
    }
    if (*write_dir && connection_log(fd)) {	// a trigger file is used once: its unlink() tells that it was there
	char path[4096];
	strcpy(path, write_dir);
	strcat(path, "/enospc-log");
	if (!unlink(path)) {
	    errno = ENOSPC;
	    return -1;
	}
	strcpy(path, write_dir);
	strcat(path, "/again-next");
	if (!unlink(path)) {
	    create(write_dir, "again-failed", "", 0);
	    errno = EAGAIN;
	    return -1;
	}
	strcpy(path, write_dir);
	strcat(path, "/again-log");
	if (len > 10 && !unlink(path)) {
	    errno = caller_errno;
	    ssize_t result = real_write(fd, buf, 10);
	    int e = errno;
	    create(write_dir, "again-next", "", 0);
	    errno = e;
	    return result;
	}
	strcpy(path, write_dir);
	strcat(path, "/enospc-next-log");
	if (len > 10 && !unlink(path)) {
	    errno = caller_errno;
	    ssize_t result = real_write(fd, buf, 10);
	    int e = errno;
	    create(write_dir, "enospc-log", "", 0);
	    errno = e;
	    return result;
	}
	strcpy(path, write_dir);
	strcat(path, "/short-write-log");
	int f = len > 10 ? open(path, O_RDONLY) : -1;
	if (f > -1) {
	    char offset[32];
	    ssize_t l = read(f, offset, sizeof(offset) - 1);
	    offset[l > 0 ? l : 0] = 0;
	    close(f);
	    if (!unlink(path)) {
		errno = caller_errno;
		ssize_t result = real_write(fd, buf, 10);
		int e = errno;
		create(write_dir, "monotonic-offset", offset, 0);
		errno = e;
		return result;
	    }
	}
    }
    if (*write_dir && len > 10 && (connection_log(fd) || log_file(fd, "/connection2.log"))) {
	char path[4096];
	strcpy(path, write_dir);
	strcat(path, "/slow-write-log");
	if (!access(path, F_OK)) {
	    errno = caller_errno;
	    ssize_t result = real_write(fd, buf, 10);
	    int e = errno;
	    struct timespec wait = {.tv_nsec = 300000000 };
	    nanosleep(&wait, NULL);
	    errno = e;
	    return result;
	}
    }
    if (*write_dir) {
	char path[4096];
	strcpy(path, write_dir);
	strcat(path, "/full-write-udp");
	if (!access(path, F_OK) && udp_socket(fd)) {
	    strcpy(path, write_dir);
	    strcat(path, "/full-written-udp");
	    if (access(path, F_OK)) {
		struct timespec now;
		char text[64];
		clock_gettime(CLOCK_MONOTONIC, &now);
		snprintf(text, sizeof(text), "%d %lld.%09ld", (int) getpid(), (long long) now.tv_sec, now.tv_nsec);
		create(write_dir, "full-written-udp", text, 1);
	    }
	    errno = EAGAIN;
	    return -1;
	}
	strcpy(path, write_dir);
	strcat(path, "/fail-write-cache");
	if (len > 1 && !access(path, F_OK) && cache_tmp_file(fd)) {
	    errno = caller_errno;
	    return real_write(fd, buf, len / 2);
	}
    }
    errno = caller_errno;
    return real_write(fd, buf, len);
}

// also in signal handlers: async-signal-safe as write() above
int close(int fd)
{
    if (!real_close)		// a close before the constructor ran
	return (int) syscall(SYS_close, fd);
    if (*close_path && !access(close_path, F_OK) && cache_tmp_file(fd)) {
	real_close(fd);
	errno = EIO;
	return -1;
    }
    return real_close(fd);
}

// Raw system calls only: write() above calls it in signal handlers, and the allocator of ASan calls it (no dlsym())
int clock_gettime(clockid_t id, struct timespec *ts)
{
    int result = (int) syscall(SYS_clock_gettime, id, ts);
    if (result || id != CLOCK_MONOTONIC || !*offset_path)
	return result;
    int e = errno;
    char text[32];
    long fd = syscall(SYS_openat, AT_FDCWD, at_path, O_RDONLY);
    if (fd > -1) {
	long n = syscall(SYS_read, fd, text, sizeof(text)), i = 0, scale = 100000000;
	syscall(SYS_close, fd);
	ts->tv_sec = 0;
	ts->tv_nsec = 0;
	for (; i < n && text[i] >= '0' && text[i] <= '9'; i++)
	    ts->tv_sec = ts->tv_sec * 10 + text[i] - '0';
	if (i < n && text[i] == '.')
	    for (i++; i < n && scale && text[i] >= '0' && text[i] <= '9'; i++, scale /= 10)
		ts->tv_nsec += (text[i] - '0') * scale;
	errno = e;
	return result;
    }
    fd = syscall(SYS_openat, AT_FDCWD, offset_path, O_RDONLY);
    if (fd > -1) {
	long n = syscall(SYS_read, fd, text, sizeof(text));
	syscall(SYS_close, fd);
	long offset = 0;
	for (long i = 0; i < n && text[i] >= '0' && text[i] <= '9'; i++)
	    offset = offset * 10 + text[i] - '0';
	ts->tv_sec += offset;
    }
    errno = e;
    return result;
}

// Raw system calls only, as clock_gettime(); the type of tz as in glibc 2.31 and later
int gettimeofday(struct timeval *restrict tv, void *restrict tz)
{
    int result = (int) syscall(SYS_gettimeofday, tv, tz);
    if (result || !*realtime_path)
	return result;
    int e = errno;
    char text[32];
    long fd = syscall(SYS_openat, AT_FDCWD, realtime_path, O_RDONLY);
    if (fd > -1) {
	long n = syscall(SYS_read, fd, text, sizeof(text));
	syscall(SYS_close, fd);
	long long usec = 0;
	for (long i = 0; i < n && text[i] >= '0' && text[i] <= '9'; i++)
	    usec = usec * 10 + text[i] - '0';
	tv->tv_sec = (time_t) (usec / 1000000);
	tv->tv_usec = (suseconds_t) (usec % 1000000);
    }
    errno = e;
    return result;
}

ssize_t sendto(int fd, const void *buf, size_t len, int flags, const struct sockaddr *sa, socklen_t sa_len)
{
    static ssize_t (*real)(int, const void *, size_t, int, const struct sockaddr *, socklen_t);
    int caller_errno = errno;
    if (!real)
	real = (ssize_t (*)(int, const void *, size_t, int, const struct sockaddr *, socklen_t)) dlsym(RTLD_NEXT, "sendto");
    const char *dir = getenv("TACTEST_SPAWND_HOOK");
    if (dir && sa && (sa->sa_family == AF_INET || sa->sa_family == AF_INET6)) {
	char path[4096];
	snprintf(path, sizeof(path), "%s/fail-sendto-%u", dir, (unsigned) ntohs(sa->sa_family == AF_INET
										 ? ((const struct sockaddr_in *) sa)->sin_port
										 : ((const struct sockaddr_in6 *) sa)->sin6_port));
	if (!access(path, F_OK)) {
	    create(dir, "sendto-failed", "", 0);
	    errno = EACCES;
	    return -1;
	}
    }
    errno = caller_errno;
    return real(fd, buf, len, flags, sa, sa_len);
}

static int armed(const char *name, char *text, size_t size)
{
    const char *dir = getenv("TACTEST_SPAWND_HOOK");
    char path[4096];
    if (!dir)
	return 0;
    snprintf(path, sizeof(path), "%s/%s", dir, name);
    int fd = (int) syscall(SYS_openat, AT_FDCWD, path, O_RDONLY | O_CLOEXEC);
    if (fd < 0)
	return 0;
    ssize_t n = text ? read(fd, text, size - 1) : 0;
    if (text)
	text[n > 0 ? n : 0] = 0;
    close(fd);
    return 1;
}

// 1 if only is empty or the path of the directory descriptor fd
static int only_dir(int fd, const char *only)
{
    char fd_path[64], dir[4096];
    snprintf(fd_path, sizeof(fd_path), "/proc/self/fd/%d", fd);
    ssize_t n = readlink(fd_path, dir, sizeof(dir) - 1);
    dir[n > 0 ? n : 0] = 0;
    return !*only || !strcmp(only, dir);
}

int renameat(int olddirfd, const char *oldpath, int newdirfd, const char *newpath)
{
    static int (*real)(int, const char *, int, const char *);
    if (!real)
	real = (int (*)(int, const char *, int, const char *)) dlsym(RTLD_NEXT, "renameat");
    size_t len = strlen(newpath);
    char only[4096];
    if (len > 2 && !strcmp(newpath + len - 2, ".t") && armed("fail-rename-taint", only, sizeof(only))) {
	if (only_dir(newdirfd, only)) {
	    char pid[32];
	    snprintf(pid, sizeof(pid), "%d", (int) getpid());
	    create(getenv("TACTEST_SPAWND_HOOK"), "rename-failed", pid, 1);
	    errno = ENOSPC;
	    return -1;
	}
    }
    // a cache file name "xx/<32 hex digits>" of tacinfo_cache or tacauth_limit
    if (len == 35 && newpath[2] == '/' && getenv("TACTEST_SPAWND_HOOK")) {
	char text[64];
	snprintf(text, sizeof(text), "%d %s\n", (int) getpid(), newpath);
	if (take(getenv("TACTEST_SPAWND_HOOK"), "pause-rename-cache"))
	    hold_text(getenv("TACTEST_SPAWND_HOOK"), text);
	if (armed("fail-rename-cache", NULL, 0)) {
	    create(getenv("TACTEST_SPAWND_HOOK"), "rename-failed", text, 1);
	    errno = ENOSPC;
	    return -1;
	}
    }
    return real(olddirfd, oldpath, newdirfd, newpath);
}

// path is the temporary file "xx/<32 hex digits>[.t]-<32 hex digits>" of a cache or taint file write
static int cache_tmp_name(const char *path)
{
    const char *hex = "0123456789abcdef";
    if (strlen(path) < 35 || strspn(path, hex) != 2 || path[2] != '/' || strspn(path + 3, hex) != 32)
	return 0;
    const char *rest = path + 35;
    if (!strncmp(rest, ".t", 2))
	rest += 2;
    return rest[0] == '-' && strlen(rest + 1) == 32 && strspn(rest + 1, hex) == 32;
}

// the write probe of a cache module: "<32 hex digits>" in the cache directory; a cache file "xx/<32 hex digits>"
int unlinkat(int dirfd, const char *path, int flags)
{
    static int (*real)(int, const char *, int);
    if (!real)
	real = (int (*)(int, const char *, int)) dlsym(RTLD_NEXT, "unlinkat");
    char only[4096];
    if ((strlen(path) == 32 && !strchr(path, '/') && armed("fail-unlink-probe", NULL, 0))
	|| (cache_tmp_name(path) && armed("fail-unlink-cache-tmp", only, sizeof(only)) && only_dir(dirfd, only))) {
	errno = EPERM;
	return -1;
    }
    if (strlen(path) == 35 && path[2] == '/' && getenv("TACTEST_SPAWND_HOOK")) {
	char text[64];
	snprintf(text, sizeof(text), "%d %s\n", (int) getpid(), path);
	if (take(getenv("TACTEST_SPAWND_HOOK"), "pause-unlink-cache"))
	    hold_text(getenv("TACTEST_SPAWND_HOOK"), text);
    }
    return real(dirfd, path, flags);
}

static int no_entropy(void)
{
    if (!armed("fail-entropy", NULL, 0))
	return 0;
    char pid[32];
    snprintf(pid, sizeof(pid), "%d", (int) getpid());
    create(getenv("TACTEST_SPAWND_HOOK"), "entropy-failed", pid, 1);
    return 1;
}

int getentropy(void *buf, size_t len)
{
    static int (*real)(void *, size_t);
    if (!real)
	real = (int (*)(void *, size_t)) dlsym(RTLD_NEXT, "getentropy");
    if (no_entropy() || !real) {
	errno = ENOSYS;
	return -1;
    }
    return real(buf, len);
}

static int open_hooked(const char *name, const char *path, int flags, va_list ap)
{
    int (*real)(const char *, int, ...) = (int (*)(const char *, int, ...)) dlsym(RTLD_NEXT, name);
    mode_t mode = (flags & O_CREAT) || (flags & O_TMPFILE) == O_TMPFILE ? (mode_t) va_arg(ap, int) : 0;
    if (!strcmp(path, "/dev/urandom") && no_entropy()) {
	errno = ENOENT;
	return -1;
    }
    if (!real) {
	errno = ENOSYS;
	return -1;
    }
    return real(path, flags, mode);
}

int open(const char *path, int flags, ...)
{
    va_list ap;
    va_start(ap, flags);
    int fd = open_hooked("open", path, flags, ap);
    va_end(ap);
    return fd;
}

#ifdef __GLIBC__
// -D_FILE_OFFSET_BITS=64 makes open() of the daemon a call of open64(), _FORTIFY_SOURCE a call of __open64_2()
int open64(const char *path, int flags, ...)
{
    va_list ap;
    va_start(ap, flags);
    int fd = open_hooked("open64", path, flags, ap);
    va_end(ap);
    return fd;
}

static int open_2_hooked(const char *name, const char *path, int flags)
{
    int (*real)(const char *, int) = (int (*)(const char *, int)) dlsym(RTLD_NEXT, name);
    if (!strcmp(path, "/dev/urandom") && no_entropy()) {
	errno = ENOENT;
	return -1;
    }
    if (!real) {
	errno = ENOSYS;
	return -1;
    }
    return real(path, flags);
}

int __open_2(const char *path, int flags)
{
    return open_2_hooked("__open_2", path, flags);
}

int __open64_2(const char *path, int flags)
{
    return open_2_hooked("__open64_2", path, flags);
}
#endif

// "K F" in fail-setegid: 1 if this call fails; the file keeps the counts of the calls that come after it
static int setegid_fails(void)
{
    char path[4096];
    snprintf(path, sizeof(path), "%s/fail-setegid", getenv("TACTEST_SPAWND_HOOK"));
    int fd = (int) syscall(SYS_openat, AT_FDCWD, path, O_RDWR | O_CLOEXEC);
    if (fd < 0)
	return 1;
    char text[64];
    ssize_t n = pread(fd, text, sizeof(text) - 1, 0);
    text[n > 0 ? n : 0] = 0;
    int skip, fail, fails = 1;
    if (sscanf(text, "%d %d", &skip, &fail) == 2) {
	fails = !skip && fail > 0;
	int len = snprintf(text, sizeof(text), "%d %d\n", skip ? skip - 1 : 0, skip || !fail ? fail : fail - 1);
	// a count that the file does not keep: the call fails, and the test sees a failure that it did not set
	if (pwrite(fd, text, (size_t) len, 0) != len || ftruncate(fd, (off_t) len))
	    fails = 1;
    }
    close(fd);
    return fails;
}

int setegid(gid_t gid)
{
    static int (*real)(gid_t);
    if (!real)
	real = (int (*)(gid_t)) dlsym(RTLD_NEXT, "setegid");
    if (armed("fail-setegid", NULL, 0) && setegid_fails()) {
	char pid[32];
	snprintf(pid, sizeof(pid), "%d", (int) getpid());
	create(getenv("TACTEST_SPAWND_HOOK"), "setegid-failed", pid, 1);
	errno = EIO;
	return -1;
    }
    return real(gid);
}

static int drain_armed(void)
{
    char path[4096];
    if (!*write_dir)
	return 0;
    strcpy(path, write_dir);
    strcat(path, "/drain-poll");
    return !access(path, F_OK);
}

// keep: the first stamp stays; else each stamp replaces the last
static void stamp(const char *name, int keep)
{
    char text[64];
    struct timespec now;
    syscall(SYS_clock_gettime, CLOCK_MONOTONIC, &now);
    snprintf(text, sizeof(text), "%d %lld.%09ld", (int) getpid(), (long long) now.tv_sec, now.tv_nsec);
    create(write_dir, name, text, keep);
}

// A stderr text of the tac_plus-ng report() path: time the first and the last loss report, hold one if the test asks.
// Keeps errno for "%m".
static void check_stderr(FILE *f, const char *fmt, va_list ap)
{
    static int reported;
    char text[4096], path[4096];
    va_list copy;
    int e = errno;
    if (f != stderr || !drain_armed()) {
	errno = e;
	return;
    }
    va_copy(copy, ap);
    vsnprintf(text, sizeof(text), fmt, copy);
    va_end(copy);
    if (strstr(text, "not written at exit")) {
	if (!reported) {
	    reported = 1;
	    stamp("report-at", 1);
	}
	stamp("report-last", 0);
	strcpy(path, write_dir);
	strcat(path, "/pause-report");
	if (!unlink(path))
	    wait_for_go(write_dir, "report-paused", "report-go");
    }
    errno = e;
}

// Each entry forwards to its own libc function; the sanitizer runtimes call vfprintf() for the others
int vfprintf(FILE *f, const char *fmt, va_list ap)
{
    static int (*real)(FILE *, const char *, va_list);
    int e = errno;
    if (!real)
	real = (int (*)(FILE *, const char *, va_list)) dlsym(RTLD_NEXT, "vfprintf");
    errno = e;
    check_stderr(f, fmt, ap);
    return real(f, fmt, ap);
}

int fprintf(FILE *f, const char *fmt, ...)
{
    static int (*real)(FILE *, const char *, va_list);
    int e = errno;
    if (!real)
	real = (int (*)(FILE *, const char *, va_list)) dlsym(RTLD_NEXT, "vfprintf");
    errno = e;
    va_list ap;
    va_start(ap, fmt);
    check_stderr(f, fmt, ap);
    int result = real(f, fmt, ap);
    va_end(ap);
    return result;
}

int __vfprintf_chk(FILE *f, int flag, const char *fmt, va_list ap)
{
    static int (*real)(FILE *, int, const char *, va_list);
    int e = errno;
    if (!real)
	real = (int (*)(FILE *, int, const char *, va_list)) dlsym(RTLD_NEXT, "__vfprintf_chk");
    errno = e;
    check_stderr(f, fmt, ap);
    return real(f, flag, fmt, ap);
}

int __fprintf_chk(FILE *f, int flag, const char *fmt, ...)
{
    static int (*real)(FILE *, int, const char *, va_list);
    int e = errno;
    if (!real)
	real = (int (*)(FILE *, int, const char *, va_list)) dlsym(RTLD_NEXT, "__vfprintf_chk");
    errno = e;
    va_list ap;
    va_start(ap, fmt);
    check_stderr(f, fmt, ap);
    int result = real(f, flag, fmt, ap);
    va_end(ap);
    return result;
}

int poll(struct pollfd *fds, nfds_t n, int timeout)
{
    static int (*real)(struct pollfd *, nfds_t, int);
    int e = errno;
    if (!real)
	real = (int (*)(struct pollfd *, nfds_t, int)) dlsym(RTLD_NEXT, "poll");
    static int waited;
    if (!n && !waited && drain_armed()) {
	waited = 1;
	char text[64];
	snprintf(text, sizeof(text), "%d %d", (int) getpid(), timeout);
	create(write_dir, "drain-timeout", text, 1);
	stamp("in-drain", 1);
	if (take(write_dir, "pause-drain"))
	    wait_for_go(write_dir, "drain-paused", "drain-go");
    }
    errno = e;
    return real(fds, n, timeout);
}

static void check_seek(int fd)
{
    int e = errno;
    if (*write_dir && log_file(fd, "/connection2.log") && !access(offset_path, F_OK))
	create(write_dir, "late-seek", "", 1);
    errno = e;
}

off_t lseek(int fd, off_t offset, int whence)
{
    static off_t (*real)(int, off_t, int);
    int e = errno;
    if (!real)
	real = (off_t (*)(int, off_t, int)) dlsym(RTLD_NEXT, "lseek");
    errno = e;
    check_seek(fd);
    return real(fd, offset, whence);
}

#ifdef __GLIBC__			// musl has no lseek64() symbol
off64_t lseek64(int fd, off64_t offset, int whence)
{
    static off64_t (*real)(int, off64_t, int);
    int e = errno;
    if (!real)
	real = (off64_t (*)(int, off64_t, int)) dlsym(RTLD_NEXT, "lseek64");
    errno = e;
    check_seek(fd);
    return real(fd, offset, whence);
}
#endif

// field f of the lock argument; is64: a struct flock64 of fcntl64() (glibc, a daemon with -D_FILE_OFFSET_BITS=64)
#ifdef __GLIBC__
#define LOCK_FIELD(arg, is64, f) ((is64) ? ((struct flock64 *) (arg))->f : ((struct flock *) (arg))->f)
#else
#define LOCK_FIELD(arg, is64, f) ((void) (is64), ((struct flock *) (arg))->f)
#endif

static int fcntl_hooked(const char *name, int fd, int cmd, void *arg, int is64)
{
    int (*real)(int, int, ...) = (int (*)(int, int, ...)) dlsym(RTLD_NEXT, name);
    if (!real) {
	errno = ENOSYS;
	return -1;
    }
    int result = real(fd, cmd, arg);
    int e = errno;
    int lock = cmd == F_SETLK;
#ifdef F_SETLK64
    lock |= cmd == F_SETLK64;
#endif
#ifdef F_OFD_SETLK
    lock |= cmd == F_OFD_SETLK;
#endif
    // the byte of the last lock request that had to wait
    static pid_t busy;
    static off_t busy_start;
    char pid[32];
    snprintf(pid, sizeof(pid), "%d", (int) getpid());
    if (result == -1 && lock && (e == EAGAIN || e == EACCES) && getenv("TACTEST_SPAWND_HOOK")) {
	busy = getpid();
	busy_start = LOCK_FIELD(arg, is64, l_start);
	create(getenv("TACTEST_SPAWND_HOOK"), "lock-busy", pid, 1);
	if (take(getenv("TACTEST_SPAWND_HOOK"), "go-on-lock-busy"))
	    create(getenv("TACTEST_SPAWND_HOOK"), "go", "", 0);
    } else if (!result && lock && busy == getpid() && LOCK_FIELD(arg, is64, l_type) == F_WRLCK
	       && LOCK_FIELD(arg, is64, l_start) == busy_start && LOCK_FIELD(arg, is64, l_len) == 1) {
	busy = 0;
	create(getenv("TACTEST_SPAWND_HOOK"), "lock-after-busy", pid, 1);
    }
    errno = e;
    return result;
}

// the third argument as glibc reads it: an int or a pointer, or none
int fcntl(int fd, int cmd, ...)
{
    va_list ap;
    va_start(ap, cmd);
    void *arg = va_arg(ap, void *);
    va_end(ap);
    return fcntl_hooked("fcntl", fd, cmd, arg, 0);
}

#ifdef __GLIBC__
// -D_FILE_OFFSET_BITS=64 makes fcntl() of the daemon a call of fcntl64()
int fcntl64(int fd, int cmd, ...)
{
    va_list ap;
    va_start(ap, cmd);
    void *arg = va_arg(ap, void *);
    va_end(ap);
    return fcntl_hooked("fcntl64", fd, cmd, arg, 1);
}
#endif

// fd is a cache file "xx/<32 hex digits>" (not a temporary file)
static int cache_file(int fd)
{
    char fd_path[64], name[4096];
    snprintf(fd_path, sizeof(fd_path), "/proc/self/fd/%d", fd);
    ssize_t l = readlink(fd_path, name, sizeof(name) - 1);
    if (l < 36)
	return 0;
    name[l] = 0;
    const char *slash = name + l - 33;
    return *slash == '/' && slash[-3] == '/' && strspn(slash + 1, "0123456789abcdef") == 32;
}

static int read_fails(int fd)
{
    if (getenv("TACTEST_SPAWND_HOOK") && cache_file(fd)
	&& (armed("fail-read-count", NULL, 0) || take(getenv("TACTEST_SPAWND_HOOK"), "fail-read-count-once"))) {
	errno = EIO;
	return 1;
    }
    return 0;
}

ssize_t read(int fd, void *buf, size_t len)
{
    static ssize_t (*real)(int, void *, size_t);
    if (!real)
	real = (ssize_t (*)(int, void *, size_t)) dlsym(RTLD_NEXT, "read");
    return read_fails(fd) ? -1 : real(fd, buf, len);
}

#ifdef __GLIBC__
// _FORTIFY_SOURCE makes read() of the daemon a call of __read_chk()
ssize_t __read_chk(int fd, void *buf, size_t len, size_t size)
{
    static ssize_t (*real)(int, void *, size_t, size_t);
    if (!real)
	real = (ssize_t (*)(int, void *, size_t, size_t)) dlsym(RTLD_NEXT, "__read_chk");
    return read_fails(fd) ? -1 : real(fd, buf, len, size);
}
#endif

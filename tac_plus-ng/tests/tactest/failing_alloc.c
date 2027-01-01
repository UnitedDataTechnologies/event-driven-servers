/* LD_PRELOAD for the daemon: one failed calloc(), malloc() or realloc() in a worker.
 *
 * Environment:
 *   FAIL_ALLOC_FUNC    calloc, malloc or realloc
 *   FAIL_ALLOC_SIZE    the number of bytes of the call that fails (nmemb * size for calloc)
 *   FAIL_ALLOC_ARM     the test creates this file; the Nth such call of a process while it exists removes it and returns NULL
 *   FAIL_ALLOC_NTH     N (unset: 1)
 *   FAIL_ALLOC_PARENT  the pid of the test: its child (spawnd) never fails
 *   FAIL_ALLOC_LOG     gets "fail <pid>" for the failed call, and "exit <pid> <code>" when that process calls exit()
 */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static void *(*real_calloc)(size_t, size_t);
static void *(*real_malloc)(size_t);
static void *(*real_realloc)(void *, size_t);
static int resolving, failed;
static unsigned long seen;

// dlsym() of glibc before 2.34 can ask calloc() for an error buffer; it copes with NULL
static int resolve(void)
{
    if (real_calloc && real_malloc && real_realloc)
	return 1;
    if (resolving)
	return 0;
    resolving = 1;
    real_calloc = (void *(*)(size_t, size_t)) dlsym(RTLD_NEXT, "calloc");
    real_malloc = (void *(*)(size_t)) dlsym(RTLD_NEXT, "malloc");
    real_realloc = (void *(*)(void *, size_t)) dlsym(RTLD_NEXT, "realloc");
    resolving = 0;
    return real_calloc && real_malloc && real_realloc;
}

static void note(const char *text)
{
    int e = errno;
    int log = open(getenv("FAIL_ALLOC_LOG"), O_WRONLY | O_APPEND | O_CREAT, 0600);
    if (log > -1) {
	if (write(log, text, strlen(text)) < 0) {
	}
	close(log);
    }
    errno = e;
}

static int take(const char *func, size_t size)
{
    const char *want = getenv("FAIL_ALLOC_FUNC");
    const char *bytes = getenv("FAIL_ALLOC_SIZE");
    const char *parent = getenv("FAIL_ALLOC_PARENT");
    if (!want || !bytes || !parent || strcmp(want, func) || size != strtoul(bytes, NULL, 10) || getppid() == atoi(parent))
	return 0;
    const char *nth = getenv("FAIL_ALLOC_NTH");
    int e = errno;
    int took = !access(getenv("FAIL_ALLOC_ARM"), F_OK) && ++seen >= (nth ? strtoul(nth, NULL, 10) : 1) && !unlink(getenv("FAIL_ALLOC_ARM"));
    errno = e;
    if (!took)
	return 0;
    char text[32];
    snprintf(text, sizeof(text), "fail %d\n", (int) getpid());
    note(text);
    failed = 1;
    errno = ENOMEM;
    return 1;
}

void *calloc(size_t nmemb, size_t size)
{
    size_t total;
    if (!resolve())
	return NULL;
    if (!__builtin_mul_overflow(nmemb, size, &total) && take("calloc", total))
	return NULL;
    return real_calloc(nmemb, size);
}

void *malloc(size_t size)
{
    if (!resolve())
	return NULL;
    if (take("malloc", size))
	return NULL;
    return real_malloc(size);
}

void *realloc(void *ptr, size_t size)
{
    if (!resolve())
	return NULL;
    if (take("realloc", size))
	return NULL;
    return real_realloc(ptr, size);
}

void exit(int code)
{
    if (failed) {
	char text[48];
	snprintf(text, sizeof(text), "exit %d %d\n", (int) getpid(), code);
	note(text);
    }
    void (*real_exit)(int) = (void (*)(int)) dlsym(RTLD_NEXT, "exit");
    if (real_exit)
	real_exit(code);
    _exit(code);
}

/*
 * pid_write.c
 * (C)2002-2011 by Marc Huber <Marc.Huber@web.de>
 * All rights reserved.
 *
 * $Id$
 *
 */

#include "misc/sysconf.h"

#include <sys/types.h>
#include <sys/stat.h>
#include <unistd.h>
#include <stdio.h>
#include <stdlib.h>
#include <fcntl.h>
#include <ctype.h>
#include <strings.h>
#include <string.h>
#include <errno.h>

static const char rcsid[] __attribute__((used)) = "$Id$";

struct pidfile {
    int fd;
    char path[1];
};

// 0: path names the file of fd; 1: path is gone or names another file; -1: error, with errno
static int moved(int fd, char *path)
{
    struct stat s1, s2;
    if (fstat(fd, &s1))
	return -1;
    if (stat(path, &s2))
	return errno == ENOENT ? 1 : -1;
    return s1.st_dev != s2.st_dev || s1.st_ino != s2.st_ino;
}

// Lock first: a second instance must not change or remove the file of the instance that holds the lock.
struct pidfile *pid_write(char *path, int *locked)
{
    *locked = 0;
    if (!path || !*path) {
	errno = EINVAL;
	return NULL;
    }

    size_t l = strlen(path);
    struct pidfile *p = calloc(1, sizeof(struct pidfile) + l);
    if (!p)
	return NULL;
    memcpy(p->path, path, l + 1);

    for (int tries = 0; tries < 10; tries++) {
	p->fd = open(path, O_WRONLY | O_CREAT | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, S_IROTH | S_IRGRP | S_IWUSR | S_IRUSR);
	if (p->fd < 0)
	    break;

	int e = 0, contended = 0;
	struct stat st;
	struct flock fl = {.l_type = F_WRLCK,.l_whence = SEEK_SET };
	if (fcntl(p->fd, F_SETLK, &fl)) {
	    e = errno;
	    contended = (e == EACCES || e == EAGAIN);
	    struct flock gl = {.l_type = F_WRLCK,.l_whence = SEEK_SET };
	    // EACCES can also come from a policy that denies locks: report a lock only if F_GETLK shows one
	    *locked = contended && !fcntl(p->fd, F_GETLK, &gl) && gl.l_type != F_UNLCK;
	} else if (fstat(p->fd, &st))
	    e = errno;
	else if (!S_ISREG(st.st_mode))
	    e = EINVAL;

	// also when F_GETLK found no lock: the holder can have removed the file and ended after our F_SETLK
	if (!e || contended) {
	    int m = moved(p->fd, path);
	    if (m) {
		e = (m > 0) ? ESTALE : errno;
		*locked = 0;
	    }
	}
	if (e) {
	    close(p->fd);
	    errno = e;
	    // ESTALE: the holder before us removed or replaced the file after our open()
	    if (e == ESTALE)
		continue;
	    break;
	}

	char s[20];
	int n = snprintf(s, sizeof(s), "%lu", (u_long) getpid());
	ssize_t w = -1;
	if (n > 0 && (size_t) n < sizeof(s) && !ftruncate(p->fd, 0) && (w = write(p->fd, s, (size_t) n)) == n
	    && !fchmod(p->fd, S_IROTH | S_IRGRP | S_IWUSR | S_IRUSR))
	    return p;

	e = (w > -1 && w < n) ? EIO : errno;
	if (!moved(p->fd, path))
	    unlink(path);
	close(p->fd);
	errno = e;
	break;
    }

    free(p);
    return NULL;
}

void pid_unlink(struct pidfile **p)
{
    if (*p) {
	struct stat s1, s2;
	if (!fstat((*p)->fd, &s1) && !stat((*p)->path, &s2)
	    && s1.st_dev == s2.st_dev && s1.st_ino == s2.st_ino && s1.st_uid == s2.st_uid) {
	    unlink((*p)->path);
	    close((*p)->fd);
	    free(*p);
	    *p = NULL;
	}
    }
}

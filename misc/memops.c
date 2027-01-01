/*
 * memops.c
 * (C) 2000-2011 Marc Huber <Marc.Huber@web.de>
 * All rights reserved.
 *
 * $Id$
 *
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sysexits.h>
#include <errno.h>
#include <unistd.h>
#include <sys/mman.h>

#if !defined(MADV_DONTDUMP) && defined(MADV_NOCORE)
#define MADV_DONTDUMP MADV_NOCORE	// FreeBSD, DragonFly
#endif
#ifndef MAP_CONCEAL		// OpenBSD
#define MAP_CONCEAL 0
#endif
#include "misc/memops.h"
#include "mavis/log.h"

int vsnprintf_buf(char **out, char *buf, size_t buf_len, const char *fmt, va_list ap)
{
    va_list aq;
    va_copy(aq, ap);
    int len = vsnprintf(buf, buf_len, fmt, aq);
    va_end(aq);
    *out = buf;
    if (len < 0) {
	*buf = 0;
	return 0;
    }
    if ((size_t) len < buf_len)
	return len;
    size_t n = (size_t) len + 1;
    char *t = malloc(n);
    if (!t)
	return (int) buf_len - 1;	// without memory, the text is cut
    int len2 = vsnprintf(t, n, fmt, ap);
    if (len2 < 0 || (size_t) len2 >= n) {
	free(t);
	return (int) buf_len - 1;
    }
    *out = t;
    return len2;
}

// the one place that ends the process when the system has no memory
static void __attribute__((noreturn)) alloc_failed(const char *what, char *file, int line)
{
    logerr("%s (%s:%d)", what, file, line);
    exit(EX_OSERR);
}

char *XXstrdup(const char *s, char *file, int line)
{
    char *a = strdup(s);
    if (!a)
	alloc_failed("strdup", file, line);
    return a;
}

void *XXcalloc(size_t nmemb, size_t size, char *file, int line)
{
    void *a = calloc(nmemb, size);
    if (!a)
	alloc_failed("calloc", file, line);
    return a;
}

void *XXrealloc(void *ptr, size_t size, char *file, int line)
{
    void *a = realloc(ptr, size);
    if (!a)
	alloc_failed("realloc", file, line);
    return a;
}

static void mempool_free(rb_tree_t *, void *);
static void mempool_destroy(rb_tree_t *);

static rb_tree_t *mempool_create(void);
static __inline__ void *mempool_attach(rb_tree_t * pool, void *p)
{
    if (pool && p)
	RB_insert(pool, p);
    return p;
}

static __inline__ void *mempool_detach(rb_tree_t * pool, void *ptr)
{
    if (pool && ptr) {
	rb_node_t *rbn = RB_search(pool, ptr);
	if (rbn) {
	    RB_delete_but_keep_data(pool, rbn);
	    return ptr;
	}
    }
    return NULL;
}

static __inline__ void mempool_free(rb_tree_t * pool, void *ptr)
{
    void **m = ptr;

    if (*m) {
	if (pool) {
	    rb_node_t *rbn = RB_search(pool, *m);
	    if (rbn) {
		RB_delete(pool, rbn);
		*m = NULL;
	    } else
		logerr("potential double-free attempt on %p", *m);
	} else {
	    free(*m);
	    *m = NULL;
	}
    }
}

static int pool_cmp(const void *a, const void *b)
{
    return (a < b) ? -1 : ((a == b) ? 0 : +1);
}

static __inline__ void mempool_destroy(rb_tree_t * pool)
{
    if (pool)
	RB_tree_delete(pool);
}

static __inline__ rb_tree_t *mempool_create(void)
{
    rb_tree_t *pool = RB_tree_new(pool_cmp, free);
    if (!pool)
	alloc_failed("malloc", __FILE__, __LINE__);
    return pool;
}

static __inline__ void *mempool_realloc(rb_tree_t * pool, void *p, size_t len)
{
    return mempool_attach(pool, Xrealloc(mempool_detach(pool, p), len));
}

////

typedef struct {
    u_int arr_count;
    void **arr;
} memlist_t;

static memlist_t *memlist_create(void);
static void *memlist_realloc(memlist_t *, void *, size_t);
static void memlist_destroy(memlist_t *);
static void memlist_add(memlist_t *, void *);
static void *memlist_attach(memlist_t *, void *);

static __inline__ memlist_t *memlist_create(void)
{
    return Xcalloc(1, sizeof(memlist_t));
}

static __inline__ void memlist_add(memlist_t * list, void *p)
{
    if (list && p) {
	// the room doubles at each power of two from 128 on: a realloc() that copies keeps n additions at O(n)
	if (!list->arr_count || (list->arr_count >= 128 && !(list->arr_count & (list->arr_count - 1))))
	    list->arr = Xrealloc(list->arr, (list->arr_count ? 2 * (size_t) list->arr_count : 128) * sizeof(*list->arr));
	list->arr[list->arr_count] = p;
	list->arr_count++;
    }
}

static __inline__ void *memlist_realloc(memlist_t * list, void *p, size_t size)
{
    if (list && p) {
	u_int i = 0;
	for (; i < list->arr_count && list->arr[i] != p; i++);
	p = Xrealloc(p, size);
	if (i < list->arr_count)
	    list->arr[i] = p;
	return p;
    }
    p = Xcalloc(1, size ? size : 1);
    memlist_attach(list, p);
    return p;
}

static __inline__ void memlist_destroy(memlist_t * list)
{
    for (u_int i = 0; i < list->arr_count; i++)
	if (list->arr[i])
	    free(list->arr[i]);
    free(list->arr);
    free(list);
}

static __inline__ void memlist_free(memlist_t * list, void *ptr)
{
    void **m = ptr;
    if (list && *m)
	for (u_int i = 0; i < list->arr_count; i++)
	    if (list->arr[i] == *m) {
		free(*m);
		*m = NULL;
		list->arr_count--;
		if (list->arr_count > 0)
		    list->arr[i] = list->arr[list->arr_count];
		return;
	    }
}

static __inline__ void *memlist_attach(memlist_t * list, void *p)
{
    if (list && p)
	memlist_add(list, p);
    return p;
}

static __inline__ void *memlist_detach(memlist_t * list, void *ptr)
{
    if (list && ptr)
	for (u_int i = 0; i < list->arr_count; i++)
	    if (list->arr[i] == ptr) {
		list->arr_count--;
		if (list->arr_count > 0)
		    list->arr[i] = list->arr[list->arr_count];
		return ptr;
	    }
    return NULL;
}

//

struct mem_free_s {
    void (*f)(void *);
    void *p;
};

struct mem {
    union {
	memlist_t *list;
	rb_tree_t *pool;
    } u;
    enum mem_type type;
    u_int arr_count;
    struct mem_free_s *arr;
};

mem_t *mem_create(enum mem_type type)
{
    if (type) {
	mem_t *m = Xcalloc(1, sizeof(struct mem));
	m->type = type;
	if (type == M_LIST)
	    m->u.list = memlist_create();
	else if (type == M_POOL)
	    m->u.pool = mempool_create();
	return m;
    }
    return NULL;
}

void *mem_alloc(mem_t * m, size_t size)
{
    char *p = Xcalloc(1, size);
    if (m) {
	if (m->type == M_LIST)
	    memlist_attach(m->u.list, p);
	else if (m->type == M_POOL)
	    mempool_attach(m->u.pool, p);
    }
    return p;
}

void *mem_destroy(mem_t * m)
{
    if (m) {
	// the free functions first: their objects (a regex_t, for example) can be in the memory of m
	for (u_int i = 0; i < m->arr_count; i++)
	    m->arr[i].f(m->arr[i].p);
	if (m->type == M_LIST)
	    memlist_destroy(m->u.list);
	else if (m->type == M_POOL)
	    mempool_destroy(m->u.pool);
	if (m->arr)
	    free(m->arr);
	free(m);
    }
    return NULL;
}

void *(mem_free)(mem_t * m, void *ptr)
{
    void **p = ptr;
    if (*p) {
	if (m) {
	    if (m->type == M_POOL)
		mempool_free(m->u.pool, ptr);
	    else if (m->type == M_LIST)
		memlist_free(m->u.list, ptr);
	} else
	    free(*p);
	*p = NULL;
    }
    return NULL;
}

char *mem_strdup(mem_t * m, char *s)
{
    char *p = Xstrdup(s);
    mem_attach(m, p);
    return p;
}

char *mem_strndup(mem_t * m, u_char * s, size_t len)
{
    /* 
     * Add space for a null terminator if needed. Also, no telling
     * what various mallocs will do when asked for a length of zero.
     */
    size_t n = len + 1;
    char *p = Xcalloc(1, n);
    memcpy(p, s, len);
    mem_attach(m, p);
    return p;
}

void *mem_realloc(mem_t * m, void *p, size_t len)
{
    if (m) {
	if (m->type == M_LIST)
	    return memlist_realloc(m->u.list, p, len);
	if (m->type == M_POOL)
	    return mempool_realloc(m->u.pool, p, len);
    }
    return Xrealloc(p, len);
}

void *mem_copy(mem_t * m, void *p, size_t len)
{
    size_t n = len + 1;
    char *b = Xcalloc(1, n);
    memcpy(b, p, len);
    mem_attach(m, b);
    return b;
}

void mem_add_free(mem_t * m, void (*freefun)(void *), void *p)
{
    if (m) {
	if (!(m->arr_count % 16))
	    m->arr = Xrealloc(m->arr, sizeof(struct mem_free_s) * (m->arr_count + 16));
	m->arr[m->arr_count].f = freefun;
	m->arr[m->arr_count].p = p;
	m->arr_count++;
    }
}

struct wipe_span {
    void *p;
    size_t len;
};

static void wipe_span(void *p)
{
    struct wipe_span *w = p;
    memwipe(w->p, w->len);
}

void mem_add_wipe(mem_t * m, void *p, size_t len)
{
    if (!m)
	return;
    struct wipe_span *w = mem_alloc(m, sizeof(struct wipe_span));
    w->p = p;
    w->len = len;
    mem_add_free(m, wipe_span, w);
}

// pages that core dumps leave out (Linux, FreeBSD, DragonFly, OpenBSD), for data that the process keeps until it ends: never freed
void *mem_alloc_nodump(size_t len)
{
    static u_char *next, *end;
    len = (len + 15) & ~(size_t) 15;
    if (!next || (size_t) (end - next) < len) {
	size_t chunk = 16 * (size_t) sysconf(_SC_PAGESIZE);
	size_t n = (len + chunk - 1) / chunk * chunk;
	next = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_CONCEAL, -1, 0);
	if (next == MAP_FAILED)
	    alloc_failed("mmap", __FILE__, __LINE__);
#ifdef MADV_DONTDUMP
	if (madvise(next, n, MADV_DONTDUMP)) {
	    logerr("madvise (%s:%d)", __FILE__, __LINE__);
	    exit(EX_OSERR);
	}
#endif
	end = next + n;
    }
    void *p = next;
    next += len;
    return p;
}

void *mem_attach(mem_t * m, void *p)
{
    if (m && p) {
	if (m->type == M_LIST)
	    return memlist_attach(m->u.list, p);
	if (m->type == M_POOL)
	    return mempool_attach(m->u.pool, p);
    }
    return p;
}

// p is a block of m (from mem_alloc(), mem_strdup() or mem_attach())
int mem_contains(mem_t * m, void *p)
{
    if (!m || !p)
	return 0;
    if (m->type == M_LIST) {
	for (u_int i = 0; i < m->u.list->arr_count; i++)
	    if (m->u.list->arr[i] == p)
		return 1;
	return 0;
    }
    if (m->type == M_POOL)
	return RB_lookup(m->u.pool, p) != NULL;
    return 0;
}

void *mem_detach(mem_t * m, void *p)
{
    if (m && p) {
	if (m->type == M_LIST)
	    return memlist_detach(m->u.list, p);
	if (m->type == M_POOL)
	    return mempool_detach(m->u.pool, p);
    }
    return p;
}

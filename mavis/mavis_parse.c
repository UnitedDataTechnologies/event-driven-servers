/*
   Copyright (C) 1999-2016 Marc Huber (Marc.Huber@web.de)
   All rights reserved.

   Redistribution and use in source and binary  forms,  with or without
   modification, are permitted provided  that  the following conditions
   are met:

   1. Redistributions of source code  must  retain  the above copyright
      notice, this list of conditions and the following disclaimer.

   2. Redistributions in binary form must reproduce the above copyright
      notice, this list of conditions  and  the following disclaimer in
      the  documentation  and/or  other  materials  provided  with  the
      distribution.

   3. The end-user documentation  included with the redistribution,  if
      any, must include the following acknowledgment:

          This product includes software developed by Marc Huber
	  (Marc.Huber@web.de).

      Alternately,  this  acknowledgment  may  appear  in  the software
      itself, if and wherever such third-party acknowledgments normally
      appear.

   THIS SOFTWARE IS  PROVIDED  ``AS IS''  AND  ANY EXPRESSED OR IMPLIED
   WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF
   MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED.
   IN NO EVENT SHALL  ITS  AUTHOR  BE  LIABLE FOR ANY DIRECT, INDIRECT,
   INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING,
   BUT NOT LIMITED  TO,  PROCUREMENT OF  SUBSTITUTE  GOODS OR SERVICES;
   LOSS OF USE,  DATA,  OR PROFITS;  OR  BUSINESS INTERRUPTION) HOWEVER
   CAUSED AND ON ANY THEORY OF LIABILITY,  WHETHER IN CONTRACT,  STRICT
   LIABILITY,  OR TORT  (INCLUDING NEGLIGENCE OR OTHERWISE)  ARISING IN
   ANY WAY OUT OF THE  USE  OF  THIS  SOFTWARE,  EVEN IF ADVISED OF THE
   POSSIBILITY OF SUCH DAMAGE.
 */

/*
   Copyright (c) 1995-1998 by Cisco systems, Inc.

   Permission to use, copy, modify, and distribute this software for
   any purpose and without fee is hereby granted, provided that this
   copyright and permission notice appear on all copies of the
   software and supporting documentation, the name of Cisco Systems,
   Inc. not be used in advertising or publicity pertaining to
   distribution of the program without specific prior permission, and
   notice be given in supporting documentation that modification,
   copying and distribution is by permission of Cisco Systems, Inc.

   Cisco Systems, Inc. makes no representations about the suitability
   of this software for any purpose.  THIS SOFTWARE IS PROVIDED ``AS
   IS'' AND WITHOUT ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING,
   WITHOUT LIMITATION, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND
   FITNESS FOR A PARTICULAR PURPOSE.
*/


#include <stdio.h>
#include <setjmp.h>
#include <syslog.h>
#include <sysexits.h>
#include <string.h>
#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <unistd.h>
#include <ctype.h>
#include <limits.h>
#include <pwd.h>
#include <grp.h>
#include <time.h>
#include <sys/mman.h>
#include <sys/stat.h>

#include <glob.h>
#ifndef GLOB_NOMAGIC
#define GLOB_NOMAGIC 0
#endif
#ifndef GLOB_BRACE
#define GLOB_BRACE 0
#endif
#ifndef GLOB_NOESCAPE
#define GLOB_NOESCAPE 0
#endif

#ifdef WITH_PCRE2
#include "misc/mypcre2.h"
#endif

#include <regex.h>

#include "log.h"
#include "misc/ostype.h"
#include "mavis.h"
#include "spawnd_headers.h"
#include "misc/strops.h"
#include "tac_plus-ng/tacng_crypt.h"

static const char rcsid[] __attribute__((used)) = "$Id$";

struct common_data common_data = { 0 };

#ifdef WITH_PCRE2
// no PCRE2_MATCH_INVALID_UTF: with it, "." and [^...] do not match a byte that is not UTF-8, so a deny regex can miss
#define REGEX_PCRE_FLAGS_CASELESS (PCRE2_CASELESS | PCRE2_UTF)
#endif

void init_common_data(void)
{
    common_data.syslog_facility = LOG_UUCP;
    common_data.syslog_level = LOG_INFO;
    common_data.syslog_dflt = 1;
    if ((common_data.debugtty = isatty(2))) {
	common_data.font_black = "\033[1;30m";
	common_data.font_red = "\033[1;31m";
	common_data.font_green = "\033[1;32m";
	common_data.font_yellow = "\033[1;33m";
	common_data.font_blue = "\033[1;34m";
	common_data.font_magenta = "\033[1;35m";
	common_data.font_cyan = "\033[1;36m";
	common_data.font_white = "\033[1;37m";
	common_data.font_plain = "\033[1;0m";
	common_data.font_bold = "\033[1;1m";
    } else {
	common_data.font_black = "";
	common_data.font_red = "";
	common_data.font_green = "";
	common_data.font_yellow = "";
	common_data.font_blue = "";
	common_data.font_magenta = "";
	common_data.font_cyan = "";
	common_data.font_white = "";
	common_data.font_plain = "";
	common_data.font_bold = "";
    }
    common_data.pid = getpid();

    {
	char *g[] = { "/usr/bin/gcore", "/usr/local/bin/gcore", NULL };
	char **gc = g;
	while (*gc && access(*gc, X_OK))
	    gc++;
	common_data.gcorepath = *gc;
    }

    common_data.scm_send_msg = scm_send_msg;
    common_data.scm_recv_msg = scm_recv_msg;
#ifdef WITH_PCRE2
    common_data.regex_pcre_flags = REGEX_PCRE_FLAGS_CASELESS;
#endif
    common_data.regex_posix_flags = REG_ICASE;
    common_data.cleanup_interval = 2;	/* seconds, used to be 60 */
    common_data.syslog_filter = 0xffff;
    logopen();
}

#define SECRET_MASK "***"

// a "pkcs11:" URI can hold the PIN in a "pin-value" (RFC 7512), also inside a list
int text_has_pkcs11_uri(const char *s)
{
    for (; s && *s; s++)
	if (!strncasecmp(s, PKCS11_PREFIX, PKCS11_PREFIX_LEN))
	    return 1;
    return 0;
}

// the end of the current token: sym->tin is after the next character
static const char *sym_token_end(struct sym *sym)
{
    return sym->tin - (*sym->ch == CHAREOF ? 0 : sym->chlen);
}

// The line of the parse error, up to the error. A secret value and the text after it show as SECRET_MASK.
static void parse_error_context(struct sym *sym)
{
    const char *end = sym_token_end(sym), *cut = end, *start;
    if (sym->lexing && sym->raw >= sym->in && sym->raw < cut)
	cut = sym->raw;
    for (start = cut; start > sym->in && start[-1] != '\n'; start--);
    if (sym->secret_to && sym->in + sym->secret_to > start && sym->in + sym->secret_from < cut) {
	cut = sym->in + sym->secret_from;
	for (start = cut; start > sym->in && start[-1] != '\n'; start--);
    }
    fprintf(stderr, "%.*s%s\n", (int) (cut - start), start, cut < end ? SECRET_MASK : "");
}

static void parse_error_report(struct sym *sym, char *fmt, va_list ap)
{
    char msg[2 * MAX_INPUT_LINE_LEN];

    if (sym->secret || sym->lexing) {	// the message gets the token as sym->buf
	char token[sizeof(sym->buf)];
	memcpy(token, sym->buf, sizeof(token));
	strcpy(sym->buf, SECRET_MASK);
	vsnprintf(msg, sizeof(msg), fmt, ap);
	memcpy(sym->buf, token, sizeof(token));
    } else
	vsnprintf(msg, sizeof(msg), fmt, ap);

    if (common_data.debugtty || common_data.debugstderr) {
	parse_error_context(sym);
	fprintf(stderr, "%s:%u: %s\n", sym->filename, sym->line, msg);
    }
    report_cfg_error(LOG_ERR, ~0, "%s:%u: %s", sym->filename, sym->line, msg);
}

void parse_error_continue(struct sym *sym, char *fmt, ...)
{
    va_list ap;

    va_start(ap, fmt);
    parse_error_report(sym, fmt, ap);
    va_end(ap);
}

static struct token_list **alias_body = NULL;	// the tokens of the alias that parse_alias() reads

void parse_error(struct sym *sym, char *fmt, ...)
{
    va_list ap;

    va_start(ap, fmt);
    parse_error_report(sym, fmt, ap);
    va_end(ap);

    alias_body = NULL;
    for (;;) {
	while (sym->next)
	    sym = sym->next;
	if (sym->env_valid)
	    longjmp(sym->env, 1);
	if (!sym->parent)
	    break;
	struct sym *child = sym;
	sym = sym->parent;
	sym_child_free(child);
    }
    exit(EX_CONFIG);
}

void parse_check_local_file(struct sym *sym)
{
    if (sym->flag_prohibit_include)
	parse_error(sym, "'%s' is not available in text from a backend", sym->buf);
}

void parse_error_expect(struct sym *sym, ...)
{
    size_t len = 20;
    va_list ap;
    u_char a[S_null + 1];
    size_t token_count = 0, j = 0, dec = 1;
    memset(a, 0, sizeof(a));

    va_start(ap, sym);
    for (enum token token = va_arg(ap, enum token); token != S_unknown; token = va_arg(ap, enum token)) {
	a[token] = 1;
	token_count++;
	len += 4 + codestring[token].len;
    }
    va_end(ap);

    char s[len];
    char *p = s;

    if (token_count > 1)
	token_count--, dec = 0;
    for (size_t i = 0; i < token_count; i++) {
	while (!a[j])
	    j++;
	if (i) {
	    *p++ = ',';
	    *p++ = ' ';
	}
	*p++ = '\'';
	memcpy(p, codestring[j].txt, codestring[j].len);
	p += codestring[j].len;
	*p++ = '\'';
	j++;
    }
    token_count -= dec;
    if (token_count) {
	while (!a[j])
	    j++;
	*p++ = ' ';
	*p++ = 'o';
	*p++ = 'r';
	*p++ = ' ';
	*p++ = '\'';
	memcpy(p, codestring[j].txt, codestring[j].len);
	p += codestring[j].len;
	*p++ = '\'';
    }
    *p = 0;

    parse_error(sym, "Expected %s, but got '%s'", s, sym->buf);
}

enum token parse_permission(struct sym *sym)
{
    enum token sc = sym->code;

    switch (sc) {
    default:
	parse_error_expect(sym, S_permit, S_deny, S_unknown);
    case S_permit:
    case S_deny:
	sym_get(sym);
	return sc;
    }
}

// the value of the current token, without a read of the next one
static u_int bool_value(struct sym *sym)
{
    // a quoted keyword is an S_string
    enum token sc = (sym->code == S_string) ? keycode(sym->buf) : sym->code;

    switch (sc) {
    default:
	parse_error_expect(sym, S_yes, S_no, S_permit, S_deny, S_true, S_false, S_unknown);
    case S_yes:
    case S_permit:
    case S_true:
	return 1;
    case S_no:
    case S_deny:
    case S_false:
	return 0;
    }
}

u_int parse_bool(struct sym *sym)
{
    u_int b = bool_value(sym);
    sym_get(sym);
    return b;
}

int parse_comma(struct sym *sym)
{
    int res = 0;
    while (sym->code == S_comma) {
	sym_get(sym);
	res = -1;
    }
    return res;
}

void parse(struct sym *sym, enum token sc)
{
    if (sym->code != sc)
	parse_error_expect(sym, sc, S_unknown);
    sym_get(sym);
}

// each user of sym->buf sees it as a C string, so a NUL would silently cut the value
#define NUL_IN_TEXT "The configuration cannot contain a NUL byte."

static void sym_getchar(struct sym *sym)
{
    if (sym->tlen < 1) {
	*(sym->ch) = CHAREOF;
	sym->chlen = 1;
    } else {
	sym->chlen = 1;
	sym->start = sym->tin;
	/* Fast path for single-byte ASCII, the overwhelmingly common case.
	   sym->ch is a fixed-size buffer read together with sym->chlen and is
	   intentionally not NUL-terminated: a 4-byte UTF-8 sequence fills the
	   whole buffer, so callers must always use sym->chlen, never treat
	   sym->ch as a C string. */
	if (!(*sym->tin & 0x80)) {
	    sym->ch[0] = *sym->tin++;
	    sym->tlen--;
	    if (!sym->ch[0])
		parse_error(sym, NUL_IN_TEXT);
	    return;
	}
	if (sym->tlen > 1 && ((*sym->tin & 0xE0) == 0xC0) && (*(sym->tin + 1) & 0xC0) == 0x80)
	    sym->chlen = 2;
	else if (sym->tlen > 2 && (*sym->tin & 0xF0) == 0xE0 && (*(sym->tin + 1) & 0xC0) == 0x80 && (*(sym->tin + 2) & 0xC0) == 0x80)
	    sym->chlen = 3;
	else if (sym->tlen > 3 && (*sym->tin & 0xF8) == 0xF0 && (*(sym->tin + 1) & 0xC0) == 0x80
		 && (*(sym->tin + 2) & 0xC0) == 0x80 && (*(sym->tin + 3) & 0xC0) == 0x80)
	    sym->chlen = 4;
	for (int i = 0; i < sym->chlen; i++) {
	    sym->ch[i] = *sym->tin;
	    sym->tin++;
	    sym->tlen--;
	}
    }
}

static void sym_start(struct sym *sym)
{
    sym->pos = 0;
    sym->raw = sym->start;
}

static void substitute_envvar(struct sym *sym)
{
    int found = 0;
    char *t = sym->buf;

    /* Hot path: if the token has no '$' there is nothing to expand, skip the
       whole scan-and-copy. */
    if (!strchr(t, '$'))
	return;

    char buf[MAX_INPUT_LINE_LEN];
    char *b = buf;
    char *be = buf + MAX_INPUT_LINE_LEN - 1;
    while (*t) {
	if (*t == '$' && *(t + 1) == '{') {
	    char *vs = t + 2;
	    char *ve = vs;
	    while (*ve && *ve != '}')
		ve++;
	    if (*ve) {
		size_t var_len = ve - vs + 1;
		char var[var_len];
		memcpy(var, vs, var_len);
		var[var_len - 1] = 0;
		char *e = getenv(var);
		found = 1;
		if (e) {
		    t = ve;
		    t++;
		    while (b < be && *e)
			*b++ = *e++;
		    continue;
		}
	    }
	}
	if (b < be)
	    *b++ = *t;
	t++;
    }
    *b++ = 0;
    if (found) {
	report_cfg_error(LOG_DEBUG, DEBUG_PARSE_FLAG,
			 "file=%s line=%u sym=[%s%s%s] buf='%s%s%s' => buf='%s%s%s'",
			 sym->filename ? sym->filename : "(unset)",
			 sym->line, common_data.font_red,
			 codestring[sym->code].txt, common_data.font_plain, common_data.font_blue, sym->buf, common_data.font_plain, common_data.font_blue,
			 buf, common_data.font_plain);
	memcpy(sym->buf, buf, b - buf);
    }
}

// parse errors show SECRET_MASK for the current token, and the terminal line ends at it
void sym_secret(struct sym *sym)
{
    sym->secret = 1;
    if (!sym->in || sym->raw < sym->in || sym->raw > sym->tin)
	return;
    int from = sym->raw - sym->in;
    int to = sym_token_end(sym) - sym->in;
    while (from < to && isspace((u_char) sym->in[from]))	// raw of a one-character token is before the space
	from++;
    if (!sym->secret_to || (from >= sym->secret_to && memchr(sym->in + sym->secret_to, '\n', from - sym->secret_to)))
	sym->secret_from = from;
    else if (from < sym->secret_from)
	sym->secret_from = from;
    if (to > sym->secret_to)
	sym->secret_to = to;
    if (sym->secret_to <= sym->secret_from)
	sym->secret_to = sym->secret_from + 1;
}

void sym_get_secret(struct sym *sym)
{
    sym->secret_next = 1;
    sym_get(sym);
}

void parse_secret(struct sym *sym, enum token sc)
{
    if (sym->code != sc) {
	sym_secret(sym);
	parse_error_expect(sym, sc, S_unknown);
    }
    sym_get_secret(sym);
}

int av_attribute_is_secret(int a)
{
    return a == AV_A_PASSWORD || a == AV_A_DBPASSWORD || a == AV_A_PASSWORD_NEW;
}

// a "pkcs11:" URI can hold the PIN, in every value
static void sym_secret_mark(struct sym *sym, u_int secret_next)
{
    sym->secret = 0;
    sym->lexing = 0;
    if (secret_next || ((sym->code == S_string || sym->code == S_slash) && text_has_pkcs11_uri(sym->buf)))
	sym_secret(sym);
}

static void buf_add(struct sym *, char);

static void getsym(struct sym *sym)
{
    char quote;
    *sym->buf = 0;
    sym->lexing = 1;
    sym->quoted = 0;
    sym->raw = sym->start;
    while (1)
	switch (*sym->ch) {
	case 0:
	case CHAREOF:
	    sym->code = S_eof;
	    return;
	case '\n':
	    sym->line += !sym->line_fixed;
	case '\r':
	case '\t':
	case ' ':
	    sym_getchar(sym);
	    continue;
	case '=':
	    sym->code = S_equal;
	  sym_code_to_buf:
	    sym->buf[0] = *sym->ch;
	    sym->buf[1] = 0;
	    sym_getchar(sym);
	    return;
	case ',':
	    sym->code = S_comma;
	    goto sym_code_to_buf;
	case '{':
	    sym->code = S_openbra;
	    goto sym_code_to_buf;
	case '}':
	    sym->code = S_closebra;
	    goto sym_code_to_buf;
	case '!':
	    sym->code = S_exclmark;
	    goto sym_code_to_buf;
	case '(':
	    sym->code = S_leftbra;
	    goto sym_code_to_buf;
	case ')':
	    sym->code = S_rightbra;
	    goto sym_code_to_buf;
	case '[':
	    sym->code = S_leftsquarebra;
	    goto sym_code_to_buf;
	case ']':
	    sym->code = S_rightsquarebra;
	    goto sym_code_to_buf;
	case '&':
	    sym_start(sym);
	    buf_add(sym, *sym->ch);
	    sym->code = S_string;
	    buf_add(sym, *sym->ch);
	    sym_getchar(sym);
	    if (*sym->ch == '&') {
		buf_add(sym, *sym->ch);
		buf_add(sym, 0);
		sym_getchar(sym);
		sym->code = S_and;
		return;
	    }
	    continue;
	case '|':
	    sym_start(sym);
	    buf_add(sym, *sym->ch);
	    sym->code = S_string;
	    buf_add(sym, *sym->ch);
	    sym_getchar(sym);
	    if (*sym->ch == '|') {
		buf_add(sym, *sym->ch);
		buf_add(sym, 0);
		sym_getchar(sym);
		sym->code = S_or;
		return;
	    }
	    continue;
	case '#':
	    while (*sym->ch != '\n' && *sym->ch != '\r' && *sym->ch != (char) EOF)
		sym_getchar(sym);
	    continue;
	case '"':
	case '\'':
	    quote = *sym->ch;
	    sym_start(sym);
	    sym_getchar(sym);
	    /* implement C style quoting */
	    while (*sym->ch != quote) {
		if (*sym->ch == (char) EOF)
		    parse_error(sym, "EOF unexpected");
		if (*sym->ch == '\n')
		    sym->line += !sym->line_fixed;
		if (!sym->noescape && *sym->ch == '\\') {
		    char scc, sc = 0;
		    sym_getchar(sym);
		    scc = *sym->ch;
		    if (scc == '\n')
			sym->line += !sym->line_fixed;
		    sym_getchar(sym);
		    switch (scc) {
		    case 'a':
			sc = '\a';
			break;
		    case 'b':
			sc = '\b';
			break;
		    case 'e':
			sc = '\033';
			break;
		    case 't':
			sc = '\t';
			break;
		    case 'n':
			sc = '\n';
			break;
		    case 'v':
			sc = '\v';
			break;
		    case 'f':
			sc = '\f';
			break;
		    case 'r':
			sc = '\r';
			break;
		    case '\\':
			sc = '\\';
			break;
		    case '"':
		    case '\'':
			sc = scc;
			break;
		    case '0':
		    case '1':
		    case '2':
		    case '3':
		    case '4':
		    case '5':
		    case '6':
		    case '7':
			sc = scc - '0';
			if (*sym->ch >= '0' && *sym->ch <= '7') {
			    sc <<= 3;
			    sc |= (*sym->ch - '0');
			    sym_getchar(sym);
			    if (*sym->ch >= '0' && *sym->ch <= '7') {
				sc <<= 3;
				sc |= (*sym->ch - '0');
				sym_getchar(sym);
			    }
			}
			break;
		    default:
			if (!sym->nowarn)
			    report_cfg_error(LOG_INFO, ~0, "%s:%u: Unknown escape sequence", sym->filename, sym->line);	// the character can be a part of a key
			continue;
		    }
		    if (!sc)
			parse_error(sym, NUL_IN_TEXT);
		    buf_add(sym, sc);
		    continue;
		}
		for (int i = 0; i < sym->chlen; i++)
		    buf_add(sym, sym->ch[i]);
		sym_getchar(sym);
	    }
	    buf_add(sym, 0);
	    sym->code = S_string;
	    sym->quoted = 1;
	    sym_getchar(sym);
	    if (!sym->flag_prohibit_envvar)
		substitute_envvar(sym);
	    return;
	case '/':
	    if (sym->flag_parse_pcre) {
#ifdef WITH_PCRE2
		sym_start(sym);
		sym_getchar(sym);
		while (*sym->ch != '/') {
		    switch (*(sym->ch)) {
		    case CHAREOF:
			parse_error(sym, "EOF unexpected");
		    case '\r':
		    case '\n':
			parse_error(sym, "EOL unexpected");
		    case '\\':
			sym_getchar(sym);
			if (*sym->ch != '\\' && *sym->ch != '/')
			    buf_add(sym, '\\');
		    }
		    buf_add(sym, *sym->ch);
		    sym_getchar(sym);
		}
		buf_add(sym, 0);
		sym->code = S_slash;
		sym_getchar(sym);
		return;
#else
		parse_error(sym, "You're using PCRE2 syntax, but this binary wasn't compiled with PCRE2 support.");
#endif
	    }
	    /* Fallthrough */
	default:
	    sym_start(sym);
	    while (1)
		switch (*(sym->ch)) {
		case CHAREOF:
		case ' ':
		case '\t':
		case '\r':
		case '\n':
		case '=':
		case '{':
		case '}':
		case '(':
		case ')':
		case '[':
		case ']':
		case '|':
		case '&':
		case '!':
		case ',':
		    buf_add(sym, 0);
		    sym->code = keycode(sym->buf);
		    return;
		default:
		    for (int i = 0; i < sym->chlen; i++)
			buf_add(sym, sym->ch[i]);
		    sym_getchar(sym);
		}
	}
}

static void buf_add(struct sym *sym, char c)
{
    if (sym->pos >= (int) sizeof(sym->buf)) {
	sym->buf[sizeof(sym->buf) - 1] = '\0';
	parse_error(sym, "Line too long: buf='%s%.*s%s'", common_data.font_blue, sym->pos, sym->buf, common_data.font_plain);
    }
    sym->buf[sym->pos++] = c;
}

static struct sym *globerror_sym = NULL;
static int globerror(const char *epath, int eerrno)
{
    report_cfg_error(LOG_ERR, ~0, "%s:%u: glob(%s): %s", globerror_sym->filename, globerror_sym->line, epath, strerror(eerrno));
    return 0;
}

static int sym_from_file(char *url, struct sym *sym)
{
    char *buf;
    int buflen;

    if (cfg_open_and_read(url, &buf, &buflen)) {
	report_cfg_error(LOG_ERR, ~0, "Couldn't open %s: %s", url, strerror(errno));
	return -1;
    }

    sym->filename = strdup(url);
    sym->line = 1;
    sym->tlen = sym->len = buflen;
    sym->tin = sym->in = buf;
    return 0;
}

// noescape: the first token of the file is read without escape processing; depth: the include level of the file.
// sym_get() reads the first token of the new file (read_first), and at its end the next token of sym.
static void sym_prepend_file(struct sym *sym, char *url, u_int noescape, int depth)
{
    struct sym *nsym = Xcalloc(1, sizeof(struct sym));
    nsym->noescape = noescape;
    nsym->include_depth = depth;
    if (sym_from_file(url, nsym)) {
	free(nsym);
	return;
    }
    nsym->read_first = 1;
    nsym->next = Xcalloc(1, sizeof(struct sym));
    memcpy(nsym->next, sym, sizeof(struct sym));
    memcpy(sym, nsym, sizeof(struct sym));
    free(nsym);
}

struct token_list {
    enum token code;
    int line;
    struct token_list *next;
    char *filename;
    char buf[1];
};

struct token_chain {
    struct token_list *list;
    struct token_chain *next;
};

struct alias {
    struct token_list *list;
    char name[1];
};

static rb_tree_t *aliastable = NULL;

void sym_free_alias_cursors(struct sym *sym)
{
    while (sym->token_chain) {
	struct token_chain *next = sym->token_chain->next;
	free(sym->token_chain);
	sym->token_chain = next;
    }
}

// the next token, with the aliases expanded
static void sym_get_token(struct sym *sym)
{
    // a loop, not a recursion: back-end text can repeat the name of an empty alias many times
    for (;;) {
	if (sym->token_chain) {
	    struct token_list *token_list = sym->token_chain->list;
	    strncpy(sym->buf, token_list->buf, sizeof(sym->buf));
	    sym->code = token_list->code;
	    report_cfg_error(LOG_DEBUG, DEBUG_PARSE_FLAG,
			     "file=%s line=%u sym=[%s%s%s] buf='%s%s%s' (alias)",
			     token_list->filename ? token_list->filename : "(unset)", token_list->line,
			     common_data.font_red, codestring[sym->code].txt, common_data.font_plain, common_data.font_blue, token_list->buf,
			     common_data.font_plain);
	    sym->token_chain->list = sym->token_chain->list->next;
	    if (!sym->token_chain->list) {
		struct token_chain *chain = sym->token_chain->next;
		free(sym->token_chain);
		sym->token_chain = chain;
	    }
	} else {
	    getsym(sym);
	    report_cfg_error(LOG_DEBUG, DEBUG_PARSE_FLAG,
			     "file=%s line=%u sym=[%s%s%s] buf='%s%s%s'",
			     sym->filename ? sym->filename : "(unset)",
			     sym->line, common_data.font_red,
			     codestring[sym->code].txt, common_data.font_plain, common_data.font_blue, sym->buf, common_data.font_plain);
	}

	if (!aliastable || sym->code != S_string)
	    break;
	int len = strlen(sym->buf);
	char _a[sizeof(struct alias) + len];
	struct alias *a = (struct alias *) _a;
	memcpy(a->name, sym->buf, len + 1);
	a = RB_lookup(aliastable, (void *) a);
	if (!a)
	    break;
	// the expansion would read the tokens that parse_alias() adds
	if (a->list && &a->list == alias_body) {
	    sym_secret_mark(sym, 0);
	    parse_error(sym, "Alias '%s' is used in its own definition", sym->buf);
	}
	// an empty alias adds no chain, the loop reads the token after it
	if (a->list) {
	    struct token_chain *chain = calloc(1, sizeof(struct token_chain));
	    chain->list = a->list;
	    chain->next = sym->token_chain;
	    sym->token_chain = chain;
	}
    }
    // sym_get() marks the token after the include and the directives again
    sym_secret_mark(sym, 0);
}

static void set_regex_match_case(u_int b)
{
    if (b) {
	common_data.regex_match_case &= ~1LL;
#ifdef WITH_PCRE2
	common_data.regex_pcre_flags = 0;
#endif
	common_data.regex_posix_flags = 0;
    } else {
	common_data.regex_match_case |= 1UL;
#ifdef WITH_PCRE2
	common_data.regex_pcre_flags = REGEX_PCRE_FLAGS_CASELESS;
#endif
	common_data.regex_posix_flags = REG_ICASE;
    }
}

// the braces, an include and the end of an included file; 1: sym_get() reads the next token
static int sym_get_end(struct sym *sym)
{
    if (sym->code == S_openbra) {
	long long b = common_data.regex_match_case & 1LL;
	common_data.regex_match_case <<= 1;
	common_data.regex_match_case |= b;
	return 0;
    }
    if (sym->code == S_closebra) {
	common_data.regex_match_case >>= 1;
	if (common_data.regex_match_case & 1LL) {
#ifdef WITH_PCRE2
	    common_data.regex_pcre_flags = REGEX_PCRE_FLAGS_CASELESS;
#endif
	    common_data.regex_posix_flags = REG_ICASE;
	} else {
#ifdef WITH_PCRE2
	    common_data.regex_pcre_flags = 0;
#endif
	    common_data.regex_posix_flags = 0;
	}
	return 0;
    }
    if (sym->code == S_include && !sym->flag_parse_pcre) {
	parse_check_local_file(sym);
	// the level of the file with the include: the read of the next token can already be in the parent file
	int depth = sym->include_depth + 1;
	if (depth > INCLUDE_DEPTH_MAX)
	    parse_error(sym, "Too many nested includes (more than %d)", INCLUDE_DEPTH_MAX);
	// a read without escape processing applies to the token after the include, not to the include itself
	u_int noescape = sym->noescape;
	sym->noescape = 0;
	sym_get(sym);
	if (sym->code == S_equal)
	    sym_get(sym);
	char *sb = NULL;
#define S "$CONFDIR/"
	if (!strncmp(sym->buf, S, sizeof(S) - 1) && common_data.conffile) {
	    size_t len = strlen(sym->buf) + strlen(common_data.conffile);
	    sb = alloca(len);
	    strncpy(sb, common_data.confdir, len);
	    strncat(sb, sym->buf + sizeof(S) - 2, len);
#undef S
	} else {
	    size_t sb_len = strlen(sym->buf);
	    sb = alloca(sb_len + 1);
	    memcpy(sb, sym->buf, sb_len);
	    sb[sb_len] = 0;
	}
	globerror_sym = sym;
	glob_t globbuf = { 0 };
	switch (glob(sb, GLOB_ERR | GLOB_NOESCAPE | GLOB_NOMAGIC | GLOB_BRACE, globerror, &globbuf)) {
	case 0:
	    for (int i = (int)globbuf.gl_pathc - 1; i > -1; i--)
		sym_prepend_file(sym, globbuf.gl_pathv[i], i ? 0 : noescape, depth);
	    break;
#ifdef GLOB_NOMATCH
	case GLOB_NOMATCH:
	    globerror(sb, ENOENT);
	    break;
#endif				/* GLOB_NOMATCH */
	default:
	    sym_prepend_file(sym, sb, noescape, depth);
	}
	globfree(&globbuf);
	// each file and the token after the include are read after the file before: its tokens can end an alias definition
	return 1;
    }
    // the next file, or the file with the include: sym_get() reads its next token
    if (sym->code == S_eof && sym->next) {
	struct sym *nsym = sym->next;
	if (sym->filename) {
	    cfg_close(sym->filename, sym->in, sym->len);
	    free(sym->filename);
	}
	memcpy(sym, sym->next, sizeof(struct sym));
	sym->next = nsym->next;
	free(nsym);
	return 1;
    }
    return 0;
}

void sym_get(struct sym *sym)
{
    // the mark goes to the token after an include or a directive, not to the include or the directive
    u_int secret_next = sym->secret_next;
    sym->secret_next = 0;
    // a loop, not a recursion: a glob can include many empty files
    int again;
    do {
	int match_case = -1;
	if (sym->read_first) {	// an included file, before its first character
	    sym->read_first = 0;
	    sym_getchar(sym);
	}
	sym_get_token(sym);
	// a loop, not a recursion: back-end text can repeat the setting many times
	while (sym->code == S_regex_match_case) {
	    sym_get_token(sym);
	    if (sym->code != S_equal)
		parse_error_expect(sym, S_equal, S_unknown);
	    sym_get_token(sym);
	    u_int b = bool_value(sym);
	    // the first setting of a series applies
	    if (match_case < 0)
		match_case = b;
	    sym_get_token(sym);
	}
	// a brace changes the scope before the setting; an included file and the end of a file come after it
	if (match_case > -1 && sym->code != S_openbra && sym->code != S_closebra) {
	    set_regex_match_case(match_case);
	    match_case = -1;
	}
	again = sym_get_end(sym);
	if (match_case > -1)
	    set_regex_match_case(match_case);
    } while (again);
    sym_secret_mark(sym, secret_next);
}

#ifdef WITH_CURL
#include <curl/curl.h>

struct curl_write_cb_data {
    char *buf;
    size_t size;
    size_t maxsize;
};

static size_t curl_write_cb(void *ptr, size_t size, size_t nmemb, void *stream)
{
    struct curl_write_cb_data *cd = (struct curl_write_cb_data *) stream;
    if (!cd->maxsize) {
	cd->maxsize = CURL_MAX_WRITE_SIZE;
	cd->buf = calloc(1, cd->maxsize);
    } else if (cd->size + CURL_MAX_WRITE_SIZE > cd->maxsize) {
	cd->maxsize += CURL_MAX_WRITE_SIZE;
	cd->buf = realloc(cd->buf, cd->maxsize);
    }

    memcpy(cd->buf + cd->size, ptr, size * nmemb);
    cd->size += size * nmemb;
    return size * nmemb;
}

static int curl_open_and_read(char *url, char **buf, int *buflen)
{
    CURL *curl = curl_easy_init();

    if (curl) {
	struct curl_write_cb_data *cd = calloc(1, sizeof(struct curl_write_cb_data));
	CURLcode res;
	FILE *devnull = fopen("/dev/null", "r");
	curl_easy_setopt(curl, CURLOPT_URL, url);
	curl_easy_setopt(curl, CURLOPT_TRANSFERTEXT, 1L);
	curl_easy_setopt(curl, CURLOPT_NOPROGRESS, 1L);
	curl_easy_setopt(curl, CURLOPT_FAILONERROR, 1L);
	curl_easy_setopt(curl, CURLOPT_WRITEFUNCTION, curl_write_cb);
#ifndef CURLOPT_WRITEDATA
#define CURLOPT_WRITEDATA CURLOPT_FILE
#endif
	curl_easy_setopt(curl, CURLOPT_WRITEDATA, cd);
	curl_easy_setopt(curl, CURLOPT_STDERR, devnull);
	res = curl_easy_perform(curl);
	curl_easy_cleanup(curl);
	fclose(devnull);
	*buf = cd->buf;
	*buflen = cd->size;
	if (res)
	    errno = ENOENT;
	return res;
    }
    return -1;
}
#endif

static int mmap_open_and_read(char *url, char **buf, int *buflen)
{
    struct stat st;
    int fn = open(url, O_RDONLY);
    if (fn < 0)
	return -1;
    if (fstat(fn, &st) || !S_ISREG(st.st_mode)) {
	close(fn);
	errno = ENOENT;
	return -1;
    }
    *buflen = (int) st.st_size;
    *buf = (char *) mmap(0, (size_t) (st.st_size), PROT_READ, MAP_SHARED, fn, 0);
    close(fn);
    return 0;
}

int cfg_open_and_read(char *url, char **buf, int *buflen)
{
#ifdef WITH_CURL
    if (strstr(url, "://"))
	return curl_open_and_read(url, buf, buflen) ? -1 : 0;
#endif
    return mmap_open_and_read(url, buf, buflen);
}

int cfg_close(char *url __attribute__((unused)), char *buf, int buflen)
{
#ifdef WITH_CURL
    if (strstr(url, "://")) {
	free(buf);
	return 0;
    }
#endif
    return munmap(buf, (size_t) buflen);
}

static void clear_alias(void);

void cfg_read_config(char *url, void (*parsefunction)(struct sym *), char *id)
{
    struct sym sym = { 0 };
    int found, buflen;
    char *buf;

    clear_alias();
    sym.filename = url;
    sym.line = 1;

    sym.env_valid = 1;
    if (setjmp(sym.env)) {
	struct scm_data sd = {.type = SCM_BAD_CFG };
	common_data.scm_send_msg(0, &sd, -1);
	report_cfg_error(LOG_ERR, ~0, "Detected fatal configuration error. Exiting.");
	exit(EX_CONFIG);
    }

    found = 0;

    if (cfg_open_and_read(url, &buf, &buflen)) {
	report_cfg_error(LOG_ERR, ~0, "Couldn't open %s: %s", url, strerror(errno));
	report_cfg_error(LOG_ERR, ~0, "Exiting.");
	exit(EX_NOINPUT);
    }

    sym.tlen = sym.len = buflen;
    sym.tin = sym.in = buf;

    sym_init(&sym);
    while (sym.code != S_eof) {
	switch (sym.code) {
	case S_id:
	    sym_get(&sym);
	    if (sym.code == S_equal)
		sym_get(&sym);
	    if (strcmp(sym.buf, id)) {
		sym.nowarn = 1;
		int bc = 1;
		sym_get(&sym);
		parse(&sym, S_openbra);
		while (bc) {
		    switch (sym.code) {
		    case S_openbra:
			bc++;
			break;
		    case S_closebra:
			bc--;
			break;
		    case S_eof:
			parse_error(&sym, "EOF unexpected");
		    default:
			;
		    }
		    sym_get(&sym);
		}
		sym.nowarn = 0;
	    } else {
		found = 1;
		sym_get(&sym);
		parse(&sym, S_openbra);
		parsefunction(&sym);
		parse(&sym, S_closebra);
		sym.code = S_eof;
	    }
	    break;
	case S_eof:
	    break;
	case S_alias:
	case S_trace:
	case S_debug:
	case S_syslog:
	case S_proctitle:
	case S_coredump:
	case S_gcore:
	case S_debug_cmd:
	case S_setenv:
	case S_cleanup:
	    parse_common(&sym);
	    break;
	default:
	    parse_error_expect(&sym, S_alias, S_id, S_debug, S_trace, S_syslog, S_proctitle, S_gcore, S_debug_cmd, S_cleanup, S_unknown);

	}
    }

    cfg_close(url, buf, buflen);
    fflush(stderr);

    if (!found) {
	report_cfg_error(LOG_ERR, ~0, "%s:%u: FATAL: No configuration for id '%s' found.", sym.filename, sym.line, id);
	exit(EX_CONFIG);
    }
}

enum token keycode(char *keyword)
{
    int mid, len = S_null, start = 0, i;

    do {
	mid = len / 2;
	i = strcmp(keyword, codestring[start + mid].txt);
	if (i < 0)
	    len = mid;
	else if (!i) {
	    return (enum token) (start + mid);
	} else
	    start += mid, len -= mid;
    }
    while (mid);
    return S_string;
}

int parse_int(struct sym *sym)
{
    char *s = sym->buf;
    int negative = (*s == '-');
    if (*s == '-' || *s == '+')
	s++;
    if (!isdigit((int) *s)) {
	parse_error(sym, "expected an integer, but got '%s'", sym->buf);
	return -1;
    }
    int base = (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) ? 16 : 10;
    char *end;
    errno = 0;
    unsigned long long v = strtoull(s, &end, base);
    int shift = 0;
    switch (*end) {
    case 'g':
    case 'G':
	shift += 10;
	/* FALLTHROUGH */
    case 'm':
    case 'M':
	shift += 10;
	/* FALLTHROUGH */
    case 'k':
    case 'K':
	shift += 10;
	end++;
    }
    if (*end)
	parse_error(sym, "expected an integer, but got '%s'", sym->buf);
    if (negative && shift)
	parse_error(sym, "a negative integer takes no binary prefix");
    unsigned long long max = negative ? (unsigned long long) INT_MAX + 1 : INT_MAX;
    if (errno || v > (max >> shift))
	parse_error(sym, "integer value too large");
    sym_get(sym);
    if (negative)
	return v > INT_MAX ? INT_MIN : -(int) v;
    return (int) (v << shift);
}

u_int parse_uint(struct sym *sym)
{
    if (isdigit((int) sym->buf[0])) {
	char *end;
	int base = (sym->buf[0] == '0' && (sym->buf[1] == 'x' || sym->buf[1] == 'X')) ? 16 : 10;
	int shift = 0;
	errno = 0;
	unsigned long long u = strtoull(sym->buf, &end, base);
	switch (*end) {
	case 'g':
	case 'G':
	    shift += 10;
	case 'm':
	case 'M':
	    shift += 10;
	case 'k':
	case 'K':
	    shift += 10;
	    end++;
	}
	if (!errno && !*end && u <= (UINT_MAX >> shift)) {
	    sym_get(sym);
	    return (u_int) (u << shift);
	}
    }
    parse_error(sym, "expected an unsigned integer from 0 to %u, but got '%s'", UINT_MAX, sym->buf);
    return -1;
}

int parse_seconds(struct sym *sym)
{
    char *end;
    errno = 0;
    long long v = strtoll(sym->buf, &end, 10);
    long long unit = 1;
    if (end > sym->buf)
	switch (*end) {
	case 'd':
	case 'D':
	    unit *= 24;
	    /* FALLTHROUGH */
	case 'h':
	case 'H':
	    unit *= 60;
	    /* FALLTHROUGH */
	case 'm':
	case 'M':
	    unit *= 60;
	    /* FALLTHROUGH */
	case 's':
	case 'S':
	    end++;
	}
    if (end == sym->buf || *end)
	parse_error(sym, "expected a number of seconds, but got '%s'", sym->buf);
    if (errno == ERANGE || v > INT_MAX / unit || v < INT_MIN / unit)
	parse_error(sym, "time value too large: '%s'", sym->buf);
    sym_get(sym);
    return (int) (v * unit);
}

void sym_init(struct sym *sym)
{
    sym_getchar(sym);
    sym_get(sym);
}

struct regex_scope regex_scope_save(void)
{
    return (struct regex_scope) {.match_case = common_data.regex_match_case,
#ifdef WITH_PCRE2
	.pcre_flags = common_data.regex_pcre_flags,
#endif
	.posix_flags = common_data.regex_posix_flags };
}

void regex_scope_restore(struct regex_scope *scope)
{
    common_data.regex_match_case = scope->match_case;
#ifdef WITH_PCRE2
    common_data.regex_pcre_flags = scope->pcre_flags;
#endif
    common_data.regex_posix_flags = scope->posix_flags;
}

/* Single source of truth for whether a config message is emitted at all.
   The body below still decides *how* it is emitted (stderr vs syslog, debug
   vs error), but "whether" must only be defined here so the early-return
   guard and the emission code can never drift apart. */
static int cfg_error_visible(int priority, int level)
{
    return (common_data.debug & level) || ((priority & LOG_PRIMASK) != LOG_DEBUG);
}

void report_cfg_error(int priority, int level, char *fmt, ...)
{
    char buf[1024], *msg;
    va_list ap;

    /* Skip formatting entirely when the message would be suppressed. */
    if (!cfg_error_visible(priority, level))
	return;

    va_start(ap, fmt);
    vsnprintf_buf(&msg, buf, sizeof(buf), fmt, ap);
    va_end(ap);

    if ((common_data.debug & level) /*|| common_data.parse_only */ ) {
	// "-P" prints an error on stderr also when stderr is not a terminal
	if (common_data.debugtty || common_data.debugstderr || (common_data.parse_only && (priority & LOG_PRIMASK) != LOG_DEBUG)) {
	    fprintf(stderr, "%ld: %s\n", (long int) common_data.pid, msg);
	    fflush(stderr);
	} else
	    syslog(LOG_DEBUG, "%s%s", (priority & LOG_PRIMASK) == LOG_ERR ? "Error " : "", msg);
    } else if ((priority & LOG_PRIMASK) != LOG_DEBUG) {
	priority &= LOG_PRIMASK;
	if (common_data.parse_only) {
	    fprintf(stderr, "%ld: %s\n", (long int) common_data.pid, msg);
	    fflush(stderr);
	} else
	    syslog(priority, "%s%s", priority == LOG_ERR ? "Error " : "", msg);
    }
    if (msg != buf)
	free(msg);
}

void parse_debug(struct sym *sym, u_int *d)
{
    int bit, add = ~0;
    while (sym->code != S_eof) {
	switch (sym->code) {
	case S_comma:
	    sym_get(sym);
	    continue;
	case S_string:
	    if (isdigit((int) (sym->buf[0]))
		|| ((sym->buf[0] == '-')
		    && isdigit((int) (sym->buf[1])))) {
		*d |= parse_int(sym);
		*d &= DEBUG_ALL_FLAG;
		continue;
	    }
	    switch (sym->buf[0]) {
	    case '-':
		add = 0;
		break;
	    case '+':
		add = ~0;
		break;
	    default:
		return;
	    }
	    sym->code = keycode(sym->buf + 1);
	    if (sym->code == S_string)
		return;
	    continue;
	case S_PARSE:
	    bit = DEBUG_PARSE_FLAG;
	    break;
	case S_AUTHOR:
	    bit = DEBUG_AUTHOR_FLAG;
	    break;
	case S_AUTHEN:
	    bit = DEBUG_AUTHEN_FLAG;
	    break;
	case S_ACCT:
	    bit = DEBUG_ACCT_FLAG;
	    break;
	case S_CONFIG:
	    bit = DEBUG_CONFIG_FLAG;
	    break;
	case S_PACKET:
	    bit = DEBUG_PACKET_FLAG;
	    break;
	case S_HEX:
	    bit = DEBUG_HEX_FLAG;
	    break;
	case S_LOCK:
	    bit = DEBUG_LOCK_FLAG;
	    break;
	case S_REGEX:
	    bit = DEBUG_REGEX_FLAG;
	    break;
	case S_ACL:
	    bit = DEBUG_ACL_FLAG;
	    break;
	case S_CMD:
	    bit = DEBUG_CMD_FLAG;
	    break;
	case S_NET:
	    bit = DEBUG_NET_FLAG;
	    break;
	case S_PATH:
	    bit = DEBUG_PATH_FLAG;
	    break;
	case S_CONTROL:
	    bit = DEBUG_CONTROL_FLAG;
	    break;
	case S_INDEX:
	    bit = DEBUG_INDEX_FLAG;
	    break;
	case S_AV:
	    bit = DEBUG_AV_FLAG;
	    break;
	case S_MAVIS:
	    bit = DEBUG_MAVIS_FLAG;
	    break;
	case S_BUFFER:
	    bit = DEBUG_BUFFER_FLAG;
	    break;
	case S_PROC:
	    bit = DEBUG_PROC_FLAG;
	    break;
	case S_DNS:
	case S_LWRES:		// deprecated
	    bit = DEBUG_DNS_FLAG;
	    break;
	case S_USERINPUT:
	    bit = DEBUG_USERINPUT_FLAG;
	    break;
	case S_NONE:
	    if (add) {
		bit = DEBUG_NONE_FLAG;
		*d = 0;
		break;
	    } else
		add = 1;
	    // fallthrough
	case S_ALL:
	    bit = DEBUG_ALL_FLAG;
	    break;
	default:
	    if ((*d & DEBUG_NONE_FLAG) != *d)
		*d &= ~DEBUG_NONE_FLAG;
	    return;
	}
	if (add)
	    *d |= bit;
	else
	    *d &= ~bit, add = 1;

	sym_get(sym);
    }
}

struct searchpath {
    struct searchpath *next;
    char dir[1];
};

static struct searchpath *mavis_searchpath = NULL;

void parse_mavispath(struct sym *sym)
{
    char buf[MAX_INPUT_LINE_LEN];
    struct searchpath **sp = &mavis_searchpath;
    while ((*sp))
	sp = &((*sp)->next);
    sym_get(sym);		// S_path
    parse(sym, S_equal);
    ostypef(sym->buf, buf, sizeof(buf));
    size_t l = strlen(buf);
    *sp = calloc(1, sizeof(struct searchpath) + l);
    memcpy((*sp)->dir, buf, l);
    (*sp)->dir[l] = 0;
    sym_get(sym);
}

static int mavis_method_addf(mavis_ctx **mcx, struct io_context *ioctx, char *id, char *fmt, ...)
{
    int len = 1024, nlen;
    char *p = alloca(len);
    va_list ap;

    va_start(ap, fmt);
    nlen = vsnprintf(p, len, fmt, ap);
    va_end(ap);
    if (len <= nlen) {
	p = alloca(++nlen);
	va_start(ap, fmt);
	vsnprintf(p, nlen, fmt, ap);
	va_end(ap);
    }
    return mavis_method_add(mcx, ioctx, p, id);
}


int parse_mavismodule(mavis_ctx **mcx, struct io_context *ioctx, struct sym *sym)
{
    char *identity_source_name = NULL;
    mavis_ctx *m;
    int res = -1;
    static int i = 0;
    char id[10];
    snprintf(id, 10, "%d", i++);

    sym_get(sym);		//S_module
    if (sym->code != S_equal) {	// identity_source_name
	identity_source_name = strdup(sym->buf);
	sym_get(sym);
    }
    parse(sym, S_equal);
    /* sym->buf is the module name, might be an absolute path */
    if (sym->buf[0] == '/') {
	char buf[MAX_INPUT_LINE_LEN];
	ostypef(sym->buf, buf, sizeof(buf));
	res = mavis_method_addf(mcx, ioctx, id, "%s", buf);
    } else {
	if (mavis_searchpath) {
	    struct searchpath *sp = mavis_searchpath;
	    while (sp) {
		res = mavis_method_addf(mcx, ioctx, id, "%s/libmavis_%s.so", sp->dir, sym->buf);
		if (!res)
		    break;
		sp = sp->next;
	    }
	}
#ifdef MAVIS_DIR
	if (res)
	    res = mavis_method_addf(mcx, ioctx, id, MAVIS_DIR "/libmavis_%s.so", sym->buf);
#endif
	if (res) {
	    static char *bp = NULL;
	    if (!bp) {
		get_exec_path(&bp, "");
		if (*bp) {
		    char *s = bp + strlen(bp);
		    while (s > bp && *s != '/')
			*s-- = 0;
		    while (s > bp && *s == '/')
			*s-- = 0;
		    while (s > bp && *s != '/')
			*s-- = 0;
		    while (s > bp && *s == '/')
			*s-- = 0;
		    if (s > bp)
			res = mavis_method_addf(mcx, ioctx, id, "%s/lib/mavis/libmavis_%s.so", bp, sym->buf);
		}
	    }
	}
    }

    m = *mcx;
    if (m) {
	while (m->down)
	    m = m->down;
	m->identity_source_name = identity_source_name ? identity_source_name : strdup(m->identifier);
    }

    if (res) {
	report_cfg_error(LOG_ERR, ~0, "%s:%u: FATAL: module '%s' not found.", sym->filename, sym->line, sym->buf);
	return -1;
    }

    sym_get(sym);

    parse(sym, S_openbra);
    if (mavis_parse(*mcx, sym, id) != MAVIS_CONF_OK)
	return -1;
    parse(sym, S_closebra);
    return 0;
}

// a numeric user or group id: -1 means "no change" to setegid(), seteuid() and chown()
static u_int parse_id(struct sym *sym, char *what)
{
    // before parse_uint(): it reads the next token
    char *end;
    int base = (sym->buf[0] == '0' && (sym->buf[1] == 'x' || sym->buf[1] == 'X')) ? 16 : 10;
    errno = 0;
    if (strtoull(sym->buf, &end, base) == UINT_MAX && !errno && !*end)
	parse_error(sym, "%s id %u is not valid", what, UINT_MAX);
    return parse_uint(sym);
}

void parse_userid(struct sym *sym, uid_t *uid, gid_t *gid)
{
    sym_get(sym);
    parse(sym, S_equal);
    if (isdigit((int) (sym->buf[0])))
	*uid = (uid_t) parse_id(sym, "user");
    else {
	struct passwd *pw = getpwnam(sym->buf);
	if (!pw)
	    parse_error(sym, "UNIX user '%s' not found.", sym->buf);
	*uid = pw->pw_uid;
	if (gid)
	    *gid = pw->pw_gid;
	sym_get(sym);
    }
}

void parse_groupid(struct sym *sym, gid_t *gid)
{
    sym_get(sym);
    parse(sym, S_equal);
    if (isdigit((int) (sym->buf[0])))
	*gid = (gid_t) parse_id(sym, "group");
    else {
	struct group *gr = getgrnam(sym->buf);
	if (!gr)
	    parse_error(sym, "UNIX group '%s' not found.", sym->buf);
	*gid = gr->gr_gid;
	sym_get(sym);
    }

}

void parse_umask(struct sym *sym, mode_t *m)
{
    u_int i;
    sym_get(sym);
    parse(sym, S_equal);
    if (1 != sscanf(sym->buf, "%o", &i))
	parse_error(sym, "Unrecognized file node creation mask '%s'", sym->buf);
    sym_get(sym);
    *m = (mode_t) i;
}

struct a2n {
    char *a;
    int n;
};

static struct a2n loglevels[] = {
#ifdef LOG_EMERG
    { "EMERG", LOG_EMERG, },
#endif
#ifdef LOG_ALERT
    { "ALERT", LOG_ALERT, },
#endif
#ifdef LOG_CRIT
    { "CRIT", LOG_CRIT, },
#endif
#ifdef LOG_ERR
    { "ERR", LOG_ERR, },
#endif
#ifdef LOG_WARNING
    { "WARNING", LOG_WARNING, },
#endif
#ifdef LOG_NOTICE
    { "NOTICE", LOG_NOTICE, },
#endif
#ifdef LOG_INFO
    { "INFO", LOG_INFO, },
#endif
#ifdef LOG_DEBUG
    { "DEBUG", LOG_DEBUG, },
#endif
    { NULL, 0, }
};

static struct a2n logfacilities[] = {
#ifdef LOG_AUTH
    { "AUTH", LOG_AUTH, },
#endif
#ifdef LOG_AUTHPRIV
    { "AUTHPRIV", LOG_AUTHPRIV, },
#endif
#ifdef LOG_CRON
    { "CRON", LOG_CRON, },
#endif
#ifdef LOG_DAEMON
    { "DAEMON", LOG_DAEMON, },
#endif
#ifdef LOG_KERN
    { "KERN", LOG_KERN, },
#endif
#ifdef LOG_LOCAL0
    { "LOCAL0", LOG_LOCAL0, },
#endif
#ifdef LOG_LOCAL1
    { "LOCAL1", LOG_LOCAL1, },
#endif
#ifdef LOG_LOCAL2
    { "LOCAL2", LOG_LOCAL2, },
#endif
#ifdef LOG_LOCAL3
    { "LOCAL3", LOG_LOCAL3, },
#endif
#ifdef LOG_LOCAL4
    { "LOCAL4", LOG_LOCAL4, },
#endif
#ifdef LOG_LOCAL5
    { "LOCAL5", LOG_LOCAL5, },
#endif
#ifdef LOG_LOCAL6
    { "LOCAL6", LOG_LOCAL6, },
#endif
#ifdef LOG_LOCAL7
    { "LOCAL7", LOG_LOCAL7, },
#endif
#ifdef LOG_LPR
    { "LPR", LOG_LPR, },
#endif
#ifdef LOG_MAIL
    { "MAIL", LOG_MAIL, },
#endif
#ifdef LOG_NEWS
    { "NEWS", LOG_NEWS, },
#endif
#ifdef LOG_SYSLOG
    { "SYSLOG", LOG_SYSLOG, },
#endif
#ifdef LOG_USER
    { "USER", LOG_USER, },
#endif
#ifdef LOG_UUCP
    { "UUCP", LOG_UUCP, },
#endif
#ifdef LOG_FTP
    { "FTP", LOG_FTP, },
#endif
    { NULL, 0, }
};

int get_syslog_level(char *s)
{
    struct a2n *l;
    for (l = loglevels; l->a; l++)
	if (!strcasecmp(l->a, s))
	    return l->n;
    return 0;
}

int get_syslog_facility(char *s)
{
    struct a2n *l;
    for (l = logfacilities; l->a; l++)
	if (!strcasecmp(l->a, s))
	    return l->n;
    return 0;
}

static void parse_syslog(struct sym *sym)
{
    sym_get(sym);
    switch (sym->code) {
    case S_level:
    case S_severity:
	sym_get(sym);
	parse(sym, S_equal);
	common_data.syslog_level = get_syslog_level(sym->buf);
	sym_get(sym);
	break;
    case S_facility:
	sym_get(sym);
	parse(sym, S_equal);
	common_data.syslog_facility = get_syslog_facility(sym->buf);
	sym_get(sym);
	break;
    case S_ident:
	sym_get(sym);
	parse(sym, S_equal);
	common_data.syslog_ident = strdup(sym->buf);
	sym_get(sym);
	break;
    case S_default:
	sym_get(sym);
	parse(sym, S_equal);
	common_data.syslog_dflt = parse_bool(sym) ? 1 : 0;
	break;
    case S_filter:
	sym_get(sym);
	parse(sym, S_equal);
	common_data.syslog_filter = parse_uint(sym);
	break;
    default:
	parse_error_expect(sym, S_severity, S_facility, S_ident, S_default, S_unknown);
    }
    logopen();
}

void add_token_to_alias(struct token_list **p, struct sym *sym)
{
    while (*p)
	p = &(*p)->next;
    size_t len = strlen(sym->buf) + 1;
    size_t flen = sym->filename ? strlen(sym->filename) + 1 : 0;
    size_t size = sizeof(struct token_list) + len + flen;
    struct token_list *n = mem_alloc_nodump(size);	// a token can be a secret; zeroed, never freed
    n->code = sym->code;
    memcpy(n->buf, sym->buf, len);
    n->line = sym->line;
    // keep a copy: sym_get() frees the name of an included file at its end, the alias lives longer
    if (sym->filename)
	n->filename = memcpy(n->buf + len, sym->filename, flen);
    *p = n;
}

static int compare_alias(const void *a, const void *b)
{
    return strcmp(((struct alias *) a)->name, ((struct alias *) b)->name);
}

// the tokens stay: add_token_to_alias() takes them from memory that is never freed
static void free_alias(void *p)
{
    free(p);
}

struct token_list **add_alias(char *name)
{
    int len = strlen(name);
    struct alias *a = calloc(1, sizeof(struct alias) + len);
    memcpy(a->name, name, len + 1);
    if (!aliastable)
	aliastable = RB_tree_new(compare_alias, free_alias);
    RB_insert(aliastable, a);
    return &a->list;
}

static void clear_alias(void)
{
    RB_tree_delete(aliastable);
    aliastable = NULL;
}

static void parse_alias(struct sym *sym)
{
    struct token_list **p = NULL;
    int bc = 1;
    sym_get(sym);
    if (sym->code == S_equal)
	sym_get(sym);
    p = add_alias(sym->buf);
    alias_body = p;
    sym_get(sym);
    parse(sym, S_openbra);
    while (bc && sym->code != S_eof) {
	switch (sym->code) {
	case S_openbra:
	    bc++;
	    break;
	case S_closebra:
	    bc--;
	default:
	    break;
	}
	if (bc)
	    add_token_to_alias(p, sym);
	else
	    alias_body = NULL;	// the token after the definition can use the alias
	sym_get(sym);
    }
    alias_body = NULL;
}

void parse_common(struct sym *sym)
{
    switch (sym->code) {
    case S_trace:
    case S_debug:
	sym_get(sym);
	switch (sym->code) {
	case S_redirect:
	    sym_get(sym);
	    parse(sym, S_equal);
	    if (sym->code == S_syslog) {
		common_data.debug_redirected = 0;
		common_data.debugtty = 0;
	    } else if (!strcmp(sym->buf, "stderr")) {
		common_data.debug_redirected = 1;
		common_data.debugtty = 0;
	    } else if (freopen(sym->buf, "w+", stderr)) {
		common_data.debug_redirected = 1;
		common_data.debugtty = 0;
	    }
	    if (!common_data.debugtty) {
		common_data.font_blue = "";
		common_data.font_red = "";
		common_data.font_plain = "";
		common_data.font_bold = "";
	    }
	    sym_get(sym);
	    break;
	case S_equal:
	    sym_get(sym);
	    parse_debug(sym, &common_data.debug);
	    break;
	default:
	    parse_error_expect(sym, S_redirect, S_equal, S_unknown);
	}
	break;
    case S_alias:
	parse_alias(sym);
	break;
    case S_syslog:
	parse_syslog(sym);
	break;
    case S_proctitle:
	sym_get(sym);
	parse(sym, S_equal);
	strset(&common_data.proctitle, sym->buf);
	sym_get(sym);
	break;
    case S_coredump:
	sym_get(sym);
	parse(sym, S_directory);
	parse(sym, S_equal);
	strset(&common_data.coredumpdir, sym->buf);
	sym_get(sym);
	break;
    case S_gcore:
	sym_get(sym);
	parse(sym, S_equal);
	common_data.gcorepath = strdup(sym->buf);
	sym_get(sym);
	break;
    case S_debug_cmd:
	sym_get(sym);
	parse(sym, S_equal);
	strset(&common_data.debug_cmd, sym->buf);
	sym_get(sym);
	break;
    case S_setenv:{
	    sym_get(sym);
	    size_t sb_len = strlen(sym->buf);
	    char e[sb_len + 1];
	    memcpy(e, sym->buf, sb_len);
	    e[sb_len] = 0;
	    sym_get(sym);
	    if (sym->code == S_equal)
		sym_get_secret(sym);
	    else
		sym_secret(sym);
	    setenv(e, sym->buf, 1);
	    sym_get(sym);
	    break;
	}
    case S_cleanup:
	sym_get(sym);
	parse(sym, S_interval);
	parse(sym, S_equal);
	common_data.cleanup_interval = (time_t) parse_int(sym);
	break;
    default:
	parse_error_expect(sym, S_alias, S_debug, S_trace, S_syslog, S_proctitle, S_coredump, S_gcore, S_debug_cmd, S_setenv, S_unknown);
    }
}

void common_usage(void)
{
    fprintf(stderr,
	    "%sUsage:%s %s%s%s [ <%sOptions%s> ] <%sconfiguration file%s> [ <%sid%s> ]\n"
	    "\n"
	    "%sOptions:%s\n"
	    "-P                parse configuration file, then quit\n"
	    "-1                enable single-process (\"degraded\") mode\n"
	    "-v                show version, then quit\n"
	    "-b                force going to background\n"
	    "-f                force staying in foreground\n"
	    "-i <child-id>     select child configuration id\n"
	    "-I <spawnd-id>    select spawnd configuration id\n"
	    "-p <pid-file>     write master process ID to the file specified\n"
	    "-d <debug-level>  set debugging level\n"
	    "-D                send debug to stderr even if it's not a TTY\n"
	    "\n"
	    "%sVersion:%s %s%s%s\n"
	    "\n"
	    "%sCopyright (C) 1996-2025 by Marc Huber <Marc.Huber@web.de>\n"
	    "Portions Copyright (C) 1995-1998 by Cisco Systems, Inc.%s\n"
	    "\n"
	    "%sHome site:%s  %shttps://www.pro-bono-publico.de/projects/%s\n"
	    "%sSoure code:%s %shttps://github.com/tacplus-ng/event-driven-servers/%s\n"
	    "\n"
	    "%sPlease open discussions and issues via the corresponding GitHub pages at\n"
	    "\n"
	    "    https://github.com/tacplus-ng/event-driven-servers/discussions\n"
	    "    https://github.com/tacplus-ng/event-driven-servers/issues\n"
	    "\n"
	    "Support requests sent to the author's private email address may be silently\n"
	    "ignored.%s\n"
	    "\n",
	    common_data.font_bold, common_data.font_plain,
	    common_data.font_blue, common_data.progname,
	    common_data.font_plain, common_data.font_blue,
	    common_data.font_plain, common_data.font_blue,
	    common_data.font_plain, common_data.font_blue,
	    common_data.font_plain, common_data.font_bold,
	    common_data.font_plain, common_data.font_bold,
	    common_data.font_plain, common_data.font_blue,
	    common_data.version, common_data.font_plain,
	    common_data.font_bold, common_data.font_plain,
	    common_data.font_bold, common_data.font_plain,
	    common_data.font_blue, common_data.font_plain,
	    common_data.font_bold, common_data.font_plain, common_data.font_blue, common_data.font_plain, common_data.font_red, common_data.font_plain);
    exit(EX_USAGE);
}

struct mavis_cond *mavis_cond_add(struct mavis_cond *a, mem_t *mem, struct mavis_cond *b)
{
    int room = (int) (sizeof(a->m.e) / sizeof(a->m.e[0]));
    // a full list doubles its room: at room, 2 * room, 4 * room, ... conditions
    if (a->m.n >= room && !(a->m.n & (a->m.n - 1))) {
	size_t used = sizeof(struct mavis_cond) + (a->m.n - room) * sizeof(struct mavis_cond *);
	size_t len = used + a->m.n * sizeof(struct mavis_cond *);
	if (mem) {
	    // mem_realloc() searches all the memory of mem; the old room stays in mem until mem goes
	    struct mavis_cond *n = mem_alloc(mem, len);
	    memcpy(n, a, used);
	    a = n;
	} else
	    a = Xrealloc(a, len);
    }

    a->m.e[a->m.n] = b;
    a->m.n++;
    return a;
}

struct mavis_cond *mavis_cond_new(struct sym *sym, mem_t *mem, enum token type)
{
    struct mavis_cond *m = mem_alloc(mem, sizeof(struct mavis_cond));
    m->type = type;
    m->line = sym->line;
    return m;
}

// A parser for text that parent read, which all is at filename and line: it has the restrictions of parent, and
// parse_error() frees it and goes on with the error handling of parent.
static struct sym *sym_child_new(struct sym *parent, char *in, size_t len, char *filename, u_int line)
{
    struct sym *sym = Xcalloc(1, sizeof(struct sym));
    sym->filename = Xstrdup(filename);
    sym->line = line;
    sym->line_fixed = 1;
    sym->in = sym->tin = Xcalloc(1, len + 1);
    memcpy(sym->in, in, len);
    sym->len = sym->tlen = (int) len;
    sym->flag_prohibit_include = parent->flag_prohibit_include;
    sym->flag_prohibit_envvar = parent->flag_prohibit_envvar;
    sym->parent = parent;
    sym_init(sym);
    return sym;
}

void sym_child_free(struct sym *sym)
{
    sym_free_alias_cursors(sym);
    free(sym->filename);
    free(sym->in);
    free(sym);
}

#define REGEX_POSIX_DEPTH_MAX 100

static unsigned long regex_posix_count(const char **s)
{
    unsigned long c = 0;
    for (; isdigit((unsigned char) **s); (*s)++)
	if (c <= REGEX_POSIX_SIZE_MAX)
	    c = 10 * c + (unsigned long) (**s - '0');
    return c;
}

// The ']' that ends the bracket expression at s, or the end of the string.
static const char *regex_posix_bracket_end(const char *s)
{
    s++;
    if (*s == '^')
	s++;
    if (*s == ']')
	s++;
    for (; *s && *s != ']'; s++)
	if (*s == '[' && (s[1] == ':' || s[1] == '=' || s[1] == '.')) {
	    const char *e = s + 2;
	    while (*e && !(e[0] == s[1] && e[1] == ']'))
		e++;
	    if (!*e)
		return e;
	    s = e + 1;
	}
    return s;
}

// glibc regcomp() copies the nodes after an assertion for each path and set of conditions with no character between
#define REGEX_POSIX_ASSERT_MAX 16

// The assertions, and the choices of two ways that both match the empty string, with no character between them.
// Each sum stops at REGEX_POSIX_ASSERT_MAX + 1.
struct regex_run {
    int entry;			// the assertions and empty choices that the start of the item reaches
    int exit;			// the largest reach of an assertion that gets to the end of the item, 0 for none
    int worst;			// the largest reach of an assertion in the item
    int empty;			// the item can match the empty string
};

static int regex_run_add(int a, int b)
{
    return a + b > REGEX_POSIX_ASSERT_MAX ? REGEX_POSIX_ASSERT_MAX + 1 : a + b;
}

static int regex_run_max(int a, int b)
{
    return a > b ? a : b;
}

static struct regex_run regex_run_cat(struct regex_run a, struct regex_run b)
{
    int through = a.exit ? regex_run_add(a.exit, b.entry) : 0;
    struct regex_run r;
    r.entry = a.empty ? regex_run_add(a.entry, b.entry) : a.entry;
    r.exit = b.empty ? regex_run_max(b.exit, through) : b.exit;
    r.worst = regex_run_max(regex_run_max(a.worst, b.worst), through);
    r.empty = a.empty && b.empty;
    return r;
}

static struct regex_run regex_run_alt(struct regex_run a, struct regex_run b)
{
    struct regex_run r;
    r.entry = regex_run_add(regex_run_add(a.entry, b.entry), a.empty && b.empty);
    r.exit = regex_run_max(a.exit, b.exit);
    r.worst = regex_run_max(a.worst, b.worst);
    r.empty = a.empty || b.empty;
    return r;
}

// x{lo,hi} as glibc builds it: lo copies, then hi - lo nested optional copies, ((x? x)? x)?. With no upper limit,
// lo copies and a loop, which reaches one copy from its start and the next copy from its end: (x x)?
static struct regex_run regex_run_rep(struct regex_run x, unsigned long lo, unsigned long hi, int open)
{
    const struct regex_run empty = {.empty = 1 };
    struct regex_run r = empty, o = empty;
    for (unsigned long i = 0; i < lo; i++)
	r = regex_run_cat(r, x);
    if (open)
	o = regex_run_alt(regex_run_cat(x, x), empty);
    else
	for (unsigned long i = lo; i < hi; i++)
	    o = regex_run_alt(regex_run_cat(o, x), empty);
    return regex_run_cat(r, o);
}

// An estimate of the automaton of glibc regcomp(), which copies the item before a repetition; its memory grows with
// the square of this size. Each item and '|' count 1, an empty group 2, and a repetition multiplies the item before it.
// *assertions is the largest struct regex_run sum that one assertion reaches.
static size_t regex_posix_size(const char *s, int *assertions)
{
    size_t total[REGEX_POSIX_DEPTH_MAX + 1] = { 0 }, last[REGEX_POSIX_DEPTH_MAX + 1] = { 0 }, n = 0;
    struct regex_run alt[REGEX_POSIX_DEPTH_MAX + 1], seq[REGEX_POSIX_DEPTH_MAX + 1], item[REGEX_POSIX_DEPTH_MAX + 1];
    const struct regex_run empty = {.empty = 1 };
    int depth = 0;

    *assertions = 0;
    alt[0] = (struct regex_run) { 0 };
    seq[0] = item[0] = empty;
    for (; *s && n <= REGEX_POSIX_SIZE_MAX; s++) {
	unsigned long w = 0, lo = 1, hi = 2;
	int open = 1, weight = 0;
	switch (*s) {
	case '(':
	    if (depth == REGEX_POSIX_DEPTH_MAX)
		return REGEX_POSIX_SIZE_MAX + 1;
	    depth++;
	    total[depth] = last[depth] = 0;
	    alt[depth] = (struct regex_run) { 0 };
	    seq[depth] = item[depth] = empty;
	    continue;
	case ')':
	    if (!depth)
		break;
	    depth--;
	    if (!total[depth + 1])	// with REG_NOSUB, glibc keeps the open and close nodes of an empty group only
		total[depth + 1] = 2, n += 2;
	    last[depth] = total[depth + 1];
	    total[depth] += last[depth];
	    seq[depth] = regex_run_cat(seq[depth], item[depth]);
	    item[depth] = regex_run_alt(alt[depth + 1], regex_run_cat(seq[depth + 1], item[depth + 1]));
	    continue;
	case '|':
	    total[depth]++, n++;
	    last[depth] = 0;
	    alt[depth] = regex_run_alt(alt[depth], regex_run_cat(seq[depth], item[depth]));
	    seq[depth] = item[depth] = empty;
	    continue;
	case '{':
	    {
		const char *e = s + 1;
		lo = hi = regex_posix_count(&e);
		open = 0;
		if (*e == ',') {
		    e++;
		    open = !isdigit((unsigned char) *e);
		    hi = open ? (lo ? lo + 1 : 2) : regex_posix_count(&e);
		}
		if (*e != '}')
		    break;
		s = e;
	    }
	    /* FALLTHROUGH */
	case '*':
	case '?':
	case '+':
	    if (*s == '*' || *s == '?')
		lo = 0;
	    if (*s == '?')
		hi = 1, open = 0;
	    w = hi < 2 ? 2 : (hi > REGEX_POSIX_SIZE_MAX ? REGEX_POSIX_SIZE_MAX + 1 : hi);
	    n += last[depth] * (w - 1);
	    total[depth] += last[depth] * (w - 1);
	    last[depth] *= w;
	    if (open && item[depth].empty && item[depth].worst)	// no limit for the count of assertions
		item[depth].worst = REGEX_POSIX_ASSERT_MAX + 1;
	    else {
		hi = hi > REGEX_POSIX_SIZE_MAX ? REGEX_POSIX_SIZE_MAX + 1 : hi;
		item[depth] = regex_run_rep(item[depth], lo > hi ? hi : lo, hi, open);
	    }
	    continue;
	case '\\':
	    if (s[1])
		s++;
	    if (*s == 'b' || *s == 'B')	// glibc makes two assertions of it
		weight = 2;
	    else if (*s == '<' || *s == '>' || *s == '`' || *s == '\'')
		weight = 1;
	    break;
	case '^':
	case '$':
	    weight = 1;
	    break;
	case '[':
	    s = regex_posix_bracket_end(s);
	    if (!*s)
		return n;	// regcomp() reports it
	    break;
	}
	total[depth]++, n++;
	last[depth] = 1;
	seq[depth] = regex_run_cat(seq[depth], item[depth]);
	item[depth] = (struct regex_run) {.entry = weight,.exit = weight,.worst = weight,.empty = weight > 0 };
    }
    if (!depth)
	*assertions = regex_run_alt(alt[0], regex_run_cat(seq[0], item[0])).worst;
    return n;
}

// regcomp() for the parser: a parse error for a regex that is wrong, too large, or past the budget of the text
void parse_regcomp(struct sym *sym, regex_t *r, int cflags)
{
    struct sym *top = sym;
    while (top->parent)
	top = top->parent;

    int assertions;
    size_t size = regex_posix_size(sym->buf, &assertions);
    if (size > REGEX_POSIX_SIZE_MAX)
	parse_error(sym, "In regular expression '%s': too large (more than %d items or %d levels of groups)", sym->buf,
		    REGEX_POSIX_SIZE_MAX, REGEX_POSIX_DEPTH_MAX);
    if (assertions > REGEX_POSIX_ASSERT_MAX)
	parse_error(sym, "In regular expression '%s': too large (more than %d assertions or empty choices with no character between them)", sym->buf,
		    REGEX_POSIX_ASSERT_MAX);
    if (top->regex_budget) {
	if (size * size > top->regex_budget - top->regex_used)
	    parse_error(sym, "In regular expression '%s': the regular expressions of the backend answer are too large in total", sym->buf);
	top->regex_used += size * size;
    }

    int errcode = regcomp(r, sym->buf, cflags);
    if (errcode) {
	char e[160];
	regerror(errcode, r, e, sizeof(e));
	parse_error(sym, "In regular expression '%s': %s", sym->buf, e);
    }
}

int sym_normalize_cond_start(struct sym *sym, struct sym **mysym)
{
    if (sym->code == S_leftbra) {
	// on the stack: a parse error in the loop leaves nothing behind
#define COND_BUF_MAX 40960
	char buf[COND_BUF_MAX];
	char *b = buf, *be = buf + COND_BUF_MAX - 100;
	int bc = 1;
	enum token prev = S_unknown;
#define EC_MAX 1024
	int e[EC_MAX], ec = 0;
	// the place of the '(': an include can end before the ')' and free sym->filename
	size_t filename_size = strlen(sym->filename) + 1;
	char filename[filename_size];
	memcpy(filename, sym->filename, filename_size);
	u_int line = sym->line;

	sym_get(sym);		// S_leftbra

	*b++ = '(';
	*b++ = '(';
	*b++ = '(';
	*b++ = '(';
	*b++ = '(';

	while (bc) {
	    if (b > be)
		parse_error(sym, "Condition too long.");
	    switch (sym->code) {
	    case S_and:
		*b++ = ')';
		*b++ = ' ';
		*b++ = '&';
		*b++ = '&';
		*b++ = ' ';
		*b++ = '(';
		prev = sym->code;
		sym_get(sym);
		continue;
	    case S_or:
		*b++ = ')';
		*b++ = ')';
		*b++ = ' ';
		*b++ = '|';
		*b++ = '|';
		*b++ = ' ';
		*b++ = '(';
		*b++ = '(';
		prev = sym->code;
		sym_get(sym);
		continue;
	    case S_leftbra:
		if (prev == S_exclmark) {
		    *b++ = '(';
		    *b++ = '(';
		    *b++ = '(';
		    if (ec < EC_MAX) {
			e[ec++] = bc;
		    } else
			parse_error(sym, "Too many nested negations.");
		}
		*b++ = '(';
		*b++ = '(';
		bc++;
		prev = sym->code;
		sym_get(sym);
		continue;
	    case S_rightbra:
		bc--;
		if (ec > 0 && e[ec - 1] == bc) {
		    *b++ = ')';
		    *b++ = ')';
		    *b++ = ')';
		    ec--;
		}
		*b++ = ')';
		*b++ = ')';
		if (bc == 0) {
		    sym_get(sym);
		    *b++ = ')';
		    *b++ = ')';
		    *b++ = ')';
		    bc = 0;
		    continue;
		}
		prev = sym->code;
		sym_get(sym);
		continue;
	    case S_openbra:
	    case S_closebra:
		if (bc)
		    parse_error(sym, "Got '%s' -- did you omit a ')' somewhere?", codestring[sym->code].txt);
		prev = sym->code;
		break;
	    case S_tilde:
		sym->flag_parse_pcre = 1;
		break;
	    case S_eof:
		parse_error(sym, "EOF unexpected");
	    default:;
	    }
	    prev = sym->code;
	    *b++ = ' ';

	    // the token ends where the character after it starts; at the end of the text no character follows
	    ptrdiff_t raw_len = (*sym->ch == CHAREOF ? sym->tin : sym->start) - sym->raw;
	    if (raw_len > be - b)
		parse_error(sym, "Condition too long.");
	    if (raw_len > 0) {
		memcpy(b, sym->raw, raw_len);
		b += raw_len;
	    }
	    sym_get(sym);
	    sym->flag_parse_pcre = 0;
	}

	*mysym = sym_child_new(sym, buf, b - buf, filename, line);
	return -1;
    }
    return 0;
}

static struct mavis_cond *mavis_cond_parse_attr_lhs(struct sym *sym, mem_t *mem, enum token token)
{
    struct mavis_cond *m = mavis_cond_new(sym, mem, token);
    m->s.lhs = (void *) (long) av_attr_token_to_i(sym);
    if ((long) m->s.lhs < 0)
	parse_error(sym, "'%s' is not a recognized attribute", sym->buf);
    m->s.lhs_txt = strdup(sym->buf);
    sym_get(sym);
    return m;
}

static struct mavis_cond *mavis_cond_parse_r(struct sym *sym, mem_t *mem, int depth)
{
    struct mavis_cond *m, *p = NULL;

    if (depth > COND_DEPTH_MAX)
	parse_error(sym, "Condition nested too deeply.");
    switch (sym->code) {
    case S_leftbra:{
	    sym_get(sym);
	    u_int line = sym->line;
	    m = mavis_cond_parse_r(sym, mem, depth + 1);
	    // one condition in brackets is that condition: no list
	    if (sym->code == S_and || sym->code == S_or) {
		m = mavis_cond_add(mavis_cond_new(sym, mem, sym->code), mem, m);
		m->line = line;
	    }
	    while (sym->code == S_and || sym->code == S_or) {
		sym_get(sym);
		m = mavis_cond_add(m, mem, mavis_cond_parse_r(sym, mem, depth + 1));
	    }
	    parse(sym, S_rightbra);
	    return m;
	}
    case S_exclmark:
	sym_get(sym);
	m = mavis_cond_add(mavis_cond_new(sym, mem, S_exclmark), mem, mavis_cond_parse_r(sym, mem, depth + 1));
	return m;
    case S_undef:
    case S_defined:{
	    int bracket = 0;
	    enum token sc = sym->code;
	    sym_get(sym);
	    while (sym->code == S_leftbra) {
		bracket++;
		sym_get(sym);
	    }
	    m = mavis_cond_parse_attr_lhs(sym, mem, sc);
	    while (bracket) {
		parse(sym, S_rightbra);
		bracket--;
	    }
	    return m;
	}
    case S_eof:
	parse_error(sym, "EOF unexpected");
    default:
	m = mavis_cond_parse_attr_lhs(sym, mem, S_equal);
	switch (sym->code) {
	case S_exclmark:
	    p = mavis_cond_add(mavis_cond_new(sym, mem, S_exclmark), mem, m);
	case S_equal:
	    break;
	default:
	    parse_error_expect(sym, S_exclmark, S_equal, S_unknown);
	}
	sym_get(sym);
	switch (sym->code) {
	case S_equal:
	    m->type = S_equal;
	    break;
	case S_tilde:
	    m->type = S_regex;
	    sym->flag_parse_pcre = 1;
	    break;
	default:
	    parse_error_expect(sym, S_equal, S_tilde, S_unknown);
	}
	sym_get(sym);
	m->s.token = S_unknown;

	if (m->type == S_equal) {
	    if (sym->code == S_string) {
		if (sym->buf[0] == '$') {
		    m->s.rhs = (void *) (long) av_attribute_to_i(sym->buf + 1);
		    if ((long) m->s.rhs > -1)
			m->s.token = S_attr;
		    else
			m->s.rhs = strdup(sym->buf);
		} else
		    m->s.rhs = strdup(sym->buf);
	    } else {
		m->s.rhs = (void *) (long) av_attr_token_to_i(sym);
		if ((long) m->s.rhs < 0)
		    parse_error(sym, "'%s' is not a recognized attribute", sym->buf);
		m->s.token = S_attr;
	    }
	    m->s.rhs_txt = strdup(sym->buf);
	    sym_get(sym);
	    return p ? p : m;
	} else {
	    int errcode = 0;
	    if (sym->code == S_slash) {
#ifdef WITH_PCRE2
		PCRE2_SIZE erroffset;
		m->type = S_slash;
		m->s.rhs =
		    mypcre2_compile((PCRE2_SPTR8) sym->buf, PCRE2_ZERO_TERMINATED, PCRE2_DOLLAR_ENDONLY | common_data.regex_pcre_flags, &errcode, &erroffset, NULL);
		if (!m->s.rhs) {
		    PCRE2_UCHAR buffer[256];
		    pcre2_get_error_message(errcode, buffer, sizeof(buffer));
		    parse_error(sym, "In PCRE2 expression /%s/ at offset %zu: %s", sym->buf, erroffset, buffer);
		}
		m->s.rhs_txt = strdup(sym->buf);
		sym->flag_parse_pcre = 0;
		sym_get(sym);
		return p ? p : m;
#else
		parse_error(sym, "You're using PCRE2 syntax, but this binary wasn't compiled with PCRE2 support.");
#endif
	    }
	    m->s.rhs = calloc(1, sizeof(regex_t));
	    parse_regcomp(sym, (regex_t *) m->s.rhs, REG_EXTENDED | REG_NOSUB | common_data.regex_posix_flags);
	    m->s.rhs_txt = strdup(sym->buf);
	    sym_get(sym);
	    return p ? p : m;
	}
    }
}

struct mavis_cond *mavis_cond_parse(struct sym *sym, mem_t *mem)
{
    struct sym *cond_sym = NULL;
    if (sym_normalize_cond_start(sym, &cond_sym)) {
	struct mavis_cond *m = mavis_cond_parse_r(cond_sym, mem, 0);
	sym_child_free(cond_sym);
	return m;
    }
    return mavis_cond_parse_r(sym, mem, 0);
}

#ifdef WITH_PCRE2
static pcre2_match_data *match_data = NULL;
static PCRE2_SIZE *ovector = NULL;
static uint32_t ovector_count = 0;
static int pcre_res = 0;
static PCRE2_SPTR8 pcre_arg = NULL;
#endif
static int cond_match_error = 0;	// a regex of the condition stopped with an error: the script cannot decide

static void mavis_cond_match_error(mavis_ctx *mcx, struct mavis_cond *m, char *error)
{
    report_cfg_error(LOG_ERR, ~0, "%s/line %u: regex '%s': %s, the answer fails", mcx->identity_source_name, m->line, m->s.rhs_txt, error);
    cond_match_error = 1;
}

static int mavis_cond_eval_res(mavis_ctx *mcx, struct mavis_cond *m, int res)
{
    char *r = res ? "true" : "false";
    switch (m->type) {
    case S_exclmark:
    case S_and:
    case S_or:
	if (common_data.debug & DEBUG_ACL_FLAG)
	    fprintf(stderr, "%s/line %u: [%s] => %s\n", mcx->identity_source_name, m->line, codestring[m->type].txt, r);
	break;
    default:
	if (common_data.debug & DEBUG_ACL_FLAG)
	    fprintf(stderr, "%s/line %u: [%s] %s%s%s '%s' => %s\n", mcx->identity_source_name, m->line,
		    codestring[m->s.token].txt, m->s.lhs_txt ? m->s.lhs_txt : "",
		    m->s.lhs_txt ? " " : "", codestring[m->type].txt, m->s.rhs_txt ? m->s.rhs_txt : "", r);
    }

    return res;
}

static int mavis_cond_eval(mavis_ctx *mcx, av_ctx *ac, struct mavis_cond *m)
{
    int res = 0;
    char *v, *rhs;
    if (!m)
	return 0;
    switch (m->type) {
    case S_exclmark:
	res = !mavis_cond_eval(mcx, ac, m->m.e[0]);
	return mavis_cond_eval_res(mcx, m, res);
    case S_and:
	res = -1;
	for (int i = 0; res && i < m->m.n; i++)
	    res = mavis_cond_eval(mcx, ac, m->m.e[i]);
	return mavis_cond_eval_res(mcx, m, res);
    case S_or:
	for (int i = 0; !res && i < m->m.n; i++)
	    res = mavis_cond_eval(mcx, ac, m->m.e[i]);
	return mavis_cond_eval_res(mcx, m, res);
    case S_defined:
	res = av_get(ac, (int) (long) m->s.lhs) ? 1 : 0;
	return mavis_cond_eval_res(mcx, m, res);
    case S_undef:
	res = av_get(ac, (int) (long) m->s.lhs) ? 0 : 1;
	return mavis_cond_eval_res(mcx, m, res);
    case S_equal:
	if (!(v = av_get(ac, (int) (long) m->s.lhs)))
	    return mavis_cond_eval_res(mcx, m, 0);
	if (m->s.token == S_attr) {
	    rhs = av_get(ac, (int) (long) m->s.rhs);
	    if (rhs && ((int) (long) m->s.lhs == AV_A_IDENTITY_SOURCE) && !strcmp(rhs, "self") && !strcmp(v, mcx->identity_source_name))
		return mavis_cond_eval_res(mcx, m, -1);
	} else
	    rhs = m->s.rhs;
	if (rhs)
	    return mavis_cond_eval_res(mcx, m, !strcmp(v, rhs));
	return mavis_cond_eval_res(mcx, m, 0);
    case S_regex:
	if (!(v = av_get(ac, (int) (long) m->s.lhs)))
	    return mavis_cond_eval_res(mcx, m, 0);
	{
	    int rc = regexec((regex_t *) m->s.rhs, v, 0, NULL, 0);
	    if (rc && rc != REG_NOMATCH) {
		char buffer[256];
		regerror(rc, (regex_t *) m->s.rhs, buffer, sizeof(buffer));
		mavis_cond_match_error(mcx, m, buffer);
	    }
	    return mavis_cond_eval_res(mcx, m, !rc);
	}
    case S_slash:
#ifdef WITH_PCRE2
	if (!(v = av_get(ac, (int) (long) m->s.lhs)))
	    return mavis_cond_eval_res(mcx, m, 0);
	if (match_data) {
	    pcre2_match_data_free(match_data);
	    match_data = NULL;
	}
	match_data = pcre2_match_data_create_from_pattern((pcre2_code *) m->s.rhs, NULL);
	pcre_arg = (PCRE2_SPTR8) v;
	pcre_res = mypcre2_match((pcre2_code *) m->s.rhs, pcre_arg, (PCRE2_SIZE) strlen(v), 0, 0, match_data, NULL);
	if (pcre_res < 0 && pcre_res != PCRE2_ERROR_NOMATCH) {
	    PCRE2_UCHAR buffer[256];
	    pcre2_get_error_message(pcre_res, buffer, sizeof(buffer));
	    mavis_cond_match_error(mcx, m, (char *) buffer);
	}
	ovector = pcre2_get_ovector_pointer(match_data);
	ovector_count = pcre2_get_ovector_count(match_data);
	res = -1 < pcre_res;
	return mavis_cond_eval_res(mcx, m, res);
#else
	report_cfg_error(LOG_INFO, ~0, "You're using PCRE2 syntax, but this binary wasn't compiled with PCRE2 support.");
#endif
    default:;
    }
    return 0;
}

static void mavis_cond_drop(struct mavis_cond **m)
{
    switch ((*m)->type) {
    case S_and:
    case S_or:
    case S_exclmark:
	for (int i = 0; i < (*m)->m.n; i++)
	    mavis_cond_drop(&(*m)->m.e[i]);
	free(*m);
	*m = NULL;
	return;
    case S_equal:
	// S_attr: rhs is the number of an attribute
	if ((*m)->s.token != S_attr)
	    free((*m)->s.rhs);
	break;
    case S_regex:
	regfree((*m)->s.rhs);
	free((*m)->s.rhs);
	break;
    case S_slash:
#ifdef WITH_PCRE2
	pcre2_code_free((*m)->s.rhs);
#endif
	break;
    default:;
    }
    if ((*m)->s.lhs_txt)
	free((*m)->s.lhs_txt);
    if ((*m)->s.rhs_txt)
	free((*m)->s.rhs_txt);
    free(*m);
    *m = NULL;
}

// a loop over the list, not a recursion: the list can be long
void mavis_script_drop(struct mavis_action **m)
{
    while (*m) {
	struct mavis_action *n = (*m)->n;
	switch ((*m)->code) {
	case S_if:
	    mavis_cond_drop(&(*m)->a.c);
	    mavis_script_drop(&(*m)->b.a);
	    mavis_script_drop(&(*m)->c.a);
	    break;
	case S_eval:
	    mavis_cond_drop(&(*m)->a.c);
	    break;
	case S_set:
	    free((*m)->b.v);
	default:;
	}
	free(*m);
	*m = n;
    }
}

static void mavis_script_eval_debug(mavis_ctx *mcx, struct mavis_action *m)
{
    if (common_data.debug & DEBUG_ACL_FLAG)
	fprintf(stderr, "%s/line %u: [%s]\n", mcx->identity_source_name, m->line, codestring[m->code].txt);
}

static enum token mavis_script_eval_r(mavis_ctx *mcx, av_ctx *ac, struct mavis_action *m)
{
    enum token r;

    // a loop over the list, not a recursion: the list can be long
  next:
    if (!m)
	return S_unknown;

    switch (m->code) {
    case S_continue:
    case S_return:
    case S_skip:
	mavis_script_eval_debug(mcx, m);
	return m->code;
    case S_set:
	{
#ifdef WITH_PCRE2
	    uint32_t i;
#endif
	    // calculate length first
	    char *v = m->b.v;
	    size_t s_len = 1;
	    while (*v) {
		switch (*v) {
		case '$':
		    v++;
		    if (!isdigit((int) *v)) {
			s_len++;
			break;
		    }
#ifdef WITH_PCRE2
		    i = *v - '0';
#endif
		    v++;
#ifdef WITH_PCRE2
		    if (pcre_arg && ovector && i < ovector_count && ovector[2 * i] < ovector[2 * i + 1]) {
			size_t l = ovector[2 * i + 1] - ovector[2 * i];
			s_len += l;
		    }
#else
		    report_cfg_error(LOG_INFO, ~0, "You're using PCRE2 syntax, but this binary wasn't compiled with PCRE2 support.");
#endif
		    continue;
		case '\\':
		    v++;
		    if (!*v)
			continue;
		default:;
		}
		v++;
		s_len++;
	    }
	    // now allocate mem and copy actual strings; on the heap, as a capture can hold a back-end value of any size
	    char *s = Xcalloc(1, s_len);
	    v = m->b.v;
	    char *t = s;
	    while (*v) {
		switch (*v) {
		case '$':
		    v++;
		    if (!isdigit((int) *v)) {
			*t++ = '$';
			break;
		    }
#ifdef WITH_PCRE2
		    i = *v - '0';
#endif
		    v++;
#ifdef WITH_PCRE2
		    if (pcre_arg && ovector && i < ovector_count && ovector[2 * i] < ovector[2 * i + 1]) {
			size_t l = ovector[2 * i + 1] - ovector[2 * i];
			strncpy(t, (char *) pcre_arg + ovector[2 * i], l);
			t += l;
		    }
#else
//                  report_cfg_error(LOG_INFO, ~0, "You're using PCRE2 syntax, but this binary wasn't compiled with PCRE2 support.");
#endif
		    continue;
		case '\\':
		    v++;
		    if (!*v)
			continue;
		default:;
		}
		*t++ = *v++;
	    }
	    *t = 0;
	    av_set(ac, m->a.a, s);
	    if (common_data.debug & DEBUG_ACL_FLAG) {
		size_t len = strlen(s);
		size_t olen = len * 4 + 1;
		size_t out_len = olen;
		char *out = Xcalloc(1, out_len);
		fprintf(stderr, "%s/line %u: [%s] %s = \"%s\"\n", mcx->identity_source_name, m->line, codestring[m->code].txt, av_char[m->a.a].name,
			escape_string(s, len, out, &olen));
		memwipe(out, out_len);
		free(out);
	    }
	    // the value can be a password
	    memwipe(s, s_len);
	    free(s);
	}
	break;
    case S_unset:
	av_unset(ac, m->a.a);
	mavis_script_eval_debug(mcx, m);
	if (common_data.debug & DEBUG_ACL_FLAG)
	    fprintf(stderr, "%s/line %u: [%s] %s\n", mcx->identity_source_name, m->line, codestring[m->code].txt, av_char[m->a.a].name);
	break;
    case S_toupper:{
	    char *t = av_get(ac, m->a.a);
	    if (t)
		for (; *t; t++)
		    *t = toupper((int) *t);
	    mavis_script_eval_debug(mcx, m);
	    break;
	}
    case S_tolower:{
	    char *t = av_get(ac, m->a.a);
	    if (t)
		for (; *t; t++)
		    *t = tolower((int) *t);
	    mavis_script_eval_debug(mcx, m);
	    break;
	}
    case S_eval:
	mavis_cond_eval(mcx, ac, m->a.c);
	if (cond_match_error) {
	    av_refuse_answer(ac);
	    return S_return;
	}
	break;
    case S_if:
	if (mavis_cond_eval(mcx, ac, m->a.c) && !cond_match_error) {
	    r = mavis_script_eval_r(mcx, ac, m->b.a);
	    if (r != S_unknown)
		return r;
	} else if (cond_match_error) {
	    av_refuse_answer(ac);
	    return S_return;
	} else if (m->c.a) {
	    if (common_data.debug & DEBUG_ACL_FLAG)
		fprintf(stderr, "%s/line %u: [%s]\n", mcx->identity_source_name, m->line, codestring[S_else].txt);
	    r = mavis_script_eval_r(mcx, ac, m->c.a);
	    if (r != S_unknown)
		return r;
	}
	break;
    default:
	return S_unknown;
    }
    m = m->n;
    goto next;
}

struct mavis_action *mavis_action_new(struct sym *sym, mem_t *mem)
{
    struct mavis_action *m = NULL;
    m = mem_alloc(mem, sizeof(struct mavis_action));
    m->code = sym->code;
    m->line = sym->line;
    sym_get(sym);
    return m;
}

static struct mavis_action **mavis_script_parse_r(mavis_ctx *, mem_t *, struct sym *, struct mavis_action **, int, int);

// one statement at *tail; a block in braces gives its statements, maybe none; returns the new end of the list
static struct mavis_action **mavis_script_statement_parse(mavis_ctx *mcx, mem_t *mem, struct sym *sym, struct mavis_action **tail, int depth)
{
    struct mavis_action *m = NULL;

    switch (sym->code) {
    case S_eof:
	parse_error(sym, "EOF unexpected");
    case S_closebra:
	return tail;
    case S_openbra:
	sym_get(sym);
	tail = mavis_script_parse_r(mcx, mem, sym, tail, 1, depth + 1);
	parse(sym, S_closebra);
	return tail;
    case S_return:
    case S_continue:
    case S_skip:
	m = mavis_action_new(sym, mem);
	break;
    case S_set:
    case S_unset:
    case S_toupper:
    case S_tolower:
	m = mavis_action_new(sym, mem);
	m->a.a = av_attr_token_to_i(sym);
	if (m->a.a < 0)
	    parse_error(sym, "'%s' is not a recognized attribute", sym->buf);
	sym_get(sym);
	if (m->code == S_set) {
	    if (av_attribute_is_secret(m->a.a))
		parse_secret(sym, S_equal);
	    else
		parse(sym, S_equal);
	    m->b.v = strdup(sym->buf);
	    sym_get(sym);
	}
	break;
    case S_eval:
	m = mavis_action_new(sym, mem);
	m->a.c = mavis_cond_parse(sym, mem);
	break;
    case S_if:
	m = mavis_action_new(sym, mem);
	m->a.c = mavis_cond_parse(sym, mem);
#ifdef MAVIS_COND_DUMP
	mavis_cond_dump(m->a.c);
#endif
	mavis_script_parse_r(mcx, mem, sym, &m->b.a, 0, depth + 1);
	if (sym->code == S_else) {
	    sym_get(sym);
	    mavis_script_parse_r(mcx, mem, sym, &m->c.a, 0, depth + 1);
	}
	break;
    default:
	parse_error_expect(sym, S_if, S_unset, S_set, S_skip, S_toupper, S_tolower, S_return, S_continue, S_openbra, S_unknown);
    }
    *tail = m;
    return &m->n;
}

// a section is a list of statements, else one statement; a loop, not a recursion: the list can be long
static struct mavis_action **mavis_script_parse_r(mavis_ctx *mcx, mem_t *mem, struct sym *sym, struct mavis_action **tail, int section, int depth)
{
    if (depth > NEST_DEPTH_MAX)
	parse_error(sym, "Script blocks nested too deeply.");
    do
	tail = mavis_script_statement_parse(mcx, mem, sym, tail, depth);
    while (section && sym->code != S_closebra && sym->code != S_eof);
    return tail;
}

void mavis_script_parse(mavis_ctx *mcx, mem_t *mem, struct sym *sym)
{
    struct mavis_action **m = NULL;

    sym_get(sym);

    switch (sym->code) {
    case S_in:
	m = &mcx->script_in;
	break;
    case S_out:
	m = &mcx->script_out;
	break;
    case S_interim:
	m = &mcx->script_interim;
	break;
    default:
	parse_error_expect(sym, S_in, S_out, S_openbra, S_unknown);
    }

    while (*m)
	m = &(*m)->n;

    sym_get(sym);

    if (sym->code == S_equal)
	sym_get(sym);
    parse(sym, S_openbra);
    mavis_script_parse_r(mcx, mem, sym, m, 1, 0);

    parse(sym, S_closebra);
}

enum token mavis_script_eval(mavis_ctx *mcx, av_ctx *ac, struct mavis_action *m)
{
    // a script cannot decide on a malformed list: av_list_refuse() refuses the answer, and the script does not run
    int a = av_lists_check(ac);
    if (a > -1) {
	av_list_refuse(ac, a, mcx->identifier);
	// a refused ERR answer goes on through the module, as each backend error
	char *r = av_get(ac, AV_A_RESULT);
	return (r && !strcmp(r, AV_V_RESULT_ERROR)) ? S_unknown : S_return;
    }
#ifdef WITH_PCRE2
    pcre_res = 0;
    pcre_arg = NULL;
#endif
    cond_match_error = 0;
    return mavis_script_eval_r(mcx, ac, m);
}

static int dow2n(char *t)
{
    int i = 0;
    char *d = "sunmontuewedthufrisat";
    while (d[i] && strncasecmp(d + i, t, 3))
	i += 3;
    return i / 3;
}

static int mon2n(char *t)
{
    int i = 0;
    char *d = "janfebmaraprmayjunjulaugsepoctnovdec";
    while (d[i] && strncasecmp(d + i, t, 3))
	i += 3;
    return i / 3;
}

static int cron_space(char c)
{
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

int parse_cron(struct mavis_tm *tm, char *t)
{
    int start = -1, val = 0, field = 0, valid = 0, i;
    long long a[5] = { 0 };
    int amax[5] = { 60, 24, 31, 12, 7 };
    int nmax[5] = { 59, 23, 31, 12, 7 };	// the largest number crontab(5) takes in each field

    while (*t && field < 5) {
	switch (*t) {
	case '-':
	    if (!valid || start > -1)
		return 1;	// a range needs a first value, and has one "-" only
	    start = val;
	    val = 0;
	    valid = 0;
	    t++;
	    break;
	case '*':
	    if (valid || start > -1 || a[field] || (t[1] && !cron_space(t[1])))
		return 1;	// "*" is a whole field
	    a[field] = ~0;
	    field++;
	    t++;
	    while (cron_space(*t))
		t++;
	    break;
	case ',':
	    if (!valid)
		return 1;	// empty list item
	    if (start < 0)
		start = val;
	    for (i = start; i <= val; i++)
		a[field] |= 1LL << i;
	    t++;
	    valid = 0;
	    start = -1;
	    val = 0;
	    break;
	case ' ':
	case '\t':
	case '\r':
	case '\n':
	    if (!valid)
		return 1;	// empty field or list item
	    if (start < 0)
		start = val;
	    for (i = start; i <= val; i++)
		a[field] |= 1LL << i;
	    valid = 0;
	    while (cron_space(*t))
		t++;
	    field++;
	    start = -1;
	    val = 0;
	    break;
	default:
	    if (valid)
		return 1;	// two values without a separator
	    if (*t >= '0' && *t <= '9') {
		while (*t >= '0' && *t <= '9') {
		    val *= 10;
		    val += *t - '0';
		    t++;
		}
		valid = 1;
		if (val > nmax[field])
		    return 1;
		if (field == 3) {	// crontab months are 1-12, tm_mon is 0-11
		    if (val < 1)
			return 1;
		    val--;
		}
		if (start > -1 && val < start) {	// "6-0", "11-2" wrap around, as "Sat-Sun" and "Nov-Feb" do
		    for (i = start; i <= nmax[field] - (field == 3); i++)
			a[field] |= 1LL << i;
		    start = (field == 2) ? 1 : 0;
		}
	    } else if ((field == 4 && amax[field] > (val = dow2n(t)))
		       || (field == 3 && amax[field] > (val = mon2n(t)))) {
		valid = 1, t += 3;
		if (start > -1 && val < start) {
		    for (i = start; i < amax[field]; i++)
			a[field] |= 1LL << i;
		    start = 0;
		}
	    } else
		return 1;
	}
    }
    if (*t)
	return 1;		// more than five fields
    if (field < 5) {
	if (!valid)
	    return 1;		// empty field or list item
	if (start < 0)
	    start = val;
	for (i = start; i <= val; i++)
	    a[field] |= 1LL << i;
	field++;
    }
    if (field < 5)
	return 1;		// less than five fields

    tm->min = a[0];
    tm->hour = (long) (a[1] & 0xFFFFFFFF);
    tm->mday = (long) (a[2] & 0xFFFFFFFF);
    tm->mon = (long) (a[3] & 0xFFFFFFFF);
    tm->wday = (long) ((a[4] | a[4] >> 7) & 0x7F);	// 7 is Sunday, too

    return 0;
}

static __inline__ int check_cron(struct mavis_tm *tm, struct tm *loc)
{
    return (tm->min & (1LL << loc->tm_min))
	&& (tm->hour & (1L << loc->tm_hour))
	&& (tm->mon & (1L << loc->tm_mon))
	&& (tm->mday & (1L << loc->tm_mday))
	&& (tm->wday & (1L << loc->tm_wday));
}

int eval_timespec(struct mavis_timespec *ts, char **s)
{
    if (ts->valid_until <= (time_t) io_now.tv_sec) {	// valid_until is the first second of the next minute
	time_t dummy = (time_t) io_now.tv_sec;
	struct tm *loc = localtime(&dummy);

	ts->matched = 0;
	ts->string = NULL;
	for (struct mavis_tm * tm = ts->tm; tm; tm = tm->next)
	    if (check_cron(tm, loc)) {
		ts->matched = ~0;
		ts->string = tm->string;
		break;
	    }
	ts->valid_until = io_now.tv_sec - loc->tm_sec + 60;
    }

    if (s)
	*s = ts->string;

    return ts->matched;
}

//static rb_tree_t *timespectable = NULL;


static int compare_timespec(const void *a, const void *b)
{
    return strcmp(((struct mavis_timespec *) a)->name, ((struct mavis_timespec *) b)->name);
}

static void free_timespec(const void *payload)
{
    struct mavis_timespec *ts = (struct mavis_timespec *) payload;
    struct mavis_tm *tm = ts->tm;
    while (tm) {
	struct mavis_tm *tm_next = tm->next;
	free(tm->string);
	free(tm);
	tm = tm_next;
    }
    free(ts);
}

rb_tree_t *init_timespec(void)
{
    return rbtree_create(compare_timespec, free_timespec);
}

static int parse_uucptime(struct mavis_tm ***, char *in);

// Append a list entry for the cron entry cron; string is the entry of the configuration.
static int add_cron(struct mavis_tm ***tail, char *string, char *cron)
{
    struct mavis_tm *tm = calloc(1, sizeof(struct mavis_tm));
    tm->string = strdup(string);
    **tail = tm;
    *tail = &tm->next;
    return parse_cron(tm, cron);
}

// sym is at the token after the name of the time range
void parse_timespec_named(rb_tree_t *timespectable, struct sym *sym, char *name)
{
    size_t l = strlen(name);

    char _ts[sizeof(struct mavis_timespec) + l];
    struct mavis_timespec *ts = (struct mavis_timespec *) _ts;
    memcpy(ts->name, name, l);
    ts->name[l] = 0;

    ts = RB_lookup(timespectable, (void *) ts);
    if (!ts) {
	ts = (struct mavis_timespec *) calloc(1, sizeof(struct mavis_timespec)
					      + l);
	memcpy(ts->name, name, l);
	ts->name[l] = 0;
	RB_insert(timespectable, ts);
    }

    parse(sym, S_openbra);

    // 0: no entry yet, 1: after an entry, 2: after a comma
    int state = 0;
    while (1)
	switch (sym->code) {
	case S_eof:
	    parse_error(sym, "EOF unexpected");
	case S_closebra:
	    if (state == 2)
		parse_error(sym, "Expected a time entry after ',', but got '%s'", sym->buf);
	    sym_get(sym);
	    return;
	case S_comma:		// an unquoted uucp list ("Wk2305-0855,Sa") comes as one token per entry
	    if (state != 1)
		parse_error(sym, "Expected a time entry, but got '%s'", sym->buf);
	    state = 2;
	    sym_get(sym);
	    continue;
	default:{
		state = 1;
		struct mavis_tm **tm = &ts->tm;
		while (*tm)
		    tm = &(*tm)->next;
		if (isalpha((int) sym->buf[0])) {
		    if (parse_uucptime(&tm, sym->buf))
			parse_error(sym, "Unrecognized 'uucp' style time specification '%s'", sym->buf);
		} else if (add_cron(&tm, sym->buf, sym->buf))
		    parse_error(sym, "Unrecognized 'cron' style time specification '%s'", sym->buf);
		sym_get(sym);
	    }
	}
}

// sym is at the token after "time"
void parse_timespec_value(rb_tree_t *timespectable, struct sym *sym)
{
    if (sym->code == S_equal)
	sym_get(sym);
    size_t l = strlen(sym->buf);
    char name[l + 1];
    memcpy(name, sym->buf, l + 1);
    sym_get(sym);
    parse_timespec_named(timespectable, sym, name);
}

void parse_timespec(rb_tree_t *timespectable, struct sym *sym)
{
    sym_get(sym);
    parse_timespec_value(timespectable, sym);
}

struct mavis_timespec *find_timespec(rb_tree_t *timespectable, char *s)
{
    size_t l = strlen(s);
    char _ts[sizeof(struct mavis_timespec) + l];
    struct mavis_timespec *ts = (struct mavis_timespec *) _ts;
    memcpy(ts->name, s, l);
    ts->name[l] = 0;
    ts = RB_lookup(timespectable, (void *) ts);
    return ts;
}

static char *uucpdow2n(char **t)
{
    int i = 0;
    char *d = "sumotuwethfrsawkwd";
    char *dn = "0\0\0\0001\0\0\0002\0\0\0003\0\0\0004\0\0\0" "5\0\0\0006\0\0\0001-5\0000,6";
    while (d[i] && strncasecmp(d + i, *t, 2))
	i += 2;
    if (d[i]) {
	*t += 2;
	return dn + 2 * i;
    }
    if (!strncasecmp("any", *t, 3)) {
	*t += 3;
	return "*";
    }
    return NULL;
}

static void uucptime2cron(struct mavis_tm ***tail, char *string, int from, int to, char *dow)
{
    char tmp[80];
    if (from / 100 == to / 100) {
	snprintf(tmp, sizeof(tmp), "%d-%d %d * * %s", from % 100, to % 100, from / 100, dow);
	add_cron(tail, string, tmp);
	return;
    }
    if (from % 100) {
	snprintf(tmp, sizeof(tmp), "%d-59 %d * * %s", from % 100, from / 100, dow);
	add_cron(tail, string, tmp);
	from /= 100;
	from++;
	from *= 100;
    }
    if (to % 100 != 59) {
	snprintf(tmp, sizeof(tmp), "0-%d %d * * %s", to % 100, to / 100, dow);
	add_cron(tail, string, tmp);
	to /= 100;
	to--;
	to *= 100;
    }
    if (from == to) {
	snprintf(tmp, sizeof(tmp), "* %d * * %s", from / 100, dow);
	add_cron(tail, string, tmp);
    } else if (from < to) {
	snprintf(tmp, sizeof(tmp), "* %d-%d * * %s", from / 100, to / 100, dow);
	add_cron(tail, string, tmp);
    }
}

static int parse_uucptime(struct mavis_tm ***tail, char *in)
{
    char buf[strlen(in) + 1];
    char *next = strcpy(buf, in);
    while (next) {
	// not strtok(): it skips an empty item
	char *uucptime = next;
	next = strpbrk(next, ",|");
	if (next)
	    *next++ = 0;
	char *dow = uucpdow2n(&uucptime);
	if (!dow)
	    return -1;
	if (*uucptime) {
	    int i;
	    int from = 0, to = 0;
	    for (i = 0; i < 4; i++) {
		if (!isdigit((int) *uucptime))
		    return -1;
		from *= 10;
		from += *uucptime - '0';
		uucptime++;
	    }
	    if (from / 100 > 23 || from % 100 > 59)
		return -1;
	    if (*uucptime != '-')
		return -1;
	    uucptime++;
	    to = 0L;
	    for (i = 0; i < 4; i++) {
		if (!isdigit((int) *uucptime))
		    return -1;
		to *= 10;
		to += *uucptime - '0';
		uucptime++;
	    }
	    if (from < to) {
		uucptime2cron(tail, in, from, to, dow);
	    } else {
		uucptime2cron(tail, in, from, 2359, dow);
		uucptime2cron(tail, in, 0, to, dow);
	    }
	    if (to / 100 > 23 || to % 100 > 59)
		return -1;
	    if (*uucptime)
		return -1;
	} else {
	    char tmp[80];
	    snprintf(tmp, sizeof(tmp), "* * * * %s", dow);
	    add_cron(tail, in, tmp);
	}
    }
    return 0;

}

void mavis_module_parse_action(mavis_ctx *mcx, struct sym *sym)
{
    sym_get(sym);
    switch (sym->code) {
    case S_error:
	sym_get(sym);
	parse(sym, S_equal);
	if (sym->code == S_continue || sym->code == S_reject) {
	    mcx->action_error = sym->code;
	    sym_get(sym);
	    return;
	}
	parse_error_expect(sym, S_continue, S_reject, S_unknown);
    case S_notfound:
	sym_get(sym);
	parse(sym, S_equal);
	if (sym->code == S_continue || sym->code == S_reject) {
	    mcx->action_notfound = sym->code;
	    sym_get(sym);
	    return;
	}
	parse_error_expect(sym, S_continue, S_reject, S_unknown);
    default:
	parse_error_expect(sym, S_error, S_notfound, S_unknown);
    }
}

static char *(*type6_decryptfun)(const char *encoded, const char *master_key) = NULL;
static void (*type6_not_decrypted)(struct mavis_setenv *, int) = NULL;
static char *type6_masterkey = NULL;
static char *(*tacng_decryptfun)(const char *encoded, const char *master_key) = NULL;
static void (*tacng_not_decrypted)(struct mavis_setenv *, int) = NULL;
static char *tacng_masterkey = NULL;

void mavis_set_type6(char *(*fun)(const char *, const char *), void (*not_decrypted)(struct mavis_setenv *, int key_set), char *master_key)
{
    type6_decryptfun = fun;
    type6_not_decrypted = not_decrypted;
    type6_masterkey = master_key;
}

void mavis_set_tacng(char *(*fun)(const char *, const char *), void (*not_decrypted)(struct mavis_setenv *, int key_set), char *master_key)
{
    tacng_decryptfun = fun;
    tacng_not_decrypted = not_decrypted;
    tacng_masterkey = master_key;
}

static int is_tacng(const char *in)
{
    return !strncmp(in, TACNG_CRYPT_PREFIX, TACNG_CRYPT_PREFIX_LEN);
}

static char *mavis_decrypt_type6(const char *in)
{
    return (type6_decryptfun && type6_masterkey) ? type6_decryptfun(in, type6_masterkey) : NULL;
}

static char *mavis_decrypt_type6_or_tacng(const char *in)
{
    if (is_tacng(in))
	return (tacng_decryptfun && tacng_masterkey) ? tacng_decryptfun(in, tacng_masterkey) : NULL;
    return mavis_decrypt_type6(in);
}

// a decrypted value
static void wipe_free(char *s)
{
    memwipe(s, strlen(s));
    free(s);
}

// type 6 only check, the result is not used; a tacng value has no backslash, so do not route this through the wrapper
static int mavis_type6_decrypts(char *in)
{
    char *d = mavis_decrypt_type6(in);
    if (!d)
	return 0;
    wipe_free(d);
    return 1;
}

// raw: the value to decrypt in mavis_setenv_init(), or NULL
static void mavis_setenv_add(struct mavis_setenv **in, int *count, struct sym *sym, char *name, char *raw)
{
    size_t name_len = strlen(name);
    size_t len = name_len + strlen(sym->buf) + 2;
    struct mavis_setenv *e = NULL;
    // the last value of a name wins: replace an entry of the same name, else append
    for (int i = 0; i < *count; i++)
	if (!strncmp((*in)[i].parsed, name, name_len) && (*in)[i].parsed[name_len] == '=') {
	    e = &(*in)[i];
	    free(e->parsed);
	    free(e->raw);
	    free(e->file);
	    break;
	}
    if (!e) {
	*in = Xrealloc(*in, (*count + 1) * sizeof(struct mavis_setenv));
	e = &(*in)[(*count)++];
    }
    e->parsed = Xcalloc(1, len);
    snprintf(e->parsed, len, "%s=%s", name, sym->buf);
    e->raw = raw ? Xstrdup(raw) : NULL;
    e->file = Xstrdup(sym->filename ? sym->filename : "");
    e->line = sym->line;
}

void mavis_setenv_parse(struct sym *sym, struct mavis_setenv **in, int *count)
{
    sym_get(sym);
    size_t l = strlen(sym->buf);
    char name[l + 1];
    memcpy(name, sym->buf, l + 1);
    // a copy of sym shares the token list of an alias, and its read would free that list
    int alias = sym->token_chain != NULL;
    char *raw = NULL, *raw_file = NULL;
    long raw_offset = 0;
    if (!alias) {
	struct sym as_written = *sym;
	// the braces that this read can meet change the regex case scope; the read of sym meets them again
	struct regex_scope scope = regex_scope_save();
	// an end of file in this read must not close the files of sym
	as_written.next = NULL;
	as_written.noescape = 1;
	sym_get(&as_written);
	if (as_written.code == S_equal)
	    sym_get(&as_written);
	raw = Xstrdup(as_written.buf);
	raw_file = Xstrdup(as_written.filename ? as_written.filename : "");
	raw_offset = as_written.tin - as_written.in;
	// close the files that an include in this read opened and free its alias cursors; the read of sym opens them again
	for (;;) {
	    while (as_written.token_chain) {
		struct token_chain *chain = as_written.token_chain->next;
		free(as_written.token_chain);
		as_written.token_chain = chain;
	    }
	    if (!as_written.next)
		break;
	    struct sym *outer = as_written.next;
	    cfg_close(as_written.filename, as_written.in, as_written.len);
	    free(as_written.filename);
	    as_written = *outer;
	    free(outer);
	}
	regex_scope_restore(&scope);
	// a type 6 value can end with a backslash, so read it without escape processing
	if (mavis_type6_decrypts(raw))
	    sym->noescape = 1;
    }
    sym_get(sym);
    if (sym->code == S_equal)
	sym_get_secret(sym);
    else
	sym_secret(sym);
    // a read that ends at an escaped quote is no type 6 value; an alias has only the tokens as the parser read them
    int same_end = raw && sym->tin - sym->in == raw_offset && !strcmp(sym->filename ? sym->filename : "", raw_file);
    mavis_setenv_add(in, count, sym, name, alias ? sym->buf : same_end ? raw : NULL);
    free(raw);
    free(raw_file);
    sym->noescape = 0;
    sym_get(sym);
}

void mavis_setenv_init(char ***env, struct mavis_setenv *in, int count)
{
    if (!count)
	return;
    if (!*env)
	*env = Xcalloc(count + 1, sizeof(char *));
    for (int i = 0; i < count; i++) {
	free((*env)[i]);
	int name_len = (int) (strchr(in[i].parsed, '=') - in[i].parsed);
	char *d = in[i].raw ? mavis_decrypt_type6_or_tacng(in[i].raw) : NULL;
	if (d) {
	    size_t len = name_len + strlen(d) + 2;
	    (*env)[i] = Xcalloc(1, len);
	    snprintf((*env)[i], len, "%.*s=%s", name_len, in[i].parsed, d);
	    wipe_free(d);
	    continue;
	}
	if (in[i].raw) {
	    if (is_tacng(in[i].raw)) {
		if (tacng_not_decrypted)
		    tacng_not_decrypted(&in[i], tacng_masterkey != NULL);
	    } else if (type6_not_decrypted)
		type6_not_decrypted(&in[i], type6_masterkey != NULL);
	}
	(*env)[i] = Xstrdup(in[i].parsed);
    }
}

void mavis_setenv_free(struct mavis_setenv *in, int count)
{
    for (int i = 0; i < count; i++) {
	free(in[i].parsed);
	free(in[i].raw);
	free(in[i].file);
    }
    free(in);
}

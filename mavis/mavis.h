/*
 * mavis.h
 * (C)1998-2023 by Marc Huber <Marc.Huber@web.de>
 * All rights reserved.
 *
 * $Id$
 *
 */

#ifndef __MAVIS_H_
#define __MAVIS_H_
#define MAVIS_API_VERSION "6"

#include <sys/types.h>
#include <unistd.h>
#include <sys/time.h>
#ifdef WITH_SYSPOLL
#include <sys/poll.h>
#else
#include <poll.h>
#endif
#include <sys/types.h>
#include <stdarg.h>
#include <setjmp.h>
#include <regex.h>

#include "misc/sysconf.h"
#include "misc/io.h"

#include "scm.h"
#include "debug.h"
#include "token.h"

#include "misc/io_sched.h"
#include "misc/io_child.h"
#include "misc/pid_write.h"
#include "misc/rb.h"
#include "misc/memops.h"

/* Response codes for MAVIS modules */

/* External + internal interface: */
#define MAVIS_FINAL	0	/* response available */
#define MAVIS_DEFERRED	1	/* response deferred */
#define MAVIS_IGNORE	2	/* ignore response */
#define MAVIS_TIMEOUT	3	/* query timed out */
#define MAVIS_FINAL_DEFERRED	4	/* final response, but don't run scripts twice */

/* Internal interface: */
#define MAVIS_DOWN	16	/* pass request to lower module */

/* Module configuration return codes: */
#define MAVIS_CONF_OK	0	/* configuration succeeded */
#define MAVIS_CONF_ERR	1	/* configuration failed */

/* Initialization return codes: */
#define MAVIS_INIT_OK	0	/* initialization succeeded */
#define MAVIS_INIT_ERR	1	/* initialization failed */

#define BUFSIZE_MAVIS 0xffff

struct av_char {
	char *name;
	enum token token;
};

#ifdef __MAVIS_MAIN__
struct av_char av_char[] = {
#define AV_CHAR(A,B,C) A,B,C
#else
#define AV_CHAR(A,B,C)
extern struct av_char av_char[];
#endif

#define AV_A_TYPE               0
    AV_CHAR({"TYPE", S_type},)
#define AV_A_MEMBEROF		1
    AV_CHAR({"MEMBEROF", S_memberof},)
#define AV_A_SSHKEYHASH		2
    AV_CHAR({"SSHKEYHASH", S_ssh_key_hash},)
#define AV_A_TIMESTAMP		3
    AV_CHAR({"TIMESTAMP", S_unknown},)
#define AV_A_USER		4
    AV_CHAR({"USER", S_user},)
#define AV_A_DN			5
    AV_CHAR({"DN", S_dn},)
#define AV_A_RESULT             6
    AV_CHAR({"RESULT", S_result},)
#define AV_A_PATH               7
    AV_CHAR({"PATH", S_path},)
#define AV_A_PASSWORD           8
    AV_CHAR({"PASSWORD", S_password},)
#define AV_A_UID                9
    AV_CHAR({"UID", S_uid},)
#define AV_A_GID                10
    AV_CHAR({"GID", S_gid},)
#define AV_A_LIMIT		11
    AV_CHAR({"LIMIT", S_limit},)
#define AV_A_SSHKEY		12
    AV_CHAR({"SSHKEY", S_ssh_key},)
#define AV_A_TRAFFICSHAPING	13
    AV_CHAR({"TRAFFICSHAPING", S_unknown},)
#define AV_A_IPADDR             14
    AV_CHAR({"IPADDR", S_address},)
#define AV_A_QUOTA_LIMIT        15
    AV_CHAR({"QUOTA_LIMIT", S_unknown},)
#define AV_A_QUOTA_PATH         16
    AV_CHAR({"QUOTA_PATH", S_unknown},)
#define AV_A_COMMENT            17
    AV_CHAR({"COMMENT", S_unknown},)
#define AV_A_SSHKEYID		18
    AV_CHAR({"SSHKEYID", S_ssh_key_id},)
#define AV_A_HOME               19
    AV_CHAR({"HOME", S_home},)
#define AV_A_ROOT               20
    AV_CHAR({"ROOT", S_root},)
#define AV_A_SERIAL             21
    AV_CHAR({"SERIAL", S_unknown},)
#define AV_A_FTP_ANONYMOUS	22
    AV_CHAR({"FTP_ANONYMOUS", S_unknown},)
#define AV_A_EMAIL		23
    AV_CHAR({"EMAIL", S_unknown},)
#define AV_A_GIDS		24
    AV_CHAR({"GIDS", S_gids},)
#define AV_A_SERVERIP		25
    AV_CHAR({"SERVERIP", S_server},)
#define AV_A_ARGS		26
    AV_CHAR({"ARGS", S_args},)
#define AV_A_REALM		27
    AV_CHAR({"REALM", S_realm},)
#define AV_A_RARGS		28
    AV_CHAR({"RARGS", S_rargs},)
#define AV_A_ANON_INCOMING	29
    AV_CHAR({"ANON_INCOMING", S_unknown},)
#define AV_A_VHOST		30
    AV_CHAR({"VHOST", S_unknown},)
#define AV_A_UMASK		31
    AV_CHAR({"UMASK", S_umask},)
#define AV_A_USER_RESPONSE	32
    AV_CHAR({"USER_RESPONSE", S_umessage},)
#define AV_A_VERDICT	33
    AV_CHAR({"VERDICT", S_verdict},)
#define AV_A_CLASS		34
    AV_CHAR({"CLASS", S_unknown},)
#define AV_A_PASSWORD_EXPIRY	35
    AV_CHAR({"PASSWORD_EXPIRY", S_unknown},)
#define AV_A_DBPASSWORD		36
    AV_CHAR({"DBPASSWORD", S_unknown},)
#define AV_A_IDENTITY_SOURCE	37
    AV_CHAR({"IDENTITY_SOURCE", S_identity_source},)
#define AV_A_CUSTOM_0		38
    AV_CHAR({"CUSTOM_0", S_custom_0},)
#define AV_A_CUSTOM_1		39
    AV_CHAR({"CUSTOM_1", S_custom_1},)
#define AV_A_CUSTOM_2		40
    AV_CHAR({"CUSTOM_2", S_custom_2},)
#define AV_A_CUSTOM_3		41
    AV_CHAR({"CUSTOM_3", S_custom_3},)
#define AV_A_CALLER_CAP		42
    AV_CHAR({"CALLER_CAP", S_unknown},) // caller capabilities (":chpw:", possibly others)
#define AV_A_CERTDATA		43
    AV_CHAR({"TLS_PEER_DATA", S_unknown},)
#define AV_A_CERTSUBJ			44
    AV_CHAR({"CERTSUBJ", S_tls_peer_cert_subject},)
#define AV_A_DBCERTSUBJ			45
    AV_CHAR({"DBCERTSUBJ", S_unknown},)
#define AV_A_TACCLIENT			46
    AV_CHAR({"TACCLIENT", S_client},)
#define AV_A_TACMEMBER			47
    AV_CHAR({"TACMEMBER", S_member},)
#define AV_A_TACPROFILE			48
    AV_CHAR({"TACPROFILE", S_unknown},)
#define AV_A_TACTYPE			49
    AV_CHAR({"TACTYPE", S_type},)
#define AV_A_PASSWORD_NEW		50
    AV_CHAR({"PASSWDNEW", S_password_new},)
#define AV_A_CHALLENGE			51
    AV_CHAR({"CHALLENGE", S_unknown},)
#define AV_A_PASSWORD_ONESHOT		52
    AV_CHAR({"PASSWORD_ONESHOT", S_unknown},)
#define AV_A_PASSWORD_MUSTCHANGE	53
    AV_CHAR({"PASSWORD_MUSTCHANGE", S_unknown},)
#define AV_A_SHELL			54
    AV_CHAR({"SHELL", S_shell},)
#define AV_A_CURRENT_MODULE		55
    AV_CHAR({"CURRENT_MODULE", S_unknown},)
#define AV_A_ARRAYSIZE          	56
#ifdef __MAVIS_MAIN__
};
#endif
#define AV_V_TYPE_FTP           	"FTP"
#define AV_V_TYPE_TACPLUS		"TACPLUS"
/* private query types/commands, may not be used in client queries */
#define AV_V_TYPE_PRIVATE_PREFIX	"PRIV_"
#define AV_V_TYPE_PRIVATE_PREFIX_LEN	5
#define AV_V_TYPE_LOGSTATS		"PRIV_LOGSTATS"
#define AV_V_BOOL_TRUE          	"TRUE"
#define AV_V_BOOL_FALSE         	"FALSE"
/* between the subjects of AV_A_DBCERTSUBJ: the attribute encoding keeps a LF, but makes a CR a LF */
#define AV_V_DBCERTSUBJ_SEPARATOR	"\n"
#define AV_V_RESULT_OK          	"ACK"
#define AV_V_RESULT_FAIL        	"NAK"
#define AV_V_RESULT_ERROR       	"ERR"
#define AV_V_RESULT_NOTFOUND    	"NFD"
#define AV_V_TACTYPE_AUTH		"AUTH"
#define AV_V_TACTYPE_INFO		"INFO"
#define AV_V_TACTYPE_CHPW		"CHPW"
#define AV_V_TACTYPE_CHAL		"CHAL"
#define AV_V_TACTYPE_HOST		"HOST"
#define AV_V_TACTYPE_DACL		"DACL"
#define AV_V_TACTYPE_MSCHAP		"MSCH"
#define AV_V_TACTYPE_CHAP		"CHAP"
#define AV_V_TACTYPE_MFA		"MFA"
#define AV_V_TACTYPE_MAB		"MAB"
#define AV_V_TACTYPE_CRL		"CRL"
typedef struct av_ctx av_ctx;

struct av_ctx {
    char *arr[AV_A_ARRAYSIZE];
    void *app_cb;
    void *app_ctx;
};

typedef struct mavis_ctx mavis_ctx;
struct sym;

// the file of mavis_private_lock() in process pid; a negative fd: not open
struct mavis_lock_file {
    int fd;
    pid_t pid;
};

struct mavis_action {
    enum token code;
    u_int line;
    union {
	struct mavis_cond *c;	//if (c)
	int a;			// set a = v / unset a
    } a;
    union {
	struct mavis_action *a;	//then a
	char *v;
    } b;
    union {
	struct mavis_action *a;	//else a
    } c;
    struct mavis_action *n;	//a
};

struct mavis_ctx {
    void *handle;
    int (*append)(mavis_ctx *, void *);
    int (*init)(mavis_ctx *);
    int (*parse)(mavis_ctx *, struct sym *, char *);
    int (*send)(mavis_ctx *, av_ctx **);
    int (*recv)(mavis_ctx *, av_ctx **, void *);
    int (*cancel)(mavis_ctx *, void *);
    void *(*drop)(mavis_ctx *);
    mavis_ctx *down;
    mavis_ctx *top;
    int last_result;
    struct mavis_action *script_in;
    struct mavis_action *script_out;
    struct mavis_action *script_interim;
    struct io_context *io;
    char *identity_source_name;
    char *identifier;
    enum token action_error;	// Default: S_reject, optionally S_continue
    enum token action_notfound; // Default: S_continue, optionally: S_reject
#ifdef MAVIS_CTX_PRIVATE
     MAVIS_CTX_PRIVATE
#endif
};

/* Module handling: */
int mavis_method_add(mavis_ctx **, struct io_context *ctx, char *, char *);
int mavis_init(mavis_ctx *, char *, char *);
int mavis_cancel(mavis_ctx *, void *);
// MAVIS_FINAL: the request waited in a queue and no backend will see it; MAVIS_DOWN: no module removed it from a queue
int mavis_unqueue(mavis_ctx *, void *);
// a module with a queue, retransmits or child restarts exports this, found with dlsym(): struct mavis_ctx keeps its layout;
// after MAVIS_DOWN, such a module sends no new copy of the request
int Mavis_unqueue(mavis_ctx *, void *);
int mavis_drop(mavis_ctx *);
int mavis_send(mavis_ctx *, av_ctx **);
int mavis_recv(mavis_ctx *, av_ctx **, void *);
int mavis_parse(mavis_ctx *, struct sym *, char *);
// the attributes that mavis_send() needs in a request, and in an answer that a module gives back
int mavis_av_valid(av_ctx *);
int mavis_send_answer(mavis_ctx *, av_ctx **);
// -1: an FTP or TACPLUS request without an attribute of its type gets RESULT ERROR
int mavis_av_refuse_incomplete(av_ctx *);
// last char ** of mavis_private_*(): a failed check puts an allocated message there; the caller logs it after the restore of its ids
// (syslog() can block), then frees it
// a descriptor of path: a directory of the effective uid that no other user can write to, else a negative value; creates a
// missing one (mode 0700)
int mavis_private_dir(char *, char *, char **);
// for the files "<2 characters>/<name>" (path) below directory descriptor at: the checks of mavis_private_dir() also for the
// subdirectory and the file; a missing one gives -1 without a message; messages show dir/path
// 0 if the subdirectory passes, create: make a missing one (mode 0700); -1 if the check fails, -2 after an error
int mavis_private_subdir(char *, char *, int, char *, int, char **);
// a descriptor of the file for reading; -1 if it is missing or a check fails, -2 after an error (for example EMFILE)
int mavis_private_file(char *, char *, int, char *, char **);
// 0 if the module can make a file in directory descriptor at; -1 with a message
int mavis_private_probe(char *, char *, int, char **);
// buf (len bytes) as the file path ("<2 characters>/<name>") below at: a new temporary file with a random name, then a
// rename; -1 with a message; no new temporary file in a subdirectory where the process could not remove one
int mavis_private_write(char *, char *, int, char *, char *, size_t, char **);
// 0 with a write lock (fcntl()) on byte key of the file "lock" below at; -1 with a message after an error or a wait of
// more than 1 s for another process. The file stays open in l for the next calls of the process. The system releases
// the lock when the process ends; with F_OFD_SETLK, when the last descriptor of the open file closes, so a child from
// fork() can keep it until its exec().
int mavis_private_lock(char *, char *, int, struct mavis_lock_file *, off_t, char **);
// the file "lock" below at open in l for this process, without a lock; -1 with a message
int mavis_private_lock_open(char *, char *, int, struct mavis_lock_file *, char **);
void mavis_private_unlock(struct mavis_lock_file *, off_t);
void mavis_private_lock_close(struct mavis_lock_file *);

int get_syslog_level(char *);
int get_syslog_facility(char *);

/* Attribute-value handling: */
av_ctx *av_new(void *, void *);
void av_setcb(av_ctx *, void *, void *);
void av_free(av_ctx *);
void av_free_private(av_ctx *);
char *av_get(av_ctx *, int);
void av_set(av_ctx *, int, char *);
void av_setf(av_ctx *, int, char *, ...)
    __attribute__((format(printf, 3, 4)));
void av_add(av_ctx * ac, int av_attribute, char *separator, char *format, ...)
    __attribute__((format(printf, 4, 5)));
/* The list codec of TACMEMBER, MEMBEROF, SSHKEY, SSHKEYHASH and SSHKEYID (manual: the external module):
 *   list   = [ value *( "," value ) ]   blanks (space, tab) around a value; a CR or LF anywhere is malformed
 *   value  = quoted | plain
 *   quoted = q *( '\' q | other ) q     q is '"' or '\''; a backslash before anything else stays
 *   plain  = 1*( not ',' ), not starting with a quote, without its trailing blanks; an empty one is malformed
 * av_add_quoted() writes '"' and the value with a backslash before each '"'. It refuses a CR, LF, NUL
 * and a value that ends with a backslash. */
int av_add_quoted(av_ctx *, int, char *, size_t);
/* A list built in one buffer, for many values: av_list_add() and av_list_add_quoted() append, av_list_set() sets the
 * attribute. */
struct av_list {
    char *buf;
    size_t len, size;
};
void av_list_add(struct av_list *, char *, size_t);
int av_list_add_quoted(struct av_list *, char *, size_t);
void av_list_set(av_ctx *, int, struct av_list *);
int av_list_next(char **, char **, int *);
int av_list_check(char *, int);
int av_lists_check(av_ctx *);
int av_list_attribute(int);
void av_list_append(av_ctx *, int, char *);
void av_list_refuse(av_ctx *, int, char *);
void av_refuse_answer(av_ctx *);
int av_answer_refused(av_ctx *);
void av_list_set_malformed(av_ctx *, int, char *);
int av_wire_to_array(av_ctx *, char *, size_t);
#define av_unset(A,B) av_set(A,B, NULL)
void av_clear(av_ctx *);
void av_dump(av_ctx *);
void av_move(av_ctx *, av_ctx *);
void av_merge(av_ctx *, av_ctx *);
void av_copy(av_ctx *, av_ctx *);
size_t av_array_to_char_len(av_ctx *);
int av_array_to_char(av_ctx *, char *, size_t, fd_set *);
int av_char_to_array(av_ctx *, char *, fd_set *);
int av_attribute_to_i(char *);
int av_attr_token_to_i(struct sym *);

char *av_addserial(av_ctx *);

#define MAX_INPUT_LINE_LEN 0xffff
#define INCLUDE_DEPTH_MAX 32

struct token_chain;

struct sym {
    char *filename;
    char buf[MAX_INPUT_LINE_LEN];	/* parse buffer */
    char *start;
    char *raw;
    int pos;			/* current place in buf */
    u_int line:29;		/* current line number for parsing */
    u_int flag_parse_pcre:1;
    u_int flag_prohibit_include:1;	/* no include and no "file =" form, for text from a backend */
    u_int flag_prohibit_envvar:1;	/* no ${VAR} in a string, for text from a backend */
    u_int quoted:1;
    u_int noescape:1;
    u_int nowarn:1;
    u_int line_fixed:1;		/* newlines do not count: the parser of a condition, see sym_normalize_cond_start() */
    char ch[4];			/* current parse character */
    char chlen;			/* current parse character length */
    enum token code;		/* parser output */
    char *in;			/* input buffer start */
    int len;			/* input buffer length */
    char *tin;			/* pointer to remaining input buffer */
    int tlen;			/* length of remaining input buffer */
    jmp_buf env;		/* jump target of parse errors: only the function that starts the parse sets it */
    int env_valid;
    int include_depth;		/* the include level of the file */
    u_int read_first:1;		/* an included file: its first token is not read yet */
    struct token_chain *token_chain;
    struct sym *next;
    struct sym *parent;		/* a parser for text that parent read: parse errors go to parent */
    size_t regex_budget;	/* for the POSIX regexes of a backend answer; 0: no limit */
    size_t regex_used;
    u_int secret:1;		/* buf is a secret value: parse errors do not show it */
    u_int secret_next:1;	/* the next token is a secret value */
    u_int lexing:1;		/* in getsym(): buf is a part of a token, maybe of a secret value */
    int secret_from;		/* offsets in "in" of the secret values of the last line that has one */
    int secret_to;		/* 0: none */
};

void parse_error(struct sym *, char *, ...)
    __attribute__((format(printf, 2, 3)));
/* reports as parse_error() does, and the parse goes on */
void parse_error_continue(struct sym *, char *, ...)
    __attribute__((format(printf, 2, 3)));
void parse_error_expect(struct sym *, ...);
// a parse error if sym (at "include" or "file") may not name a local file
void parse_check_local_file(struct sym *);
enum token parse_permission(struct sym *);
u_int parse_bool(struct sym *);
void parse(struct sym *, enum token);
void sym_get(struct sym *);
void sym_free_alias_cursors(struct sym *);
#define PKCS11_PREFIX "pkcs11:"
#define PKCS11_PREFIX_LEN (sizeof(PKCS11_PREFIX) - 1)
int text_has_pkcs11_uri(const char *);
void sym_secret(struct sym *);	/* the current token is a secret value */
void sym_get_secret(struct sym *);	/* sym_get(), the new token is a secret value */
void parse_secret(struct sym *, enum token);	/* parse() before a secret value; without sc, the token is the value */
int av_attribute_is_secret(int);
void cfg_read_config(char *, void (*)(struct sym *), char *);
enum token keycode(char *);
int parse_int(struct sym *);
u_int parse_uint(struct sym *);
int parse_seconds(struct sym *);
void sym_init(struct sym *);
// the regex case state that sym_get() changes: a parse of backend text restores it at the end, also after a parse error
struct regex_scope {
    unsigned long long match_case;
#ifdef WITH_PCRE2
    int pcre_flags;
#endif
    int posix_flags;
};
struct regex_scope regex_scope_save(void);
void regex_scope_restore(struct regex_scope *);
void report_cfg_error(int, int, char *, ...)
    __attribute__((format(printf, 3, 4)));
void parse_debug(struct sym *, u_int *);
int parse_comma(struct sym *);

void parse_userid(struct sym *, uid_t *, gid_t *);
void parse_groupid(struct sym *, gid_t *);
void parse_umask(struct sym *, mode_t *);

void parse_mavispath(struct sym *);
int parse_mavismodule(mavis_ctx **, struct io_context *, struct sym *);

struct common_data {
    struct io_context *io;
    char *progname;
    char *progpath;
    char *version;
    u_int version_only;
    u_int parse_only;
    u_int debug;
    u_int debug_redirected;
    int syslog_level;
    int syslog_facility;
    u_int syslog_dflt:1;
    u_int syslog_filter; // currently used by tac_plus-ng only
    unsigned long long regex_match_case;
#ifdef WITH_PCRE2
    int regex_pcre_flags;
#endif
    int regex_posix_flags;
    char *syslog_ident;
    char *proctitle;
    char *coredumpdir;
    char *gcorepath;
    char *debug_cmd;
    int debugtty;
    int debugstderr;
    pid_t pid;
    int users_min;
    int users_max;
    int users_cur;
    int users_max_total;
    int servers_min;
    int servers_max;
    int servers_cur;
    char *font_black;
    char *font_red;
    char *font_green;
    char *font_yellow;
    char *font_blue;
    char *font_magenta;
    char *font_cyan;
    char *font_white;
    char *font_plain;
    char *font_bold;
    char **argv;
    char **envp;
    struct pidfile *pidfile;
    int singleprocess;
    char *conffile;
    char *confdir;
    char *id;
    time_t cleanup_interval;
    int (*scm_send_msg)(int, struct scm_data *, int);
    int (*scm_recv_msg)(int, struct scm_data_accept *, size_t, int *);
    void (*scm_accept)(int, struct scm_data_accept *);
    void (*scm_udpdata)(int, struct scm_data_udp *);
};

extern struct common_data common_data;

#define case_CC_Tokens \
        case S_trace:\
        case S_debug:\
        case S_syslog:\
        case S_proctitle:\
        case S_coredump: parse_common(sym); continue

void init_common_data(void);
void parse_common(struct sym *);
void common_usage(void);

void mavis_script_parse(mavis_ctx *, mem_t *, struct sym *);
enum token mavis_script_eval(mavis_ctx *, av_ctx *, struct mavis_action *);
void mavis_script_drop(struct mavis_action **);

struct mavis_tm {
    struct mavis_tm *next;
    char *string;
    unsigned long long min;	/* minute, 0-59 */
    unsigned long hour;		/* hour, 0-23 */
    unsigned long mday;		/* day of month, 1-31 */
    unsigned long mon;		/* month, 0-11 */
    unsigned long wday;		/* day of week, 0-6, 0 is Sunday */
};

struct mavis_timespec {
    struct mavis_tm *tm;
    char *string;
    int matched;		/* 0 == no match */
    time_t valid_until;
    char name[1];
};

int eval_timespec(struct mavis_timespec *, char **);

int parse_cron(struct mavis_tm *, char *);
void parse_timespec(rb_tree_t *, struct sym *);
void parse_timespec_value(rb_tree_t *, struct sym *);
void parse_timespec_named(rb_tree_t *, struct sym *, char *);
struct mavis_timespec *find_timespec(rb_tree_t *, char *);
rb_tree_t *init_timespec(void);

char *escape_string(char *, size_t, char *, size_t *);
size_t ememcpy(char *, char *, size_t, size_t);
// copies n bytes; each byte that starts no valid UTF-8 character becomes \ooo; dest has room for 4 * n + 1 bytes
size_t escape_invalid_utf8(char *dest, char *src, size_t n);

int sym_normalize_cond_start(struct sym *, struct sym **);
void sym_child_free(struct sym *);
// the condition parsers recurse at most this many levels
#define COND_DEPTH_MAX 4096
// script blocks (and nets of tac_plus-ng) nest at most this many levels: their parsers recurse once per level
#define NEST_DEPTH_MAX 4096

#define REGEX_POSIX_SIZE_MAX 1000
#define REGEX_POSIX_BUDGET (4 * REGEX_POSIX_SIZE_MAX * REGEX_POSIX_SIZE_MAX)
void parse_regcomp(struct sym *, regex_t *, int);

struct mavis_cond_multi {
    int n;
    struct mavis_cond *e[8];
};

struct mavis_cond_single {
    enum token token;
    void *lhs;
    char *lhs_txt;
    enum token rhs_token;
    void *rhs;
    char *rhs_txt;
};

struct mavis_cond {
    enum token type;
    u_int line;
    union {
	struct mavis_cond_single s;
	struct mavis_cond_multi m;
    };
};

struct mavis_cond *mavis_cond_new(struct sym *, mem_t *, enum token);
struct mavis_cond *mavis_cond_add(struct mavis_cond *a, mem_t *, struct mavis_cond *);
struct mavis_action *mavis_action_new(struct sym *sym, mem_t *);

int cfg_open_and_read(char *, char **, int *);
int cfg_close(char *, char *, int);

int mavis_check_version(char *, char *);

void mavis_detach(void);

void mavis_module_parse_action(mavis_ctx *, struct sym *);

/* a "setenv" value of a module: "NAME=value" as the parser read it, the value as written (or NULL), and where */
struct mavis_setenv {
    char *parsed;
    char *raw;
    char *file;
    u_int line;
};
/* not_decrypted gets each setenv value that does not decrypt; key_set tells if a key applied */
void mavis_set_type6(char *(*fun)(const char *, const char *), void (*not_decrypted)(struct mavis_setenv *, int key_set), char *master_key);
void mavis_set_tacng(char *(*fun)(const char *, const char *), void (*not_decrypted)(struct mavis_setenv *, int key_set), char *master_key);
/* reads "<name> [=] <value>" after the "setenv" keyword into the list */
void mavis_setenv_parse(struct sym *sym, struct mavis_setenv **in, int *count);
void mavis_setenv_init(char ***env, struct mavis_setenv *in, int count);
void mavis_setenv_free(struct mavis_setenv *in, int count);

/* set by the external modules without "coredump directory": the back-end clears its dumpable flag */
#define MAVIS_NODUMP_ENV "MAVIS_NODUMP"

#define MAVIS_EXT_MAGIC_V1 0x4d610001
struct mavis_ext_hdr_v1 {
    uint32_t magic;
    uint32_t body_len;
    uint32_t result;
} __attribute__((__packed__));

#if defined(MAVIS_name) && defined(DEBUG)
#undef DebugIn
#undef DebugOut
#define DebugIn(A) Debug  ((A, "+ "MAVIS_name":%s\n", __func__))
#define DebugOut(A) Debug ((A, "- "MAVIS_name":%s\n", __func__))
#endif

#define CHAREOF (char)EOF

#endif				/* __MAVIS_H_ */

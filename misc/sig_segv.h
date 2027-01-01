/*
 * sig_segv.h (C)1999-2011 by Marc Huber <Marc.Huber@web.de>
 *
 * $Id: sig_segv.h,v 1.6 2011/07/10 14:16:59 marc Exp $
 *
 */

#ifndef __SIG_SEGV__
#define __SIG_SEGV__
void setup_sig_segv(char *, char *, char *);
int set_not_dumpable(void);
char **backend_env(char **, char *);
void child_exec_backend(char *, char **, char **, char *);
void backend_set_not_dumpable(void);
#endif				/* __SIG_SEGV__ */

#!/usr/bin/env perl
#
# mavis_tacplus_sms.pl
# (C)2001-2009 Marc Huber <Marc.Huber@web.de>
# All rights reserved.
#
# Sample SMS OTP backend for libmavis_external.so. Implements
# two-factor authentication with OTP notification via SMS.

# Test input: Phase 1: Retrieve challenge
# 0 TACPLUS
# 4 $USER
# 14 1.2.3.4
# 49 CHAL
# =
#
# Test input: Phase 2: Authenticate
# 0 TACPLUS
# 4 $USER
# 8 $PASS
# 14 1.2.3.4
# 49 AUTH
# =


use lib '/usr/local/lib/mavis/';

use strict;
use Mavis;
use Digest::MD5 qw(md5_hex);
use POSIX qw(strftime);
use Fcntl qw(:DEFAULT :flock :mode);
use IO::Handle;
use Time::HiRes qw(clock_gettime CLOCK_MONOTONIC);

# This is where OTP data is stored. Please use a safer location:
my $base = "/tmp/sms-otp/"; # FIXME
$base = $ENV{'SMS_OTP_DIR'} if exists $ENV{'SMS_OTP_DIR'};
# without the slash at the end: "dir/" follows a symbolic link
(my $dir = $base) =~ s{(?<=.)/+\z}{};

# The OT password will be valid for $otp_window seconds only:
my $otp_window = 120;

# The password is expected to be >= $otp_len characters, where the first
# $otp_len chars represent the OTP, and the remainder is the password (PIN)
# for a downstream module (PAM, for example).
#
# The downstream module may choose to omit the passwort check, if
# supported and configured accordingly.
my $otp_len = 6;

# After this number of wrong codes (at most 10: the record has one digit) the code is removed, and the next
# challenge sends a new code:
my $otp_tries = 3;

my $sendmail = "/usr/sbin/sendmail";
$sendmail = $ENV{'SENDMAIL'} if exists $ENV{'SENDMAIL'};

# The mail program must take all of the mail on its input and end within this number of seconds: meanwhile all requests wait for the code directory.
my $send_timeout = 10;

# Random bytes from the kernel. Perl's rand() is no source for one-time codes or salts:
# drand48() with a 32-bit seed, so a few outputs give away the next ones.
sub random_bytes($) {
	my $n = shift;
	open(my $fh, '<:raw', '/dev/urandom') or die "/dev/urandom: $!\n";
	my $got = read($fh, my $buf, $n);
	close($fh);
	die "/dev/urandom: short read\n" unless defined($got) && $got == $n;
	return $buf;
}

# In the names of the private files of this process
my $tag = unpack('H*', random_bytes(8));

sub sms_send($$$) {
	my ($user, $serial, $secret) = @_;
# FIXME: Send a SMS with serial and secret to the user's mobile number.
# FIXME: It's up to you and your SMS provider on how exactly this works.

# FIXME: return undef if mobile number not known

# FIXME: For testing, but possibly reusable:

	my $mail = <<EOT;
From: root\@localhost
To: root\@localhost
Subject: OTP for user $user

Serial: $serial
OTP: $secret
EOT
	# its output goes to stderr: stdout of the script is for MAVIS answers
	# exec: the pid is the one of the mail program, which the time limit ends
	my $pid = open(my $SM, "|exec >&2; exec $sendmail -t") or return undef;
	# set after the fork: the mail program keeps the SIGALRM and SIGPIPE actions of the parent
	local $SIG{ALRM} = sub { kill('KILL', $pid); };
	local $SIG{PIPE} = 'IGNORE';	# a mail program that ends before it reads all: EPIPE
	alarm($send_timeout);
	# no blocking write: a child of the mail program can keep the pipe after the end of the mail program
	my $done = 0;
	if (binmode($SM) && defined($SM->blocking(0))) {
		# monotonic, in fractions of a second: a change of the system time does not move the end
		my $end = clock_gettime(CLOCK_MONOTONIC) + $send_timeout;
		while ($done < length($mail) && (my $wait = $end - clock_gettime(CLOCK_MONOTONIC)) > 0) {
			vec(my $ready = '', fileno($SM), 1) = 1;
			next unless select(undef, $ready, undef, $wait) > 0;
			my $n = syswrite($SM, $mail, length($mail) - $done, $done);
			last unless defined($n) || $!{EAGAIN};
			$done += $n // 0;
		}
	}
	kill('KILL', $pid) if $done < length($mail);
	my $sent = close($SM) && $done == length($mail);
	alarm(0);

	$sent ? 1 : undef;	# undef: failure, defined: success
}

# Records "<key>" get their name only by rename() of a complete private file "<key>.<tag>".
# A check takes the record (rename() to its private name) before it compares the code.

# Make the code directory complete under a private name, then rename it (rename() does not replace a directory
# that has a file).
sub make_dir() {
	my $new = "$dir.$tag";
	my $keep;
	mkdir($new, 0700) && chmod(0700, $new)
		&& sysopen($keep, "$new/.keep", O_WRONLY | O_CREAT | O_EXCL, 0600) && chmod(0600, $keep)
		&& rename($new, $dir);
	unlink("$new/.keep");
	rmdir($new);
}

# The stat list of a directory of the back-end user with mode 0700 (setgid accepted), else the empty list
sub private_dir($) {
	my @st = stat($_[0]);
	return @st && $st[4] == $> && (S_IMODE($st[2]) & ~S_ISGID) == 0700 ? @st : ();
}

# The code directory, opened and locked until the handle closes; undef if missing, busy ($nowait) or refused
sub lock_dir($;$) {
	my ($make, $nowait) = @_;
	for (1 .. 3) {
		my $d;
		if (sysopen($d, $dir, O_RDONLY | O_DIRECTORY | O_NOFOLLOW)) {
			# checked before the wait too: another user can lock a directory that the script refuses
			private_dir($d) or last;
			unless (flock($d, LOCK_EX | ($nowait ? LOCK_NB : 0))) {
				return undef if $nowait && $!{EWOULDBLOCK};
				last;
			}
			my @locked = private_dir($d) or last;
			my @named = lstat($dir);
			# else the name has another directory now: lock that one
			return $d if @named && $named[0] == $locked[0] && $named[1] == $locked[1];
		} elsif ($!{ENOENT}) {
			return undef unless $make;
			make_dir();
		} else {
			last;
		}
	}
	print STDERR "mavis_tacplus_sms.pl: $dir is not a directory of uid $> with mode 0700\n";
	return undef;
}

# (serial, hash, expires, wrong) of a complete record file, else the empty list
sub read_record($) {
	open(my $F, '<:raw', $_[0]) or return;	# :raw: sysread() fails on a :utf8 handle (PERL_UNICODE)
	defined(sysread($F, my $text, 256)) or return;
	return $text =~ /\Aserial=(\d{1,20})\nhash=([0-9a-f]{32})\nexpires=(\d{1,20})\nwrong=(\d)\n\z/;
}

# A complete record in a private file: its name, or undef (a private file can stay; cleanup removes it)
sub write_record($$$$$) {
	my ($key, $serial, $hash, $expires, $wrong) = @_;
	my $new = "$dir/$key.$tag";
	my $text = "serial=$serial\nhash=$hash\nexpires=$expires\nwrong=$wrong\n";
	# over the file size limit a write fails and does not end the script
	local $SIG{XFSZ} = 'IGNORE';
	unlink($new);
	my $F;
	return $new if sysopen($F, $new, O_WRONLY | O_CREAT | O_EXCL, 0600)
		&& binmode($F)	# syswrite() fails on a :utf8 handle (PERL_UNICODE)
		&& chmod(0600, $F)	# also with umask 0777 or a default ACL that takes the write bit
		&& (syswrite($F, $text) // -1) == length($text)
		&& $F->sync	# the record is on the disk before it gets its name
		&& close($F);
	unlink($new);
	return undef;
}

# Give the record of a private file the name of the key. False: the key does not have it.
sub publish($$) {
	my ($new, $key) = @_;
	return 1 if rename($new, "$dir/$key");
	unlink($new);
	return 0;
}

# Take the record of the key out of the directory and return it. From the rename() on, no request finds the code.
# The empty list: no record, or an error; the code must not be compared.
sub take_record($$) {
	my ($d, $key) = @_;
	my $mine = "$dir/$key.$tag";
	unless (rename("$dir/$key", $mine)) {
		unlink("$dir/$key");	# the code is not compared, and it is dead if unlink works
		return;
	}
	my $kept = $d->sync;	# the rename() stays after a crash of the system
	my @record = read_record($mine);
	unlink($mine);
	return $kept ? @record : ();
}

my $cleanup_count = 0;

sub cleanup () {
	my $d = lock_dir(0, 1) or return;	# a busy directory is cleaned up the next time
	opendir(my $DIR, $dir) or return;
	my $now = time;
	foreach my $name (readdir($DIR)) {
		next unless $name =~ /\A[0-9a-f]{64}(?:\.[0-9a-f]{16})?\z/;	# \z: no newline at the end
		my $file = "$dir/$name";
		my @st = lstat($file);
		next unless @st && S_ISREG($st[2]);
		my (undef, undef, $expires) = read_record($file);
		# a file that is no complete record, as a private file left behind, expires with its age
		unlink($file) if ($expires // $st[9] + $otp_window) < $now;
	}
}

sub get_otp_serial($$) {
	my ($user, $remote_ip) = @_;
	my $d = lock_dir(1) or return undef;
	my $key = md5_hex($user) . md5_hex($remote_ip);
	my ($serial, undef, $expires, $wrong) = read_record("$dir/$key");
	return $serial if defined($serial) && $expires >= time && $wrong < $otp_tries;

	$serial = strftime "%Y%m%d%H%M%S", localtime;
	my $secret = "";
	while (length($secret) < $otp_len) {
		foreach my $byte (unpack('C*', random_bytes(16))) {
			# 250 = 25 * 10: no digit more likely than another
			$secret .= $byte % 10 if $byte < 250 && length($secret) < $otp_len;
		}
	}

	# the record is written before the mail and gets its name after it; the lock is held until then, so a second
	# challenge waits and shows the same serial
	my $new = write_record($key, $serial, md5_hex($secret), time + $otp_window, 0) or return undef;
	unless (sms_send($user, $serial, $secret)) {
		unlink($new);
		return undef;
	}
	return publish($new, $key) ? $serial : undef;
}

sub sms_challenge($$){
	my $serial = get_otp_serial($_[0], $_[1]);
	return defined($serial) ? "SMS serial is $serial" : undef;
}

# 0: the code is right, and it is used up
sub sms_verify($$$){
	my ($user, $pin, $remote_ip) = @_;
	return 1 unless defined($pin);
	my $d = lock_dir(0) or return 1;
	my $key = md5_hex($user) . md5_hex($remote_ip);
	# a code is good for one login and for $otp_tries wrong codes: the check takes it before the comparison
	my ($serial, $hash, $expires, $wrong) = take_record($d, $key) or return 1;
	return 1 if $expires < time || $wrong >= $otp_tries;
	return 0 if md5_hex($pin) eq $hash;
	if ($wrong + 1 < $otp_tries) {
		my $new = write_record($key, $serial, $hash, $expires, $wrong + 1);
		publish($new, $key) if $new;	# else the code is dead
	}
	return 1;
}

$| = 1;
# requests, answers and messages are bytes, also when PERL_UNICODE gives the standard handles the :utf8 layer
binmode(STDIN);
binmode(STDOUT);
binmode(STDERR);

my ($in);

$/ = "\n=\n";

while ($in = <>) {
	my ($a, @V, $result);

	@V = ();
	$result = MAVIS_DEFERRED;

	chomp $in;

	foreach $a (split (/\n/, $in)) {
		next unless $a =~ /^(\d+) (.*)$/;
		$V[$1] = $2;
	}
	if (defined $V[AV_A_TYPE] && $V[AV_A_TYPE] ne AV_V_TYPE_TACPLUS) {
		$result = MAVIS_DOWN;
	}
	elsif (!defined $V[AV_A_USER]){
		$V[AV_A_USER_RESPONSE] = "User not set.";
		$V[AV_A_RESULT] = AV_V_RESULT_FAIL;
		$result = MAVIS_FINAL;
	}
	elsif ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_INFO){
		# this module does not answer INFO: the next module, if any, does; the result stays
		$result = MAVIS_DOWN;
	}
	elsif ($V[AV_A_USER] !~ /[-0-9a-z_]+/i && $V[AV_A_TACTYPE] eq AV_V_TACTYPE_AUTH){
		# the password still has the PIN: no other module may check it
		$V[AV_A_USER_RESPONSE] = "User name not valid.";
		$V[AV_A_RESULT] = AV_V_RESULT_FAIL;
		$result = MAVIS_FINAL;
	}
	elsif ($V[AV_A_USER] !~ /[-0-9a-z_]+/i){
		# a user name that this module cannot look up: the next module, if any, decides
		$V[AV_A_RESULT] = AV_V_RESULT_NOTFOUND;
		$result = MAVIS_DOWN;
	}
	elsif ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_AUTH &&
		!defined $V[AV_A_PASSWORD]){
		$V[AV_A_USER_RESPONSE] = "Password not set.";
		$V[AV_A_RESULT] = AV_V_RESULT_FAIL;
		$result = MAVIS_FINAL;
	}
	else {
		my $name = $V[AV_A_USER];

		if ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_AUTH) {
			$V[AV_A_PASSWORD] =~ /^(\d{$otp_len})(.*)$/;

			my ($pin, $secret);
			$pin = $1;
			$secret = $2;
			if (!defined($pin) || sms_verify($name, $pin, $V[AV_A_IPADDR])) {
				$V[AV_A_USER_RESPONSE] = "Permission denied.";
				$V[AV_A_RESULT] = AV_V_RESULT_FAIL;
				$result = MAVIS_FINAL;
		    } else {
				$V[AV_A_RESULT] = AV_V_RESULT_OK;
				# a one-time password must not get into the cache of the daemon
				$V[AV_A_PASSWORD_ONESHOT] = "1";
				$V[AV_A_PASSWORD] = $secret;
				$result = MAVIS_DOWN;
		    }
		} elsif ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_CHAL){
			$V[AV_A_CHALLENGE] = sms_challenge($name, $V[AV_A_IPADDR]);
			if (defined $V[AV_A_CHALLENGE]) {
				$V[AV_A_RESULT] = AV_V_RESULT_OK;
			} else {
				$V[AV_A_USER_RESPONSE] = "Permission denied.";
				$V[AV_A_RESULT] = AV_V_RESULT_FAIL;
			}
			$result = MAVIS_FINAL;
		} else {
		    $V[AV_A_USER_RESPONSE] = "Not implemented.";
			$V[AV_A_RESULT] = AV_V_RESULT_FAIL;
			$result = MAVIS_FINAL;
		}
	}

	my ($out) = "";
	for (my $i = 0; $i <= $#V; $i++) {
		$out .= sprintf ("%d %s\n", $i, $V[$i]) if defined $V[$i];
	}
	$out .= sprintf ("=%d\n", $result);
	print $out;

	$cleanup_count++;
	cleanup() unless $cleanup_count & 0x7F;
}

cleanup();

# vim: ts=4

#!/usr/bin/env perl
# $Id$
#
# mavis_tacplus-ng-demo-database.pl
# (C)2001-2024 Marc Huber <Marc.Huber@web.de>
# All rights reserved.
#
# Skeleton code for implementing a database backend.
# Suitable for tac_plus-ng only.
#
# Sample configuration (tac_plus-ng/sample/tac_plus-ng-demo-database.cfg):
=pod
#!/usr/bin/env -S /usr/local/bin/tactrace.pl --user demo --conf
#
# Sample config file for tac_plus-ng database backend

id = spawnd {
	background = no
	listen { port = 4949 aaa.protocol = tacacs.tcp }
	listen { port = 1812 protocol = udp aaa.protocol = radius.udp }
}

id = tac_plus-ng {
	include "$CONFDIR/radius-dict.cfg"
	mavis module = external {
		exec = ../../mavis/perl/mavis_tacplus-ng-demo-database.pl
	}
	user backend = mavis
	login backend = mavis
	pap password = login
	host world {
		address = 0.0.0.0/0
		mavis backend = yes
	}
}
=cut

use lib '/usr/local/lib/mavis/';

use strict;
use Mavis;

$| = 1;

my $in;

$/ = "\n=\n";

my @V;

while ($in = <>) {
	my ($a, $result);

	@V = ();
	$result = MAVIS_DEFERRED;

	chomp $in;

	foreach $a (split (/\n/, $in)) {
		next unless $a =~ /^(\d+) (.*)$/;
		$V[$1] = $2;
	}

	if (defined $V[AV_A_TYPE] && $V[AV_A_TYPE] ne AV_V_TYPE_TACPLUS) {
		$result = MAVIS_DOWN;
		goto bye;
	}
	# this demo checks AUTH and CHPW and answers INFO, HOST, MAB and DACL: the next module, if any, decides the
	# others; the result stays
	unless (grep { $_ eq ($V[AV_A_TACTYPE] // "") }
		(AV_V_TACTYPE_AUTH, AV_V_TACTYPE_CHPW, AV_V_TACTYPE_INFO, AV_V_TACTYPE_HOST, AV_V_TACTYPE_MAB, AV_V_TACTYPE_DACL)) {
		$result = MAVIS_DOWN;
		goto bye;
	}
	if (!defined $V[AV_A_USER]){
		$V[AV_A_USER_RESPONSE] = "User not set.";
		goto fail;
	}
	if ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_HOST) {
		# return a profile based on device IP address, realm, cert data
# XXX Add your host lookup code here.
		$V[AV_A_TACPROFILE] = <<EOT
{
	key = demo
	radius.key = demo
	tag = cust001,cust-ro # the "profile" rules from the user definition might use this
	welcome banner = "Hi! :-)"
	mavis backend = yes
}
EOT
		;
		$V[AV_A_RESULT] = AV_V_RESULT_OK;
		$result = MAVIS_FINAL;
		goto bye;
	}
	if ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_MAB) {
		# return a VLAN assignment
# XXX Add your MAB lookup code here.
		$V[AV_A_TACPROFILE] = <<EOT
{
	tag = cust001,ro # this will be evaluated in the profile, the endpoint is just handled like a user

	profile {
		script {
			#if (device.tag != user.tag)
			#	deny
			set radius[Tunnel-Type] = VLAN
			set radius[Tunnel-Medium-Type] = IEEE-802
			set radius[Tunnel-Private-Group-ID] = "1234"
			permit
		}
	}
}
EOT
		;
		$V[AV_A_RESULT] = AV_V_RESULT_OK;
		$result = MAVIS_FINAL;
		goto bye;
	}
	if ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_DACL) {
		# return a downloadble acl
# XXX Add your DACL lookup code here.
		$V[AV_A_TACPROFILE] = <<EOT
{
	#prefix = "ip:inacl" # the default, actually
	#version = 423 # internal version number from database
	data = "
		permit ip host 1.2.3.4 host 4.5.6.7
		permit tcp any any eq 443
		deny ip any any
	"
}
EOT
		;
		$V[AV_A_RESULT] = AV_V_RESULT_OK;
		$result = MAVIS_FINAL;
		goto bye;
	}
	# return a profile based on user name and realm
# XXX Add your user lookup code here.
	$V[AV_A_TACPROFILE] = <<EOT
{
	# This demo uses a profile defined in user context. Other possibilities
	# include refering to an existing profile or using a rule set.
	#
	# Do NOT put comments here in real live, it's just wasting CPU.

	tag = cust001,ro # this will be evaluated in the profile, see below

	profile {
		script {
			if (device.tag != user.tag)
				deny
			if (aaa.protocol == tacacs) {
				if (service == shell) {
					if (cmd == "") {
						set priv-lvl = 15
						permit
					}
					if (user.tag == ro) {
						if (cmd =~ /^show /) permit
						if (cmd =~ /^ping /) permit
						if (cmd =~ /^traceroute /) permit
						deny
					}
					if (user.tag == rw)
						permit
				}
				deny
			}
			if (aaa.protocol == radius) {
				set radius[Cisco:Cisco-AVPair] = "shell:priv-lvl=15"
				set radius[Cisco:Cisco-AVPair] = "ACS:CiscoSecure-Defined-ACL=\${dacl:demoacl}"
				permit
			}
			deny
		}
	}
}
EOT
	;
	if ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_INFO) {
		$V[AV_A_RESULT] = AV_V_RESULT_OK;
		$result = MAVIS_FINAL;
		goto bye;
	}
	if ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_AUTH || $V[AV_A_TACTYPE] eq AV_V_TACTYPE_CHPW) {
		if (!defined $V[AV_A_PASSWORD]){
			$V[AV_A_USER_RESPONSE] = "Password not set.";
			goto fail;
		}
# XXX Add your password verification code here.
		if ($V[AV_A_PASSWORD] ne "demo") {
			$V[AV_A_USER_RESPONSE] = "Permission denied.";
			goto fail;
		}
		if ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_AUTH) {
			$V[AV_A_RESULT] = AV_V_RESULT_OK;
			$result = MAVIS_FINAL;
			goto bye;
		}
		if ($V[AV_A_TACTYPE] eq AV_V_TACTYPE_CHPW) {
			if (!defined $V[AV_A_PASSWORD_NEW]){
				$V[AV_A_USER_RESPONSE] = "New password not set.";
				goto fail;
			}
# XXX Add your password change code here. This demo has a fixed password, so it refuses the change.
			$V[AV_A_USER_RESPONSE] = "Password change is not supported.";
			goto fail;
		}
	}

fail:
	$V[AV_A_TACPROFILE] = undef;
	$V[AV_A_RESULT] = AV_V_RESULT_FAIL;
	$result = MAVIS_FINAL;
	goto bye;

fatal:
	$V[AV_A_TACPROFILE] = undef;
	$result = MAVIS_FINAL;
	$V[AV_A_RESULT] = AV_V_RESULT_ERROR;

bye:
	my ($out) = "";
	for (my $i = 0; $i <= $#V; $i++) {
		if (defined $V[$i]) {
			$V[$i] =~ tr/\n/\r/;
			$V[$i] =~ s/\0//g;
			$out .= sprintf ("%d %s\n", $i, $V[$i]);
		}
	}
	$out .= sprintf ("=%d\n", $result);
	print $out;
}

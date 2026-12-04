#!/usr/bin/env bash
# Install the built RPMs in a clean Oracle Linux 9 and verify the package
# payload, dependencies, and runtime behavior.
#
# Usage:
#   packaging/nfpm/verify-rpms.sh <dist-dir>
set -euo pipefail

dist=${1:?usage: verify-rpms.sh <dist-dir>}
dist=$(cd -- "$dist" && pwd)

shopt -s nullglob
rpms=("$dist"/*.rpm)
shopt -u nullglob
if (( ${#rpms[@]} != 2 )); then
    printf 'expected 2 RPMs in %s, found %d\n' "$dist" "${#rpms[@]}" >&2
    exit 1
fi

dnf install -y -q "${rpms[@]}"

rpm -q udt-tac_plus-ng udt-mavis
rpm -V udt-tac_plus-ng udt-mavis

tacfiles=$(rpm -ql udt-tac_plus-ng)
mavisfiles=$(rpm -ql udt-mavis)

for f in \
    /usr/local/bin/tac_plus-ng \
    /usr/lib/systemd/system/tac_plus_ng.service \
    /usr/share/doc/udt-tac_plus-ng/tac_plus-ng.cfg.example \
    /usr/share/licenses/udt-tac_plus-ng/LICENSE \
    /etc/tacacs; do
    grep -qxF "$f" <<<"$tacfiles" || { printf 'missing from udt-tac_plus-ng: %s\n' "$f" >&2; exit 1; }
done

for f in \
    /usr/local/bin/pammavis \
    /usr/local/bin/pammavis-mt \
    /usr/local/bin/ldapmavis-mt \
    /usr/lib64/udt-tac_plus-ng/libmavis.so \
    /usr/lib64/udt-tac_plus-ng/libmavis.so.0 \
    /usr/lib64/udt-tac_plus-ng/mavis/libmavis_pam.so \
    /usr/share/licenses/udt-mavis/LICENSE; do
    grep -qxF "$f" <<<"$mavisfiles" || { printf 'missing from udt-mavis: %s\n' "$f" >&2; exit 1; }
done
grep -qE '^/usr/lib64/udt-tac_plus-ng/libmavis\.so\.0\.[0-9]+$' <<<"$mavisfiles" \
    || { echo 'udt-mavis has no versioned libmavis library' >&2; exit 1; }

# The live config is administrator-managed and must not be in the payload.
if grep -qxF '/etc/tacacs/tac_plus-ng.cfg' <<<"$tacfiles"; then
    echo 'udt-tac_plus-ng unexpectedly packages /etc/tacacs/tac_plus-ng.cfg' >&2
    exit 1
fi

rpm -q --provides udt-mavis | grep -qF 'libmavis.so.0()(64bit)' \
    || { echo 'udt-mavis does not provide libmavis.so.0()(64bit)' >&2; exit 1; }
rpm -qR udt-tac_plus-ng | grep -qF 'libmavis.so.0()(64bit)' \
    || { echo 'udt-tac_plus-ng does not require libmavis.so.0()(64bit)' >&2; exit 1; }
rpm -qR udt-tac_plus-ng | grep -qF 'udt-mavis = ' \
    || { echo 'udt-tac_plus-ng does not require a matching udt-mavis' >&2; exit 1; }

for bin in /usr/local/bin/tac_plus-ng /usr/local/bin/pammavis /usr/local/bin/pammavis-mt /usr/local/bin/ldapmavis-mt; do
    if ldd "$bin" | grep -q 'not found'; then
        printf 'unresolved shared library for %s:\n' "$bin" >&2
        ldd "$bin" >&2
        exit 1
    fi
done

timeout --kill-after=2s 15s /usr/local/bin/tac_plus-ng -P -D \
    /usr/share/doc/udt-tac_plus-ng/tac_plus-ng.cfg.example </dev/null

echo 'package verification passed'

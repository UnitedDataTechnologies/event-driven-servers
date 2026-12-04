#!/usr/bin/env bash
# Build the UDT tac_plus-ng RPMs with nfpm.
#
# Run this inside Oracle Linux 9 (the package targets el9, so the binaries
# must be linked against OL9's glibc). In CI it runs in an oraclelinux:9
# container on an Ubuntu runner.
#
# Usage:
#   packaging/nfpm/build.sh [--install-deps]
#
# Environment:
#   VERSION       RPM version (default: UTC build timestamp YYYY.MM.DD.HH)
#   RELEASE       RPM release, positive integer (default: 1)
#   ARCH          package architecture (default: uname -m)
#   OUT           output directory (default: <repo>/dist)
#   COMMIT        commit hash for build-info.txt (default: git rev-parse HEAD)
#   NFPM_VERSION  nfpm release to download when nfpm is not on PATH (default: 2.49.0)
#
# The source is exported from the checked-out commit with `git archive HEAD`,
# so uncommitted changes are not packaged.
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd -- "$here/../.." && pwd)

install_deps=0
src_repo=
while (( $# )); do
    case "$1" in
        --install-deps) install_deps=1; shift ;;
        --src)
            src_repo=${2:?--src needs a directory}
            shift 2
            ;;
        --src=*)
            src_repo=${1#--src=}
            shift
            ;;
        -h|--help)
            sed -n '2,23p' "$0"
            exit 0
            ;;
        *)
            printf 'unknown argument: %s\n' "$1" >&2
            exit 2
            ;;
    esac
done
src_repo=${src_repo:-$repo}
src_repo=$(cd -- "$src_repo" && pwd)

if (( install_deps )); then
    dnf install -y -q dnf-plugins-core
    dnf config-manager --enable ol9_codeready_builder >/dev/null
    dnf install -y -q \
        binutils gcc make perl pkgconf-pkg-config \
        openssl-devel pcre2-devel libxcrypt-devel c-ares-devel \
        pam-devel openldap-devel systemd-rpm-macros \
        git tar gzip curl >/dev/null
fi

version=${VERSION:-$(date -u +%Y.%m.%d.%H)}
release=${RELEASE:-1}
arch=${ARCH:-$(uname -m)}
out=${OUT:-$repo/dist}
nfpm_version=${NFPM_VERSION:-2.49.0}

if [[ ! $version =~ ^[0-9][0-9A-Za-z._]*$ ]]; then
    printf 'RPM version must start with a digit and contain only digits, letters, dots, and underscores; got %q\n' "$version" >&2
    exit 2
fi
if [[ ! $release =~ ^[1-9][0-9]*$ ]]; then
    printf 'RPM release must be a positive integer; got %q\n' "$release" >&2
    exit 2
fi

case "$arch" in
    x86_64)
        nfpm_arch=x86_64
        nfpm_sha256=2afaa5ffb5e3493402e31e7c67a5a1fb42133e3f66fc315ca0051934125561c7
        ;;
    aarch64)
        nfpm_arch=arm64
        nfpm_sha256=d4eee71839e92c68cbd3b101640bad32d2856fc551acae0635be9118e48c9d9c
        ;;
    *)
        printf 'unsupported architecture: %s\n' "$arch" >&2
        exit 2
        ;;
esac

export VERSION="$version" RELEASE="$release" ARCH="$arch"

mkdir -p "$out"
out=$(cd -- "$out" && pwd)
export STAGE="$out/stage"

# ---- source export ---------------------------------------------------------

rm -rf "$out/src" "$STAGE"
mkdir -p "$out/src"

git_cmd=(git -c safe.directory='*' -C "$src_repo")
if "${git_cmd[@]}" rev-parse --git-dir >/dev/null 2>&1; then
    commit=${COMMIT:-$("${git_cmd[@]}" rev-parse HEAD)}
    "${git_cmd[@]}" archive --format=tar.gz \
        --prefix="udt-tac_plus-ng-$version/" HEAD \
        > "$out/udt-tac_plus-ng-$version.tar.gz"
    "${git_cmd[@]}" archive --format=tar HEAD | tar -x -C "$out/src"
else
    commit=${COMMIT:-unknown}
    tar -C "$src_repo" --exclude=.git --exclude=build --exclude=dist --exclude=temp --exclude=.hermes -cf - . \
        | tar -x -C "$out/src"
    tar -C "$out/src" --transform "s,^\./,udt-tac_plus-ng-$version/," -czf "$out/udt-tac_plus-ng-$version.tar.gz" .
fi

if [[ -z ${SOURCE_DATE_EPOCH:-} ]]; then
    if [[ $commit != unknown ]] && "${git_cmd[@]}" cat-file -e "$commit" 2>/dev/null; then
        SOURCE_DATE_EPOCH=$("${git_cmd[@]}" show -s --format=%ct "$commit")
        export SOURCE_DATE_EPOCH
    fi
fi

# ---- nfpm ------------------------------------------------------------------

if command -v nfpm >/dev/null 2>&1; then
    nfpm=$(command -v nfpm)
else
    mkdir -p "$out/tools"
    curl -fsSL --retry 3 -o "$out/tools/nfpm.tar.gz" \
        "https://github.com/goreleaser/nfpm/releases/download/v${nfpm_version}/nfpm_${nfpm_version}_Linux_${nfpm_arch}.tar.gz"
    printf '%s  %s\n' "$nfpm_sha256" "$out/tools/nfpm.tar.gz" | sha256sum -c - >/dev/null
    tar -xzf "$out/tools/nfpm.tar.gz" -C "$out/tools" nfpm
    nfpm="$out/tools/nfpm"
fi

# ---- build -----------------------------------------------------------------

cd "$out/src"

# The upstream Makefile does not set a SONAME on the versioned MAVIS library.
# Give it libmavis.so.0 so the daemon and helpers depend on the versioned name.
sed -i '/^\$(MAVIS_LIB)\.\$(LIBVER_MAJOR)\.\$(LIBVER_MINOR):/{n;s/\$(LD_SHARED) -o/$(LD_SHARED) -Wl,-soname,$(MAVIS_LIB).$(LIBVER_MAJOR) -o/;}' mavis/Makefile.obj

./configure --with-cc=gcc --prefix=/usr \
    --sbindir=/usr/local/bin --etcdir=/etc \
    --libarchdir=/usr/lib64/udt-tac_plus-ng --without-doc \
    --without-curl --without-sctp --without-radcli --without-freeradius \
    --without-freeradius_client --without-execinfo --without-zlib tac_plus-ng

# Keep the runtime search path for the private MAVIS library only.
sed -E -i 's@ -Wl,-rpath,/usr/lib64/udt-tac_plus-ng @ @g; s@(^|[ =])-Wl,-rpath,[^ ]+ ?@\1@g; /^LIB_MAVIS=/s@$@ -Wl,--enable-new-dtags,-rpath,/usr/lib64/udt-tac_plus-ng@' build/Makefile.inc.*

make

# ---- stage -----------------------------------------------------------------

shopt -s nullglob
fakeroots=(build/*/fakeroot)
shopt -u nullglob
if (( ${#fakeroots[@]} != 1 )) || [[ ! -d ${fakeroots[0]} ]]; then
    printf 'expected exactly one build/*/fakeroot directory, found %d\n' "${#fakeroots[@]}" >&2
    exit 1
fi
fakeroot=${fakeroots[0]}

install -Dpm 0755 "$fakeroot/usr/local/bin/tac_plus-ng" "$STAGE/usr/local/bin/tac_plus-ng"
for helper in pammavis pammavis-mt ldapmavis-mt; do
    install -Dpm 0755 "$fakeroot/usr/local/bin/$helper" "$STAGE/usr/local/bin/$helper"
done

install -d -m 0755 "$STAGE/usr/lib64/udt-tac_plus-ng/mavis"
cp -a "$fakeroot"/usr/lib64/udt-tac_plus-ng/libmavis.so* "$STAGE/usr/lib64/udt-tac_plus-ng/"
cp -a "$fakeroot"/usr/lib64/udt-tac_plus-ng/mavis/libmavis_*.so "$STAGE/usr/lib64/udt-tac_plus-ng/mavis/"

install -d -m 0755 "$STAGE/etc/tacacs"
install -Dpm 0644 "$here/tac_plus_ng.service" "$STAGE/usr/lib/systemd/system/tac_plus_ng.service"

install -d -m 0755 "$STAGE/usr/share/doc/udt-tac_plus-ng" "$STAGE/usr/share/licenses/udt-tac_plus-ng"
install -pm 0644 tac_plus-ng/sample/tac_plus-ng-simple.cfg \
    "$STAGE/usr/share/doc/udt-tac_plus-ng/tac_plus-ng.cfg.example"
if [[ -f tac_plus-ng/sample/tac_plus-ng-eap-ttls.cfg ]]; then
    install -pm 0644 tac_plus-ng/sample/tac_plus-ng-eap-ttls.cfg \
        "$STAGE/usr/share/doc/udt-tac_plus-ng/tac_plus-ng-eap-ttls.cfg.example"
fi
install -pm 0644 LICENSE "$STAGE/usr/share/licenses/udt-tac_plus-ng/LICENSE"
install -Dpm 0644 LICENSE "$STAGE/usr/share/licenses/udt-mavis/LICENSE"

# ---- verify the staged tree ------------------------------------------------

readelf -d "$STAGE/usr/lib64/udt-tac_plus-ng/libmavis.so.0" \
    | grep -F 'Library soname: [libmavis.so.0]' >/dev/null
readelf -d "$STAGE/usr/local/bin/tac_plus-ng" \
    | grep -F 'Shared library: [libmavis.so.0]' >/dev/null

stage_ldpath="$STAGE/usr/lib64/udt-tac_plus-ng"
for bin in tac_plus-ng pammavis pammavis-mt ldapmavis-mt; do
    if env LD_LIBRARY_PATH="$stage_ldpath" ldd "$STAGE/usr/local/bin/$bin" | grep -q 'not found'; then
        printf 'unresolved shared library for %s:\n' "$bin" >&2
        env LD_LIBRARY_PATH="$stage_ldpath" ldd "$STAGE/usr/local/bin/$bin" >&2
        exit 1
    fi
done

timeout --kill-after=2s 15s env LD_LIBRARY_PATH="$stage_ldpath" \
    "$STAGE/usr/local/bin/tac_plus-ng" -P -D \
    "$out/src/tac_plus-ng/sample/tac_plus-ng-simple.cfg" </dev/null

# ---- packages --------------------------------------------------------------

rpmarch=$arch
tacrpm="$out/udt-tac_plus-ng-$version-$release.el9.$rpmarch.rpm"
mavisrpm="$out/udt-mavis-$version-$release.el9.$rpmarch.rpm"

rm -f "$tacrpm" "$mavisrpm"
# nfpm resolves relative contents.src paths from the working directory, so run
# it from the staged tree.
(cd "$STAGE" && "$nfpm" package --config "$here/nfpm-tac_plus-ng.yaml" --packager rpm --target "$tacrpm")
(cd "$STAGE" && "$nfpm" package --config "$here/nfpm-mavis.yaml" --packager rpm --target "$mavisrpm")

# ---- verify the packages ---------------------------------------------------

tacfiles=$(rpm -qpl "$tacrpm")
mavisfiles=$(rpm -qpl "$mavisrpm")

for f in \
    /usr/local/bin/tac_plus-ng \
    /usr/lib/systemd/system/tac_plus_ng.service \
    /usr/share/doc/udt-tac_plus-ng/tac_plus-ng.cfg.example \
    /usr/share/licenses/udt-tac_plus-ng/LICENSE \
    /etc/tacacs; do
    grep -qxF "$f" <<<"$tacfiles" || { printf 'missing from %s: %s\n' "$tacrpm" "$f" >&2; exit 1; }
done
if grep -qxF '/etc/tacacs/tac_plus-ng.cfg' <<<"$tacfiles"; then
    printf '%s unexpectedly packages the live config /etc/tacacs/tac_plus-ng.cfg\n' "$tacrpm" >&2
    exit 1
fi

for f in \
    /usr/local/bin/pammavis \
    /usr/local/bin/pammavis-mt \
    /usr/local/bin/ldapmavis-mt \
    /usr/lib64/udt-tac_plus-ng/libmavis.so \
    /usr/lib64/udt-tac_plus-ng/libmavis.so.0 \
    /usr/lib64/udt-tac_plus-ng/mavis/libmavis_pam.so \
    /usr/share/licenses/udt-mavis/LICENSE; do
    grep -qxF "$f" <<<"$mavisfiles" || { printf 'missing from %s: %s\n' "$mavisrpm" "$f" >&2; exit 1; }
done
grep -qE '^/usr/lib64/udt-tac_plus-ng/libmavis\.so\.0\.[0-9]+$' <<<"$mavisfiles" \
    || { printf '%s has no versioned libmavis library\n' "$mavisrpm" >&2; exit 1; }

rpm -qp --provides "$mavisrpm" | grep -qF 'libmavis.so.0()(64bit)' \
    || { printf '%s does not provide libmavis.so.0()(64bit)\n' "$mavisrpm" >&2; exit 1; }
rpm -qpR "$tacrpm" | grep -qF 'libmavis.so.0()(64bit)' \
    || { printf '%s does not require libmavis.so.0()(64bit)\n' "$tacrpm" >&2; exit 1; }
rpm -qpR "$tacrpm" | grep -qF "udt-mavis = $version-$release.el9" \
    || { printf '%s does not require udt-mavis = %s-%s.el9\n' "$tacrpm" "$version" "$release" >&2; exit 1; }

# ---- artifacts -------------------------------------------------------------

(cd "$out" && sha256sum ./*.rpm ./*.tar.gz > SHA256SUMS)

{
    printf 'label=udt-tac_plus-ng-%s\n' "$version"
    printf 'version=%s\n' "$version"
    printf 'release=%s.el9\n' "$release"
    printf 'arch=%s\n' "$arch"
    printf 'commit=%s\n' "$commit"
    printf 'ref=%s\n' "${REF:-${GITHUB_REF:-unknown}}"
    printf 'source_date_epoch=%s\n' "${SOURCE_DATE_EPOCH:-unknown}"
    printf 'nfpm=%s\n' "$("$nfpm" --version | sed -n 's/^GitVersion:[[:space:]]*//p')"
} > "$out/build-info.txt"

printf '\nBuilt packages in %s:\n' "$out"
find "$out" -maxdepth 1 -type f -printf '  %f\n' | sort
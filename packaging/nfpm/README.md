# Packaging: UDT TACACS+ NG RPMs with nfpm

This directory builds the `udt-tac_plus-ng` and `udt-mavis` RPMs for Oracle
Linux 9 with [nfpm](https://nfpm.goreleaser.com/) and is the packaging entry
point used by `.github/workflows/packaging.yml`. It replaces the earlier
`rpmbuild` recipe (`build-rpm.sh` + `tac_plus-ng.spec`): nfpm assembles the
packages from a staged build tree, so no spec file or rpmbuild is needed.

## Why the build runs in an Oracle Linux 9 container

The packages target Oracle Linux 9 (glibc 2.34). A binary built on an Ubuntu
24.04 runner would link against glibc 2.39 and fail on OL9 with
`GLIBC_2.39 not found`. The workflow therefore runs the build inside an
`oraclelinux:9` container on an `ubuntu-24.04` runner. The runner only needs
Docker; the compiler and libraries come from OL9.

## Packages

| Package | Contents |
| --- | --- |
| `udt-tac_plus-ng` | `/usr/local/bin/tac_plus-ng`, `/usr/lib/systemd/system/tac_plus_ng.service`, `/etc/tacacs/` (empty config directory), example configs in `/usr/share/doc/udt-tac_plus-ng/` |
| `udt-mavis` | `/usr/local/bin/{pammavis,pammavis-mt,ldapmavis-mt}`, `/usr/lib64/udt-tac_plus-ng/libmavis.so*`, native modules in `/usr/lib64/udt-tac_plus-ng/mavis/` |

`udt-tac_plus-ng` requires the matching version, release, and architecture of
`udt-mavis` and the `libmavis.so.0()(64bit)` SONAME. The live configuration
`/etc/tacacs/tac_plus-ng.cfg` is deliberately **not** packaged; the
administrator creates or migrates it. The RPMs contain no service-management
scriptlets, so run `systemctl daemon-reload` after installing or upgrading.

## CI workflow

`.github/workflows/packaging.yml` runs on:

- push to `master` — builds packages for the pushed commit;
- pull requests touching `packaging/**` or the workflow — builds packages for
  the PR merge commit (no publishing);
- `workflow_dispatch` — package any ref, with optional `ref`, `version`, and
  `release` inputs. Dispatch from a branch that contains this workflow (for
  example `master`) and set `ref` to the branch to package, e.g.
  `feature/eap-ttls`.

Every run uploads the RPMs, the source tarball, `SHA256SUMS`, and
`build-info.txt` as the `udt-tac_plus-ng-rpms-<version>-<release>` artifact.
The workflow also installs the RPMs in a clean `oraclelinux:9` container and
runs `verify-rpms.sh` (payload, dependency, `ldd`, and config-parse checks).

### Version and release

`VERSION` defaults to the UTC build timestamp `YYYY.MM.DD.HH` (the convention
of the earlier recipe); `RELEASE` defaults to the workflow run number. Both
can be overridden on dispatch. RPM compares versions segment by segment, so a
later timestamp sorts higher. Builds in the same hour are distinguished by
the release number.

## Local build

Use podman or Docker with an Oracle Linux 9 image; run from the repository
root. The script packages the checked-out commit (`git archive HEAD`), so
commit your changes first.

```bash
podman run --rm -v "$PWD:/src" -w /src oraclelinux:9 \
    packaging/nfpm/build.sh --install-deps
```

To package a different checkout, pass `--src <path>`: the script exports that
checkout's `HEAD` and still uses the nfpm configs in this repository. The CI
workflow does this to package a `workflow_dispatch` ref while taking the
packaging scripts from the ref that contains the workflow.

Outputs land in `dist/`:

```
dist/udt-tac_plus-ng-<version>-<release>.el9.<arch>.rpm
dist/udt-mavis-<version>-<release>.el9.<arch>.rpm
dist/udt-tac_plus-ng-<version>.tar.gz
dist/SHA256SUMS
dist/build-info.txt
```

Verify the packages in a fresh OL9 container:

```bash
podman run --rm -v "$PWD:/src:ro" -w /src oraclelinux:9 \
    packaging/nfpm/verify-rpms.sh dist
```

`build.sh` downloads a pinned nfpm release (v2.49.0) when `nfpm` is not on
`PATH` and verifies its SHA-256. Set `NFPM_VERSION` only when deliberately
upgrading nfpm. Supported architectures are `x86_64` and `aarch64`.

The script also applies two build-tree fixes that the rpmbuild spec used to
apply:

- it gives the versioned MAVIS library the SONAME `libmavis.so.0` (the
  upstream Makefile does not set one);
- it keeps the runtime search path `RUNPATH=/usr/lib64/udt-tac_plus-ng` on
  the daemon and helpers, so they find the private library without touching
  the system linker configuration.

## Inspect the RPMs

```bash
rpm -qpl dist/udt-tac_plus-ng-*.rpm dist/udt-mavis-*.rpm
rpm -qpc dist/udt-tac_plus-ng-*.rpm dist/udt-mavis-*.rpm   # must print nothing
rpm -qpR dist/udt-tac_plus-ng-*.rpm | grep -E 'udt-mavis|libmavis'
rpm -qp --provides dist/udt-mavis-*.rpm | grep -E 'udt-mavis|libmavis'
```

Install both RPMs in one transaction:

```bash
sudo dnf install dist/udt-tac_plus-ng-*.rpm dist/udt-mavis-*.rpm
```

## Migrate a manually installed service

Pilot on one server with an independent admin session open. Record the
current unit and check for path collisions before installing.

```bash
unit=tac_plus_ng.service
legacy=tac_plus-ng.service   # set to the currently installed unit name
sudo systemctl cat "$legacy"
sudo systemctl show "$legacy" -p FragmentPath -p DropInPaths -p UnitFileState -p MainPID
sudo ss -lntup
for path in /usr/local/bin/{tac_plus-ng,pammavis,pammavis-mt,ldapmavis-mt} \
            /usr/lib/systemd/system/tac_plus_ng.service; do
    if sudo test -e "$path" || sudo test -L "$path"; then
        sudo ls -ld "$path"
        rpm -qf "$path" || true
    fi
done
```

Back up the manual unit and drop-ins, any unmanaged files at the RPM paths,
the config and its includes, and any required helpers. Check for earlier
service names (`tac_plus-ng.service`, `udt-tac_plus-ng.service`); stop and
disable whichever is active, and confirm its listen sockets have closed.

1. Prepare `/etc/tacacs/tac_plus-ng.cfg` (copy the live config, preserving
   permissions, and review relative includes, certificates, helper paths, and
   explicit MAVIS library paths). The packaged examples are references only.
2. Stop and disable the legacy service.
3. Move unmanaged files at the RPM paths into your backup. An unmanaged unit
   in `/etc/systemd/system/` overrides the packaged unit of the same name;
   move it out of the systemd search path and preserve site settings in a
   drop-in if needed.
4. Install, then validate:

```bash
sudo dnf install dist/udt-tac_plus-ng-*.rpm dist/udt-mavis-*.rpm
sudo systemctl daemon-reload
sudo systemctl show "$unit" -p FragmentPath -p DropInPaths -p ExecStart
sudo timeout --kill-after=2s 15s /usr/local/bin/tac_plus-ng -P -D /etc/tacacs/tac_plus-ng.cfg </dev/null
sudo systemctl start "$unit"
sudo systemctl status "$unit" --no-pager
sudo journalctl -u "$unit" -b -n 100 --no-pager
```

Test authentication, authorization, and accounting from a representative
network device (and an EAP-TTLS client where applicable). Enable the unit at
boot only after the pilot passes.

## Roll back or upgrade

To roll back, stop and disable the packaged service, remove both RPMs, restore
the saved manual binaries, unit, and drop-ins, run `systemctl daemon-reload`,
verify the effective unit, and start the manual service with its previous boot
enablement. Keep the original config throughout.

For upgrades, pass both new RPMs to one `dnf upgrade`, reload systemd, and
validate the live config before restarting during the maintenance window.

## Notes

- nfpm does not produce a source RPM. The workflow publishes the
  `udt-tac_plus-ng-<version>.tar.gz` source tarball for traceability instead.
- The package set matches the earlier spec: no RADIUS proxy helpers, Perl or
  Python MAVIS modules, or site-managed helpers are packaged. Keep those in
  place during migration and check production configs for dependencies on
  them.
- `-f` in the systemd unit is the daemon's *foreground* flag (not a config
  path); the config path is the positional argument.

This product includes software developed by Marc Huber
(Marc.Huber@web.de).

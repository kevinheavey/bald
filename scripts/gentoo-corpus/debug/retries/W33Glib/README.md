# W33 GLib debug retries

Use a private scratch directory outside Git on Linux amd64. The runner uses
Bash, Python 3.12+, zstd, GNU readelf and a local Docker daemon at
`/var/run/docker.sock`. Allow room for the 2.2 GiB base and Docker's copies.
Run from the repository root. The `--fetch` step uses curl for anonymous HTTPS.
Keep the cache, captures, linker inputs and logs local.

```bash
set -euo pipefail
umask 077
r=$PWD/scripts/gentoo-corpus/debug/retries/W33Glib
w=$(mktemp -d)
echo "$w"
python3 -B "$r/test_w33_glib.py" -v Controls
python3 -B "$r/w33_glib.py" "$w" --fetch

# Offline from here. Use a fresh output directory each time.
bash "$r/run.sh" "$w" "$w/run"
LC_ALL=C DEBUGINFOD_URLS= W33_RUN="$w/run" python3 -B "$r/test_w33_glib.py" -v RealCaptures
cat "$w/run/relinked.json"
```

For a subset, pass exact CPVs after the cache and before `--fetch`, then
after the output directory in `run.sh`. For example, after fetching all four,
these commands stage, retry and independently check just libgee.

```bash
cpv=dev-libs/libgee-0.20.8
python3 -B "$r/w33_glib.py" "$w" "$cpv" --stage "$w/plan"
bash "$r/run.sh" "$w" "$w/gee" "$cpv"
LC_ALL=C DEBUGINFOD_URLS= python3 -B "$r/verify.py" "$w/gee/recaptured/dev-libs__libgee-0.20.8" "$cpv"
```

## Inputs and dependencies

The [lock file](inputs.json) lists exact CPVs, target ebuild hashes, USE,
archive SHA-256 and sizes, GPKG ranges, slot, SHA-256 and BINPKGMD5.
[The existing fetch helpers](../GlibDeps/stage.py) pin the base range,
pilot SHA256SUMS and release. The runner rechecks the cache offline. The
pilot provenance pins the tree archive at Gentoo commit
`57dec8dc002a965c647f8d7acd4ffb459e7a31fc`, the base tar and the checkout's
`collect.py` and `ld-capture.py`. No target ebuild or source is patched.

The release dependency lists are installed snapshots. All four full
snapshots have unavailable entries. Start with the 304 pilot base packages
and add only the build subset below. Each GPKG matches a release dependency
including its build identity. The source builds match CPV and USE, with
new build times. They do not reproduce the original binary packages.

* All four use `dev-libs/glib-2.88.4-r1`. Every link must consume the
  release's `libglib-2.0.so` bytes and identify GLib as their owner.
* OpenRC adds D-Bus, polkit, Duktape and libdaemon. Build the messagebus
  and polkitd groups and users first. Pygments and Docutils support
  gdbus-codegen from the GLib archive.
* Libgee adds GObject Introspection and builds vala-common and Vala
  from one 0.56.19 archive. An equal-USE Vala binary had a different
  BINPKGMD5, so the final recipe builds both from source.
* Libglib-testing needs gtk-doc and Pygments. Pass `-Dyelp_manual=false`
  only to gtk-doc to omit its own translated manual and itstool dependency.
* GTK needs libpng, GdkPixbuf, the DocBook XML 4.3 DTD and shared-mime-info.

Target archives and most tool sources come from the pinned sources dataset.
The Gentoo distfiles mirror supplies Pygments, Docutils and the DocBook
DTD. The release tests below also verify every selected archive against
its pinned Gentoo Manifest's BLAKE2B and SHA512.

## Observed offline builds

Each worker starts from the filtered pilot base with an empty Docker client
configuration, `--pull=never --network=none` and zero mounts, checked before
start. Docker copies the tree and one seed into the stopped container.
Portage fetches are disabled. Only dependencies are installed (`--nodeps`).
The pilot scripts build the target with `ebuild clean compile` and the
[compile-phase archive hook](../../capture_archives.py). Configure probes
and build tools run. No target application or test program is invoked.

The following seven links used GCC 16.2.1_p20260926 and GNU ld.bfd 2.47.0
under the amd64 23.0 profile with `MAKEOPTS="-j4"`. Hash prefixes are
observed debug outputs. The counts include every direct object, excluding
18 configure links.

| CPV | Effective A | Output | SHA-256 prefix | Objects |
| --- | --- | --- | --- | ---: |
| app-admin/openrc-settingsd-1.4.0-r1 | openrc-settingsd-v1.4.0.tar.bz2 | openrc-settingsd | 0b9fe25ebeca | 11 |
| dev-libs/libgee-0.20.8 | libgee-0.20.8.tar.xz | .libs/libgee-0.8.so.2.6.1 | d0fa48a18633 | 73 |
| | | .libs/tests (test) | cd4ce5844c91 | 39 |
| dev-libs/libglib-testing-0.1.1 | libglib-testing-0.1.1.tar.xz | libglib-testing/libglib-testing-0.so.0.1.1 | ad9c0d382ce8 | 2 |
| | | libglib-testing/tests/dbus-queue (test) | 4af79fc4c427 | 1 |
| | | libglib-testing/tests/signal-logger (test) | 37de843c714f | 1 |
| dev-util/gtk-update-icon-cache-3.24.42 | gtk-update-icon-cache-3.24.42.tar.bz2 | gtk/gtk-update-icon-cache | 8ebb5408a451 | 1 |

The first GTK configure failed because gdk-pixbuf-2.0.pc requires
shared-mime-info. Installing `x11-misc/shared-mime-info-2.5.1` fixed it.
The first OpenRC compile succeeded with a tmpfiles warning during dependency
installation. Installing the account ebuilds removed it.

The first libgee build linked but `.libs/libgee_0_8_la-assemblyinfo.o` lacked
`.debug_info`. Its generated C file has no definitions. Appending `-g3` to
that CPV's CFLAGS retains macro DWARF. All targets have `-O0 -g -pipe` for
C and C++, with only libgee C adding `-g3 -Wno-incompatible-pointer-types`.
`vala_setup` adds the warning option. W33 checks this exact CFLAGS value
locally because the shared `check_capture.py` flag list omits that option.
LDFLAGS stay `-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs`.

Inspect `run/reports/CATEGORY__PF/{build.log,verify.log,isolation,evidence.json}`
and `run/recaptured/CATEGORY__PF/`. Verification requires the recorded
compile `A`, final metadata and rehashed distfile to agree. It checks
stored inputs and requires literal `-g`, active debug information and final
`-O0` in every DWARF producer of each direct object. A separate offline
container restores each checked record into a fresh chroot and compares
GNU ld output type, size and SHA-256. The `RealCaptures` tests also match
each linked object to its GCC command line in `build.log` and check the
effective flags there.

This narrow non-LTO replay avoids host mounts. It does not establish
runtime viability, licensing clearance or shard publication eligibility.

## Optional release and producer audit

For a full run, cache the additional anonymous indexes before going offline.
These use the same release revisions as the recipe. The tests verify the
index digests with [retry_plan.py](../../retry_plan.py), compare direct
object paths and dependency library hashes against the original full-build
links, verify installed USE and slots plus binary build times, and check
that the remaining installed package identities match the base.

```bash
hf=https://huggingface.co/datasets/kheavey
release=$hf/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
sources=$hf/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
pilot=gentoo-debug/recovery-20261230/w001/part-01
for f in packages runtime objects invocations; do
    curl -qfsSL --proto '=https' --retry 3 "$release/$f.parquet" -o "$w/$f.parquet"
done
for f in configurations sources; do
    curl -qfsSL --proto '=https' --retry 3 "$sources/$f.parquet" -o "$w/$f.parquet"
done
curl -qfsSL --proto '=https' --retry 3 "$release/$pilot/recipes.json" -o "$w/recipes.json"
```

Use an isolated Python environment with DuckDB 1.4.4 for the release tests.
The independent producer gate also needs PyArrow 22.0.0, pyelftools 0.32
and zstandard 0.25.0. Run after all four offline builds.

```bash
LC_ALL=C DEBUGINFOD_URLS= W33_RELEASE="$w" W33_RUN="$w/run" python3 -B "$r/test_w33_glib.py" -v
python3 -B "$r/../../producer_gate.py" --captures "$w/run/recaptured" > "$w/producers.json"
```

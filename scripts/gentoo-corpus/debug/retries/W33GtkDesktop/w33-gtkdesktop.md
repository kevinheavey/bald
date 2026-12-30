# W33GtkDesktop debug retries

Run from the Bald root on Linux amd64 with Bash, Python 3.12+, GNU tar, curl,
zstd and local Docker at `/var/run/docker.sock`. Use a private cache with one
writer. Allow several GiB for the base, layers and captures. Keep everything
under `$w` outside Git. Each run needs a new output directory.

```bash
set -euo pipefail
umask 077
r=scripts/gentoo-corpus/debug/retries/W33GtkDesktop
w=$(mktemp -d)
echo "$w"
python3 -B "$r/test_w33_gtkdesktop.py" -v
python3 -B "$r/stage.py" "$w/cache" --fetch
bash "$r/run.sh" "$w/cache" "$w/all"
```

Only `--fetch` needs network access in this sequence. It uses anonymous
HTTPS, verifies the pilot checksums and selects just the required byte
ranges from the public object packs. The driver rechecks every cached
input offline. Missing or corrupt inputs stop staging. To inspect the
seeds alone or repeat one build, use the populated cache.

```bash
python3 -B "$r/stage.py" "$w/cache" --stage "$w/plan"
bash "$r/run.sh" "$w/cache" "$w/one" x11-misc/obconf-2.0.4_p20150213-r2
```

The driver imports the filtered base and creates one disposable container
per exact CPV. It checks for network mode `none`, zero user mounts and zero
configured environment variables before starting each guest. Docker uses
an empty client configuration, a local socket, `--pull=never` and copies of
the inputs. Portage merges the selected dependencies with `--nodeps`. The
target stops at `ebuild ... clean compile`. Build tools and configure probes
run. None of the five applications is installed, started or tested.

Inspect `logs/`, `recaptured/` and `evidence/` under the run directory.
A build or verification failure gives a nonzero batch exit. Only successful
replays get a final JSON report. To print the observations with jq, run

```bash
jq -r '[.cpv, .effective.A, .source_sha256, .effective.CFLAGS,
        (.link.direct|length), .link.sha256, .replay_sha256] | @tsv' "$w/all/evidence/"*.json
```

## Pins and optional release audit

* [inputs.json](inputs.json) locks `kheavey/gentoo-linker-corpus` revision
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
  `gentoo-debug/recovery-20261230/w001/part-01`, and
  `kheavey/gentoo-linker-corpus-sources` revision
  `d816a027f196fc4fa25e17e3fa50815deac0e394`. It lists target ebuild and
  archive SHA-256s, USE, output, object operands, base and GPKG ranges and
  hashes. [stage.py](stage.py) pins the pilot checksum list and four
  additional distfiles. The pilot fixes the Gentoo tree archive at
  `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`, filter, configure and compile
  scripts and the hashes of Bald's collect.py and ld-capture.py.
* The reference profile is `default/linux/amd64/23.0`, glibc 2.43-r7,
  GCC 16.2.1 (20260926), GNU ld.bfd 2.47, `MAKEOPTS=-j4`.
  No user patches or Makefile overrides are needed. Keep the tree's own
  patches, including those for GTKDiskFree and ObConf.
* [lock.py](lock.py) regenerates the manifest using six hash-checked tables
  from [retry_plan.py](../../retry_plan.py). It selects the release USE
  configuration and shipped full-build link, then joins installed package
  identities, runtime entries and object locations. Each GPKG must match
  both SHA-256 and BINPKGMD5. Installed checks include CPV, USE, slot and
  build time. Build-only dependencies from source match CPV and USE.
  Their build times and binary hashes can differ from the release.

The optional audit uses PyArrow 27.0.0. To create a scratch environment
with uv, download the public tables once and then check a completed run
offline, use the following commands. The second comparison also checks
the release linker arguments (apart from the random GCC resolution file
suffix), working directory, output name and kind, and each absolute release
input's normalized path, size and SHA-256. The debug capture also records
indirect libraries and loader configuration.

```bash
uv --no-config --no-cache venv --python "$(command -v python3)" "$w/venv"
uv --no-config --no-cache --system-certs pip install --python "$w/venv/bin/python" \
    --only-binary :all: --index-url https://pypi.org/simple pyarrow==27.0.0
py="$w/venv/bin/python"
"$py" -B "$r/lock.py" "$w/release" --fetch > "$w/inputs.json"
cmp "$r/inputs.json" "$w/inputs.json"
"$py" -B "$r/lock.py" "$w/release" --audit "$w/all" > "$w/checked.json"
cmp "$r/inputs.json" "$w/checked.json"
```

## Local attempts and recovery

The pilot provides successful fetchlog and genromfs examples. It supplies
no failure logs for these five CPVs. These failures came from local offline
controls, each with exit 1.

1. The bare base lacked GTK and GLib headers for GTKDiskFree and Cbatticon.
   Gigolo's Meson check failed on glib-2.0. Notification-daemon lacked
   GTK, GLib, GIO and X11. ObConf lacked obrender-3.5 and obt-3.5.
2. Installing the 27 runtime GPKGs (32 for ObConf), xorg-proto and the
   daemon's generation tools still failed for all five. GTKDiskFree's GTK
   probe returned no and omitted include paths. The other four logs named
   gdk-pixbuf's missing private shared-mime-info requirement.
3. Building shared-mime-info and adding libglvnd recovered four. ObConf
   compiled its objects but ld could not find `-lSM` and `-lICE`. Adding
   libSM and libICE recovered that link too. Separate pkg-config controls
   withheld shared-mime-info.pc, egl.pc, gl.pc and xproto.pc individually.
   Each broke `pkg-config --cflags --libs gtk+-3.0` until restored.

The four GTK jobs use 28 pinned binary packages each. ObConf uses 35.
GTK+ 3.24.52 has X enabled throughout. Only ObConf needs the X variant of
Pango 1.58.2, Openbox 3.6.1-r11, libXft, libXinerama, startup-notification,
xcb-util, libSM 1.2.6 and libICE 1.1.2. Epoxy's private egl and gl come from
libglvnd 1.7.0. libSM, libICE and libglvnd are absent from the
corresponding runtime lists. The release runtime for `app-accessibility/kontrast-26.08.3`
provides all three with identical installed identities in the relevant
targets' snapshots. No donor application is staged.

Portage builds xorg-proto 2025.1 and shared-mime-info 2.5.1 from pinned
sources. The published shared-mime-info target GPKG has a different MD5
from the installed dependency. Notification-daemon also needs Docutils
0.23 from PyPI and gdbus-codegen 2.88.4 from the GLib tarball. These support builds
use base settings before the pilot selects debug mode for the target.

An initial replay trial could not read the private host-owned scripts after
Docker dropped capabilities. The driver now transfers root-owned copies to
the verifier, which keeps only the chroot capability.

## Observed results

Each row represents one successful package link. SHA-256 prefixes refer to
the debug output, reproduced by the clean GNU ld replay. System counts
are per-link release inputs matched by the audit.

| Exact CPV | Compile A | Direct objects | System inputs | Output SHA-256 prefix |
|---|---|---:|---:|---|
| app-admin/gtkdiskfree-2.0.4_p20200224-r3 | gtkdiskfree-bdda379b9109a226a37801505a19da91494144a6.tar.bz2 | 10 | 32 | 49a3ffcdcc07 |
| x11-misc/cbatticon-1.6.13 | cbatticon-1.6.13.tar.gz | 1 | 32 | 9dd6ada4bbb0 |
| x11-misc/gigolo-0.6.0-r1 | gigolo-0.6.0.tar.xz | 14 | 28 | f7542d38448f |
| x11-misc/notification-daemon-3.20.0-r1 | notification-daemon-3.20.0.tar.xz | 8 | 30 | b79fbf0dc714 |
| x11-misc/obconf-2.0.4_p20150213-r2 | obconf-2.0.4_p20150213.tar.gz | 14 | 40 | 1f171ea167dd |

[The compile hook](../../capture_archives.py) records the target's actual
`A`. All observations and effective metadata must agree with the pinned
singleton archive. The guest hashes that file in Portage's distdir after
compilation. CFLAGS and CXXFLAGS are `-O0 -g -pipe` with only Gigolo adding
`-DGENTOO_GTK_HIDE_X11` for disabled X. Cbatticon keeps GTK3, disables
libnotify and uses C99. ObConf enables nls. The `-O1` in LDFLAGS
`-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs` applies to ld.

[verify.py](verify.py) reuses the shared classification, store and DWARF
checks. All 47 direct ELF objects had nonempty debug information and final
`-O0` and `-g` in each compilation unit. The local exact compiler flag
check accommodates Gigolo's macro, which the generic gate does not allow.
[compare.py](compare.py) restores inputs under a fresh root in a separate
offline base container and runs the pinned ld.bfd there with chroot.
It compares output SHA-256, size and x86-64 ELF kind. This focused replay
does not run the bubblewrap publication gate, ownership or notice review,
or any upload. Upstream deprecation, type and translation warnings remain.

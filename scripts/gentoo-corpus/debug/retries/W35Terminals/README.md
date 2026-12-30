# W35 terminal debug retries

The five exact CPVs below build through `ebuild clean compile` in separate
offline Gentoo guests. A second clean guest per CPV replays every successful
compile link with the pilot's GNU ld.bfd. Neither the terminals nor the two
GNOME test executables are run. Configure probes and required build tools run
inside the builder.

## Run locally

Start at the repository root on amd64 Linux. Use a disposable Docker daemon
on `unix:///var/run/docker.sock`, with the CLI in `/usr/local/bin`,
`/usr/bin` or `/bin`.
Allow space for the 2.3 GiB cache, stages, logs, captures and Docker's copies
of the base. Allow about 20 GiB free for a run with the vfs driver. Guests
run sequentially with a 6 GiB memory limit and 512 PID limit. Tested with
Docker 28.4.0, Python 3.12.14 and 3.13.15, PyArrow 27.0.0, curl 8.14.1 and
zstd 1.5.7.

Use a private directory outside Git. If PyArrow is already installed, omit
the two lines using uv and the PYTHONPATH export. Only dependency setup
and `--fetch` need public HTTPS. Use no authentication.

```bash
set -euo pipefail
umask 077
d=scripts/gentoo-corpus/debug/retries/W35Terminals
w=$(mktemp -d)
export TMPDIR="$w"
UV_CACHE_DIR="$w/uv" uv --no-config --system-certs pip install --no-python-downloads \
  --python "$(command -v python3)" --only-binary=:all: --target "$w/lib" pyarrow==27.0.0
export PYTHONPATH="$w/lib"
python3 -B "$d/test_w35terminals.py"
python3 -B "$d/retry.py" "$w/cache" --fetch

# Offline from here. Each output directory must be new.
python3 -B "$d/retry.py" "$w/cache" --run "$w/run"
python3 -B "$d/retry.py" "$w/cache" --run "$w/recheck" --replay-from "$w/run"
W35_RUN="$w/run" W35_REPLAY="$w/recheck" python3 -B "$d/test_w35terminals.py" -v
```

For a smaller retry put one or more exact CPVs between the cache and the
mode, e.g. `python3 -B "$d/retry.py" "$w/cache" x11-terms/sakura-3.8.9 --run "$w/one"`.
Use `--stage "$w/plan"` in place of `--run` to verify and inspect inputs
without Docker. Both offline modes recheck the cache. Keep the verified
cache, especially the Gentoo binhost files which rotate. If a URL expires,
supply the identical verified file as `$w/cache/<sha256>.gpkg`. A missing
or corrupt object fails closed. Never substitute a newer build.

The driver imports the filtered base from stdin, uses a clean Docker client
configuration and environment, copies data with `docker cp`, and checks
network mode `none`, zero mounts and zero configured environment entries
before starting each guest. It removes its containers and image on exit.
Use a trusted private scratch directory and only replay your own captures.
Keep all generated files out of Git. There is no packing or upload step.

## Input selection

* [retry.py](retry.py) uses the pinned [release indexes](../../retry_plan.py)
  from `kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`,
  pilot `gentoo-debug/recovery-20261230/w001/part-01`. The pilot checksums
  pin the filter, configure, compile and capture scripts and the provenance.
  This fixes the base, Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`
  and the checkout's collect.py and ld-capture.py.
* [sources.py](../../sources.py) verifies exact CPV and USE, recipes and
  distfiles from `kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`.
  The driver compares tree files with the mirror, using the DIST entries
  for the tree's thin Manifests. Each unmodified ebuild uses its release
  package.use. The driver compares compile-phase `A` with the recipe and
  rehashes the actual cached distfile in the guest. The pilot copies the
  observed `A` into effective.json.
* For each target join runtime.parquet to packages.parquet's installed
  snapshot and objects.parquet. Reject equal-USE substitutions. In total
  44 distinct binary objects come from those runtime lists. [tools.json](tools.json)
  adds two other corpus objects (null path) and 17 public Gentoo binhost
  files (relative path). Verify SHA-256 and release BINPKGMD5 before use.
  Binary-only `emerge --nodeps` installs the compile subset. The verifier
  checks the installed set, including the 304 base CPVs, against the release
  CPV, USE, slot, BUILD_TIME and BINPKGMD5. This does not recreate incidental
  packages from the full release snapshot.
* Xfce needs the Wayland-enabled GTK+ and gtk-layer-shell. Its VTE 0.84.1
  has the same USE as the other four builds, with BINPKGMD5
  `fbc57b0e4e14c051ecc6c9fb196c33d7` instead of
  `7c865819c3376e6966df6773bfab17c4`. [guest.sh](guest.sh) installs
  Cairo, Pango and shared-mime-info before GTK, checking pkg-config and
  the MIME cache. It checks glib-utils and gdbus-codegen on every target,
  intltool for Tilda and itstool for GNOME and MATE.

### XML build tools

GNOME metadata generation and MATE translated help both need lxml for
itstool. The public target GPKGs for Cython and lxml have different MD5s
from the release dependency records. The Gentoo binhost had moved on to
3.3.2 and 6.2.0. Build `dev-python/cython-3.3.1` and
`dev-python/lxml-6.1.3` from the pinned tree before capture, with the
base `-O2 -pipe`. Check their exact slot and USE (Python 3.14 and lxml
threads). These two build tools have fresh build times and no BINPKGMD5.
Cython's archive comes from Gentoo distfiles, locked by SHA-256 and checked
against the pinned Manifest. lxml uses the source mirror.

| Source-built tool | Original dependency BINPKGMD5 | Rejected corpus target MD5 |
| --- | --- | --- |
| cython-3.3.1 | `f90c050a82feac29a6bd4c5dbc97846c` | `ce9dc2a5b06f615509f0a99c3babc329` |
| lxml-6.1.3 | `aadceccd22046355c85f3e765e50d1c2` | `6774187e57407a50e49ae97348fdc0c6` |

## Verification and results

The pilot uses the amd64 23.0 profile, GCC 16.2.1_p20260926 and GNU ld.bfd
2.47. Both CFLAGS and CXXFLAGS must be `-O0 -g -pipe` with the release
linker flags including `-Wl,-O1`. The latter is a linker optimization.
[verify.py](verify.py) uses [check_capture.py](../../check_capture.py)
to classify records, verify input sizes and digests, and check effective
`-O0` and debug DWARF on every direct object. It also requires literal
`-g` and matches final compilation units by producer, name and directory.

| CPV | Observed A | Added binaries | Probes excluded | Direct object uses |
| --- | --- | ---: | ---: | ---: |
| x11-terms/gnome-terminal-3.58.0 | gnome-terminal-3.58.0.tar.xz | 46 | 7 | 62 |
| x11-terms/mate-terminal-1.28.1 | mate-terminal-1.28.1.tar.xz | 50 | 9 | 22 |
| x11-terms/sakura-3.8.9 | sakura-3.8.9.tar.bz2 | 43 | 6 | 1 |
| x11-terms/tilda-2.0.0 | tilda-2.0.0.tar.gz | 47 | 12 | 21 |
| x11-terms/xfce4-terminal-1.2.0-r1 | xfce4-terminal-1.2.0.tar.xz | 49 | 3 | 16 |

The seven shipped names and two test names agree with the release's
`full-build` rows in invocations.parquet. That cross-check covers roles only.
Of the 37 debug configure probes, two Sakura linker queries with no input
files returned nonzero. All nine compile links succeeded.

There were 122 direct object uses, 103 distinct digests. MATE additionally
linked nine units from libskey.a and libegg.a. All ten archive members
had debug producers. The GNOME server also linked one prebuilt `-O2`
glibc unit, `../sysdeps/pthread/pthread_atfork.c`. Require that exact unit
from the clean base's `/usr/lib64/libc_nonshared.a` and verify the captured
archive hash against the base. It contributes no terminal debug evidence.

For each record [replay.py](../../../replay.py) restores the verified inputs
in a fresh empty directory. The guest bundles its pinned BFD and libraries
and invokes it in a chroot after dropping groups, GID and UID. These cases
need the matching GCC plugin but no LTO codegen or response files. The
verifier requires exit zero, matching size and SHA-256, and a byte comparison
with the original non-executable copy saved by the builder.

The table gives the SHA-256 shared by each original and its replay. The
last two are auxiliary GNOME links. Two independent runs in different CPV
orders also produced identical files. The required comparison is within
each capture. Other rebuilds can differ.

| Output | SHA-256 |
| --- | --- |
| gnome-terminal | `365f36c9929aed55920ccb49f5006271c5be9f7ea2e0768387f633e8f1cc97f1` |
| gnome-terminal-server | `05f09889b974591e22c63d08662d007ed8ce7203e6021da7773efe0b4ecb76fa` |
| gnome-terminal-preferences | `b5e35ae3d6f452eee9045e8788f6784dcb43b2133f9d4bf2b2e1fd22243c2912` |
| mate-terminal | `d8a1d91573f82464dedfc139677b517ae2232c52377f55e1d1cebcadcfb9d1dd` |
| sakura | `14f323a1468cb8f03b2d505f3b96ea1a4f3d79a7aff75d0e03b3b6599f1dc5f1` |
| tilda | `fb71825e42d613bb767ae57f254c196a05c539a4e47d962744780b3d0f459a26` |
| xfce4-terminal | `e063bea912fa298c8536dc7bcb49ea524d89f136b65cb2548cbdfd7687b0ec3f` |
| test-default | `8e563655e4a6ea3781ec22dc6fd873476b11602f6246e0f5099dae3da25ec144` |
| test-regex | `2df6e9063d9842f58ff8f85410a6e9f215658833af0ca7e7d99f27b81e090de2` |

Inspect `$w/run/x11-terms__NAME/retry.json` for the plan. Under
`$w/run/results/x11-terms/NAME/`, keep `build.log`, `corpus/` and
`verify.log`. A successful check adds `evidence.json` with each record's
hashes, direct objects, units and shipped-name classification. A failed
CPV makes the command fail after attempting the remaining CPVs. No target
install, runtime validation or redistribution review is implied.

As negative controls, replay-only verification rejected five separate copies
with a different archive name, a truncated object, a forced linker build ID,
a trailing `-O2` and the wrong equal-USE VTE binary. Keep originals intact
when trying failure cases.

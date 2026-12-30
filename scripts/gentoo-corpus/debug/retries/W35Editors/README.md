# W35 editor debug retries

These five Gentoo builds stop at `ebuild clean compile`. The runner captures
GNU BFD links and replays each non-probe in a separate empty root. It does
not install the debug targets, launch the editors or run their test suites.
Normal configure probes and generated build helpers such as the GObject
introspection scanner run inside the build guest.

## Local run

Start at the Bald repository root on Linux x86-64 with Bash, GNU coreutils,
Python 3.12, curl, zstd and a local disposable Docker daemon on
`/var/run/docker.sock`. Allow 20 GiB free for the cache, staging, Docker
layers and captures. The tested versions were Python 3.12.14, DuckDB 2.0.1,
curl 8.14.1, zstd 1.5.7 and Docker 28.4.0. Keep the private work directory
outside Git. The optional pip command installs DuckDB only in that directory.

```bash
set -euo pipefail
umask 077
d=$PWD/scripts/gentoo-corpus/debug/retries/W35Editors
w=$(mktemp -d)
echo "$w"
python3 -m pip --isolated install --no-cache-dir --target "$w/tools" duckdb==2.0.1
export PYTHONPATH="$w/tools"
python3 -B "$d/prepare.py" "$w/cache" --fetch

# Offline from here
bash "$d/run.sh" "$w/cache" "$w/run"
W35_CACHE="$w/cache" W35_RESULTS="$w/run/results" W35_NEGATIVE=1 \
    python3 -B "$d/test_w35editors.py" -v
```

Only setup and `--fetch` use public HTTPS. No sign-in is needed. Preserve
the verified cache, as Gentoo rotates its binhost. Missing or changed files
stop the run. A partial download can be retried with the same fetch command.
Each output directory must be new. The following independent examples
inspect the plan, rebuild one target or replay existing captures.

```bash
python3 -B "$d/prepare.py" "$w/cache" --stage "$w/plan"
bash "$d/run.sh" "$w/cache" "$w/one" app-editors/gedit-plugins-49.0-r1
bash "$d/run.sh" --replay "$w/run/results" "$w/cache" "$w/rechecked"
```

A subset still uses the five-target cache. The runner verifies the inputs
offline and generates fresh plans even for replay. It filters the pilot
base, keeps only public Portage verification material in its GnuPG directory,
and uses an empty Docker client configuration, `--network none`, no volumes,
no forwarded environment and `docker cp`. It removes its own containers and
images on exit. Run only `run.sh` on the host. The other shell scripts are
guest steps. Use trusted local scratch space and captures.

Review `prepare.log` and `results/CATEGORY__PF/` under the output. Each
build retains `plan.json`, `build.log`, the raw `corpus/`, `verify.log` and
`evidence.json`. Replay-only results refer to the original capture. Require
a zero runner exit and `ok: true` in every report. Build or check failures
can leave partial evidence. Keep all logs, archives and reports private.
The focused tests also run without environment variables for fixture-only
checks. With all three variables above, the negative control deliberately
prints one failed replay after changing a copied reference SHA-256. It
requires status `differs` and the original actual digest.

## Inputs and build order

* The release is `kheavey/gentoo-linker-corpus` at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
  `gentoo-debug/recovery-20261230/w001/part-01`. Sources use
  `kheavey/gentoo-linker-corpus-sources` at
  `d816a027f196fc4fa25e17e3fa50815deac0e394`. The verified pilot provenance
  pins the base, capture tools and Gentoo tree
  `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. The runner uses the pilot
  configure and compile scripts with the repository's target-scoped
  `capture_archives.py` wrapper. It checks ebuild hashes, source sizes and
  SHA-256, compile-phase `A`, final USE, license, restrictions and flags.
* `prepare.py` uses the hashes in `debug/retry_plan.py` and the verified
  transport in `retries/GlibDeps/stage.py`. It joins the release package,
  runtime, object and invocation tables with the two source indexes.
  The 88 distinct GPKGs comprise 62 exact runtime objects and 26 Gentoo
  binhost files in `binhost.sha256`. Each must match SHA-256 and the
  target snapshot's BINPKGMD5. Donors also match CPV, SLOT, USE and
  BUILD_TIME. Equal-USE substitutions are rejected. All 304 base entries
  and all selected binaries are checked against the captured installed
  database. Binary-only merges use `--nodeps` for a compile subset.
  The release snapshots contain additional unrelated or unneeded packages.
  The runner omits 42, 42, 60, 38 and 60 snapshot entries respectively in
  the table order below, after excluding the target.
* The runner builds Cython 3.3.1 and lxml 6.1.3 once from pinned sources
  with Python 3.14 and release flags. It checks CPV, SLOT, USE and flags
  for these two tools. Their original binary identities are unavailable
  and the rebuilds have new timestamps. Cython's archive comes from Gentoo.
  lxml supplies itstool. Of the binaries, 42 are common to every target.
  The guest checks glib-utils 2.88.4, gettext and itstool
  2.0.7_p20250326. None of the snapshots includes intltool. The check
  requires `intltool-update` to be absent.
* The shared setup installs Pango 1.58.2, Cairo 1.18.4-r1 and
  shared-mime-info 2.5.1 first and checks pkg-config and the MIME cache.
  Each target gets a fresh clone for the remaining binaries, including
  GTK 3.24.52 or 4.22.5-r1. gedit-plugins uses the recorded release gedit
  binary. For pluma-plugins the original Pluma GPKG was unavailable.
  The guest stages only 23 public headers and `pluma.pc` from matching
  Pluma 1.28.1 source. Their combined checksum matches those files in
  the same-USE release target package. No alternate Pluma binary is merged.

## Observed debug captures

| Exact CPV | Compile-phase A | Shipped names | Identical links | Debug objects | Probes |
| --- | --- | ---: | ---: | ---: | ---: |
| app-editors/gedit-49.0-r1 | `gedit-49.0.tar.bz2` and `libgd-3cccf99234288a6121b3945a25cd4ec3b7445c74.tar.bz2` | 11 | 14 | 104 | 4 |
| app-editors/gedit-plugins-49.0-r1 | `gedit-plugins-49.0.tar.bz2` | 4 | 4 | 12 | 3 |
| app-editors/gnome-text-editor-50.1 | `gnome-text-editor-50.1.tar.xz` | 1 | 1 | 62 | 9 |
| app-editors/pluma-plugins-1.28.0-r1 | `pluma-plugins-1.28.0.tar.xz` | 3 | 3 | 4 | 9 |
| app-text/gtranslator-51.0 | `gtranslator-51.0.tar.xz` | 1 | 1 | 47 | 5 |

The extra gedit links are `Gedit-3.0` and two libgd test programs.
Shipped names and roles refer to the pinned release. All 850 package-owned
input references across the 23 release links match by resolved path and
SHA-256. GNU BFD can open additional transitive libraries. The verifier
checks all captured input sizes and hashes, including those extra files.

The amd64 23.0 profile uses GCC 16.2.1_p20260926 with `-O0 -g -pipe`.
gedit's Vala setup also adds `-Wno-incompatible-pointer-types` to CFLAGS.
The release linker flags remain
`-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs`. The verifier checks
DWARF producers for literal `-g` and final `-O0` in target objects, including
libgd thin archive members, and in each reproduced ELF.

Each replay guest starts from the filtered reference base. The checker uses
`debug/check_capture.py` and `replay.py` for classification, input inspection
and restoration. It runs GNU ld.bfd 2.47 as UID 65534 in a fresh chroot with
the restored inputs, loader and linker libraries. The reference linker
SHA-256 is `fde108f718d71b7e472a8bb78a5d0053cbd8c049c03cc3b82d734c747f48ffbf`.
Byte identity compares each replay's size and SHA-256 with its own debug
capture. Independent compiles can differ, especially the scanner's temporary
paths. This is a local recovery check. Complete installed environments,
runtime behavior, Bald replay, ownership and redistribution review, shard
validation and publication remain outside its scope.

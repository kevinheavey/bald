# WindowDeps offline debug retries

Use a disposable amd64 Linux Docker worker, Python 3.12 with PyArrow 27,
curl and zstd. Run from Bald's root. Keep scratch space outside Git.
Use a private cache without concurrent writers. Each output directory must
be new. Allow several GiB each for the base, Docker layers and captures.

```bash
set -eu
d=scripts/gentoo-corpus/debug/retries/WindowDeps
w=$(mktemp -d)
echo "$w"
python3 -B "$d/test_windowdeps.py"
python3 -B "$d/retry.py" fetch "$w/cache" "$w/fetched"
python3 -B "$d/test_windowdeps.py" --audit "$w/cache"
python3 -B "$d/retry.py" plan "$w/cache" "$w/plan"
python3 -B "$d/retry.py" run "$w/cache" "$w/results"
```

Only fetch and the optional index audit use network access. The five fixture
tests and plan do no builds. Plan reconstructs the seed and verifies the
base, archives, tree, helpers and binary images from cache. Discard a partial
stage after a failed download. Run always verifies the same inputs again.
Repeat `--cpv x11-plugins/wmbiff-0.4.37` with different exact CPVs on run
to limit the targets. The shared dependency layer stays the same. The full
batch returns 1 because xtitle has no eligible link. Inspect each status.

## Inputs

* Public kheavey/gentoo-linker-corpus at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
  `gentoo-debug/recovery-20261230/w001/part-01`. Use the pilot filter,
  configure, compile and capture scripts with its verified base tar,
  profile default/linux/amd64/23.0, glibc 2.43-r7, GCC 16.2.1, GNU ld
  2.47, MAKEOPTS -j4, C/C++ flags `-O0 -g -pipe` and base LDFLAGS
  `-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs`.
  The local ld-capture.py and collect.py match provenance.json.
* Public kheavey/gentoo-linker-corpus-sources at
  `d816a027f196fc4fa25e17e3fa50815deac0e394` via debug/sources.py.
  pins.json locks each recipe including archive hashes. Compare its ebuild,
  patch files, metadata and DIST entries against the pilot's Gentoo Git
  archive at `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.
* The audit joins release packages.parquet dependency CPV, USE and BINPKGMD5
  to runtime.parquet dependencies and objects.parquet byte ranges. The
  downloaded GPKGs must match SHA-256 and BINPKGMD5. The layer includes
  libX11 1.8.14, libXext 1.3.7 and libXpm 3.5.20. See pins.json for all
  20 CPVs and hashes. Stalonetray enables xrandr without declaring its
  library. Use the release accerciser-3.48.0 dependency records for
  libXrandr 1.5.5 and libXrender 0.9.13, absent from stalonetray's list.
* The pinned X.Org upstream archives supply xorg-proto 2025.1,
  xorg-cf-files 1.0.9, imake 1.0.10 and xmessage 1.0.7. Portage checks
  the tree Manifests and builds these with the release base settings before
  target compilation. The public target binary of xmessage has a different
  MD5 from wmweather's dependency, so use the source build.

## Observed offline results

Each row covers a real Portage clean compile. Counts exclude probes.
The guest checks the compile-phase A list and effective A against the
verified source recipe, compares USE and flags, classifies GNU links and
checks stored input hashes and DWARF producers with check_capture.py.
All 86 distinct direct objects counted across the ten candidates had
debug information, enabled debug flags and final optimization -O0.

| Exact CPV | A | Links | Objects | Retry detail |
|---|---|---:|---:|---|
| x11-misc/lineak-defaultplugin-0.9.0-r3 | lineak-defaultplugin-0.9.tar.gz | 2 | 4 | lineakd 0.9.0-r4. Producers end optimization with -O0 after -O2. |
| x11-misc/stalonetray-1.5.0 | stalonetray-1.5.0.tar.xz | 1 | 15 | Supply XRandR and remove Meson's trailing -O2 via Portage user patch. Manpage generation emitted XML diagnostics. |
| x11-misc/xtitle-1.0.4 | xtitle-1.0.4.tgz | 0 | 0 | Only imake's configure probe linked. Reject. |
| x11-plugins/asapm-3.1-r1 | asapm-3.1.tar.gz | 1 | 6 | Restore CCFLAGS and LIBS_XPM after configure stripped -g and its Xpm probe failed. |
| x11-plugins/wmCalClock-1.26 | wmcalclock-1.26.tar.xz | 1 | 2 | GNU17 for pre-C23 declarations. |
| x11-plugins/wmappl-0.71-r1 | wmappl-0.71.tar.gz | 1 | 8 | GNU17 for pre-C23 declarations. |
| x11-plugins/wmbiff-0.4.37 | wmbiff-0.4.37.tar.gz | 1 | 13 | Keep crypt. Shorten libresolv.so symlink to the same verified destination to avoid parent traversal in records. |
| x11-plugins/wmmoonclock-1.30 | wmmoonclock-1.30.tar.gz | 1 | 5 | GNU17 for pre-C23 declarations. |
| x11-plugins/wmweather-2.4.8 | wmweather_2.4.8.orig.tar.gz | 1 | 2 | Configure requires xmessage. |
| x11-wm/oroborus-2.0.20-r2 | oroborus_2.0.20.tar.gz | 1 | 16 | No target override. |
| x11-wm/treewm-0.4.5-r2 | treewm-0.4.5.tar.bz2 | 1 | 15 | Override Makefile CXXFLAGS since CCOPTIONS leaves -O2. |

## Scope

Run imports the filtered base and copies only the prepared seed into one
network-disabled container without host mounts or credentials. As in the
pilot, targets run serially in that guest. Treat all guest output as
untrusted. Keep prepare.log, seed, per-CPV build.log, evidence.json and
raw corpus directories private and outside Git. A failed check can leave
an empty evidence file. The image and container are removed after the run.

This is a shared compile layer. GPKG payloads and support install trees
are copied into the guest without merging their VDB entries. Consequently
Portage may warn about missing soname owners for xmessage. The collected
ownership data needs reconciliation with the layer before packaging.
No claim of complete runtime dependencies, application tests, byte-identical
replay, notice review or publishability. See debug/check_capture.md for
the subsequent capture gate.

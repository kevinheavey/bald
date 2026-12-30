# W33Xlibs offline debug retries

From the Bald root on amd64 Linux, use Bash, Python 3.12, curl, zstd,
GNU timeout and a disposable local Docker daemon at /var/run/docker.sock.
Allow several GiB each for scratch and Docker. Use a private cache with
one writer and a new output directory per run. Keep both outside Git.

```bash
set -euo pipefail
umask 077
unset HF_TOKEN HUGGING_FACE_HUB_TOKEN HUGGINGFACE_HUB_TOKEN
x=scripts/gentoo-corpus/debug/retries/W33Xlibs
w=$(mktemp -d)
echo "$w"
python3 -B "$x/test_w33xlibs.py"
python3 -B "$x/stage.py" "$w/cache" --fetch
bash "$x/run.sh" "$w/cache" "$w/retry"
```

Only `--fetch` in this sequence needs network access. It uses anonymous HTTPS.
To check the cache and inspect one seed without Docker, run
`python3 -B "$x/stage.py" "$w/cache" x11-misc/kbdd-0.7.1 --stage "$w/plan"`.
Append one or more exact CPVs from the table to `run.sh` to build a subset.
The runner stages and verifies inputs again before importing the base.

## Pinned inputs

* [Release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
  and its `gentoo-debug/recovery-20261230/w001/part-01` pilot.
  The pilot SHA256SUMS pins provenance.json and the filter, configure,
  compile and capture scripts. Staging verifies the checkout's ld-capture.py
  and collect.py against that provenance. Use the pilot's Gentoo tree
  `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`, profile
  default/linux/amd64/23.0, GCC 16.2.1_p20260926, glibc 2.43-r7 and
  GNU ld.bfd 2.47. inputs.json includes the base tar and GPKG ranges and
  SHA-256 digests of their uncompressed bytes.
* [Sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394).
  Match configurations.parquet to each release CPV and USE, including
  Imlib without `test`. inputs.json pins the ebuild and every selected
  distfile. The tree supplies the Manifests, eclasses and Gentoo patches.
  All five jobs additionally build x11-base/xorg-proto-2025.1 from
  [X.Org](https://xorg.freedesktop.org/archive/individual/proto/xorgproto-2025.1.tar.xz).
  The headers lack a corresponding source index entry and runtime binary.
  stage.py pins both the support ebuild and archive. Portage checks the
  Manifest in the guest.
* Use the root packages.parquet installed snapshots, including failed
  builds. For each selected library, find the unique CPV and USE match
  among runtime.parquet dependencies on this base, excluding substitutions.
  Look up the range in objects.parquet. Require both its SHA-256 and the
  snapshot BINPKGMD5. This recovers build dependencies absent from an
  individual runtime row. The 29 distinct GPKGs form per-target compile
  subsets. Portage indexes the copied GPKGs and merges only exact atoms
  with dependency resolution disabled. No binhost or host package changes.

To regenerate and audit the lock, also use PyArrow 27.0.0. Fetch these
public indexes before working offline. This optional audit uses the
cache from the first example. The test also stages all five seeds offline.

```bash
release=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
source_root=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
for f in packages runtime objects; do
    curl -qfsSL --proto '=https' "$release/$f.parquet" -o "$w/cache/$f.parquet"
done
for f in configurations sources; do
    curl -qfsSL --proto '=https' "$source_root/$f.parquet" -o "$w/cache/$f.parquet"
done
python3 -B "$x/lock.py" "$w/cache" | diff -u "$x/inputs.json" -
python3 -B "$x/test_w33xlibs.py" "$w/cache"
```

## Observations

The pilot runs `ebuild clean compile` with `-j4`, C and C++ flags
`-O0 -g -pipe` and LDFLAGS
`-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs`.
The table counts compile links, including uninstalled tools, and distinct
direct objects per package. The five captures had 60 compile links and
512 distinct direct objects. This excludes 124 configure probes, including
31 nonzero probe exits.

| Exact CPV | Effective A in compile order | Links | Objects | Required outputs |
| --- | --- | ---: | ---: | --- |
| app-editors/nedit-5.8 | nedit-5.8-src.tar.gz nedit.png.xz | 2 | 33 | nedit, nc |
| media-libs/imlib-1.9.15-r9 | imlib-1.9.15.tar.bz2 gtk-1-for-imlib.m4.bz2 | 1 | 8 | libImlib.so.1.9.15 |
| media-sound/tk707-0.8-r2 | tk707-0.8.tar.gz tk707-0.8-updated_tcl2c.patch.gz | 4 | 17 | tk707bin, tk707tcl |
| x11-libs/fox-1.7.85 | fox-1.7.85.tar.gz | 52 | 451 | libFOX-1.7.so.0.0.85, libCHART-1.7.so.0.0.85, ControlPanel, reswrap |
| x11-misc/kbdd-0.7.1 | kbdd-0.7.1.tar.gz | 1 | 3 | kbdd |

* NEdit uses Motif 2.5.2-r3 and Xt 1.3.1-r1. The local Portage patch
  removes the upstream make rule's `source/nedit -V` call in every mode.
  The verifier checks 18 additional members across libNUtil.a, libXmL.a
  and libXlt.a, counting the shared libNUtil.a once. The ebuild would
  rename `nc` to `neditc` at install time.
* Imlib uses GIF, JPEG, PNG, TIFF, ICE, SM and Xext. The unmodified
  debug build linked. Since glibc supplies snprintf, the empty fallback
  `.libs/snprintf.o` lacked `.debug_info`. Append `-g3` only to CFLAGS to
  preserve macro debug information. All eight producers then had
  `-g -g3 -O0`.
* tk707 uses Tcl and Tk 8.6.17 and ALSA 1.2.16.1. GCC 16's default C23
  rejected bool, false and true in util707.h:46–48. kbdd uses GLib
  2.88.4-r1 and X11 with D-Bus disabled. Its kbdd_default_loop()
  declaration conflicted with the Display pointer argument at
  libkbdd.c:233 and kbdd.c:317. Both release rows failed with both
  linkers and had no runtime rows. For each, an exact package.env adds
  `-std=gnu17` only to CFLAGS. tk707 builds and uses the tcl2c and
  texi2help generators. Both are counted above.
* FOX keeps the release features bzip2, jpeg, opengl, truetype and zlib,
  libglvnd 1.7.0 with X, and the ebuild's `-fno-strict-aliasing` in both
  languages. Set `RESWRAP=/bin/false` through MAKEFLAGS at compile time.
  The tarball supplies the generated icon files. The four release
  outputs account for 394 direct objects. The 48 other links are charttest,
  glviewer and 46 test programs. None of them runs during the build.

To reproduce the three baseline failures, run the following separately.
Expect exit 1. No-run guards stay in place in both modes.

```bash
bash "$x/run.sh" "$w/cache" "$w/baseline" --baseline \
    media-libs/imlib-1.9.15-r9 media-sound/tk707-0.8-r2 x11-misc/kbdd-0.7.1
```

## Reading the evidence

Each build and verification uses a fresh guest with no network, mounts or
forwarded environment. The runner copies inputs, uses an empty Docker
client configuration, disables pulls and removes its guests and image.
Only configure probes and build tools run. No target installation,
application startup or test suite is requested.

Inspect `results/category__PF/` under the output directory. build.log
includes dependency and compiler diagnostics. On compile success, corpus/
contains the pilot capture. A separate guest runs verify.py as the copied
files' owner with all capabilities dropped. Check verify.log on failure.
Only a successful verification produces evidence.json. It includes the
effective environment, record and output digests, object hashes, DWARF
sizes and producer strings. The verifier requires the compile A list and
effective A to match the locked files, the recorded USE and compiler settings,
and the installed CPVs, USE and BINPKGMD5. It uses check_capture.py to
classify links, verify stored inputs and check each direct object's
compilation units. Every producer must include literal `-g`, keep debug
enabled and have final optimization `-O0`.

For a second check on the direct objects with PyArrow 27.0.0, pyelftools
0.33 and zstandard 0.26.0, use the existing producer gate offline.

```bash
for cap in "$w"/retry/results/*/corpus; do
    python3 -B scripts/gentoo-corpus/debug/producer_gate.py --captures "$cap" \
        >"${cap%/*}/producer-gate.json"
done
```

Treat captures as untrusted. Keep them and the logs private.
This checks debug build inputs only.
No complete runtime closure, reference replay, license review, shard
validation or publication is claimed. The generic check_capture.py CLI's
compiler allowlist would need separate review for GNU17 and
`-fno-strict-aliasing`.

# W33LegacyC debug retries

Run from the pinned Bald checkout on Linux amd64 with Bash, Python 3.11+,
GNU tar, curl, zstd and a local Docker daemon on /var/run/docker.sock.
Keep the cache, logs and raw captures in private scratch outside Git.
Only `--fetch` in this block uses public HTTPS. Use a fresh output path
each time. The default selects all four exact versions below.

```bash
set -euo pipefail
r=scripts/gentoo-corpus/debug/retries/W33LegacyC
w=$(mktemp -d)
python3 -B "$r/test_w33legacyc.py"
python3 -B "$r/prepare.py" "$w/cache" --fetch
bash "$r/run.sh" "$w/cache" "$w/run"
```

To stage only, use `python3 -B "$r/prepare.py" "$w/cache" --stage "$w/plan"`.
For a subset, pass distinct CPVs after the cache and before `--fetch` or
`--stage`, and after the output path for run.sh. For example, run just
TinyFugue with the same cache.

```bash
bash "$r/run.sh" "$w/cache" "$w/tf" games-mud/tf-5.0_beta8_p8-r1
```

Each CPV gets a fresh filtered base, no host mounts, no credentials and
`--network none`. The runner checks the Docker configuration, copies only
the selected inputs, merges pinned local GPKGs with `--usepkgonly --nodeps`
and runs the pilot's `ebuild clean compile` capture. Only build-time probes
and generators (including splitvt's configurator and tf's makehelp) run.
No target installation, application execution, runtime testing or upload.
Containers and the imported image are removed on exit. The extra packages
below suffice for compilation. They omit runtime and incidental dependencies
from the release inventories.

## Results and retry settings

| Exact CPV | Extra binary packages | Compiler adjustment | Application objects |
| --- | --- | --- | ---: |
| app-misc/splitvt-1.6.6_p7 | none | GNU17 and guest termio.h | 11 |
| app-mobilephone/sobexsrv-1.0.1-r3 | dev-libs/openobex-1.7.2-r3, net-wireless/bluez-5.87 | unchanged GNU23 | 5 |
| games-mud/tf-5.0_beta8_p8-r1 | dev-libs/libpcre-8.45-r4 | GNU17 and socket.o warning override | 22 |
| media-gfx/gphotofs-1.0 | dev-libs/glib-2.88.4-r1, dev-libs/libltdl-2.5.4, media-libs/libgphoto2-2.5.34-r1, sys-fs/fuse-3.18.3 | GNU23 and locale.h | 1 |

The release failed with both linkers for splitvt and tf. The other two
release rows have shipped LLD links built with `-O2 -pipe`. Local GNU ld
debug controls used the same recovered dependencies as the retries.

* splitvt failed on the old `process_char()` callback and the sgtty fallback.
  `CPPFLAGS=-std=gnu17` addresses the callback. GNU17 alone still failed on
  `struct sgttyb` and `TIOCGETP`. glibc-2.43-r7 lacks the absolute
  /usr/include/termio.h probed by config.c. In this guest only, supply that
  header from sys/ioctl.h and asm/termios.h, retaining libc's winsize and
  Linux's struct termio from sys-kernel/linux-headers-6.18 for TCGETA
  and TCSETAW. Pointer-to-int warnings remain.
* sobexsrv passed with the two extra packages and stock pilot settings.
* tf's `extern void free()` conflicted with stdlib.h under C23. GNU17
  exposed a second error at socket.c:2657, assigning `conString *` to `String *`.
  Use `-Wno-error=incompatible-pointer-types` only for socket.o. That
  warning and the signals.c format warnings remain. The base supplies
  sys-libs/ncurses-6.5_p20251220, dev-libs/openssl-3.5.9 and sys-libs/zlib-1.4.
  The tf Makefiles pass GNU17 twice through CFLAGS and CPPFLAGS.
* gphotofs failed on setlocale and LC_CTYPE. Use `-include locale.h` only
  for gphotofs-gphotofs.o. Both object-specific changes use Make target
  variables during compile. The Gentoo ebuilds and source patches are
  unchanged.

## Evidence

The pilot records compile-phase `A` in `archives` and copies it to
`effective.json`. Check both in `$w/run/recaptured/category__PF`. The
verifier matches every name and guest distfile SHA-256 against inputs.json.
The observed order was

```text
splitvt-1.6.6.tar.gz splitvt_1.6.6-7.diff.gz splitvt-1.6.6_p7-fix-build-for-clang16.patch.xz
sobexsrv-1.0.1.tar.gz sobexsrv-1.0.1-fix64.patch
tf-50b8.tar.gz tf5_5.0beta8-8.debian.tar.xz tf-allrootpatch.txt tf-allsrcpatch.txt
gphotofs-1.0.tar.bz2
```

The effective CFLAGS and CXXFLAGS were `-O0 -g -pipe`. The `-Wl,-O1` in
LDFLAGS is a linker option. All 39 direct application objects contained
DWARF from GCC 16.2.1 20260926 with `-g` and final `-O0`. Require exactly
one named application link per CPV. Exclude configure probes and the
makehelp generator from the application counts.

A fresh offline verification guest checks the raw status, settings, input
bytes, exact installed variants, library owners and DWARF. It restores each
selected link in a separate empty chroot and replays only the pinned GNU ld
2.47 as uid 65534. Output size, ELF kind and SHA-256 must match the capture.
This focused replay uses no mounts. It does not cover shard validation,
licensing review or publication. See `$w/run/logs` for build and replay logs
and `$w/run/evidence` for accepted JSON reports. Failed attempts can leave
probe records and incomplete capture directories.

| Output | Excluded links | Observed capture and replay SHA-256 |
| --- | ---: | --- |
| splitvt | 1 | `c382b2ee35dc97cda204bec63433d3d67a062d93163b563bddbdf4e29036e259` |
| sobexsrv | 0 | `01eda7f6f20460d17a9d89c6fe8744f147b0f6d21a406bb54f0d2dc9938f806d` |
| tf | 57 | `d21e48f64103eabba8b384f5cb04adcb85f51075bb53b25e45377bacba5439e4` |
| gphotofs | 14 | `3308ded1c8cc422daff0d763d44447b49b72266083b55bd8686ad9730e9e11dc` |

## Recheck successes and failures

The independent producer check uses PyArrow, pyelftools and zstandard
(tested with 27.0.0, 0.33 and 0.25.0). Set just W33_RUN to check a
successful four-target run. Both control commands below should exit 1.
The tests also check individual statuses and diagnostics.

```bash
if bash "$r/run.sh" --baseline "$w/cache" "$w/baseline"; then exit 1; else test "$?" = 1; fi
if bash "$r/run.sh" --gnu17 "$w/cache" "$w/gnu17" \
    app-misc/splitvt-1.6.6_p7 games-mud/tf-5.0_beta8_p8-r1; then exit 1; else test "$?" = 1; fi
W33_RUN="$w/run" W33_CONTROLS="$w" python3 -B "$r/test_w33legacyc.py" -v
```

## Audit the pins

[The pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
pins the base, profile, linker, build helpers and Gentoo tree
`57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. prepare.py reuses the
GlibDeps SHA-256 and range readers. The [source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
supplies the exact USE configurations, recipe files and distfiles.
The tree has thin Manifests. inputs.json records the source Manifest hash
and the hash of its DIST lines for comparison with the Git tree.

lock.py fingerprints the 304-package splitvt base snapshot. It resolves
extra CPVs and USE against runtime rows with the same base and no relevant
substitution. It checks release table and GPKG SHA-256s, then compares
BINPKGMD5. The first strict BlueZ comparison failed. Its public archive
contains sanitized kernel-release metadata, consistent with
`build-dataset.py`. inputs.json retains the historical and public MD5s
separately. Require the pinned public bytes, USE, slot and build time, and
the original shipped libbluetooth.so SHA-256. The six other GPKGs match
the historical MD5. The original shipped links identify the other extra
libraries except PCRE and libltdl, which come from their pinned GPKGs.

Optional regeneration requires the populated cache above, PyArrow and
anonymous public downloads. The last command works offline.

```bash
url=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
for table in packages invocations runtime objects; do
    curl -qfsSL --proto '=https' --retry 3 "$url/$table.parquet" -o "$w/$table.parquet"
done
python3 -B "$r/../../sources.py" --cache "$w/sources" --out "$w/stage" \
    app-misc/splitvt-1.6.6_p7 app-mobilephone/sobexsrv-1.0.1-r3 \
    games-mud/tf-5.0_beta8_p8-r1 media-gfx/gphotofs-1.0
python3 -B "$r/lock.py" "$w" | cmp - "$r/inputs.json"
```

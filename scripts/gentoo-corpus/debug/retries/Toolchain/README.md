# Toolchain debug retries

Use an amd64 Docker worker with Python 3.12, Bash, curl, tar and zstd.
Run from the Bald root with private scratch outside Git. Budget for five
simultaneous containers or pass a single exact CPV after the output path.

```bash
set -euo pipefail
t=scripts/gentoo-corpus/debug/retries/Toolchain
w=$(mktemp -d)
bash "$t/base.sh" "$w"
python3 -B "$t/stage.py" "$w" --fetch
# Disconnect here. Use a new results path for every attempt.
bash "$t/run.sh" "$w" "$w/results"
```

The cache is trusted storage with a single writer. Staging verifies the base,
Gentoo archive, scripts, distfiles and binary hashes again offline. The runner
copies a subset of the verified tree (profiles, eclasses, licenses, layout and
package directories) into fresh containers. It uses no host mounts, forwarded
credentials or network. The public compile-phase hook records A in archives
before Portage drops it from the saved environment.

## Evidence

The dataset is kheavey/gentoo-linker-corpus at
74401795299e7be1654b8dd0f72a8b41ab0f639e. The SHA256SUMS digest in stage.py
pins gentoo-debug/recovery-20261230/w001/part-01 and its provenance.json.
That pins Gentoo 57dec8dc002a965c647f8d7acd4ffb459e7a31fc, the base tar,
and Bald capture and collection scripts. Use the original ebuilds and patches.
The five archives come from kheavey/gentoo-linker-corpus-sources at
d816a027f196fc4fa25e17e3fa50815deac0e394.

Run `python3 -B "$t/test_toolchain.py"` for offline tests. To audit inputs.json
with PyArrow, run audit.py from a directory containing packages.parquet,
runtime.parquet and objects.parquet from the dataset root and sources.parquet
from the sources root. It verifies all four digests, CPVs, archive rows,
target USE and Gentoo revision. It matches runtime dependency USE to the
package snapshot and checks binary SHA-256, compressed offsets and sizes,
and BINPKGMD5. The runner installs these exact GPKGs with Portage, without
dependency solving. Runtime rows describe linked dependencies and can omit
build requirements. The verified base supplies common dependencies.

## Reading results

Inspect recaptured/category__PF/build.log and verify.log. A successful
producer.json selects final GNU ld records by name, excludes probes and
checks the SHA-256 of stored inputs and DWARF producers of direct package
objects with the shared debug checker. Static archive members are outside
that producer test. Raw links-bfd directories can contain probes. Never
treat a successful compile or producer screen as replay evidence. Keep
all outputs private pending replay, license, notice and packaging checks.

## Package-specific choices

* picp's picsnoop/serial.c includes termio.h, removed in the base glibc.
  Give just this guest a compatibility header including termios.h and
  sys/ioctl.h. Select picp, picsnoop and fixchksum, excluding the two
  conversion helpers.
* libiconv's loop_wchar.h redeclares mbrtowc with empty parentheses.
  Pass -std=gnu17 via CPPFLAGS so GCC 16 accepts the old declaration.
  The compile targets are libcharset.so.1.0.0, libiconv.so.2.6.1 and
  iconv_no_i18n. The installed iconv is linked later. This compile-only
  run does not resolve the ebuild's glibc blocker for installation.
* maxcso links the recorded lz4 binary and base libuv and zlib. Its
  Windows-only source files can produce empty objects on Linux. Use
  the pilot's -g3 and both -fno-eliminate-unused-debug-* options.
* whitespace needs GHC, random and splitmix plus dos2unix for the
  haskell-cabal prepare phase. Install GHC first and rebuild the package
  cache. Pass -O0 -g through HCFLAGS as well as CFLAGS and CXXFLAGS.
  Select wspace alone, excluding Cabal setup.
* libzia needs GTK after Pango and X11 for its input method cache update.
  Install xorg-proto for development headers, check the pkg-config modules
  and retain debug information for conditional code as for maxcso.

The exact build-only dependencies dos2unix-7.5.6 and xorg-proto-2025.1
are absent from the runtime packs for these targets. stage.py pins the
upstream source archives by SHA-256. Portage checks their Manifest digests
and builds the pinned ebuilds before the target capture. Pass one or more
records/installed.json paths to audit.py to compare the 304 common base
CPVs, BINPKGMD5s and USE strings against all five release snapshots.

## Known limit

The Whitespace compile succeeds with the pinned inputs. Its GHC 9.8.4
DW_AT_producer omits both flags. The producer check rejects wspace and
run.sh returns nonzero for a batch containing that rejection. Inspect
verify.log for the record and producer. Do not count the compile as a
confirmed debug recovery. Cabal command lines alone cannot pass the check.

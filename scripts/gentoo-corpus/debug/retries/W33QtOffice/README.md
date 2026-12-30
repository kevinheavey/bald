# QtOffice debug retries

From the Bald root on Linux amd64 with glibc 2.28+, use CPython 3.12,
uv, GNU readelf, curl, zstd, tar and a disposable Docker daemon on
/var/run/docker.sock. Give the cache one writer. Keep the cache and
all runs in a private directory outside Git.
Allow 15 GiB of free space for a run with Docker's vfs storage driver.

```bash
set -euo pipefail
umask 077
r=$PWD/scripts/gentoo-corpus/debug/retries/W33QtOffice
w=$(mktemp -d)
echo "$w"
export UV_CACHE_DIR="$w/uv-cache"
uv --no-config venv --python "$(command -v python3)" "$w/venv"
uv --no-config --system-certs pip install --python "$w/venv/bin/python3" \
    --only-binary :all: --require-hashes -r - <<'WHEELS'
pyarrow==27.0.0 --hash=sha256:b7c4215d1230d7af4f53c88010bd94a30d91c5b6fc75b4e2dbc49dd366e9fd69
pyelftools==0.32 --hash=sha256:013df952a006db5e138b1edf6d8a68ecc50630adbd0d83a2d41e7f846163d738
zstandard==0.25.0 --hash=sha256:5a56ba0db2d244117ed744dfa8f6f5b366e14148e00de44723413b2f3938a902
WHEELS
export PATH="$w/venv/bin:$PATH"
python3 -B "$r/stage.py" "$w/cache" --fetch
bash "$r/run.sh" "$w/cache" "$w/run"
QT_OFFICE_RUN="$w/run" python3 -B "$r/test_w33_qt_office.py" -v
```

Only the private Python setup and `--fetch` need public network access.
For an offline plan or one new run, reuse that cache with fresh output paths.

```bash
cpv=app-text/qpdfview-0.5_p20240423
python3 -B "$r/stage.py" "$w/cache" "$cpv" --stage "$w/plan"
bash "$r/run.sh" "$w/cache" "$w/retry" "$cpv"
python3 -B "$r/verify.py" "$w/retry/seeds/${cpv/\//__}/retry.json" \
    "$w/retry/results/$cpv/corpus"
python3 -B "$r/../../producer_gate.py" --captures "$w/retry/results/$cpv/corpus" \
    > "$w/producers.json"
```

Both `stage.py` and `run.sh` accept multiple distinct exact CPVs. Supply
them before `--fetch` or `--stage`. Without QT_OFFICE_RUN the tests use
fixtures and skip the five-capture comparison. The optional producer
screen also checks non-probe build helpers, including FocusWriter's.

## Inputs and isolation

The release is `kheavey/gentoo-linker-corpus` at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`. The checksum list for
`gentoo-debug/recovery-20261230/w001/part-01` pins the capture scripts
and provenance. The checkout's collect.py and ld-capture.py must match
the pilot. Its filter runs on the verified base tar
`856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`.
The Gentoo tree is `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.

The shared sources.py checks `kheavey/gentoo-linker-corpus-sources`
at `d816a027f196fc4fa25e17e3fa50815deac0e394`. Staging requires the
release USE set and checks ebuilds, patches and DIST entries against the
tree. The retry keeps the original Gentoo patches and release package.use.

Staging joins packages.parquet installed records to runtime.parquet
dependencies on the pilot base. It checks CPV and USE, fetches the byte
ranges in objects.parquet and verifies size, SHA-256 and BINPKGMD5.
Each `seeds/category__PF/retry.json` records all provider versions, hashes
and the runtime package used to locate each object. The PLANS constants in
stage.py pin the SHA-256 of each sorted plan. Together the five builds
use 54 distinct GPKGs. Portage merges the selected binaries with
dependency resolution disabled.

* All five use qtbase-6.11.3-r2. QDirStat adds qt5compat-6.11.3.
  The other four need Linguist tools. Take qttools-6.11.3 from
  app-editors/texworks-0.6.11 and require each target's recorded MD5.
  FocusWriter uses hunspell-1.7.2-r1 and qtmultimedia-6.11.3.
  VYM uses qtdeclarative-6.11.3 and qtsvg-6.11.3 with dbus disabled
  on VYM. The pinned vym-2.9.568 ebuild selects upstream commit
  d1ba122d89c1c580f26f3535d264250a4d5d6b64. Its src/version.h reports
  2.9.569. The package identity here is the exact Gentoo CPV.
* qpdfview failed with both release linkers and has no runtime row.
  app-text/diffpdf-2.1.3-r4 supplies the Qt and poppler-26.09.0[qt6]
  dependencies. VYM supplies qtsvg. Both sets match qpdfview's installed
  records. Keep dbus, pdf, sqlite and svg enabled. The ebuild names
  Bazaar revision 2162 with the older archive name qpdfview-0.5_p2.tar.gz.
* qps uses liblxqt-2.4.0, libqtxdg-4.4.0 and kwindowsystem-6.31.0[X].
  Build dev-util/lxqt-build-tools-2.4.0 and x11-base/xorg-proto-2025.1
  in the guest. Their upstream distfiles are absent from the source
  release. stage.py pins both upstream URLs and SHA-256 values. Portage
  checks the pinned tree Manifests.

Each CPV gets a fresh guest with no network, no mounts, an empty Docker
client configuration and no host environment passed through. The runner
uses docker cp and removes its containers and imported image. The pilot
checks the amd64 23.0 profile, uses GCC 16.2.1_p20260926 and GNU ld.bfd
2.47, and runs `ebuild clean compile` with `-O0 -g -pipe` and `-j4`.
The `-Wl,-O1` in LDFLAGS applies to the linker. No target is installed
or run. The checked Docker settings are in `results/$cpv/isolation`.
Keep the exit status, build.log, verify.log, corpus, evidence.json
and corresponding seed together. Failed attempts return nonzero.

## Evidence

The pilot copies compile-phase A from `archives` into effective.json.
verify.py compares these names with Portage's target_distfiles and the
locked source recipe. It also checks the guest distfile SHA-256 after
the build, USE, compiler and linker settings, installed providers and
key link input owners.

Each final link must have captured inputs with matching sizes and hashes.
The compiled ELF must match the record, contain .debug_info and have the
same DWARF producers and counts as its direct objects. Every unit must
identify the pinned GCC and have final optimization and debug flags
`-O0` and `-g`.

A fresh guest receives the captured records, input store and evidence.
It restores each selected link into an empty chroot, copies in the base's
hash-checked ld.bfd and its loader and libraries, and replays the recorded
arguments. The guest checks output hashes against the records and evidence
files before writing `replay/replayed.json`. Any mismatch fails the run.
The replay guest receives no final ELFs from the builds. This is a local
GNU linker check for these non-LTO jobs. The separate bubblewrap packaging
check, Bald replay, license and notice review and publication remain
outside this recipe.

## Failed attempts

* qpdfview initially built both plugins but failed to link the application.
  libQt6Svg.prl requests /usr/lib64/libGLX.so and /usr/lib64/libOpenGL.so.
  Neither file was present. Add media-libs/libglvnd-1.7.0[X] and its
  x11-libs/libXext-1.3.7 dependency using the installed and runtime
  records of app-accessibility/kontrast-26.08.3. These two additions
  were absent from qpdfview's snapshot.
* With LXQt build tools alone, qps failed at CMakeLists.txt:24.
  KF6WindowSystem requested X11 and FindX11 lacked X11_X11_INCLUDE_PATH.
  libX11-1.8.14 was already installed. xorg-proto supplies the missing
  headers.
* FocusWriter compiled, but the first evidence check rejected an extra
  link. Its resources/symbols/CMakeLists.txt builds a helper for the
  optional symbols target. Exclude only `resources/symbols/generate` on
  this CPV. The default build does not request the symbols target.
* VYM built with the pilot flags. Its final ELF had 124 units for 125
  direct objects. The source glob includes src/version.cpp, now just a
  comment. GCC emitted .debug_line and no .debug_info in that object.
  Retaining unused types and symbols did not help in a separate GCC
  probe of this file. The macro debug options `-g3 -g` retained a unit
  with the final `-g` and `-O0` recorded. Use MYCMAKEARGS to load the
  pinned vym.cmake through CMAKE_PROJECT_INCLUDE. Check the source hash
  and append those options to this one file. Keep the object on the
  link line. The new version.cpp.o had 39 bytes of .debug_info and
  `-g -g3 -g -O0` in DW_AT_producer. The other 124 object hashes were
  identical to the control. Reject missing macro DWARF or `-g3` elsewhere.
* As a negative replay control, changing just the recorded qps output
  hash to 64 zeroes in a private copy gave exit 1 and
  `replay differs: qps`. The good capture was left unchanged.

## Observed builds

All five ebuilds returned zero after the fixes. Each of the 444 direct
objects contributed one compilation unit with final `-g` and `-O0`. GPKG
counts exclude the base and the two qps dependencies built from source.

| Exact CPV | GPKGs | Compile A | Output | Units | .debug_info bytes |
| --- | ---: | --- | --- | ---: | ---: |
| app-editors/focuswriter-1.8.10 | 41 | focuswriter-1.8.10.tar.bz2 | focuswriter | 66 | 23027381 |
| app-text/qpdfview-0.5_p20240423 | 39 | qpdfview-0.5_p2.tar.gz | libqpdfview_image.so | 3 | 1121031 |
| app-text/qpdfview-0.5_p20240423 | 39 | qpdfview-0.5_p2.tar.gz | libqpdfview_pdf.so | 7 | 3029618 |
| app-text/qpdfview-0.5_p20240423 | 39 | qpdfview-0.5_p2.tar.gz | qpdfview | 55 | 20175124 |
| sys-apps/qdirstat-2.0 | 32 | qdirstat-2.0.tar.gz | qdirstat | 166 | 47585977 |
| x11-misc/qps-2.13.0 | 40 | qps-2.13.0.tar.xz | qps | 22 | 8977490 |
| x11-misc/vym-2.9.568 | 34 | vym-2.9.568.tar.gz | vym | 125 | 49545901 |

The five source archives have these pinned SHA-256 values.

```text
fe12169b38e53a3137d69009a678bbd8e78fb39a335b70c04cd2f08306728a8c  focuswriter-1.8.10.tar.bz2
7ff2d383b62b1f1f9dadca4828328f44df15ab591ef813c638a6bbe14d5e490f  qpdfview-0.5_p2.tar.gz
a0b2ba91caf68ec4ee7705d5063bc542ac8aea4d421451103245c69d272bf19f  qdirstat-2.0.tar.gz
d6f236fcafe16611b88c468502665dd5e9c73aa18eae0666e8ca9062ef5a471e  qps-2.13.0.tar.xz
5a5f3178b9d4805a821170eaaaa74d6462d03ac2540ff73c9afa3f7616ee0e9a  vym-2.9.568.tar.gz
```

These output SHA-256 values identify one successful capture per package.
A new build can differ. Replay must match the output of its own build.

```text
b4072605592e88f117583a7b94706e2378535dc75c319d258042c2b3143d83ac  focuswriter
26b34547b69d56b1b2fad9fcd512d6010b9aca39fb474f85c8bb84bb7fd8b4dd  libqpdfview_image.so
41e157415ae8cbc8afc4d8859f0440b838a9f70e9ca7d81cfef377371940ad77  libqpdfview_pdf.so
a5301f5e545fdca0927c9566ef48c6fa26b78bbff7c38f9d44b9dfcfbb5fb8a5  qpdfview
b10a85768828d0609ff434ba413962659b01c9c95cc7568f95d28106af63cd0f  qdirstat
7df57c84c809d6e060aaf5645f4b5edf915c95e98ecac716d5de0318c8b08246  qps
42fd65ad2cf9f71122fa369ccf1b41d5994e328da5c30638198ab5dd3433291f  vym
```

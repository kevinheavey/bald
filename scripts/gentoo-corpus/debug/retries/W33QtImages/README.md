# W33 Gentoo debug retries for Qt image tools

Run from the Bald root on Linux amd64. Use a disposable local Docker daemon
at `/var/run/docker.sock`, Bash, GNU readelf and ar, curl, zstd, uv and Python 3.12.
Keep a private, single-writer directory outside Git for the cache, captures
and logs. Allow space for a 2.28 GB base tar, the imported image, a working
container and debug objects.

```bash
set -euo pipefail
umask 077
unset HF_TOKEN HUGGING_FACE_HUB_TOKEN
r=scripts/gentoo-corpus/debug/retries/W33QtImages
w=$(mktemp -d)
echo "$w"
export UV_CACHE_DIR="$w/uv-cache"
uv venv --no-project --python "$(command -v python3.12)" "$w/env"
uv pip install --python "$w/env/bin/python" --only-binary :all: \
    pyarrow==27.0.0 pyelftools==0.33 zstandard==0.25.0
export PATH="$w/env/bin:$PATH"
python3 -B "$r/test_w33_qt_images.py"
python3 -B "$r/recipe.py" "$w/cache" --fetch

# Offline from here. Use a new output directory for every attempt.
python3 -B "$r/recipe.py" "$w/cache" --stage "$w/plan"
bash "$r/run.sh" "$w/cache" "$w/run"
W33_QT_IMAGES_RUN="$w/run" python3 -B "$r/test_w33_qt_images.py" -v
python3 -B scripts/gentoo-corpus/debug/producer_gate.py \
    --captures "$w/run/recaptured" > "$w/producers.json"
```

The separate stage command is optional. The runner stages and verifies the
same inputs again. The live test expects all four captures. Only virtual
environment setup and fetch need public HTTPS. To retry just qimgv from
that cache, run the following command with a fresh output path.

```bash
bash "$r/run.sh" "$w/cache" "$w/qimgv" media-gfx/qimgv-1.0.2_p20250721
```

## Input selection

* Public `kheavey/gentoo-linker-corpus` at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
  `gentoo-debug/recovery-20261230/w001/part-01`. The Qt retry helper pins
  the pilot checksums and root runtime index. Pilot provenance verifies
  packages.parquet, objects.parquet, the capture tools, Gentoo tree
  `57dec8dc002a965c647f8d7acd4ffb459e7a31fc` and base tar SHA-256
  `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`.
* Public `kheavey/gentoo-linker-corpus-sources` at
  `d816a027f196fc4fa25e17e3fa50815deac0e394`. Use the exact release
  USE set `abi_x86_64 amd64 elibc_glibc kernel_linux` to select the source
  configuration. Compare the ebuild, patches, metadata and DIST entries
  with the Git tree. Keep Gentoo's patches and the pilot helpers unchanged.

| Exact CPV | Compile A | Distfile SHA-256 |
| --- | --- | --- |
| media-gfx/converseen-0.15.2.2 | converseen-0.15.2.2.tar.gz | `9d75fa4df324ce9c6c6f3a61982cde19ff5d587945c85df21ab75f81296bb215` |
| media-gfx/phototonic-3.3.0 | phototonic-3.3.0.tar.gz | `8acffbce557a21b1f1fcf9919365bbc0b4f2dc857259b7311ab654738358834c` |
| media-gfx/qimgv-1.0.2_p20250721 | qimgv-1..tar.gz | `4ed306763114fd8a1f09c905619efb8deea4179bac554fda7133dfc2f5ffc0d6` |
| media-gfx/scantailor-advanced-1.0.19 | scantailor-advanced-1.0.19.tar.gz | `db41c3a1ba0ecfc00a40a4efe2bcc9d2abb71ecb77fdc873ae6553b07a228370` |

qimgv's ebuild uses the first eight characters of `P` before `.tar.gz`.
Preserve both dots. The pilot hook records A in the compile phase.

## Recovering the providers

Each `media-gfx__PF/retry.json` records the selected GPKG versions, USE,
SLOT, build time, BINPKGMD5, SHA-256 and pack ranges. Match the release
runtime dependencies to the exact build's installed records. Resolve the
extra build tools through other runtime roots at the same revision.
`PLAN_SHA256` in recipe.py pins each complete plan including the source
recipe, provider identities, compiler tools, flags and any substitutions.
Both staging and verification check this lock. The guest checks the GPKGs,
actual cached distfile and ld.bfd against SHA-256 before and after capture.

* Converseen uses QtBase 6.11.3-r2 without OpenGL and ImageMagick 7.1.2.38
  with C++. Get the matching QtTools 6.11.3 with Linguist from
  `app-crypt/xca-2.9.0-r2`.
* The other three use the OpenGL, Wayland and libproxy build of QtBase
  6.11.3-r2. Phototonic needs qmake6 from QtBase and Exiv2 0.28.9. qimgv
  and ScanTailor need QtSvg 6.11.3. ScanTailor also needs TIFF 4.7.1,
  libjpeg-turbo 3.1.4.1, libpng 1.6.59-r1 and Boost 1.91.0-r3. The
  `app-admin/logstalgia-1.1.4` root supplies the matching Boost package.
* For qimgv and ScanTailor use QtTools 6.11.3 from
  `dev-qt/qt-creator-20.0.2`, with identical USE, slot and QtBase binary.
  This is a build-tool substitution. The original BINPKGMD5 values
  `2a789331a2da338061544e00267a4648` and `a509fe422d4ab79de1da045655e5a292`
  respectively differ from the public provider's
  `f358334ca7690a9066d4493382bcd587`. Preserve both original identities
  in the respective plans and accept only the pinned replacement below.

| Selected provider | SHA-256 of GPKG |
| --- | --- |
| dev-qt/qtbase-6.11.3-r2 without OpenGL | `e75420888997abb068cfa5c6ab800076fa711bd964c41e99a2a0431d841826ea` |
| dev-qt/qtbase-6.11.3-r2 with OpenGL | `60aa1068f14ae0cc5a2d1d1bb475220eaeabee5ab59abf53d0a771e2ed0c37a4` |
| dev-qt/qttools-6.11.3 from xca | `b419f382c49309d64e569d39eef13c71415f3fe918fb7299246ef7db18bb6f84` |
| dev-qt/qttools-6.11.3 from qt-creator | `e3db82cf2f4f4263c39dee3b44d3b577d332850f82fdeb7895d2cc504f2e54a8` |
| dev-libs/boost-1.91.0-r3 from logstalgia | `aab41e38c1b46899c064fe5a87422b07437872b0c688f14bc73d1724410d41ae` |

## Capture and evidence

Each guest starts from the pilot-filtered base, with no Docker mounts,
network access or forwarded credentials. Copy only the prepared inputs.
Portage merges local binary packages with dependency resolution disabled.
This restores build providers and their VDB ownership records. The four
builds added 34, 38, 38 and 40 packages to the 304 base packages, omitting
30, 32, 31 and 32 entries from the respective release job snapshots after
excluding the targets. All installed identities matched the release except
the two QtTools differences above. Neither replacement owned a link input.
These subsets suffice for compilation. Runtime closure remains untested.

Run `ebuild clean compile` with the amd64 23.0 profile, GCC 16.2.1_p20260926,
GNU ld 2.47, C/C++ flags `-O0 -g -pipe` and the profile LDFLAGS
`-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs`. The linker option
`-Wl,-O1` does not set compiler optimization. For Converseen append `-g3`
to CXXFLAGS through a target-specific package.env entry.

Under `recaptured/media-gfx__PF`, keep build.log, archives, effective.json,
records, store, final.path and final.elf private. Inspect qt-images.json
for the selected compile link, exclusions, source name, object digests and
producer counts. Check all direct objects and all linked compilation units,
including those from ScanTailor's static libraries. A separate fresh guest
restores the recorded inputs with the corpus replay helper and runs the
pinned GNU ld in a chroot. relink.json records its matching output hash.
The runner stops before installing, starting or testing any application.
Notice review, official replay, packaging and publication are separate.

## Attempts and results

Three configure-only controls each used a fresh guest and omitted one
provider. All three exited 1.

* Without QtTools, Converseen failed at CMakeLists.txt line 26 looking
  for Qt6LinguistTools.
* With just qimgv's runtime providers, qimgv/CMakeLists.txt line 54
  failed on `qt_add_lupdate`. Its ebuild omits the QtTools dependency.
* With QtTools but no Boost, ScanTailor failed at CMakeLists.txt line
  196 looking for Boost headers, unit_test_framework and prg_exec_monitor.

The first Converseen build returned zero with the default flags. Only 42
of 46 direct objects had DWARF. Qt generated empty moc files for
cachingsystem, globals, magickdefine and sizeutil. GCC's unused-debug
retention switches alone did not fix an empty C++ input. Adding `-g3` for
Converseen C++ retained a compilation unit for each while keeping literal
`-g` and final `-O0`.

The initial all-unit check rejected qimgv. Its main.cpp calls `atexit`.
The linked ELF has **one extra system unit** compiled with `-O2` by
GCC 15.3.0. Verify the captured glibc 2.43-r7 owner and the pinned hashes
of /usr/lib64/libc_nonshared.a and its atexit.oS member. Require the extra
unit's name, compilation directory and producer to match that member.
Reject all other external units. No target producer exemption applies.

Two exploratory invocations exited 127 after collection because the driver
was edited while running. The table below comes from a fresh, uninterrupted
run. All four builds and all four clean GNU ld relinks returned zero.
Each relink reproduced its captured output SHA-256.

| Output | GPKGs | Direct objects | Target units | .debug_info bytes | Configure probes |
| --- | ---: | ---: | ---: | ---: | ---: |
| converseen | 34 | 46 | 46 | 11789354 | 5 |
| phototonic | 38 | 45 | 45 | 16406942 | 0 |
| qimgv | 38 | 121 | 121 | 44352256 | 5 |
| scantailor | 40 | 23 | 339 | 88420328 | 8 |

Every target unit recorded `-g` with final optimization `-O0`.
Phototonic's qmake repeated both flags. ScanTailor linked 13 local static
archives, contributing 316 additional target units. In a separate member
audit, 326 of 327 archive members contained a compilation unit. The unused
FilterOptionsWidget.cpp.o in libcore.a came from a comments-only source.
It had no code, linkable symbol or .debug_info. All 339 linked units
matched direct objects or archive members by source, directory and producer.
The 13 archive hashes changed on rebuilding. A byte comparison isolated
the differences to ar timestamps. All member payloads and the final ELF
were identical. Keep the original unmodified archive bytes for replay.

The math_tests, imageproc_tests and core_tests links are excluded from the
application counts. The producer gate includes their 30 direct objects.
One configure probe failed in each of Converseen and qimgv and two in
ScanTailor. All four invoked ld.bfd with no input files. They are excluded
from the application links.

Observed output SHA-256 values identify captures. Fresh builds may differ.
A relink must match the output from its own capture byte for byte. As
a negative control, a separate relink with a deliberately wrong expected
SHA-256 in a copy of Converseen's evidence failed the comparison.

```text
9a5c44ca79075b311f6995cca0ef211be930ad70a2a4170159d0d2b2b59fe19f  converseen
b51e41f6fda4ea2b2e235acca7b020b38ca7945d2697ac73fb03d714d62a4b55  phototonic
f835a60aead4b926239535c76d3f77f64d6fe422be55326eb79295cd8f667a01  qimgv
734649d4a599805c26f441068113ceb90d0cde4a0b7c1163482a2241d9a22647  scantailor
```

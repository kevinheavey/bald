# Expat 2.11.0 shared input review

The shared input for `dev-libs/expat-2.11.0` is the **base** copy of
`/usr/lib64/libexpat.so.1.14.0`. The release target at the same CPV
installed different ELF files. Neither of the two requested pilot links
uses Expat. The evidence below can help identify this dependency in other
captures. No owner, role or redistribution decision is issued.

## Reproduce privately

Run these commands from the Bald checkout root on Linux. Allow about
820 MB of anonymous HTTPS downloads and 4 GiB of scratch space. Use curl
with HTTP range support, Bash and uv. The tested interpreter is Python 3.13.15.

```bash
set -euo pipefail
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/W36Expat
work=$(mktemp -d)
uv venv --python 3.13 "$work/env"
py="$work/env/bin/python"
uv pip install --python "$py" duckdb==2.0.1 pyarrow==27.0.0 pyelftools==0.33 zstandard==0.26.0
"$py" -B "$p/recover_expat.py" --fetch "$work/cache" "$work/review"
"$py" -B "$p/recover_expat.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
export W36EXPAT_CACHE="$work/cache"
"$py" -B -m unittest discover -s "$p" -p 'test_w36_expat*.py' -v
```

Only `--fetch` can download missing inputs. It reuses the
[Flex release reader](../Flex/recover_flex.py) and its content-addressed
files. Existing files must match their pins. Keep the completed cache
immutable. Always choose a fresh output path and discard partial results
after errors. The tools read archives in place and never source an ebuild,
run a captured command or execute a recovered binary. Keep the cache,
reports, contact details and all captures outside Git and publication staging.

| Private output | SHA-256 |
| --- | --- |
| `base-recipes.json` | `81f213f9a1bdeb295481b17b8fe78c7dae3e02f8ed26980fc706447c59f838b8` |
| `references.json` | `f317d0f042a476c2ea4e4ab872995153acb9ef168cc82c4f4eb2c5afe2c13a5c` |
| `evidence.json` | `98351a9d747b8e4443089ecefbdb2e90ebb839c903f0afdd336c8fce10a4676b` |

`evidence.json` covers the first two hashes, pack coordinates, installed
inventories, source checks, role evidence and notice paths under `W36Expat/`.
`references.json` identifies each release or sample observation by index,
case, consumer, zero-based input position and raw path. Look up the digest,
size, real path, ordered links and issues under `inputs` in the evidence.
See [private binding](binding36.md) before using this material with a capture.

## Source and package identity

* The [pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
  is `gentoo-debug/recovery-20261230/w001/part-01` at
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`. Its provenance cites
  `40f33a94d8b040ddd770db6f50aab95fea256127`. The extractor checks its
  release file hashes against the requested revision and pinned manifests.
  The two pilot cases cover genromfs and fetchlog with 38 inputs in total.
* The [source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
  at `d816a027f196fc4fa25e17e3fa50815deac0e394` lacks this CPV in
  `sources`, `configurations` and `variants`. Its manifest lacks the
  package directory and source archive. It supplies the generic license
  texts and hashes of the nine inherited eclasses.
* The [Gentoo tree](https://github.com/gentoo/gentoo/tree/57dec8dc002a965c647f8d7acd4ffb459e7a31fc/dev-libs/expat)
  is `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`, tarball SHA-256
  `a7a45c78c6961a6fd90fae0e8f034ba3a60c0baaafbdd5ddaf88cd9af6ab6ce0`.
  The extractor checks its commit comment, DIST rows, ebuild and
  `metadata.xml` against the embedded tree and expanded Manifest. It
  checks the Portage metadata cache, including the eclass checksums.
  Both installed ebuilds match SHA-256
  `ad37d338c4b3b0415e6467dd57552a6ca75776e2016c1f61776ff8c356e979c8`.
* Both saved environments select `expat-2.11.0.tar.xz`. The
  [R_2_11_0 release](https://github.com/libexpat/libexpat/releases/download/R_2_11_0/expat-2.11.0.tar.xz)
  and [Gentoo mirror](https://distfiles.gentoo.org/distfiles/ff/expat-2.11.0.tar.xz)
  agree byte for byte, 559,812 bytes with SHA-256
  `61e7614b602201c28a189dafee78f5bceaee192bbde46a930752ff09cf5542fa`.
  The DIST size, BLAKE2B and SHA512 match. Recipe
  `dev-libs/expat-2.11.0@dadeecee85d083cc` in
  `gentoo-debug/recovery-20261229-b/w022/part-02` agrees on the archive,
  tree files, installed ebuild and settings. Its COPYING and AUTHORS
  match the tarball exactly.

Both builds have EAPI 8, slot `0`, LICENSE `MIT`, effective RESTRICT
`test` from `!test? ( test )`, USE `abi_x86_64 amd64 elibc_glibc kernel_linux unicode`
and `-O2 -pipe`. The pinned package directory has no local patches.
The ebuild edits a shell interpreter, copies the source for `XML_UNICODE`,
renames build targets, runs `eautoreconf` there, builds just the wide
library in that copy, adjusts its pkg-config entry and removes `.la` files.
The checker compares the saved settings and installed files. It performs
no patch replay, rebuild or reproduction of the installed bytes.

## Installed roles

The complete root pack 00004 and its sole decompressed base tar were
verified. The base tar SHA-256 is
`856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`.
For packs 00009 and 00067 the extractor verifies only the inclusive spans
in [expat_index.py](expat_index.py), tar headers, member coordinates, zstd
frames, raw sizes and hashes. The target GPKG SHA-256 is
`bf96c85c7c9c42f4fa41e726f55a9a8482d997f4c6c6c6a76e9d5096b2982aae`.
Its inner Manifest covers the metadata and image archives.

| Installation | BUILD_TIME | glibc RDEPEND | Repository revision |
| --- | --- | --- | --- |
| Base VDB | `1795972432` | `>=sys-libs/glibc-2.43-r4` | empty `REPO_REVISIONS` |
| Release target | `1797418551` | `>=sys-libs/glibc-2.43-r7` | pinned Gentoo tree |

The base has BUILD_ID `1` and BINPKGMD5 `41a21e6365030eafa17c5ef7119a309a`.
Its historical repository and build-time eclasses remain unknown.
Both inventories have 19 regular files and four symlinks. The extractor
checks unique base VDB claims, both CONTENTS files, MD5s, symlink targets,
ELF properties and `NEEDED.ELF.2`. Only the three ELF files differ in
content. Two headers and seven documentation files match the source after
applicable bzip2 decompression. The generated `expat_config.h` changes
`HAVE_CXX11` from defined to undefined.

| Installed file | Base bytes | Release target bytes | Release link case |
| --- | ---: | ---: | --- |
| `/usr/lib64/libexpat.so.1.14.0` | 210,960 | 203,608 | `a38e1ba17701c18b5eeb6714` |
| `/usr/lib64/libexpatw.so.1.14.0` | 210,960 | 203,488 | `9aafe42aee0938afd4be65d0` |
| `/usr/bin/xmlwf` | 39,008 | 36,000 | `cad2c163f1ca003f26d26ef8` |

For each library the unversioned `.so` and SONAME `.so.1` point directly
to the corresponding regular file. The pkg-config entries name `-lexpat`
and `-lexpatw`. Both libraries need libc and export the 86 function names
in `lib/libexpat.map.in` with DTD/GE enabled. They lack ELF version
definitions. Each `xmlwf` needs the narrow library and libc and imports
41 Expat names. There are no static archives.

The three successful x86-64 LLD links match the release target by runtime
path and build ID. Each recorded pre-install hash differs from the installed
hash. The `xmlwf` input contains the pre-install narrow DSO, whose build ID
and `.text` hash match the target image. The other two pre-install outputs
were checked by metadata only. Across the three links, 23 local object
occurrences cover 17 distinct objects and 13 C filenames. Their `STT_FILE`
names agree with the source tree and Makefiles. Filenames and build IDs
cannot establish the exact source bytes compiled into an ELF.

## Shared use and debug evidence

Only the narrow base digest
`f982d32012ed69bb0fd55593d75ff9b338bfdea829fe92f3a2608f60df45b0f6`
appears as an installed shared object in the release index. Its unpacked
bytes match the base file claimed at CONTENTS line 17.

| Raw release spelling | Cases |
| --- | ---: |
| `/usr/lib64/libexpat.so` | 748 |
| `/usr/lib64/libexpat.so.1` | 57 |
| `/usr/lib64/libexpat.so.1.14.0` | 16 |
| `/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libexpat.so` | 19 |
| `/usr/lib/gcc/x86_64-pc-linux-gnu/15/../../../../lib64//libexpat.so.1` | 1 |

**Withhold case `a30b05e29f5ebd1cc1a5eb1c`.** Its GCC 15 directory is
missing in this base. Lexical normalization would hide that gap. Three
sample debug parts at the same pin add 41 observations and three further
verified spellings. Keep the original slashes, traversal and link order.

The 841 release cases come from 111 consumers. Their full-build dependency
snapshots agree on Expat slot, USE, BUILD_TIME and BINPKGMD5. They cannot
establish the installed state of the 384 test-build cases. The release
roles comprise 277 tests, 246 build-internal links, 227 shipped links and
91 configure probes. Twelve links failed. Of the shipped links, 220 have
225 recorded runtime paths, including six paths for one Mesa link. Six
`dev-vcs/git-2.56.1` cases lack a runtime output mapping and
`sci-libs/vtk-9.5.2` lacks a runtime row. Literal `-lexpat` occurs in
567 argument lists, the exact input path in 215 and neither in 59.
Reading an input does not prove that a linker retained it or an executable
loads it.

The older `gentoo-debug/pilot-20261228/libraries` part is also read at
the requested revision. Its own provenance cites release
`11495d26c4354d32ec5e930582b52be9873fca7f` and sources
`ca43e0f2ee04a3ec2289c196d975ad119337cb63`. The tree, base, archive,
ebuild, USE, LICENSE and RESTRICT agree. All seven Expat GNU ld debug
links are published as `build-internal`. The [role helper](../../role-evidence.md)
finds exact release paths for both libraries and `xmlwf` with role
`shipped`, plus three examples and `gennmtab` with role `build-internal`.
`debug_target.hints` preserves the published labels and suggestions with
`role` unset. There is no proof of debug installation.

The full small debug pack supplies 27 direct objects and the narrow DSO
used before installation. The DWARF 5 compilation units name 17 C files.
Their line tables name 34 local source and header files. The extractor
maps those names to archive members, including the wide source copy.
The recorded member hashes describe the release archive. There was no
comparison to the compiler's working files.

## Notices to review

* `owners` contains the verbatim COPYING, AUTHORS and README, plus the
  initial comments of all 50 C and header files under `lib/` and `xmlwf/`.
  Each excerpt spans bytes `[0, byte_count)` of the named archive member.
  This includes optional implementations. Preserve the 1998–2000 Thai
  Open Source Software Center Ltd and Clark Cooper and 2001–2025 Expat
  maintainers notices in COPYING. Individual files have additional credits
  through 2026. Gentoo's generic MIT text includes optional X11 advertising
  language absent from COPYING.
* `xmlparse.c` includes `lib/siphash.h`. Both parser debug line tables name
  it. Keep its separate CC0-1.0 dedication, William Ahern attribution and
  modification history. The owner retains effective LICENSE `MIT` with
  both generic texts. Check all applicable terms independently.
* `debug_target.internal_notices` holds the four example and generator
  headers separately. `documentation` has the GNU FDL 1.1 text, the
  `xmlwf` manual source and output, HTML and CSS. `doc/xmlwf.xml` specifies
  GNU FDL 1.1. `ok.min.css` labels OK.css 1.2.0 and normalize.css 8.0.1
  as MIT and references an external Inter stylesheet. External resources
  and their attribution were not audited. Review documentation, generated
  files, build tools and other third-party materials for the actual scope.

## Optional detached signature check

This separate check used GnuPG 2.4.7 on 2026-12-30. It returned `VALIDSIG`
for the 2026-11-23 signature with signing subkey
`CB8DE70A90CFBF6C3BF5CC5696262ACFFBD3AEC6` and primary fingerprint
`3176EF7DB2367F1FCA4F306B1F9B0E909AF37285`. It also returned `EXPKEYSIG`
for a key that expired on December 28. The downloaded public key is
independent of the extractor's pins. Verify identity and trust separately.

```bash
sig="$work/signature"
mkdir -m 700 "$sig"
file=expat-2.11.0.tar.xz
url=https://github.com/libexpat/libexpat/releases/download/R_2_11_0
subkey=CB8DE70A90CFBF6C3BF5CC5696262ACFFBD3AEC6
curl -qfsSL --proto '=https' "$url/$file.asc" -o "$sig/$file.asc"
curl -qfsSL --proto '=https' "https://keys.openpgp.org/vks/v1/by-fingerprint/$subkey" -o "$sig/key.asc"
echo "544259c7f1d6772f61c9b56eac0e5935e9f86b4cfbb53e2690ab9988cce781f1  $sig/$file.asc" | sha256sum -c -
gpg --no-options --homedir "$sig" --batch --dearmor -o "$sig/key.gpg" "$sig/key.asc"
gpg --no-options --homedir "$sig" --batch --no-auto-key-retrieve \
  --no-default-keyring --keyring "$sig/key.gpg" --status-fd 1 \
  --verify "$sig/$file.asc" "$work/cache/dist/$file"
```

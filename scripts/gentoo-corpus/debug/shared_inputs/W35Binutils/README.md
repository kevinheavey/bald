# Installed binutils libraries for private review

This directory covers only `sys-libs/binutils-libs-2.47` on amd64. **Neither
pilot case uses this owner.** Both cases, all 38 input records, the pilot
object owners and digests, packages, licenses and base recipes were checked.
The installed files and the release observations below provide evidence for
reviewing other captures. There are no capture selections or approvals.

## Reproduce

Run from the checkout root on Linux. Allow about 3 GiB for the private cache
plus space for Python and temporary files. The fetcher uses anonymous HTTPS,
Bash, curl with range support, GNU tar, sha256sum and zstd. Extraction needs
Python 3.11+, GNU ar and GNU patch. The optional detached signature check
also needs GnuPG. Tested with Python 3.13.15.

```bash
set -euo pipefail
umask 077
p=scripts/gentoo-corpus/debug/shared_inputs/W35Binutils
work=$(mktemp -d)
bash "$p/fetch.sh" "$work/cache" --with-signature
uv venv --python 3.13 "$work/env"
py="$work/env/bin/python"
uv pip install --python "$py" pyarrow==27.0.0 pyelftools==0.32 zstandard==0.26.0
export W35_BINUTILS_CACHE="$work/cache"
"$py" -B "$p/extract_binutils.py" "$W35_BINUTILS_CACHE" "$work/pool"
"$py" -B "$p/test_w35_binutils.py" -v
```

Both Python commands work offline. The extractor also supports
`uv run --script` with its inline dependencies. Omit `--with-signature` to
use only the two corpus repositories. A missing signature directory records
`null`. A present but incomplete or invalid signature set fails extraction.
The tests skip only the public integration case when `W35_BINUTILS_CACHE`
is unset. Always use a new cache and a new output path. Discard incomplete
downloads and keep the verified cache unchanged during extraction.

## Private handoff

* The printed SHA-256 of `base-recipes.json` is
  `0654e1defc380a2040f2b05ebfb2012320c602dbeb4aef253e6229566675106e`.
  [review_metadata.py](../../review-metadata.md) accepts it via
  `--base-recipes SHA256 PATH` after independent owner selection.
* `base-evidence.json` contains the pins, the installed and target
  inventories, release object rows, notice hashes and a single `owners`
  entry. Use that entry only for a separately verified input. For
  [review_notices.py](../../review-notices.md), retain the relative
  `W35Binutils/` paths under `--sources`. Supply actual target recipes and
  capture evidence separately. The helpers' public template pins an older
  pilot. The tests exercise the installed side with an unselected dummy
  target, including the literal and rendered license rows and source checks.
* `inputs.json` records release case IDs, zero-based input positions, package,
  link role, exit status, raw and resolved paths, links, bytes by digest and
  size, matching library arguments and same-case ELF dependencies.
  `shared_paths` in the evidence lists only the canonical installed names
  and aliases of objects with the release index's `shared` flag.
* `attribution.json` maps archive members, patch hashes, source candidates,
  literal includes, half-open byte ranges of selected comments and
  permission references. The notice directory preserves the corresponding
  texts. Keep the entire pool private. It includes public contact details,
  paths and deliberately incomplete review material.

## Source and installation checks

The [corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
pilot `gentoo-debug/recovery-20261230/w001/part-01` has SHA256SUMS digest
`a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
Its provenance identifies release `40f33a94d8b040ddd770db6f50aab95fea256127`
and the [source revision](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394).
The root indexes at the requested corpus revision match those pins.
The root manifest also covers `runtime.parquet`. Pack 00004 was verified
in full, including the indexed member range. The decompressed base tar has
SHA-256 `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`.
Other packs were read only at the nine ranges in [fetch.sh](fetch.sh).
Five retrieve the four installed objects and the target GPKG. The other
four contain local inputs to the target links at their indexed offsets.
The extractor verifies each selected frame's stored size, decoded size
and SHA-256. Unused bytes between frames are outside this check.

| Selected distfile under the sources revision | Bytes | SHA-256 |
| --- | ---: | --- |
| `distfiles/5e/binutils-2.47.tar.xz` | 29,034,716 | `154ab23b60070e8f27013c22977f1129425d67d1e8acd6e13010e617811e4cff` |
| `distfiles/0c/binutils-2.47-patches-1.tar.xz` | 9,736 | `2553d9c4822c9c5a0b9f730bf489b7881a5fd65ad537f48cc3792c0a4ee91daf` |

Both match the saved `A`, exact CPV rows in `sources.parquet`, selected
USE configuration, source SHA256SUMS and Gentoo Manifest sizes, BLAKE2B
and SHA512. Four CPVs reference the same GNU archive. The separate
[GNU release](https://ftp.gnu.org/gnu/binutils/binutils-2.47.tar.xz) and
[Gentoo patchset](https://distfiles.gentoo.org/pub/proj/toolchain/binutils/patches/binutils-2.47-patches-1.tar.xz)
downloads also gave the hashes above. The optional GNU signature verified
against fingerprint `3A24BC1E8FB409FA9F14371813FCEF89DD9E3C4F` using
the public key and signature checked against the embedded Gentoo key and
package Manifests. This establishes no independent key trust, signature on
the patches or evidence of build-time signature verification.

The base VDB, saved declarations and release target agree on EAPI 8,
slot `0/2.47`, USE `abi_x86_64 amd64 cet elibc_glibc kernel_linux nls`,
LICENSE `|| ( GPL-3 LGPL-3 )` and RESTRICT `test`. The ebuild's
`!test? ( test )` applies. The separate configuration with USE `test`
is excluded. Neither `verify-sig` nor `static-libs` is enabled. The ebuild
enables shared libraries and installation of libiberty, disables programs
including ld, and handles static library cleanup separately. No assignment
to `sys-devel/binutils-2.47` follows from the common source archive.

The ebuild digest is
`890faccb03867c0079688c6f04aa5263311a6eabd4d363a870333b618e3db127`.
The installed environment.bz2 digest is
`03f5ad1845a66be863a3bbc826af8c7edf79f9afe4ecb7f94cf3c37137107193`.
The embedded Gentoo tree `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`
agrees with the source snapshot on the package Manifest, selected ebuild,
metadata.xml, unused 2.35.1 CET patch, inherited eclasses and license texts.
A separate comparison used the [public Gentoo tree](https://gitweb.gentoo.org/repo/gentoo.git/tree/sys-libs/binutils-libs?id=57dec8dc002a965c647f8d7acd4ffb459e7a31fc)
at this commit and the [Gentoo mirror](https://github.com/gentoo/gentoo/blob/57dec8dc002a965c647f8d7acd4ffb459e7a31fc/eclass/verify-sig.eclass)
for verify-sig.eclass. Eighteen files matched byte for byte, including the
key ebuild. The Git Manifests are thin. All 36 package and two key DIST
lines match the expanded snapshot Manifests.

The extractor checks the metadata cache and applies the six selected
patches with zero fuzz to the 22 affected release files, including the
2.47.0 version and PIC libiberty changes. No package code is executed.

## Installed roles

The installed CONTENTS digest is
`cd464b5443faba75215c0cd3434b1595b1e748a64203e72bba9222b53d4d7522`.
All six regular libraries and six symlinks under `/usr/lib64` were checked
against the base archive and VDB claims. Each DSO's SONAME and dependencies
match NEEDED.ELF.2. The unversioned BFD, opcodes, CTF and CTF-nobfd links
point to files with suffix `-2.47.0.gentoo-sys-libs-binutils-libs-st-def.so`.
Both `libsframe.so` and `libsframe.so.3` point directly to `libsframe.so.3.0.0`.

| Installed name | Release shared | Input occurrences | Consumer CPVs | SHA-256 of resolved bytes |
| --- | --- | ---: | ---: | --- |
| libiberty.a | yes | 863 | 25 | `7058c889721a5880b66755967c2efee18449a79967b292ae20a7a88aa50ee507` |
| libbfd.so | yes | 169 | 12 | `249d1434fc46c835d68d351a2a4ec8413b1265981b8e77150d8d6441a01bd03c` |
| libopcodes.so | no | 41 | 7 | `fd01ea316a6e0e1414e83ed5567b964c9800667d5ca69c939a4d1f37c6058152` |
| libsframe.so | no | 7 | 5 | `022ed3e5f982d64a6a9bfe30f3f55c81df3638813ee78567f303000848275e78` |
| libctf.so | no index match | 0 | 0 | `58c42f5dd2097590bb46c5ae3b018ca7034ac3452af246889cc6af5779baac5e` |
| libctf-nobfd.so | no index match | 0 | 0 | `078e46fff682173e97495858a60d34cd69f7ca55c91b42a92e737f4e3d60875f` |

The 1,080 inputs cover 933 distinct release cases and 35 consumers. All
35 dependency records agree with the base BUILD_TIME, BINPKGMD5, SLOT and
USE. The two shared objects account for 1,032 inputs in 921 cases across
32 consumers. Successful links account for 548 build-internal, 218 shipped,
204 configure-probe and 71 test occurrences. The other 39 occurred in failed
links. The counts include repeated cases across libraries.

The 10 raw path spellings include double slashes and GCC directory traversals.
For the static archive, 609 occurrences have an explicit path and 254
have `-liberty`. BFD has 71 with a path and 94 with `-lbfd`. Four more BFD
and six SFrame occurrences lack a literal argument match. In each instance a
co-occurring DSO names the SONAME via DT_NEEDED. Argument matching checks
complete path, `-lNAME` and `-l:FILENAME` tokens only. This cannot determine
exact load causality, archive member extraction or retention in an output.

## Attribution and unresolved questions

* Base BUILD_TIME is `1790241122` with empty REPO_REVISIONS. The embedded
  tree postdates this build. The distinct release target GPKG
  `70bf588aab2df9657a3acfbe1749b42682a8a50c9adbb50c64709827e0fae354`
  records BUILD_TIME `1797420439`, the pinned tree and different flags.
  Its manifest, image and five shipped full-build LLD links agree on
  placement through runtime case IDs, paths and ELF build IDs. The
  pre-install link bytes differ from the target image. All six target
  libraries differ from the base, including all five DSO build IDs.
* Each of the 67 installed libiberty archive members has matching STT_FILE,
  DWARF compilation unit and line-table source names. Of 26 installed
  regular headers, 24 match source bytes. Both `bfd.h` files are generated.
  The `libiberty.h` symlink is checked separately.
* The five target links have 106 local input occurrences with 84 distinct
  digests. The 94 object mentions cover 78 ELF objects. STT_FILE confirms
  the source filenames, including two generated from `bfd/peXXigen.c`.
  Three version scripts match source bytes. Two reused DSO hashes match
  pre-install link outputs. The target's local PIC archive differs from
  both installed archives. These links guide source selection only.
* The pool preserves GNU COPYING variants, component READMEs, source
  comments, patch credits and history, Gentoo build headers and three
  Gentoo license or exception texts. The scan follows literal includes
  relative to the member or `include/` within selected component directories.
  It retains 295 leading or attribution-related C comment blocks from 259
  of 262 selected source files. Two i386 EVEX headers and the SFrame version
  script have no matching block.
  Conditions, macro includes, generated code and external dependencies
  require separate review. Unused files can be present.
* BFD, opcodes, CTF and SFrame include GPL v3-or-later terms. Libiberty
  mixes GPL, GNU Library GPL v2-or-later, LGPL v2.1-or-later, BSD and
  public-domain material. Check the Regents conditions in `bsearch_r.c`,
  the unexpanded `%sccs.include.redist.c%` in `xatexit.c` and the absence
  of an explicit grant in `getpwd.c`. Review compiled-file permissions,
  the GNU compiler exceptions in `stack-limit.c` and `unlink-if-ordinary.c`
  and the GCC Runtime Library Exception 3.1 in `include/dwarf2.h` and
  `include/dwarf2.def` individually. No blanket exception or LGPL choice
  for the entire installed archive is established.

No historical rebuild, complete corresponding-source determination, legal
clearance, private capture inspection, host scan or replay was performed.
Verify each new capture's original path, link chain, owner, bytes, build
history and actual use independently. A release case ID cannot substitute
for a digest of the original capture.

# Private libnxml 0.18.6 owner evidence

This directory covers `net-libs/libnxml-0.18.6`. The installed dependency
appears in **six release links** of two other packages. The named debug
pilot has **zero** libnxml inputs. The pilot supplies provenance and a
license-text comparison. A fresh GNU ld capture needs its own evidence.

## Recover from the published data

Run from the Bald checkout root on Linux with Python 3.11+, GNU readelf
and curl. The tested interpreter was Python 3.13.15. Keep the cache, output
and any captures private and outside Git. Use immutable inputs.

```sh
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/W36Nxml
work=$(mktemp -d)
uv venv --python 3.13 "$work/env"
py=$work/env/bin/python
uv pip install --python "$py" pyarrow==27.0.0 pyelftools==0.33 zstandard==0.26.0

"$py" -B "$p/recover_nxml.py" --fetch "$work/cache" "$work/stage"
"$py" -B "$p/recover_nxml.py" "$work/cache" "$work/repeated"
diff -ru "$work/stage" "$work/repeated"
W36_NXML_CACHE="$work/cache" "$py" -B -m unittest discover -s "$p" -p 'test*36*nxml.py' -v
```

`--fetch` downloads missing public files anonymously over HTTPS, about
267 MiB. The default is offline. A hash mismatch fails even with `--fetch`.
Use a new output directory each time. Neither CLI executes captured
programs, sources shell environments or makes review decisions.

The extractor prints the SHA-256 of `release.json`. The following files
are deterministic on the tested setup.

| File | SHA-256 | Contents |
| --- | --- | --- |
| `release.json` | `f9475df344e5f0f7bec8cc9f9accdad29c3c6a84406502a8f36ae6a0cf1e425e` | Pins, source inventory, two builds, role and consumer evidence |
| `evidence.json` | `e3a54fbb41347104de84f952d46b6beea1deb0bbea9bd93ff6c037fbf31e4fc6` | Private notice owner, gaps and file references under `W36Nxml/` |
| `base-recipes.json` | `262bd46844771e9b0dc3492dd9394b97a6781dd521616d9097cd5ad1438ac949` | Numbered dependency GPKG metadata for notice review |

The tests include corruption, selection and conflict controls. Setting
`W36_NXML_CACHE` also runs recovery, compares original bytes and exercises
[notice review](../../review-notices.md) with an intentionally uncovered
consumer. Three optional [local build checks](rebuild_nxml.md) additionally
need `W36_NXML_BUILD`. No test downloads files.

## Pins and source attribution

* [Corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`, pilot
  `gentoo-debug/recovery-20261230/w001/part-01`. Its SHA256SUMS has SHA-256
  `a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
  [validate.py](../../validate.py) checks the complete pilot with both
  release indexes. Its two cases cover fetchlog and genromfs, with 38
  input occurrences and 20 objects.
* Pilot provenance identifies the original release
  `40f33a94d8b040ddd770db6f50aab95fea256127`. The requested corpus revision
  supplies the matching root indexes. Root SHA256SUMS has SHA-256
  `15fcf78035ec77548649f4b21c7240e33208027383ad06aaa8165511c6765f02`.
* [Sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
  `d816a027f196fc4fa25e17e3fa50815deac0e394`, SHA256SUMS SHA-256
  `4a59b7efeca172f5aa8ed7882ae812cd8c213084ab82fc4decba748fa8b1e7f3`.
  The only configuration is `abi_x86_64 amd64 elibc_glibc kernel_linux`.
  There are no source variants or package patches.
* [Gentoo tree](https://github.com/gentoo/gentoo/tree/57dec8dc002a965c647f8d7acd4ffb459e7a31fc/net-libs/libnxml)
  `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. The ebuild SHA-256 is
  `59231e3b0edd5f08651a81da8a198c8ceff9372ab1d681ad72ddfeb30e76a27a`.
  The source Manifest verifies the ebuild, metadata.xml and distfile with
  BLAKE2B and SHA512. Both binary packages contain this ebuild. The recipe
  has EAPI 9, slot 0 and `IUSE="doc examples"` with both disabled.
* `distfiles/9e/libnxml-0.18.6.tar.gz` has 37,420 bytes and SHA-256
  `c6de3c486f37c064eeae7d94e74f8dd25328e23effd8409a26a1170c19203ab4`.
  Its PAX comment names `a1b63cf1db05dc861f55e7a5a39300dbd408cac6`.
  Independent comparisons to the [tag archive](https://github.com/bakulf/libnxml/archive/refs/tags/0.18.6.tar.gz)
  and [Gentoo mirror](https://distfiles.gentoo.org/distfiles/9e/libnxml-0.18.6.tar.gz)
  matched byte for byte. The [rebuild notes](rebuild_nxml.md) distinguish
  these checks from the offline extractor.

### Notice coverage and unresolved terms

[Wave 32 part 05](../../pilot/wave32part05/extract05.py) already covers
this CPV. We reuse its pinned target, all-member check and byte selector.
`members` records SHA-256 for all 34 regular members. Each range gives a
zero-based start, exclusive end and SHA-256. Identical excerpts share the
first stored path. The 12 library C files, internal header, public header
template and six test sources carry two forms of the grant (863 and 865
bytes). Both credit Andrea Marchesini (baku), 2005–2021, and say LGPL 2.1
or later. The five whole files are AUTHORS, COPYING, ChangeLog, README
and doc/main.doxy. The last three extend the original selection, preserving
credits, the historical GPL to LGPL change and the conflicting wording.
Nine other files, mainly build inputs, have no selected range.

**Resolve the version discrepancy.** Gentoo says `LGPL-2.1+` and COPYING
contains LGPL 2.1. Line 31 of `doc/main.doxy` says “LGPL 2.0”. We retain the
literal Gentoo expression. `gentoo/LGPL-2.1` matches the pilot notice.
`comparison/LGPL-2` is separate context and is excluded from the owner’s
texts. Check all grants, credits, generated code, dependencies including
curl, corresponding source, modification and relinking obligations.
No special linking exception or redistribution right is inferred.

## Installed role evidence

`nxml_roles.py` scans all full-build invocation inputs and the reverse
runtime dependencies. It checks 23 indexed objects in three SHA-256-pinned
byte ranges of packs 00147 and 00155. `pins.ranges` gives inclusive ranges.
`objects` gives offsets and stored and decoded lengths. It checks tar
headers, complete zstd frames, decoded hashes, GPKG Manifests, metadata,
image membership and ELF data. This selectively verifies the objects used
here. It does not verify the two whole pack files or signatures.

All three library artifacts below have SONAME `libnxml.so.0`. Keep their
identities separate.

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Installed dependency, build 1 | 55,232 | `6b39361118b4bbc1a378b36c6b10048a243cd9ca14580ac1e10cf51621702e20` |
| Target LLD link before installation | 57,592 | `e92b39a487d9c6c7bea751c3136a56a4f13bbaa1adc2d70c2b33f5907afed3df` |
| Installed LLD target | 51,472 | `4ed23fae1c759b3462952863ec6b61de75a17959a7119312a040cdcc921a2eec` |

* The dependency GPKG SHA-256 is `40ab42a66c1cc2d0788e678328896b9127d879bd47ab2b3dda2a6de4780e287d`.
  The two consumers’ installed snapshots agree on `BUILD_TIME=1797384419`,
  `BINPKGMD5=2717823de179bd6436e0d4a589bcd94f`, USE and slot. The GPKG and
  library each have `packages=2` and `shared=false` in objects.parquet.
  The library build ID is `c62b9ae96aa5678108b37fb44e1c41900f1cf441`.
  Both `/usr/lib64/libnxml.so` and `/usr/lib64/libnxml.so.0` point directly
  to `libnxml.so.0.18.6`. All six release occurrences use the unversioned
  link, `-lnxml` and the installed dependency bytes.
* `net-libs/libmrss-0.19.4` has one shipped and four test links. Its
  installed library and the numbered build used by `net-news/rsstail-2.2`
  each need `libnxml.so.0` and import 18 matching names. rsstail’s shipped
  link reads libnxml, but its installed ELF needs only `libmrss.so.0` and
  `libc.so.6`. The runtime dependency on libnxml is transitive.
* The target GPKG SHA-256 is `924629116b79032b54b4b495f86150116da1d7049dec4737f72bb5f2dc430957`.
  Runtime maps case `ab76ee59ec123c3567ddd5c4` to
  `/usr/lib64/libnxml.so.0.18.6`. Its build ID
  `0562b790586a414624f8e134fbddcd0b512fc76d` and all 28 allocated sections
  survive installation. Both installed builds export the same 67 names
  and need `libcurl.so.4` and `libc.so.6`. The target package has CONTENTS.
  The numbered dependency carries its own image without CONTENTS.
* The library’s 12 object filenames and ELF `STT_FILE` records agree with
  `src/Makefile.am`. The three test links use the build-local
  `../src/.libs/libnxml.so`, with no installed owner. Their objects match
  `parser.c`, `write.c` and `namespace.c` from `noinst_PROGRAMS`.
  `check_PROGRAMS` lists new, easy and test_base. The ebuild disables the
  easy network test. The other ten release cases are configure probes.
  None of these classifications establishes that a test ran.
* The ebuild runs eautoreconf, adjusts the pkg-config libdir, configures
  `--disable-static` and removes .la files. The extractor reconstructs
  `nxml.h` from four version substitutions and `nxml.pc` from the lib64
  and configure edits. Both images match those bytes, AUTHORS and the
  decompressed README and ChangeLog. No examples or static library ship.

See [private binding](binding36_nxml.md) for exact captures, restrictions
and notice-review inputs. All outputs require review. No approvals, case
role decisions or packaging authority are produced.

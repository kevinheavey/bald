# Installed c-ares evidence for private review

Scope is `net-dns/c-ares-1.34.9` on amd64. **Neither pilot case uses
c-ares.** The pilot pins the runtime and release indexes. The base library
occurs in 812 release cases across 34 consumer packages. A second build
of the same CPV produced a different library. Keep the SHA-256 values and
the installed records separate.

## Reproduce

Work from the checkout root on Linux. Use Bash, curl with HTTPS ranges,
GNU tar, sha256sum, zstd, GnuPG and uv. Allow 4 GiB of private scratch
outside Git for about 755 MB of anonymous downloads, the decoded base and
the Python environment. Use fresh paths. Discard incomplete downloads.
Only cache preparation and dependency installation need the network.
Leave the cache immutable while checking it.

```bash
set -euo pipefail
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/W36Cares
work=$(mktemp -d)
uv venv --python 3.13 "$work/env"
py="$work/env/bin/python"
uv pip install --python "$py" pyarrow==27.0.0 pyelftools==0.33 zstandard==0.26.0
export W36_CARES_CACHE="$work/cache" W36_CARES_WORK="$work/review"
bash "$p/fetch.sh" "$W36_CARES_CACHE"
"$py" -B "$p/extract_cares.py" "$W36_CARES_CACHE" "$W36_CARES_WORK"
"$py" -B -m unittest discover -s "$p" -p 'test_*cares.py' -v
```

The extractor prints the SHA-256 of `evidence.json`. It walks archives in
memory, never executes a captured program and reads literal declarations
from saved environments without evaluating them. The tests include the
existing metadata and notice reviewers with a deliberately uncovered dummy
consumer. Unset the two variables to run only local fixtures.

### Optional audit of every published debug index

The commands above skip one test for the full set of indexes. To include
it, cache the other invocation indexes with [inventory.py](../../inventory.py)
and use the same source and corpus revisions. DuckDB is needed only for
the inventory helper. The hard link avoids fetching the root index twice.

```bash
rev=74401795299e7be1654b8dd0f72a8b41ab0f639e
src=d816a027f196fc4fa25e17e3fa50815deac0e394
export W36_CARES_INDEX="$work/index/kheavey/gentoo-linker-corpus/$rev"
mkdir -p "$W36_CARES_INDEX"
ln "$work/cache/invocations.parquet" "$W36_CARES_INDEX/invocations.parquet"
uv pip install --python "$py" duckdb==2.0.1
PYTHONPATH="$d" "$py" -B - "$work/index" "$rev" "$src" <<'PY'
from pathlib import Path
import sys
import inventory
inventory.indexes(Path(sys.argv[1]), sys.argv[2], sys.argv[3], False)
PY
export W36_CARES_WORK="$work/review-all"
"$py" -B "$p/extract_cares.py" "$W36_CARES_CACHE" "$W36_CARES_WORK" \
  --debug-index "$W36_CARES_INDEX"
"$py" -B -m unittest discover -s "$p" -p 'test_*cares.py' -v
```

[case_duplicates.py](../../case_duplicates.py) verifies the aggregate index
pin. The 399 parts contain 89 matching cases from 42 consumers in 20 parts,
87 build-internal links and two tests. All exited zero. Only 18 published
IDs equal the IDs recomputed from the available public fields. Treat both
forms as lookup hints. Original private JSON hashes are still required.

## Private handoff

| File under `$W36_CARES_WORK` | SHA-256 |
| --- | --- |
| `evidence.json` | `a6cfd523e5bfbc7681055fad98b12321e33c41df76a6468144cee7c777d11073` |
| `base-recipes.json` | `342b2c0c4e5d03356537fa45c0f5c5a47a4f96611050e573fe91472e7e08ea3a` |
| `references.json` | `bb369bf94bd7bf8387f58b4a4d8b8ceb0e9f52b3f7ed2b4e9732cc3cb9684e80` |
| `attribution.json` | `b67ce35fcc35df8930c850b5be3d3f3424b6d807bd793c12204c9f5eb4b6a80b` |
| `debug-references.json` (optional) | `46bc81ff91546fb76c3b09667b8468a444dbb30216c95b44c5b7cae0757fe678` |

* `evidence.json` pins the three required companion files, the installed
  and target package evidence, all five raw path spellings and all
  `W36Cares/` notice files. It has one owner, an empty `packages` map,
  `review_required: true` and `redistributable: false`.
* Supply the recipe digest above and the file to
  [review_metadata.py](../../review-metadata.md) via `--base-recipes SHA256 PATH`,
  with `--distfiles "$work/cache/distfiles"` and the pinned source index
  `"$work/cache/src/sources.parquet"`. Supply the other reviewed inputs
  separately. The recipe came from the base VDB via `base_evidence.recipe`.
* `references.json` separates root release uses, observations in one
  supplemental debug part and build-local uses. Join by exact `path` to
  `aliases` in the evidence for the installed resolution, links, size and
  hash. Input indexes are zero-based. The optional `debug-references.json`
  covers the entire debug revision, including that supplemental part.
  It is independent of the binding inputs.
* `attribution.json` maps object and source hashes, installation matches,
  tree files and notice origins. Each `[start, end)` range addresses bytes
  of the original archive member under `c-ares-1.34.9/`. Preserve the
  relative paths in `W36Cares/`. Keep all outputs outside Git and out of
  public staging, including the private capture material and contact details.

## Evidence chain

The [pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
has SHA256SUMS digest
`a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
Both cases, all 38 inputs, objects, packages, recipes, licenses and sources
were checked. Its provenance names release
`40f33a94d8b040ddd770db6f50aab95fea256127`. Root files fetched at the
requested corpus revision match the pilot's release hashes. Pack 00004
was checked in full, including the runtime base, SHA-256
`856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`.
Other packs were checked only at the ranges in [fetch.sh](fetch.sh).
The extractor checks the selected tar headers, offsets, compressed and
decoded lengths and decoded object hashes.

The [source revision](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
has no matching configuration, source, variant or archive listing.
[Another part of the same corpus revision](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261229/w037/part-03)
has SHA256SUMS digest
`e5f0c3704700a8b1b693ca5c46402988d1cc38deaf16332040880ed833103672`.
It independently records the installed owner fields, ebuild and environment
hashes, exact distfile, license, `LICENSE.md`, `AUTHORS` and 14 library
uses in 11 consumers. Its compressed library member matches the root
member byte for byte. The Gentoo MIT and ISC text hashes agree as well.

### Sources and package identity

* The [v1.34.9 release archive](https://github.com/c-ares/c-ares/releases/download/v1.34.9/c-ares-1.34.9.tar.gz)
  and [Gentoo distfile](https://distfiles.gentoo.org/distfiles/f3/c-ares-1.34.9.tar.gz)
  are identical, 1,083,895 bytes with SHA-256
  `9364b70a12eb59a06830fb488d9357f90100dff0d98b23ea3593a183d43e6f2f`.
  Both detached signature copies match. The extractor verifies Gentoo DIST
  length, BLAKE2B and SHA512 for the archive, signature and public key.
  GnuPG verifies the signature offline with a temporary keyring, subkey
  `75EB6CA0E63E90C4FF2C868FC1D15611B2E4720B` and Gentoo's bradhouse primary
  `DA7D64E4C82C6294CB73A20E22E3D13B5411B7CA`. This check establishes
  consistency with the pinned key. Key trust and build-time verification
  remain separate questions.
* The [Gentoo tree](https://github.com/gentoo/gentoo/tree/57dec8dc002a965c647f8d7acd4ffb459e7a31fc/net-dns/c-ares)
  matches the runtime's repository timestamp, DIST lines, selected ebuild
  and `metadata.xml`. The expanded Manifests and metadata cache corroborate
  the package and key. Eleven inherited eclasses and four license texts
  match the source repository. The ebuild has SHA-256
  `7d425848a7f72722f3f1fce745b7eaf7e73dacccbb6396fd55f190dea581887f`
  in both installations and the tree. The base `environment.bz2` has SHA-256
  `8782cfbd8290c44fb8ee421998155cdc71db166cbf63796fa59ded6ddb544d05`.
* Both installations have EAPI 8, slot `0/2`, C/C++ flags `-O2 -pipe`,
  USE `abi_x86_64 amd64 elibc_glibc kernel_linux`, LICENSE `MIT ISC` and
  effective RESTRICT `test`. The saved `A` is just `c-ares-1.34.9.tar.gz`.
  The USE lists omit `static-libs`, `test` and `verify-sig`. BDEPEND includes
  `>=app-portage/elt-patches-20250306`. The RDEPEND minimum for glibc is
  2.43-r4 in the base and 2.43-r7 in the release target.
* Only the target records this tree in `REPO_REVISIONS`. The base has `{}`.
  The matching ebuild calls `elibtoolize` and contains Darwin-specific edits.
  Its Manifest lists no AUX files. Historical eclasses, local changes and
  preparation steps have not been reconstructed or replayed.

### Installed library and links

Both images have 165 file and link entries matching their respective
CONTENTS. The sole byte difference between those installed files is
`/usr/lib64/libcares.so.2.19.8`. In the base, lines 175 and 174 give
`libcares.so` and `libcares.so.2` as direct symlinks to that file on line
12. [owner_paths.Base](../../owner_paths.py) checks unambiguous claims
and resolves paths inside the tar. MD5 serves as a VDB consistency check.
The x86-64 ELF has SONAME `libcares.so.2` and needs `libc.so.6`.

| Library | Bytes | SHA-256 |
| --- | ---: | --- |
| Installed base and shared object | 256,040 | `b2728f0bb0962033c360176a9a9ead012cad453e2a9db3990bd65b2787a282b5` |
| Release target GPKG image | 258,808 | `88cf0fcb1bd24837f219d77d4ae8e52a76343ea9c3c56e59050c0d31ded30a79` |
| Release link before installation | 300,136 | `1f9de1b040f86576430c713359095905f5cb403025b47588ca4a5fad8787dc35` |

The base build ID is `50795f686721a0aabab2ff1c9cfe86adf0dbc5fa`.
All 34 full-build consumer dependency snapshots agree on USE, slot,
BUILD_TIME `1793553515` and BINPKGMD5 `cad9d02254f58b813ef6e936ef33a255`.
This comparison cannot establish the installed state of test or private builds.

| Raw path | Release | All debug indexes |
| --- | ---: | ---: |
| `/usr/lib64/libcares.so` | 642 | 0 |
| `/usr/lib64/libcares.so.2` | 169 | 86 |
| `/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libcares.so` | 1 | 1 |
| `/usr/lib64///libcares.so.2` | 0 | 1 |
| `/usr/lib64////libcares.so.2` | 0 | 1 |

There are 244 full-build and 568 test-build uses. Published roles comprise
535 build-internal links (one failed QGIS link), 131 shipped, 125 tests and
21 probes. Of the 812 argument lists, 535 name the library path, 108 contain
`-lcares` and the remaining 169 include the verified [base libcurl](../Curl/README.md)
among their inputs. Its DT_NEEDED includes `libcares.so.2`, consistent with
an indirect dependency. Input presence alone cannot establish why the
linker opened a file or whether the output retained it.

The runtime index maps x86-64 LLD case `ef190f34bc290700948592f5` to the
installed release target. Its GPKG has SHA-256
`918a8cf2bec74cb0f803eb17f72bdc48d6734ee8b0b35d79610d7c1388aec5d7`
and BUILD_TIME `1797420032`. The link output and image share build ID
`fb3bfe4010d8fbdd832662764d73dffae2916078` and 29 matching allocated ELF
sections. The base and link output have the same 311 defined dynamic symbol
names. ABI equivalence remains unproven. The other target links comprise
16 probes, two internal links and five tests. The last seven used the
build-local library. The release records an identical replay and a successful
`dlopen` probe. Neither operation was rerun here.

### Attribution requiring review

The extractor matches all 91 C sources in `src/lib/Makefile.inc` in order
to the release library's direct objects and their STT_FILE entries. It
cross-checks the linked file symbols. Seven objects have no defined
functions. The following findings concern source candidates for the
release target. Filenames and symbol matches cannot prove the exact source
bytes compiled into either installation.

* `ares_sortaddrinfo.c` has an Android Bionic origin comment and a
  BSD-3-Clause notice for WIDE, Android and Andrew Selivanov. Preserve its
  binary attribution, disclaimer and non-endorsement language.
* `inet_ntop.c` and `inet_net_pton.c` pair MIT SPDX tags with ISC-style
  grants. Retain the ISC, Gilles Chehade and Paul Vixie credits. The
  ebuild comment also names `bitncmp.c`, absent from this release.
* `util/ares_math.c` mentions public-domain snippets. For these four
  sources, the direct objects and pre-install library contain the respective
  `ares_sortaddrinfo`, `ares_inet_ntop`, `ares_inet_pton` and
  `ares_count_bits_u8` symbols.
* `thirdparty/apple/dnsinfo.h` under `src/lib/` references APSL 2.0.
  `ares_sysconfig_mac.c` is conditional and its object defines no functions.
  Review applicability before using the supplemental Gentoo BSD and APSL-2
  texts. The literal package license stays `MIT ISC`.
* Preserve the full `LICENSE.md` and `AUTHORS`, including MIT's 1998 and
  Daniel Stenberg's 2007–2023 notices. Check the differing 2004–2025
  `ARES_COPYRIGHT` macro and individual file years.

Five headers, 151 man pages and three documents match the archive after
decompression where needed. The two generated `ares_build.h` files and
`libcares.pc` have hashes and marker checks only. The notice inventory
covers four complete documents, 137 C files, headers and templates, eight
build inputs and 151 manuals. Its 309 byte spans produce 81 distinct texts.
`ares_config.h.in` has no matching notice. Review generated and optional
code, other archive members, build helpers, third-party terms, public
contact details, exceptions and redistribution obligations separately.
No general linking exception is assumed.

## Bind an independently selected private capture

[bind36.py](bind36.py) follows the Flex `bind35.py` interface from
`rollup/corpus` at `ca3a4f9d342e103ae84558f77ea1d178a98a9e02`.
It uses the helpers on main and needs no rollup checkout. It was tested
with synthetic private records and all five paths against the verified
public library. No real private capture was supplied.

Set `target` to a consumer CPV. Keep each selected consumer's unchanged
`$work/recaptured/category__package-version/` directory, including `status`,
`effective.json`, `records/installed.json`, all `records/links-bfd/*.json`
and the object store. Make a fresh [ownership draft](../../review-owners.md)
and repeat `--cpv` for more consumers.

```bash
"$py" -B "$d/review_owners.py" --captures "$work/recaptured" --cpv "$target" \
  --release-objects "$work/cache/objects.parquet" --out "$work/draft.json"
```

Leave the draft unedited. Select one or more records in a private UTF-8
`$work/candidates.csv` with this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

Copy the key from `packages[cpv].candidates` as `capture_sha256` and the
entry's case ID, record basename and output verbatim. Quote fields that
contain commas. Case IDs and raw digests must be unique. Record basenames
must be unique within a consumer.

```bash
"$py" -B "$p/bind36.py" --work "$W36_CARES_WORK" --captures "$work/recaptured" \
  --draft "$work/draft.json" --candidates "$work/candidates.csv" \
  --out "$work/cares-supplement.json"
```

The binder rechecks the evidence and files, rescans selected consumers,
and compares the draft snapshot if all draft consumers are selected.
For a subset, `snapshot_checked` is false and only selected packages and
their observations are compared. It checks the target's debug flags,
terms, successful GNU ld record, response-file list, release match for
this object, owner, installed fields, literal path, real path, ordered
symlink chain, size and SHA-256. Omitted private ebuild or environment
hashes leave an explicit warning. If present, they must match the base.
Use `--store DIR` for one shared store. Otherwise the binder decodes the
library from each target's `store/HH/SHA256.zst`.

| Exit | Meaning |
| --- | --- |
| 0 | A mechanical match. Review `targets`, `reference`, `uses` and `gaps` in the new mode-0600 file. |
| 1 | No matching use, missing target store or conflicting evidence. The owner is withheld across the selection. |
| 2 | Invalid input, stale draft, failed build, integrity or I/O error, including a missing object in a present store. Discard partial output. |

The supplement has no package selection, role decisions or approvals.
It checks only this installed owner. It does not certify other inputs,
the full release intersection, link replay, DWARF or a host-detail scan.
After independent review, merge only the applicable `owners` entry into
private [notice evidence](../../review-notices.md) for the same selection.
Provide the actual consumers, other owners, selections and recipes separately.
Use `--sources "$W36_CARES_WORK"` or preserve all relative notice paths and
hashes in a combined source pool. Omit `--public-part`, which pins an older
pilot. Keep `review_required` true and `redistributable` false.

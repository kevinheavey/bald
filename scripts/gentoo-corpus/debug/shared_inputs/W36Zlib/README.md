# Installed zlib 1.4 evidence

The requested pilot has **no `sys-libs/zlib-1.4` input, base recipe or target**.
Its two cases cannot establish a zlib binding. The same corpus revision
contains the installed recipe, a separate consumer and a historical target.
This directory recovers evidence for this one CPV and keeps those populations
separate. All generated data belongs in private storage outside Git.

## Reproduce

Run from the Bald checkout root. Use a fresh private directory with about
4 GiB free, Bash, curl with byte ranges, GNU tar, sha256sum, zstd, GNU patch,
GnuPG and GNU readelf for the integration tests. The tested versions include
Python 3.12.14, GnuPG 2.4.7, GNU patch 2.8 and readelf 2.44.

```bash
set -euo pipefail
umask 077
work=$(mktemp -d)
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/W36Zlib
uv venv --python 3.12 "$work/env"
. "$work/env/bin/activate"
uv pip install pyarrow==27.0.0 duckdb==2.0.1 zstandard==0.26.0 pyelftools==0.33
bash "$p/fetch.sh" "$work/cache"
python3 -B "$p/owner_zlib.py" "$work/cache" "$work/stage"
W36_ZLIB_CACHE="$work/cache" python3 -B -m unittest discover -s "$p" -p 'test_*zlib.py' -v
```

After dependency setup, only [fetch.sh](fetch.sh) uses the network. It
downloads public files anonymously, including the whole base pack, and
decompresses `base.tar` without installing it. Keep this cache immutable.
Use new paths for both cache and stage. Discard incomplete downloads on
failure. The [extractor](owner_zlib.py) runs offline, checks the selected
objects and writes a private stage after validation. It executes no package
scripts, captured commands or binaries. The tests without `W36_ZLIB_CACHE`
run only the small controls. The full tests also validate both complete
recovery shards, exercise the notice reader and reconstruct temporary input
records for the binder. Those records have synthetic capture hashes.

| Private output | SHA-256 |
| --- | --- |
| `base-recipes.json`, printed by the extractor | `f93dac9b9cd20f09098b708a891a6655828dfe22e5229e911820a91ef59d5661` |
| `evidence.json`, including member and notice hashes | `26bb8d515a8a5e94bf0d5f2ca95c0a88feaff4069da9b5cf0fffb9517cbbd18f` |
| `references.jsonl`, one row per public consumer input | `a04a92a8032ec3056f0a98df4f54de9a42c37279f7ccbe02cddbe820ed7d1fc6` |

[TerminalBase](../TerminalBase/terminal_base.py) supplies the pilot checks
and sibling inputs. [base_evidence.py](../../base_evidence.py) stages only
zlib here. The recipe is usable as a checksum-pinned supplemental pool for
[review_metadata.py](../../review-metadata.md). Use the notice paths under
`notices/` and `upstream/` with [review_notices.py](../../review-notices.md)
only for independently matched captures. Keep `review_required` true.
There are no package decisions and `redistributable` remains false.

## Public pins and source recovery

* [Corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
  `74401795299e7be1654b8dd0f72a8b41ab0f639e`. The pilot is
  `gentoo-debug/recovery-20261230/w001/part-01`. The sibling
  `gentoo-debug/recovery-20261229-b/w001/part-01` provides one matching use
  in `media-libs/leptonica-1.87.0`, case `f275264f23d9f8d32a7bafa6`.
  The earlier `gentoo-debug/pilot-20261228/pilot` supplies the zlib target.
  The three manifest digests and historical provenance labels are in
  `evidence.json`. The root and source manifest hashes, base and Gentoo
  tree agree despite older revision labels in the shard records.
* [Sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
  `d816a027f196fc4fa25e17e3fa50815deac0e394` has no row for this CPV in
  `sources`, `configurations` or `variants` and no zlib recipe or DIST
  archive in its manifest. It supplies the generic `ZLIB` text and
  checksums for all 15 inherited eclasses.
* [Gentoo package](https://github.com/gentoo/gentoo/tree/57dec8dc002a965c647f8d7acd4ffb459e7a31fc/sys-libs/zlib)
  `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`. The pinned tar digest and
  PAX commit cover the ebuild, Manifest, metadata.xml, eight local files,
  eclasses, license and verification-key Manifest. The ebuild SHA-256
  `84b3a157005db44cc6d3d78037d02f0d7095d6dbb76e45c829b50f164e8ada6d`
  matches the base VDB, release binary package and earlier debug recipe.
* The [Gentoo DIST](https://distfiles.gentoo.org/distfiles/75/zlib-1.4.tar.xz)
  is 1,320,316 bytes. SHA-256
  `4f11c512053d7bab8d9e9b89bde3575add3e4c50a383b42ef6cb837035fc5a7c`
  matches both debug source rows and the sibling recipe. Manifest size,
  BLAKE2B and SHA-512 also match. An independent download of the
  [upstream archive](https://zlib.net/zlib-1.4.tar.xz) compared byte for byte.
  The extractor needs only the Gentoo copy.
* Both saved environments select only `zlib-1.4.tar.xz`. For an independent
  check the extractor verifies the detached signature with Gentoo's
  `openpgp-keys-madler-20220328.asc` in an isolated keyring. Both files
  match their Manifests. GnuPG reported `VALIDSIG` for
  `5ED46A6721D365587791E2AA783FCD8E58BCAFBA` dated 2026-11-05.
  This is legacy DSA/SHA-1 with no independent certification of key
  ownership. A local policy that rejects this signature stops extraction.

The base and release package have `LICENSE=ZLIB`, `SLOT=0/1`, C and C++
flags `-O2 -pipe` and `USE=abi_x86_64 amd64 elibc_glibc kernel_linux`.
`minizip`, `static-libs` and `verify-sig` are disabled. Both saved
environments declare empty `RESTRICT`. Both installed metadata sets omit
the file. The release package records the Gentoo commit above. The base
has empty `REPO_REVISIONS`, leaving its historical patch and eclass bytes
unproven. The three saved patch names match in order. Applying those tree
patches with zero fuzz changes `contrib/minizip/Makefile.am` and `configure`
only. The Darwin hunk applies with an offset. Patch headers credit Pavel
Raiskup and Adrian Ratiu, with a suggestion by Manoj Gupta. The Darwin diff
has no author header. Review the Gentoo Authors' GPL v2 ebuild separately.

## Attribution and installed role

The generic Gentoo `ZLIB` text has placeholders. The actual `zlib-1.4/LICENSE`
SHA-256 `e32ff4e00d9d94930537635291da39e7e612703334bf6fde8c7f1686fe8a45a2`
matches the sibling and historical target notices. It credits
**(C) 1995-2026 Jean-loup Gailly and Mark Adler**. Retain the actual notice,
identify the origin and mark altered sources. The 34 upstream attachments
include LICENSE, README and FAQ in full plus selected exact excerpts from
the man page, Makefile, source and header files. They preserve additional
credits including Cosmin Truta, John Reiser and Haruhiko Okumura. The
deflate and inflate strings occur in all four library files below.

Read FAQ 22–24, especially the guidance on changed sources, version marking
and shipping the library with headers. The installed `zlib.h` matches
upstream, including `1.4` and `0x1400`. The installed `zconf.h` matches
`zconf.h.in` after the two UNISTD and STDARG substitutions. Check the
implications for the patched package. FAQ 42 distinguishes contrib terms.
`source.related_notices` keeps the two test program credits and the
separate L. Peter Deutsch and Jean-Loup Gailly notices for RFC 1950–1952
outside the library attachment list. The nine installed compressed
documents match the source members after decompression. The installed
pkg-config file matches the template with the observed paths and version.

| File or public output | Bytes | SHA-256 |
| --- | ---: | --- |
| Shared base input | 108,640 | `bc6264041aacf976037b9b5343811100c01edba7f9ec49d42dbf7ebedc37bb98` |
| Release link, LLD | 110,360 | `da2d7a5eb71d2eb1da70639242dcee11bfc745f090b6caa4c04dc2cbc1b0df37` |
| Release GPKG image | 102,528 | `818a63ff8bbb38f569cbd2b27b3beabde37f7bd08c54305543d067e80ec0bf10` |
| Earlier debug link, GNU ld | 249,888 | `ac3c42cbd04c8537fba3825d268c72ed5c9c4bd3ad78294572ad04dd0af7eb94` |

* In base `856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843`,
  VDB `CONTENTS` lines 6–8 establish both `/usr/lib64/libz.so` and
  `/usr/lib64/libz.so.1` as direct links to `libz.so.1.4`. The base
  file matches the shared release object and sibling bytes. Its ELF
  build ID is `47d90c1534c092fd5090d6e40558be8019b66828`. Its SONAME is
  `libz.so.1` and its sole DT_NEEDED is `libc.so.6`.
* The release runtime places case `371a9892228116f24ca9c6c8` at
  `/usr/lib64/libz.so.1.4`. The captured link and installed GPKG agree
  on all 30 allocated sections and build ID
  `3cbd941cecd9f9208bc99407c553c22c2c8b719f`. The release calls this
  `shipped`. Earlier debug case `bb1319d06f8e2255085ae39c` records
  `build-internal`. [Role hints](../../role-evidence.md) show the exact
  release match while leaving the decision null. No debug install is proven.
* Both links have the 15 PIC operands from `Makefile.in` with matching
  ELF source filenames and exact `zlib.map` bytes. The debug objects also
  have matching DWARF paths and `-O0 -g` producers. In each build, two
  example links use the captured DSO and four use a build-local `libz.a`.
  The release labels these six links internal and the earlier debug shard
  labels them tests. The ebuild removes the static archive with the observed
  USE. Neither installed file list includes it or minizip.
* `references.jsonl` joins to `aliases` by literal path. It covers other
  CPVs with the installed owner or digest. The release has 22,385 uses in
  1,163 consumer CPVs, including 742 failed links. The matching dependency
  snapshots cover full builds only. Across 399 debug indexes there are
  2,773 uses in 2,771 cases, 862 consumer CPVs and 237 parts. Two cases
  have two spellings each. The recorded roles describe consumer links.
  [owner_paths.py](../../owner-paths.md) resolves 13 of the 15 spellings.
  The other two traverse a GCC 15 directory absent from the base.
* The [case ID audit](../../case-duplicates.md) reproduces 1,490 of 2,771
  debug consumer IDs from the published columns. The other 1,281 differ.
  The log keeps both `case_id` and `recomputed_case_id` for these debug rows.
  For example, the sibling's published `f275264f23d9f8d32a7bafa6` becomes
  `4710f92dcd629d2c7f587170` from the available fields. The original capture
  may contain data omitted from publication. These differences alone cannot
  identify a cause or establish a private match. Always use IDs and raw
  digests from a fresh private ownership draft.

## Bind an independent private selection

[bind36.py](bind36.py) follows the Flex `bind35.py` interface on
`rollup/corpus`. Keep all inputs immutable. Under `$work/captures` retain
the complete `category__package-version` folder for each selected consumer,
including `status`, `effective.json`, `records/installed.json` and all
`records/links-bfd/*.json`. Set `target` to an exact consumer CPV. Repeat
`--cpv` as needed or use an existing unedited [draft](../../review-owners.md).

```bash
python3 -B "$d/review_owners.py" --captures "$work/captures" --cpv "$target" \
  --release-objects "$work/cache/root/objects.parquet" --out "$work/draft.json"
```

Prepare a UTF-8 CSV in `$work/candidates.csv` with this exact header and one
row per independently selected case. Copy the original candidate digest key,
case ID, JSON basename and output from `packages[cpv].candidates`. Quote
fields containing commas. Each case ID and digest must be unique. Public
invocations alone cannot supply the original raw capture hashes.

```csv
cpv,case_id,capture_sha256,record,output
```

```bash
python3 -B "$p/bind36.py" --work "$work/stage" --captures "$work/captures" \
  --draft "$work/draft.json" --candidates "$work/candidates.csv" \
  --out "$work/zlib-supplement.json"
```

The binder checks the pinned report, recipe, reference log and all notice
bytes, then rescans the selected targets. It verifies the global snapshot
only if all draft targets are selected. It requires eligible debug GNU links,
matching target metadata, installed build fields and terms, release membership,
exact owner, literal spelling, resolution, ordered links, input group, size
and digest. One conflicting zlib use withholds the owner across the selection.
The two GCC 15 paths and unobserved spellings are ineligible. Add `--store DIR`
for a shared store. Otherwise each present `store/HH/SHA256.zst` is checked
under its target. A missing object in a present store fails verification.

| Exit | Meaning |
| --- | --- |
| 0 | Matching zlib input with checked bytes and explicit private RESTRICT. Review all gaps. |
| 1 | Report written with no match, a withheld owner, missing store or unknown private RESTRICT. |
| 2 | Invalid inputs, failed build, stale draft, integrity or I/O failure. Discard partial output. |

The new mode-0600 supplement keeps every zlib occurrence and its input hash.
Only a matching `owners` entry and its referenced files are candidates for a
separate private notice review. Omit `--public-part` in the notice reader.
Supply the selection, consumer and remaining owners independently. Never
fill missing private `RESTRICT` from the public saved environment. Normal
collection omits ebuild, environment and CONTENTS digests. Supplied values
must agree, and missing ones remain a review gap even on exit 0.

The three release pack ranges (00007, 00058, 00194) are verified by range
digest, tar coordinates and selected object hashes. Other bytes of those
packs are outside the check. Index counts do not verify every external pack
or private build. No original private captures were supplied. There was no
rebuild, replay, execution of the test programs, exhaustive file or generated
code audit, privacy assessment or redistribution determination.

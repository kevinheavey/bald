# W36Bg · dev-libs/bglibs-2.04-r5

Private reviewer evidence for one owner. **Redistribution needs independent
review.** Gentoo and the upstream README say `LGPL-2.1+`, but
`crypto/surfrand.c` says GPL version 2 or later. Both installed copies of
`libbg.so.2.0.0` export its five functions. No package, input, role, license
or distribution decision is made here.

## Reproduce outside Git

Run from the checkout root on Linux with Python 3.11+ (tested with 3.13),
GNU patch, GNU ar and curl. The public restoration test also needs the
zstd command. Keep the cache, excerpts, drafts, captures and
outputs in a trusted private directory. The first command that uses
`--fetch` makes anonymous HTTPS reads, about 304 MiB with an empty cache.

```sh
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/W36Bg
work=$(mktemp -d)
uv venv --python 3.13 "$work/env"
py=$work/env/bin/python
uv pip install --python "$py" duckdb==2.0.1 pyarrow==27.0.0 pyelftools==0.33 zstandard==0.26.0
"$py" -B "$p/extract.py" --fetch --cross-check "$work/cache" "$work/review"
"$py" -B "$p/extract.py" "$work/cache" "$work/repeat"
diff -qr "$work/review" "$work/repeat"
```

The extractor defaults to offline. `--fetch` fills missing cache entries.
`--cross-check` additionally compares live upstream, Gentoo mirror and
Git tree bytes. It requires `--fetch`, even with a full cache. Each run
verifies the cache and requires a new output directory. A mismatch fails
the run. No ebuild, upstream generator, captured command or saved build
environment is executed.

Expected `evidence.json` SHA-256 is
`a0ea4d035b7748f7c159a2ea3d539dabeb88ff442c1836338eb29a3046680b53`.
The report binds the verified public files, exact aliases, owner evidence
and limitations to these local files.

| File in `review/` | Reviewer use |
| --- | --- |
| `sources.json` | Source rows, both configurations, recipe files, patch order, prepared digests and notice byte ranges |
| `sources/W36Bg/` | 187 upstream or recipe excerpts and three separate Gentoo license texts |
| `installed.json` | Release package, license, dependency snapshots, two GPKG images, headers, archives and ELF identities |
| `objects.json` | Release pack spans, object coordinates, g09 object records, build rules and compilation units |
| `roles.json` | Release installation evidence, debug case IDs and corresponding release rows, with decisions left null |
| `base-recipes.json` | One private reference for the notice reviewer, with the dependency GPKG metadata location |

## Pins and source attribution

* [Public corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
  at `74401795299e7be1654b8dd0f72a8b41ab0f639e`. The requested pilot
  `gentoo-debug/recovery-20261230/w001/part-01` has two unrelated rows.
  Its base, profile, linker, Gentoo tree and index pins agree with the
  relevant debug parts. Their historical release commit IDs differ.
  `provenance.recorded_releases` retains them. All public corpus reads
  use the requested revision and checked file hashes.
* [Sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
  at `d816a027f196fc4fa25e17e3fa50815deac0e394`. Both configurations use
  `distfiles/b4/bglibs-2.04.tar.gz`, 713,673 bytes, SHA-256
  `e4ae34a4c43f72ff0c5f100b3ac432460e7d736a7f0708d5e429c97dd5c52474`.
  [Upstream](https://untroubled.org/bglibs/archive/bglibs-2.04.tar.gz)
  and the [Gentoo mirror](https://distfiles.gentoo.org/distfiles/b4/bglibs-2.04.tar.gz)
  served identical bytes. The installed USE is
  `abi_x86_64 amd64 elibc_glibc kernel_linux`. The other row adds `test`.
* [Gentoo ebuild](https://github.com/gentoo/gentoo/blob/57dec8dc002a965c647f8d7acd4ffb459e7a31fc/dev-libs/bglibs/bglibs-2.04-r5.ebuild)
  at `57dec8dc002a965c647f8d7acd4ffb459e7a31fc`, SHA-256
  `8aee1b5e7d31032ecc62397e35bc23a5911193a0fb8c8fa1ade1a637cdfecd93`.
  The full source Manifest covers DIST, EBUILD, metadata.xml and six
  AUX patches by size, SHA512 and BLAKE2B. Its DIST line equals the thin
  Git Manifest. Cross-checking also compares the ebuild, metadata, patches,
  three inherited eclasses and three license texts with the pinned Git tree.
  The patches apply in ebuild order with zero fuzz to 28 files. Three
  further literal `src_prepare` edits affect Makefile, TARGETS and
  `net/resolve_ipv4addr.c`.

[Flex recovery](../Flex/recover_flex.py) supplies the revision pins,
cache verification and downloads. The [part 2 helpers](../../pilot/part2/extract.py)
check manifests. The [wave 32 scanner](../../pilot/wave32part07/extract07.py)
binds 473 regular members to their SHA-256 and selected half-open byte
ranges. Names in `sources/W36Bg` flatten `/` to `__`. The selection
includes 151 of 464 C or header files, full README, ANNOUNCEMENT, COPYING
and NEWS, and additional credits and historical excerpts. Every one of
g09's 145 published sections is present under the same source member
after trimming surrounding whitespace. The bcron part's COPYING matches
the complete upstream file. The latter differs from Gentoo `LGPL-2.1`.
Both are retained, along with `LGPL-2` and `GPL-2`.

Review Bruce Guenter's 2018 notice, the historical GPL to LGPL change,
the RPM spec's GPL field and the conflicting per-file terms. The three
GPL-2+ pwcmp sources belong to separate archives. Keep the GNU Library
GPL v2 or later notices and FSF, Drepper, Plumb, Bernstein, Reid, djbdns
and CDB credits. Check the Matsumoto and Nishimura email and reference
language and Cokus request in `misc/random.c`. No mail was sent.
The ebuild installs HTML even with `doc` disabled. Nine `jquery.js` notice
blocks document additional MIT, BSD and GPL terms. Check the full texts,
versions, generated documentation and contact details separately.

## Installed builds and inputs

Both packages have EAPI 8, SLOT `0/2`, the pinned ebuild, `-O2 -pipe`,
the selected USE and the same six saved patches. Neither GPKG contains
a RESTRICT member. Both saved environments declare the empty string.
The release package row also has empty RESTRICT. Preserve any missing
private value until independently checked.

| Property | Consumer dependency | Release target |
| --- | --- | --- |
| GPKG SHA-256 | `dd01410dc5f275f2c70a688cd33737a6e20b185414be285a4d327c38750ec878` | `dfe61df5b745fc90bbe56e2896a4ee6670e6d98c3d60ec5157d125275af8b254` |
| BUILD_TIME | `1797369492` | `1797360507` |
| BUILD_ID | `1` | absent |
| BINPKGMD5 | `4e8a215a7aaeb89e55ec761092b39a09` | absent from snapshot |
| CONTENTS | absent, inspect image and literal links | 229 verified file or symlink claims |
| Installed DSO | 194,856 bytes | 188,360 bytes |
| ELF build ID | `8fbebf2ced5dc74ec292772130bcdbe765068c8a` | `4f17352ed6b58759902231a4b831b2790476725e` |

The dependency agrees with [Systems retry inputs](../../retries/Systems/inputs.json).
Its listed size is the compressed member size. Only this build matches
the following consumer bytes. Both objects have `shared=false` in the
release index. Search by actual ownership, path and SHA-256.

| Captured operand | Occurrences | Verified dependency file |
| --- | ---: | --- |
| `/usr/lib64/libbg.so` | 11 | `/usr/lib64/libbg.so.2.0.0` via one link |
| `/usr/lib64/bglibs/libbg.so` | 7 | Same file via `libbg.so.2.0.0` then `../libbg.so.2.0.0` |
| `/usr/lib64/bglibs/libbg-cli.a` | 2 | Regular archive, 14,072 bytes, `main.o` and `help.o` |

The DSO SHA-256 is `9a43a9da95db33a74e790a7a4b45648cc9d2d7bf47689c5dae72d25748b4d6e0`.
The CLI archive SHA-256 is `33690a66a0d7304260245070826e2410d9d7aa5472765ffc320908a81b8c51f1`.
The other installed link spellings have no matching consumer operand
in this release. The two builds' CLI archives have different hashes
even though the extracted member bytes agree.

The verifier reads four hashed spans of release packs and validates
380 selected tar headers, zstd payloads, sizes and hashes. It also reads
the two complete debug packs. Both bglibs images match 57 source
headers including patched `resolve.h`. The other two match the Makefile
include lines and the concatenation of the sysdeps head, 33 observed
choices and tail. Probe results are inferred from installed bytes.
All five installed archives match 366 ordered Makefile members after
accounting for libtool duplicate-name prefixes. The shared library
exports 537 defined global symbols, needs `libc.so.6` and has SONAME
`libbg.so.2`. The five `surfrand_*` symbols also match the direct release
and debug objects and the installed `libbg.a` member.

## Role evidence

For the full release, `net-mail/relay-ctrl-3.2` has six links,
`sys-apps/ucspi-proxy-1.1-r1` five and `sys-process/bcron-0.11` seven.
The 17 shipped outputs match runtime paths, installed ELF build IDs
and `DT_NEEDED` for `libbg.so.2`. The remaining `test-sched` link is a
test. It and `bcrontab` also take the CLI archive. The dependency snapshot
for `sys-apps/ucspi-unix-1.0-r1` alone gives no link evidence.

Two public debug parts contain bglibs inputs. All 13 corresponding
GNU ld rows have published role `build-internal`. The six bcron rows in
`gentoo-debug/recovery-20261229/w016/part-04` match the installed
dependency bytes and have shipped release counterparts. The seven
target rows in `gentoo-debug/wave-20261228-c/g09` match these full-build
release outputs by CPV, working directory and output.

| g09 output | Debug case | Release installation evidence |
| --- | --- | --- |
| `.libs/libbg.so.2.0.0` | `7ba02b1c4e54745a845fe8d3` | `417664c96218670071855f8f` maps to `/usr/lib64/libbg.so.2.0.0` |
| `crc-gentab` | `511284c3f17479543fb979c0` | `03d2568ff5a2ae78beb4540c` maps to `/usr/bin/crc-gentab` |
| `bg-installer` | `7b34a34c289d3cc79b71632b` | Compile `97a62116aa3bf0c4afece380` and install `155190f39c3790769b7fd528` have identical outputs. Runtime maps the install row to `/usr/bin/bg-installer` |
| Four other `.libs/*.so.2.0.0` outputs | See `roles.json` | CLI, pwcmp, pwcmp-module and vmailmgr have static archives installed. Their shared variants stay build-internal |

The full-build installation check excludes 22 `sys/try*` probes and
177 test-build rows. For comparison, [role_evidence.py](../../role_evidence.py)
considers every matching release path and output kind. Its `release_hint`
for `bg-installer` has no suggestion. Two test-build rows call that same
path build-internal, conflicting with the two shipped full-build rows.
Keep both observations and check the actual build phase and installation.

**Public identity limitation.** The current `build-dataset.py` case ID
from the exported arguments, environment and input paths and digests
matches all seven g09 rows. It differs for all six bcron rows, including
after local restoration with `fetch-case.py`. For example, published
`bcrontab` is `7ca3634e5618d46c9f90b923` and the recomputed ID is
`04f6d79c8dc3cc66f571aa9a`. `roles.json` keeps `case_id`,
`restored_case_id` and `case_id_matches`. The reason is unresolved.
These public rows still provide independently checked object and path
evidence. The private binder rejects conflicting IDs. Do not substitute
a restored case or change its ID to obtain a match.

All 385 direct object paths match release inputs. The GNU ld
input structs have null DWARF fields. The extractor checks the object
index, row counts, actual debug sections, `DW_AT_name`, compilation
directory and producer flags against the release object file names and
the source inventory. Six CRC table sources have generator rules only.
The installer has three archive operands, including a repeated CLI
archive. Its dynamic and static dependencies require separate review.

## Bind selected private consumer records

[bind36.py](bind36.py) follows the Flex `bind35.py` interface from
`rollup/corpus` at `ca3a4f9d342e103ae84558f77ea1d178a98a9e02`.
It reuses the [wave 32 selection and metadata checks](../../pilot/wave32part07/bind_captures.py)
available on main. Use an immutable local capture tree. For each consumer
keep `category__package-version/status`, `effective.json`,
`records/installed.json` and **all** `records/links-bfd/*.json` siblings.
Prepare the original, unedited [owner draft](../../review-owners.md).
Set `captures` and `target` to the private root and exact consumer CPV.
Repeat `--cpv` for more targets.

```sh
objects=0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42
"$py" -B "$d/review_owners.py" --captures "$captures" --cpv "$target" \
  --release-objects "$work/cache/$objects" --out "$work/draft.json"
```

Choose one or more candidates independently. Use a UTF-8 CSV with
exact header `cpv,case_id,capture_sha256,record,output`. Copy the raw
capture digest from the key of `packages[cpv].candidates` and copy
the case ID, record basename and output verbatim. IDs and digests must
be unique across the selection and names unique per target. Public
invocation rows cannot recover private JSON digests.

```sh
"$py" -B "$p/bind36.py" --work "$work/review" --captures "$captures" \
  --draft "$work/draft.json" --candidates "$work/candidates.csv" \
  --out "$work/bglibs-supplement.json"
```

Use a fresh output file, created with mode 0600. By default the join
reads per-target `store/HH/SHA256.zst` files. Add `--store DIR` for a
shared store. The CLI makes no network requests.

* **0** means a mechanical match with store bytes and explicit installed
  RESTRICT. Review all `gaps` even on success.
* **1** writes a report for no match, a withheld owner, a missing whole
  per-target store or absent installed RESTRICT.
* **2** means invalid selection, stale metadata, failed build, integrity
  or I/O error. A missing matching object in a present store is an
  error. Discard any partial result.

The binder verifies all report and text hashes. It rescans selected
targets including excluded siblings and checks the full snapshot only
when every draft target is selected. For a subset, `snapshot_checked`
stays false. Check the selected target flags, successful BFD link,
direct response-file list and literal per-occurrence evidence. Matching
requires the exact dependency build, release membership, digest, size,
path, resolution, ordered links, input group and installed owner. Any
conflicting use withholds bglibs across the selection. A simultaneous
bglibs draft target also withholds it. Normal collection omits ebuild
and environment digests. The join checks supplied values and flags
missing hashes. It never fills absent private RESTRICT from public data.

For [notice review](../../review-notices.md), combine only applicable
`owners` entries with independently reviewed records, consumer and other
owner evidence, and the corresponding recipe arrays. Use
`--sources "$work/review/sources"` or preserve the relative paths in
a combined directory. Omit `--public-part` because it pins an older
manifest. The GPKG reference is for this notice check only. It makes
no claim of a VDB entry in `base.tar`. Keep `review_required` true,
`redistributable` false and the supplement private.

## Tests and limits

```sh
# The first run omits the optional all-shard audit.
W36BG_CACHE="$work/cache" "$py" -B -m unittest discover -s "$p" -p 'test_*bg.py' -v

# Optional audit of all 399 public debug indexes. This uses a separate cache.
"$py" -B "$d/inventory.py" --revision 74401795299e7be1654b8dd0f72a8b41ab0f639e \
  --sources-revision d816a027f196fc4fa25e17e3fa50815deac0e394 \
  --cache "$work/indexes" --out "$work/inventory"
W36BG_CACHE="$work/cache" W36BG_INDEXES="$work/indexes" \
  "$py" -B -m unittest discover -s "$p" -p 'test_*bg.py' -v
```

Without either variable the small offline tests still run. The optional
index audit pins all 399 names and digests, finding 388 target and seven
bcron input occurrences. Integration tests use synthetic private records
and verified public objects. They exercise the existing reviewers with
no selected package decisions and expect the consumer to remain uncovered.
A separate negative test restores the six public bcron cases locally and
checks the identity rejection with projected metadata.

No private captures accompanied this recovery. No base image extraction,
full release pack verification, signature authentication, host scan,
rebuild, generator execution or private replay was performed. Source
paths and symbol evidence cannot establish complete source equivalence,
archive member retention, private installation or approval. Review other
inputs, private build identities, generated and unmarked files, responses
and actual installation independently. Resolve the license conflict,
source and modification obligations and static or dynamic relinking
requirements before considering redistribution. No linking exception
is assumed.

# Join Flex and Readline notices to selected debug links

Run from the Bald checkout root on immutable local inputs. Keep all captures,
drafts and outputs private, outside Git and public staging. The join reads
local files only. It runs no capture commands and issues no approvals.

## Prepare the inputs

Use Python 3.11+ with PyArrow 17+ and zstandard. For recovery and the public
tests use the [Flex recovery instructions](README.md) with Python 3.12,
DuckDB 2.0.1 and zstandard 0.26.0. Add PyArrow to that environment. Only
preparing the public cache needs network access. The pins are

* `kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`
  and its pilot `gentoo-debug/recovery-20261230/w001/part-01`
* `kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`
* `flex.json` SHA-256
  `857592a3ff40c5364a6ffd0ee1fd0c7c3657666230cb0b8006d0db4727d25545`
  from [recover_flex.py](recover_flex.py). This covers all three manifests,
  source inventories and object aliases. The join rechecks all 71 referenced
  upstream files, excerpts and Gentoo license texts.

Set `work` to the private directory containing the populated `cache/` and
`recaptured/`. Use the existing `stage/` if already recovered. For each
selected consumer retain its entire `recaptured/category__package-version/`
snapshot including `status`, `effective.json`, `records/installed.json` and
`records/links-bfd/*.json`. Use the original [ownership draft](../../review-owners.md)
before any edits. To generate one, set `target` to the consumer CPV and repeat
`--cpv` for additional consumers. The release object index is in the cache.

```sh
umask 077
d=scripts/gentoo-corpus/debug
p=$d/shared_inputs/Flex
objects=0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42
python -B "$p/recover_flex.py" --offline "$work/cache" "$work/stage"
python -B "$d/review_owners.py" --captures "$work/recaptured" --cpv "$target" \
  --release-objects "$work/cache/$objects" --out "$work/draft.json"
```

Select one or more candidates independently in UTF-8 `candidates.csv`. Use
the exact header below. For each consumer copy the key of
`packages[cpv].candidates` as `capture_sha256` and its 24-hex case ID,
record basename and output verbatim. Quote CSV fields containing commas.
Case IDs and digests must be unique across the selection. Record names
must be unique within each target. Public invocation rows cannot recover
original capture hashes.

```csv
cpv,case_id,capture_sha256,record,output
```

## Run and inspect

```sh
python -B "$p/bind35.py" --work "$work/stage" --captures "$work/recaptured" \
  --draft "$work/draft.json" --candidates "$work/candidates.csv" \
  --out "$work/flex-supplement.json"
```

Use a new output file (mode 0600). Add `--store DIR` for one shared store.
Otherwise the join checks each target's `store/HH/SHA256.zst`. It verifies
the complete zstd frames, uncompressed size and SHA-256 of matching inputs.
If a whole per-target store is absent, the report records a metadata match
only. A missing object in a supplied or present store is an error.

* **0** means at least one shared owner matched and the mechanical checks
  passed. Inspect `gaps` for human review even on success.
* **1** writes a report with no matching owner, a withheld owner, missing
  private store verification or an unknown installed restriction.
* **2** signals invalid inputs, a stale draft, a failed build, an integrity
  error or an I/O failure. Discard any partial output.

A fresh ownership scan checks candidate identities, input hashes, proposed
owners, terms, exclusions and metadata hashes for each selected target.
`snapshot_checked` is true when every draft target was scanned and the batch
snapshot matched. For a subset, unselected target directories are unnecessary.
The join requires successful GNU ld candidates in the exact target build
directory, effective LICENSE, USE and RESTRICT and complete direct
response-file records. In both CFLAGS and CXXFLAGS the last optimization
flag must be `-O0` and the last debug level must be `-g`, `-g2` or `-g3`,
as in the metadata reviewer and packer. The join checks release membership
only for the pinned objects. It does not certify unrelated inputs or the
full release intersection.

`targets` records the selected identities and observed installed fields.
Compare these with `reference`, derived from the pilot runtime. `uses` identifies
each occurrence by target, original capture digest, group, zero-based index
and literal path. Matching requires the exact installed CPV and build fields,
a resolved installed owner, digest, size, raw path, real path, ordered symlink
chain and response-file status. One conflicting use withholds the whole owner
across the selection. The other owner is checked independently.

Merge only the relevant `owners[cpv]` entries into separate, private
[notice evidence](../../review-notices.md) for this exact selection. Resolve
conflicting evidence before merging. Supply the consumer and other owners,
package selection and recipe arrays independently. Use `stage/` as
`--sources` or preserve the referenced relative files and hashes in a combined
source directory. Omit `--public-part` because it pins an older manifest.
The supplement contains no package decisions or roles. `review_required`
stays true and every emitted `redistributable` stays false. Each emitted
entry carries its gaps in `exceptions` so they reach the reviewer's warnings.

## Evidence limits

* **sys-devel/flex-2.6.4-r6** has LICENSE `FLEX` and RESTRICT `test`.
  Its installed ebuild differs from the release tree at the same CPV.
  The installed version lacks the malloc prototype patch and changes to LTO
  handling. Check the actual build inputs, the advertising language and
  libfl.a's runtime headers separately from generated scanners.
* **sys-libs/readline-8.3_p6-r1** has LICENSE `GPL-3+`. The installed
  ebuild matches. The runtime VDB omits RESTRICT while its saved environment
  declares an empty value. Missing private RESTRICT stays missing in the
  supplement and must be verified independently. An explicit empty value
  remains empty. Check the GPL obligations for both libraries.
* The build comparison uses the installed slot, binary package identifiers,
  build time, repository, EAPI, toolchain flags, inherited eclasses and literal
  USE, LICENSE and RESTRICT. Normal collection omits the installed ebuild
  and environment hashes. If supplied, `ebuild_sha256` and
  `build_environment_sha256` (also spelled `environment_sha256`) must
  agree with the public runtime. The report keeps missing hashes distinct
  from reference values. Confirm private build history, ownership, source
  correspondence, notice completeness, privacy, replay and redistribution
  rights separately.

## Offline checks

Run `python -B "$p/test_bind35_Flex.py" -v` for small independent fixtures.
For all checks, set the following paths and repeat the command.

```sh
export FLEX35_CACHE="$work/cache" FLEX35_BASE="$work/base.tar"
export FLEX35_PILOT="$work/pilot" FLEX35_INDEX="$work/release"
python -B "$p/test_bind35_Flex.py" -v
```

Use the complete pilot at the revision above and GNU readelf. Obtain the
uncompressed base tar from the [verified runtime pack](../../retries/MathDeps/README.md).
For the index directory use the [inventory cache](../../inventory-coverage.md)
at the revision above, rooted where `invocations.parquet` sits beside
`gentoo-debug/`. The aggregate pin covers all 399 debug indexes.

The two pilot cases use neither owner. Across all 399 indexes, 270 links
for 171 consumers in 87 parts use these shared libraries. There are 20
libfl.a, 250 libreadline and 11 libhistory observations matching the pinned
object and alias metadata. Case `b8b9b0553176ef76015658e6` also uses
`//usr/lib64/libreadline.so.8`, an unlisted spelling that remains a gap.
Another 84 inputs belong to builds of the packages themselves.

The [case ID audit](../../case-duplicates.md) reproduces 157 of those 270
IDs from public rows. The other 113 differ. Select only from a fresh
private draft. The runtime verifies all three object paths and lacks the
GCC 15 directory in one release alias. Its saved environments name the two
Flex and seven Readline distfiles in the recovered evidence. A filename
does not prove which source bytes were built. The tests exercise all 12
pinned aliases through both reviewers with temporary records. They do not
establish a private capture match.

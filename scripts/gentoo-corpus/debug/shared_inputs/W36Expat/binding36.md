# Bind Expat evidence to private captures

[Recover the public reference](README.md) first. Run `bind36.py` offline
on a trusted immutable local snapshot. Its arguments and selection CSV
follow `shared_inputs/Flex/bind35.py` as read at rollup/corpus
`ca3a4f9d342e103ae84558f77ea1d178a98a9e02`. It needs no rollup checkout.

Keep all inputs and outputs private. Use the same `work`, `py`, `d` and
`p` variables as in the recovery instructions. Set `target` to the exact
consumer CPV. For each target, keep its complete `recaptured/category__PF/`
directory with `status`, `effective.json`, `records/installed.json`,
`records/links-bfd/*.json` and the object store. Start with the **unedited**
[owner draft](../../review-owners.md). Repeat `--cpv` for more targets.

```bash
umask 077
objects=0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42
"$py" -B "$d/review_owners.py" --captures "$work/recaptured" --cpv "$target" \
  --release-objects "$work/cache/$objects" --out "$work/draft.json"
```

Select one or more candidates in a UTF-8 `$work/candidates.csv`. Use the
exact header below. For each consumer, copy the key from
`packages[cpv].candidates` as `capture_sha256`. Copy its case ID, record
basename and output verbatim. Quote fields containing commas. Case IDs
and capture hashes must be unique across the selection. Record names must
be unique per target.

```csv
cpv,case_id,capture_sha256,record,output
```

```bash
"$py" -B "$p/bind36.py" --work "$work/review" --captures "$work/recaptured" \
  --draft "$work/draft.json" --candidates "$work/candidates.csv" \
  --out "$work/expat-supplement.json"
```

Use a fresh output file. It is created with mode 0600. By default, each
matching target uses its own `store/HH/SHA256.zst`. Alternatively, specify
`--store DIR` for a shared store. The checker verifies the full zstd frames,
raw size and SHA-256 of matching Expat inputs.

| Exit | Meaning |
| ---: | --- |
| 0 | A matching owner was found, all its selected uses passed and the corresponding stores were checked. Review the gaps. |
| 1 | Report written. There was no match, a conflict withheld the owner, or a whole per-target store was absent. Absent stores leave metadata-only observations with `store_checked=false`. |
| 2 | Invalid selection, stale draft, failed build, evidence or blob integrity error, or I/O error. A missing blob in a present or supplied store is an error. Discard any partial output. |

## What the report establishes

* The binder verifies the pinned recovery report, recipe, reference list
  and all 65 staged texts and excerpts. It rescans every selected consumer
  with `review_owners.scan`. `snapshot_checked` is true for a full draft.
  For a subset it checks the selected packages and owner observations.
  It checks release membership for the pinned Expat object only. Other
  owners and unselected records still require independent review.
* The original raw record digest, case ID, output and record name must
  agree. Eligible candidates require successful GNU ld links in the correct
  package build directory, complete direct response-file records, usable
  effective LICENSE, USE and RESTRICT and debug settings. In both CFLAGS
  and CXXFLAGS, the final optimization flag must be `-O0` and the final
  debug level `-g`, `-g2` or `-g3`.
* `uses` gives the target, capture hash, input group, zero-based position,
  raw and resolved paths, ordered symlinks, proposed owner, digest, size
  and issues. Only the seven verified raw spellings of the narrow base DSO
  qualify. The installed resolved path must name the exact CPV. A conflict
  on any Expat occurrence withholds the owner across the selection.
* Compare `targets` with `reference`. All 16 recorded base fields must
  agree, including RESTRICT `test`, USE, repository, slot, toolchain flags,
  inherited eclasses, build time and binary package identifiers. Normal
  collection omits the installed ebuild and saved-environment hashes.
  If supplied, `ebuild_sha256` and `build_environment_sha256` (also
  `environment_sha256`) must match. Missing hashes remain gaps.
* Use [review_metadata.py](../../review-metadata.md) with the printed
  `--base-recipes SHA256 PATH` pair and the mirror archive in
  `$work/cache/dist`. Its template pins an older part. Supply the actual
  consumer recipes, metadata, other owners and independently reviewed
  selection. Merge only the relevant `owners` entry for that exact
  selection into private [notice evidence](../../review-notices.md).
  Preserve the `W36Expat/` paths under `--sources`. Omit `--public-part`
  because it also pins an older manifest.

The supplement supplies no package decisions or roles. `review_required`
stays true and `redistributable` stays false. The binding tests use
synthetic capture fixtures, including a check against the verified shared
object. No private capture, full replay, application test, privacy scan,
exhaustive attribution audit or legal clearance is represented.

## Optional all-index test

With no environment variables the focused suite runs the local controls
and binding fixtures. `W36EXPAT_CACHE` enables the offline recovery and
reviewer checks. For all checks, add the [inventory](../../inventory-coverage.md)
cache directory that contains the pinned root `invocations.parquet` beside
`gentoo-debug/`. Skip the inventory command when reusing a prepared cache.

```bash
rev=74401795299e7be1654b8dd0f72a8b41ab0f639e
src=d816a027f196fc4fa25e17e3fa50815deac0e394
"$py" -B "$d/inventory.py" --revision "$rev" --sources-revision "$src" \
  --cache "$work/index-cache" --out "$work/index-summary"
export W36EXPAT_CACHE="$work/cache"
export W36EXPAT_INDEX="$work/index-cache/kheavey/gentoo-linker-corpus/$rev"
"$py" -B -m unittest discover -s "$p" -p 'test_w36_expat*.py' -v
```

Across all 399 pinned debug indexes, 753 links from 308 other CPVs in
72 parts use this digest and the seven verified spellings. Published roles
include 737 build-internal, nine test and seven shipped links. Expat's own
seven links have 31 local input observations, counted separately. The
[case ID audit](../../case-duplicates.md) reconstructs 217 of the 753
published consumer IDs and disagrees on 536. Public rows alone cannot
recover a capture SHA-256 or certify a private owner.

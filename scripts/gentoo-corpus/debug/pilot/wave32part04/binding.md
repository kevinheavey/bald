# Wave 32 part 04 capture binding

Use Python 3.11+ with PyArrow >=17. Run from the checkout root. Keep all
inputs and outputs private and outside Git. Work from immutable snapshots.
Only the public cache preparation needs network access.

## Inputs

Use [extract04.py](extract04.py) and [targets.json](targets.json) from
`Gentoo32Attribution04` at `39bc8c62d59e463a571896bc39238b4e40d08525`.
Follow the [extractor instructions](README.md) to fill a public cache.
The extractor verifies sources at
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`
and GPL texts from `gentoo-debug/recovery-20261230/w001/part-01` at
`kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`.
The adapter pins the complete extractor evidence to SHA-256
`639c1e0e982fb33daba0e7645ce1512d8df9e4b33d45c556685c4ce9629ec346`
and rechecks every selected excerpt and license text.

Set `CACHE` to the filled cache and `PRIVATE` to the local batch directory.
The offline extraction below creates `work04`. An existing verified extractor
output can be used directly as `--work`.

```text
$PRIVATE/
  recaptured/<category>__<pf>/
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
  draft.json
  candidates.csv
  work04/
    evidence.json
    sources/wave32part04/...
```

Use the original [review_owners.py draft](../../review-owners.md) for this
batch, before human edits. Select rows from its `packages[cpv].candidates`.
The CSV header must be exactly

```csv
cpv,case_id,capture_sha256,record,output
```

Use the candidate key for `capture_sha256` (SHA-256 of the original JSON
bytes), the basename including `.json` for `record` and the exact recorded
output string. Quote CSV fields as needed. Select any nonempty subset of the
nine target CPVs, including multiple links per target. Other CPVs in the
batch are counted and skipped. Only selected CPVs need capture directories.
Each selected case ID and digest must be unique. Public replay records
cannot supply original capture identities.

## Offline staging

Use fresh destinations. Keep stdout from the notice reviewer private.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave32part04
work=$PRIVATE/work04
out=$PRIVATE/bound04
python3 -B "$p/extract04.py" "$CACHE" "$work"
python3 -B "$p/bind_captures.py" --captures "$PRIVATE/recaptured" \
  --draft "$PRIVATE/draft.json" --candidates "$PRIVATE/candidates.csv" \
  --work "$work" --out "$out"
python3 -B "$d/review_notices.py" --captures "$PRIVATE/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$out/sources" --evidence "$out/evidence.json" \
  --out "$PRIVATE/notice-stage04" > "$PRIVATE/notice-draft04.json"
```

Omit `--public-part` because the reviewer pins an older manifest. The
selected texts travel under `sources/wave32part04`. The two recipe arrays
project captured flags for notice review only. Full source and build recipes
still require [metadata review](../../review-metadata.md).

The binder exits 0 after writing a private draft. Exit 2 indicates invalid
input or I/O failure. Discard partial output after I/O errors.

The binder hashes the original link JSON and recomputes each case ID and
owner suggestion. It compares the recorded input paths and digests to the
draft, including response files. Direct `@file` arguments must match the
recorded response paths in order. It also checks installed and effective
file hashes, owner observations, target LICENSE and effective RESTRICT.
A captured compile `A` must name the one pinned archive. A recorded build
status must be zero. Unresolved or cross-target owners, stale selections,
inconsistent terms and fetch, mirror or bindist restrictions stop binding.
`snapshot_checked` records whether the full draft snapshot was recomputed.
A mixed subset checks its selected evidence independently.

## Reading the drafts

* `evidence.json` retains selected archive inventories, record identities,
  input paths and ownership evidence. The reviewer's required `approved`
  key selects records by digest. The binder sets `redistributable` to
  false for every owner, omits packer roles and issues no approvals.
* `gaps.json` lists unselected targets, missing compile archive lists,
  possible generators, exception notes and files needing manual review.
  `shared_owners` maps each installed owner to every affected
  `[target, capture_sha256, group, path]`. Obtain independent installed
  recipes, attribution and texts for these CPVs. `unknown_restrict` lists
  absent installed values. Preserve the distinction from a recorded empty
  string. Verify build-root and generated-file assignments independently.
* [review_notices.py](../../review-notices.md) exits 1 with a draft when
  evidence is incomplete, as expected for shared owners. Inspect `issues`,
  `uncovered` and `warnings`. Exit 2 indicates an error. Even exit 0
  leaves redistribution, corresponding sources, exceptions, object bytes,
  host screening and replay for separate checks.

## Tests

Run `python3 -B "$p/test_bind_04.py" -v` for local controls. For all cases,
also install Python zstandard, GNU readelf and the zstd CLI. Point `PILOT`
at the complete public part above and `RELEASE` at a separate directory
containing the corpus root `objects.parquet` and sources root
`sources.parquet` from the specified revisions.

```sh
WAVE32PART04_CACHE="$CACHE" CAPTURE04_PILOT="$PILOT" CAPTURE04_RELEASE="$RELEASE" \
  python3 -B "$p/test_bind_04.py" -v
```

The integration tests verify the public part and all nine source tuples.
The two public cases belong to fetchlog and genromfs and exercise exclusion
from this part. Test-only capture fixtures exercise the selected-record
join and shared input paths. They provide no private batch evidence.

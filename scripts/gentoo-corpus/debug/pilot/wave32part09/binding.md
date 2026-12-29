# Bind wave 32 part 09 to private captures

Run from the repository root with Python 3.11+, PyArrow 17+ and zstandard.
Keep all inputs, extracts, drafts and staged notices outside Git in a private
directory. Use a completed read-only capture snapshot throughout. Binding
and notice staging work offline and run no package or capture code.

## Inputs

Use the source recipe from `Gentoo32Attribution09` at
`bf8f81e6b8b74d6a13582fa99bf6bea97b52de45`. The [extractor](https://github.com/kevinheavey/bald/blob/bf8f81e6b8b74d6a13582fa99bf6bea97b52de45/scripts/gentoo-corpus/debug/pilot/wave32part09/README.md)
checks nine archives from `kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Generic BSD, GPL-2 and
LGPL-2.1 texts come from `kheavey/gentoo-linker-corpus` at
`74401795299e7be1654b8dd0f72a8b41ab0f639e` under
`gentoo-debug/recovery-20261230/w001/part-01`.

Set `LOCAL` to an existing private directory. `--work` takes the extractor's
output. Its original `evidence.json` must hash to
`749b5273f8958355398b3c6b89cb0e05b7abbaca0e376a8f6085e04b82f7f5da`.
Preserve the relative paths and bytes under `sources/`.

```text
$LOCAL/
  cache/                         public extractor cache
  work/evidence.json
  work/sources/wave32part09/...
  owners.json                    unedited review_owners.py draft
  candidates.csv
  recaptured/<category>__<pf>/
    status
    effective.json
    records/installed.json
    records/links-bfd/<timestamp>-<pid>.json
```

Use the [ownership workflow](../../review-owners.md) for `owners.json`.
The release index is the dataset root `objects.parquet` with SHA-256
`0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42`.
The CSV selects a subset of the draft candidates. Use this exact UTF-8 header.

```csv
cpv,case_id,capture_sha256,record,output
```

For each chosen entry in `packages[cpv].candidates`, use the map key as
`capture_sha256` and copy `case_id`, the `record` basename and `output`
verbatim. Use CSV quoting for commas. Select once per raw digest and case ID.
The ID alone can repeat across different records. Other CPVs in a mixed CSV
are skipped. At least one of this part's exact CPVs must match.

## Offline staging

To populate an empty public cache separately, run the extractor command
with `--fetch` before the two paths on a connected machine. Transfer just
the public cache or the verified extraction. With the cache present, run
the following once. Skip the first Python command if work already exists.

```sh
set -euC
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave32part09
b=$LOCAL/bound-09
python3 -B "$p/extract09.py" "$LOCAL/cache" "$LOCAL/work"
python3 -B "$p/bind_captures.py" --captures "$LOCAL/recaptured" \
  --draft "$LOCAL/owners.json" --candidates "$LOCAL/candidates.csv" \
  --work "$LOCAL/work" --out "$b"
python3 -B "$d/review_notices.py" --captures "$LOCAL/recaptured" \
  --recipes "$b/recipes.json" --base-recipes "$b/base-recipes.json" \
  --evidence "$b/evidence.json" --sources "$b/sources" \
  --out "$LOCAL/stage-09" >"$LOCAL/notice-draft-09.json"
```

Use new destinations every time. The adapter returns 0 for a written
private draft, including drafts with gaps. A mismatch or malformed selection
fails without installing the output. The [notice reviewer](../../review-notices.md)
returns 1 for open issues and 0 for mechanically complete evidence.
Exit 2 indicates invalid inputs or an I/O error. Discard that attempt.
It pins an older manifest for `--public-part`, so use the local texts above.

## Review boundaries

* `evidence.json` retains selected archive inventories, source notes, raw
  record identities, input digests, path resolution evidence and installed
  observations. The reviewer's required `packages[cpv].approved` lookup
  contains only raw hashes and input owner maps. No role or approval is
  granted. Every owner has `redistributable: false`.
* The adapter rescans selected CPVs with `review_owners.py` and checks
  capture, installed and effective hashes, the canonical case ID, build
  directory, target identity, input and response owners and terms. It
  checks the draft snapshot when all draft CPVs are selected. Otherwise
  it reports the missing whole-batch check and leaves other CPVs untouched.
  The release index intersection is outside this check.
* `recipes.json` holds actual effective flags. `base-recipes.json` carries
  installed terms for used shared owners. These are notice reviewer inputs
  only. `sources/` contains the selected targets' hash-checked excerpts and
  texts. A recorded compile archive list must match the pinned basename.
* Read `gaps.json` alongside the notice draft. Shared inputs, generator
  hints and unresolved paths use `[cpv, capture_sha256, group, path]`.
  Check all owner suggestions, including build-root matches. Supply
  independent shared-owner notices and resolve missing LICENSE or RESTRICT
  evidence privately. Unknown RESTRICT stays distinct from verified empty.
  Treat fetch, mirror and bindist as blockers. Review missing status or
  archive evidence, each source note and the full member gaps before use.
  This step cannot establish object provenance, generated code coverage,
  replay success, privacy clearance or redistribution rights.

## Tests

Run `python3 -B "$p/test_bind_09.py" -v` for offline fixtures. For all tests,
place the complete pinned part under `$LOCAL/public/pilot/`, and put
the dataset root `objects.parquet` and source dataset root `sources.parquet`
directly under `$LOCAL/public/`. Reuse the populated extractor cache.

```sh
WAVE32PART09_CACHE="$LOCAL/cache" WAVE32PART09_PUBLIC="$LOCAL/public" \
  python3 -B "$p/test_bind_09.py" -v
```

The test uses GNU readelf to validate the pilot and checks all nine source
index rows. The pilot contains fetchlog and genromfs. Neither is in this
part. The tests use constructed capture records only in temporary fixtures.

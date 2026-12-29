# Wave 32 part 12 capture binding

Run from the Bald root with Python 3.11+, PyArrow 17+ and zstandard.
Use private storage outside Git. The adapter works offline. It reads an
unchanged [ownership draft](../../review-owners.md) and selects **only**
CSV rows for exact CPVs in this part. Neither published pilot target
(fetchlog and genromfs) belongs to the nine.

## Prepare the public inputs separately

Use the [source recipe](https://github.com/kevinheavey/bald/tree/11022a6d93d38639ae54d55cdecdd763ba5affd4/scripts/gentoo-corpus/debug/pilot/wave32part12)
from `Gentoo32Attribution12` at `11022a6d93d38639ae54d55cdecdd763ba5affd4`.
The extractor, targets.json and its test must be beside this adapter
to prepare the inputs and rerun the public tests.
Set `scratch` to a fresh private directory. Only the cache preparation
step here needs network access and curl.

```sh
set -eu
umask 077
debug=scripts/gentoo-corpus/debug
p=$debug/pilot/wave32part12
python3 -B "$p/extract12.py" --fetch "$scratch/cache" "$scratch/seed"
```

The cache mirrors `kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394`. Its `public/` holds the subset
of `kheavey/gentoo-linker-corpus` at
`74401795299e7be1654b8dd0f72a8b41ab0f639e` under
`gentoo-debug/recovery-20261230/w001/part-01` used for text comparisons.
For offline staging use the seed directly or reproduce it in a new directory.

```sh
work=$scratch/review
python3 -B "$p/extract12.py" "$scratch/cache" "$work"
```

`--work` takes that read-only extractor output. The adapter pins
`evidence.json` to SHA-256
`900e1e3d2d0f0ef3b5bffe4943b298943db9d2a3ededf02344308697086faa33`
and checks each selected upstream excerpt, Gentoo text and build exception
under `sources/wave32part12/` against it.

## Bind and stage offline

Set `batch` to the local batch root. Keep captures and evidence immutable
through both commands. Use new output paths for every attempt. Expect the
notice command to return 1 when it reports shared-owner gaps.

```text
batch/
  draft.json                         review_owners.py without --review
  candidates.csv                     selected rows, UTF-8
  recaptured/<category>__<pf>/
    effective.json
    status                           must be zero if present
    records/installed.json
    records/links-bfd/<record>
```

The CSV header is exactly
`cpv,case_id,capture_sha256,record,output`. Use the candidate's 24-digit
lowercase hexadecimal case ID, its key (SHA-256 of the original JSON
bytes), its filename including `.json` and its exact output spelling.
Quote CSV fields as needed. Select one or more links for any subset of
the nine. Other CPVs need no capture directories. Repeated selected IDs
or digests, an empty intersection and stale selections fail.

```sh
out=$scratch/bound
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$work" --out "$out"

python3 -B "$debug/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$work/sources" --evidence "$out/evidence.json" \
  --out "$scratch/notice-stage" > "$scratch/notice-draft.json"
```

Binding exits 0 for a written private draft. Discard any partial output
after errors. The [notice reviewer](../../review-notices.md) exits 1 for
issues (expected with shared owners) and 2 on invalid input or I/O failure.
Inspect the JSON even on exit 0. Omit `--public-part` because the reviewer
pins an earlier pilot.

* `evidence.json` supplies target notices and exact path assignments.
  The reviewer's required `packages[cpv].approved` map selects records by
  digest. Each entry contains only `input_owners`. No roles, rights decisions
  or packing approvals are issued. Every owner has `redistributable: false`.
* `recipes.json` and `base-recipes.json` are notice-review inputs only.
  They use captured effective flags and the selected installed owners'
  LICENSE and RESTRICT observations. A missing RESTRICT stays unknown.
  An observed empty string stays empty. Conflicts and fetch, mirror or
  bindist restrictions stop binding.
* `gaps.json` links each target to its selected records, metadata hashes,
  archive, unmatched members, helper exceptions and review notes. It lists
  unknown restrictions, missing or additional archive evidence, generator
  hints and each shared owner lacking attribution and license texts.
  Input rows give target, capture digest, group and exact recorded path.
  Supply separately reviewed shared evidence for the exact installed CPVs.

The adapter recomputes case identity and ownership suggestions. It compares
recorded digests for inputs and response files. It rejects unresolved
and cross-target assignments and requires a target-owned input. It checks
the draft snapshot digest when every draft CPV is selected. For a mixed
subset, `snapshot_checked` is false and only selected evidence is checked.
Review generated, copied and build-local inputs independently. Matching
archive names and pinned source excerpts cannot establish what was linked.
Object-store verification, release matching, replay, sensitive-data review,
source obligations and final rights decisions remain separate.

## Reproduce the checks

`python3 -B "$p/test_bind_12.py" -v` runs the local negative controls.
Set `W32P12_CACHE=$scratch/cache` for the real nine-target extraction and
review tests. For full pilot validation, also install GNU readelf
and prepare these public files in scratch before going offline.

```sh
hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
release=$hub/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
sources=$hub-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
part=gentoo-debug/recovery-20261230/w001/part-01
export W32P12_CACHE=$scratch/cache W32P12_PILOT=$scratch/$part
export W32P12_INDEX=$scratch/sources.parquet W32P12_OBJECTS=$scratch/objects.parquet
curl -qfsSL --retry 3 "$sources/sources.parquet" -o "$W32P12_INDEX"
curl -qfsSL --retry 3 "$release/objects.parquet" -o "$W32P12_OBJECTS"
mkdir -p "$W32P12_PILOT"
(
  cd "$W32P12_PILOT"
  curl -qfsSLO --retry 3 "$release/$part/SHA256SUMS"
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r digest path
  do
    curl -qfsSL --retry 3 --create-dirs "$release/$part/$path" -o "$path"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
python3 -B "$p/test_wave32part12.py" -v
python3 -B "$p/test_bind_12.py" -v
```

The pilot test validates the full shard against both release indexes,
checks all nine source rows and confirms zero pilot target overlap. Only
the tests create link fixtures and use the pilot's base flags to exercise
the data formats. Public invocation rows cannot replace private raw JSON.

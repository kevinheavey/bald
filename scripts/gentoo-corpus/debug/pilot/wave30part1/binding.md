# Bind wave 30 part 1 notices to private captures

Run from a trusted Bald checkout with Python 3.11+, PyArrow 17+ and
zstandard 0.22+. Keep the capture snapshot immutable and all inputs,
diagnostics and results in private scratch outside Git. Binding is offline.
It never runs captured commands, opens guest paths or grants approval.

## Prepare the public inputs

Use the [committed extractor](README.md) for all eleven targets. The
following preparation uses anonymous HTTPS and curl. Skip it if the
verified public cache and root object index already exist.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave30part1
scratch=$(mktemp -d)
hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
revision=74401795299e7be1654b8dd0f72a8b41ab0f639e
sources=d816a027f196fc4fa25e17e3fa50815deac0e394
release=$hub/resolve/$revision
export WAVE30PART1_CACHE=$scratch/$sources WAVE30PART1_OBJECTS=$scratch/objects.parquet
python3 -B "$p/extract_wave30.py" "$WAVE30PART1_CACHE" "$scratch/seed" --fetch
curl -qfsSL --retry 3 "$release/objects.parquet" -o "$WAVE30PART1_OBJECTS"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $WAVE30PART1_OBJECTS" | sha256sum -c -
```

The object index is for [ownership review](../../review-owners.md).
The binder needs only the extractor **output** for `--work`. It pins
`owners.json` and `provenance.json` to the same byte digests as
`test_wave30part1.py`. Leave the relative paths and bytes in `sources/`
intact. Every selected excerpt and license text is hash checked.

## Select local records

Use the original `review_owners.py` draft generated without `--review`.
Set `batch` to the private batch root. The inputs can also live separately.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<package-version>/
    effective.json
    status                         if retained
    archives                       if retained
    records/installed.json
    records/links-bfd/<record>.json
```

Use this exact UTF-8 CSV header.

```csv
cpv,case_id,capture_sha256,record,output
```

For each desired link copy the exact CPV and the key of
`packages[cpv].candidates[capture_sha256]` plus that entry's 24-hex case ID,
JSON basename including `.json` and verbatim output. Quote commas as CSV.
Both hashes use lowercase hex. Use the SHA-256 of the original record bytes.
A normalized case ID can repeat across captures. Choose at most one per ID.
Duplicate digests and repeated filenames within a target also fail.
The binder counts and skips rows outside these eleven exact CPVs. At least
one row must match. Only selected targets need local capture directories.

## Bind offline

With the public cache available locally, reproduce the extraction offline
or set `work` to the intact seed above. Use a new output under an existing
private directory for each run.

```sh
work=$scratch/extracted
out=$scratch/bound
python3 -B "$p/extract_wave30.py" "$WAVE30PART1_CACHE" "$work"
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$work" --out "$out" || status=$?
test "$status" -le 1
```

* **2** rejects invalid evidence, an existing destination or a staging error.
* **1** writes a private draft with open issues. Expect this for shared
  owners and unknown RESTRICT. Inspect `gaps.json` before further review.
* **0** means the mechanical notice checks found no issues. Review the
  warnings and outstanding source questions even on success.

For each selected CPV the binder verifies the installed and effective file
hashes, installed target and any retained build status and compile archive
observations. It recomputes the GNU link identity and ownership candidate
from raw bytes, including every input and response path. Probes, incomplete
links, unresolved or conflicting owners and cross-target assignments fail.
A link needs a target-owned input. Direct `@file` names must match the
record in order. Check their actual expansion separately.

The effective LICENSE must match the extraction. A captured A must name
the exact archive. Missing A, USE or status and USE outside the published
source configurations generate warnings. The public index lists two
librsync configurations. Verify private build choices independently.
Installed and effective terms must agree where observed. Missing RESTRICT
remains unknown, including when a prior installation supplies a value.
An observed empty string stays empty. The tokens fetch, mirror and bindist
block binding, including inside conditions.

## Review the result

* `evidence.json` links selected raw digests, ownership suggestions, metadata
  hashes, draft and CSV hashes to the pinned archives, member origins and
  notice selections. `packages[cpv].approved` is the notice reader's lookup.
  No role is assigned. All redistribution flags stay false. A whole-draft
  snapshot check needs every draft CPV's installed inventory. Mixed subsets
  report `snapshot_checked: false` and still check each selected observation.
* `gaps.json` contains the notice review, unknown restrictions, shared owners,
  unselected targets and archive members without excerpts. `uncovered` groups
  affected paths by owner, target, raw digest and input group. Check generator
  hints, repeated banners, the [target-specific gaps](README.md#specific-gaps)
  and especially the bbtools hold for an upstream grant.
* `recipes.json` and `base-recipes.json` project the observed notice fields.
  The binder runs [notice review](../../review-notices.md) into `notice-stage/`.
  Omit `--public-part` because that option pins an older pilot.

To repeat the notice check with a new destination, run the following.
The reviewer also exits 1 for unresolved issues.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$work/sources" --evidence "$out/evidence.json" \
  --out "$scratch/repeat" > "$scratch/repeat.json" || test "$?" -eq 1
```

Verify actual source membership, patches, generated code, installed owners
and their notices separately. Store integrity, release overlap, private
data review, replay, corresponding sources and rights remain independent
checks. Keep the entire draft local.

## Reproduce the offline tests

The basic fixture tests run with `python3 -B "$p/test_bind_w30_1.py" -v`.
Set `WAVE30PART1_CACHE` for the real extractor tests. For full coverage
also install GNU readelf and prepare these additional public fixtures
before going offline, using the variables from the first command block.

```sh
part=$release/gentoo-debug/recovery-20261230/w001/part-01
export WAVE30PART1_PART=$scratch/part-01
for name in sources.parquet configurations.parquet
do
  curl -qfsSL --retry 3 "$hub-sources/resolve/$sources/$name" -o "$WAVE30PART1_CACHE/$name"
done
mkdir "$WAVE30PART1_PART"
(
  cd "$WAVE30PART1_PART"
  curl -qfsSL --retry 3 "$part/SHA256SUMS" -o SHA256SUMS
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash path
  do
    curl -qfsSL --retry 3 --create-dirs "$part/$path" -o "$path"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Then run both commands offline.

```sh
python3 -B "$p/test_wave30part1.py" -v
python3 -B "$p/test_bind_w30_1.py" -v
```

The tests verify both source indexes and the complete public pilot against
the pinned release files. Its two targets are fetchlog and genromfs.
Neither belongs to this part. Tests use temporary link fixtures, including
one with the public shared input metadata. They establish no private case
identity or redistribution rights.

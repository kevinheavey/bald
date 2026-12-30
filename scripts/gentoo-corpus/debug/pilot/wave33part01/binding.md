# Bind wave 33 part 01 notices to private debug captures

Use Python 3.11+, PyArrow 17+ and zstandard 0.22+ from the Bald checkout.
Keep captures, candidate lists, diagnostics and outputs in private scratch
outside Git. Work offline on a completed, immutable snapshot. The binder
reads local files and writes a review draft. It never runs an ebuild, opens
a path named by a linker argument or makes a redistribution decision.

## Prepare the public material

Only this preparation step needs a network connection. On a connected
machine use the [committed extractor](README.md) and anonymous HTTPS.
Use a fresh scratch directory. Skip the fetch for an existing verified cache.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave33part01
w=$(mktemp -d)
src=d816a027f196fc4fa25e17e3fa50815deac0e394
export WAVE33PART01_CACHE="$w/cache/$src"
python3 -B "$p/extract_wave33part01.py" --fetch "$WAVE33PART01_CACHE" "$w/seed"
```

Use the populated cache offline. The following command rebuilds the
extractor output without downloading anything.

```sh
python3 -B "$p/extract_wave33part01.py" "$WAVE33PART01_CACHE" "$w/extracted"
```

Pass **the extractor output directory** as `--work`. Keep its `sources/`
tree and its original `evidence.json` together. The pinned SHA-256
`30343561ddc49fb6c508f2ad57bc40f9d95541ad07023ca7d86bc7237ccb461d`
covers both revisions, all seven target CPVs, archive inventories, Gentoo
files, exception notes and every excerpt and license text reference.
The notice reader checks the bytes of each referenced file for selected targets.

## Bind a local selection

Use an unedited [ownership draft](../../review-owners.md) and a UTF-8 CSV.
The paths may be supplied separately. A typical batch looks like this.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<pf>/
    status
    effective.json
    records/installed.json
    records/links-bfd/<record>
```

Use the exact header below. Select one row per desired link from
`packages[cpv].candidates` in the draft.

```csv
cpv,case_id,capture_sha256,record,output
```

Keep the CPV including revision, 24 lowercase hex case ID, 64 lowercase
hex candidate key (SHA-256 of the original JSON bytes), record basename
including `.json` and literal output spelling. Quote commas as CSV.
Multiple records for one CPV are allowed. Select each case ID and digest
once, and each filename once within a CPV. A case ID can recur across raw
captures. Choose the precise capture by hash and filename. Other parts'
CPVs are counted and skipped. At least one row must select this part.

Set `batch` to the local batch directory. Choose a new destination under
an existing private parent.

```sh
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$w/bound" || status=$?
test "$status" -le 1
python3 -m json.tool "$w/bound/gaps.json"
```

* **2** rejects invalid data, a staging error or a used destination. No
  new draft is installed. Check the private diagnostic.
* **1** writes a private draft with unresolved notice or restriction issues.
* **0** writes a draft without mechanical notice issues. File-level gaps,
  warnings, ownership and legal review still apply on every run.

The binder hashes the selected record, installed inventory and effective
metadata before parsing. It recomputes the GNU link candidate, including the
case ID, working directory, owner suggestions, resolution evidence and
input and response digests. It rejects configure probes, failed or incomplete
links, ambiguous owners, cross-target assignments, conflicting metadata,
edited decisions and `fetch`, `mirror` or `bindist` restrictions. A selected
link must have a target-owned ordinary input. A recorded failed build blocks
binding. Missing build status produces a warning.

Effective LICENSE must agree with the verified source expression. When
present, compile-phase A must name exactly the pinned archives, including
both files for FAM and eblook. USE must match one indexed configuration.
The two xine-lib variants differ by `imagemagick` and the GPSBabel variants
by `test`. Missing A or USE produces a warning. An installed copy of a target
can predate the compile. It cannot fill missing compile flags.

## Review the private output

* `evidence.json` pins the draft, CSV, extraction and metadata. The
  [notice reviewer](../../review-notices.md) uses `packages[cpv].approved`
  to select records by raw digest. The map contains no role or attestation.
  Review exact path spellings, inputs, response files and generator hints.
  All redistribution flags stay false.
* `recipes.json` and `base-recipes.json` contain only the notice review
  fields. A recorded empty RESTRICT remains `""`. Missing RESTRICT stays
  absent, including when only one build lacks a shared owner's value.
  Per-target `observations` in the evidence retain the distinction using
  JSON null for missing observations.
* `gaps.json` lists `issues`, `warnings`, `unknown_restrict` by owner and
  target, and `uncovered` paths grouped by owner with target, raw digest,
  input group and path. Supply independent attribution and license texts
  for `shared_owners`. Inspect `source_gaps` by CPV, archive member and
  Gentoo file alongside the [target review notes](README.md#matching-to-a-build).
  With only a subset of the draft CPVs, `snapshot_checked` is false because
  the global checksum needs every installed inventory. The selected records
  and observations are still checked.
* `notice-stage/` contains the reviewer's draft attachments. To reproduce
  the review independently, run the following command. Leave off
  `--public-part` because the reviewer pins an older manifest.

```sh
status=0
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$w/bound/recipes.json" --base-recipes "$w/bound/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$w/bound/evidence.json" \
  --out "$w/repeat" > "$w/repeat.json" || status=$?
test "$status" -le 1
```

Verify actual distfile bytes, patches, generated files, linked archive
members, response expansion, installed owners, build roles, object store,
debug producers, replay, privacy and license obligations independently.
No match establishes which source members were compiled or grants rights.

## Reproduce the offline tests

Small fixtures run with `python3 -B "$p/test_bind_w33_01.py" -v` alone.
For all integration tests, also install GNU readelf. Prepare the public
indexes and pilot alongside the cache above on the connected machine.

```sh
hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
base=$hub/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
part=$base/gentoo-debug/recovery-20261230/w001/part-01
for file in configurations.parquet sources.parquet; do
  curl -qfsSL "$hub-sources/resolve/$src/$file" -o "$WAVE33PART01_CACHE/$file"
done
curl -qfsSL "$base/objects.parquet" -o "$w/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/objects.parquet" | sha256sum -c -
mkdir "$w/part-01"
(
  cd "$w/part-01"
  curl -qfsSL "$part/SHA256SUMS" -o SHA256SUMS
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r digest file; do
    curl -qfsSL --create-dirs "$part/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Then run offline. The source stager checks both Parquet indexes against
the pinned source manifest.

```sh
export WAVE33PART01_STAGED="$w/staged"
export WAVE33PART01_PART="$w/part-01" WAVE33PART01_OBJECTS="$w/objects.parquet"
cpvs=$(python3 -c 'import json,sys; print(*json.load(sys.stdin))' < "$p/targets.json")
python3 -B "$d/sources.py" --offline --cache "$w/cache" --out "$WAVE33PART01_STAGED" $cpvs
python3 -B "$p/test_wave33part01.py" -v
python3 -B "$p/test_bind_w33_01.py" -v
```

The pilot contains fetchlog and genromfs. Neither target nor any of the
four base CPVs belongs to this part. The tests verify the pilot separately
and use synthetic link records for the seven targets with the real
extracted notices. They run both reviewer CLIs without private inputs.

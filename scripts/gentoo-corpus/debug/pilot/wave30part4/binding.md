# Bind wave 30 part 4 notices to private captures

Run from the Bald root with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
Keep the cache, captures, diagnostics and all outputs in private scratch
outside Git. Use an immutable snapshot. The binder reads local files only.

## Prepare public inputs separately

On a connected machine use the [committed extractor](README.md) to populate
a cache. Skip the fetch if the cache is already complete.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave30part4
w=$(mktemp -d)
python3 -B "$p/extract_wave30part4.py" --fetch "$w/cache" "$w/seed"
```

The extractor pins the source and pilot manifests. To reproduce its output
offline in a fresh directory, run

```sh
python3 -B "$p/extract_wave30part4.py" "$w/cache" "$w/work"
```

Pass that **extracted directory** as `--work`. Keep `owners.json`,
`provenance.json` and `wave30part4/` together. The adapter pins the two
indexes to the byte hashes in `test_wave30part4.py`. The notice reviewer
checks the selected excerpts and license texts against the pinned owners.
Keep provenance for full member names, patch hashes and excerpt ranges.

## Select records offline

Set `batch` to the local batch root. The directory names follow the pilot's
`build/run.sh`. Only selected CPVs need capture directories.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<package-version>/
    status                         zero if present
    effective.json
    records/installed.json
    records/links-bfd/<record>
```

Use the original [ownership draft](../../review-owners.md) made without
`--review`. To make one locally, supply the release root object index
described below and repeat `--cpv` for the actual targets. For example,

```sh
python3 -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --cpv app-admin/watchfolder-0.3.3-r2 --release-objects "$w/objects.parquet" \
  --out "$batch/draft.json"
```

Use this exact UTF-8 CSV header.

```csv
cpv,case_id,capture_sha256,record,output
```

Copy each wanted link from `packages[cpv].candidates[capture_sha256]`.
Include the full CPV with revision, the 24 lowercase hex digits of the case
ID, the 64 lowercase hex digits of the original record's SHA-256, its JSON
basename and its verbatim output. Quote commas using CSV rules. Different
captures can share a normalized case ID. Select only one of them. Repeated
selected IDs, digests or package filenames fail. Other CPVs in a mixed CSV
are counted and skipped. At least one of the eleven CPVs must be selected.

```sh
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/work" --out "$w/bound" || status=$?
if [ "$status" -gt 1 ]; then exit "$status"; fi
python3 -m json.tool "$w/bound/gaps.json"
```

* Exit 2 rejects invalid inputs or a staging error. Use a new directory
  under an existing private parent outside the captures and work tree.
* Exit 1 writes a draft with open issues. Check `shared_owners`,
  `unknown_restrict`, `issues` and `uncovered` in `gaps.json`. Each uncovered
  path names its target, raw digest, input group and exact spelling.
* Exit 0 means the mechanical notice checks have no issues. Always inspect
  `warnings`, including generator hints, missing status, missing A or USE,
  response expansion and the [target exceptions](README.md#coordinator-handoff).

## What the draft establishes

The binder hashes the original capture, installed inventory and effective
metadata. It checks the installed target, Portage directory, GNU link
outcome and probe classification, then regenerates the case and owner
suggestions with `review_owners.py`. It checks input and response path
spellings, recorded hashes, observed terms and the complete selected draft
candidate. Unresolved, conflicting or cross-target owners fail. A selected
link needs a target-owned input. The global snapshot includes inventories
for every draft CPV. With a subset, `snapshot_checked` is false.

The stripped effective LICENSE must match the pinned notice expression.
If present, effective A must name the single pinned distfile, including the
raw normalizemime source. USE is retained for review. The extractor does
not pin a unique build configuration. Missing effective or shared-owner
RESTRICT stays absent and produces an unknown restriction issue. An
explicit empty string remains empty. A previous target installation cannot
fill missing compile flags. Conflicting terms or fetch, mirror or bindist
restrictions stop binding.

`evidence.json` records the selection and input hashes. Its
`packages[cpv].approved` map is the notice reader's digest selector.
No role or redistribution approval is issued. Every redistribution flag
is false. The recipe arrays project only the fields used for review.
`notice-stage/` contains the draft notices. To repeat the notice check,
leave off `--public-part`, which pins an earlier release.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$w/bound/recipes.json" --base-recipes "$w/bound/base-recipes.json" \
  --evidence "$w/bound/evidence.json" --sources "$w/work" \
  --out "$w/repeat" > "$w/repeat.json" || test "$?" -eq 1
```

Supply independent shared-owner notices and restrictions in a separate
review copy. Verify ownership, response contents, stored objects, actual
build inputs, generated files, source obligations, privacy and replay
separately. Neither a matching filename nor a successful check proves
which source bytes contributed to a link.

## Offline tests

The fixture tests run with `python3 -B "$p/test_bind_w30_4.py" -v`.
For all tests install GNU readelf and first cache the public files
anonymously. Use the same scratch root as above.

```sh
hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
release=$hub/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
sources=$hub-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
pilot=$release/gentoo-debug/recovery-20261230/w001/part-01
(
  cd "$w"
  curl -qfsSL --retry 3 "$release/objects.parquet" -o objects.parquet
  echo '0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  objects.parquet' | sha256sum -c -
  for file in sources.parquet configurations.parquet; do
    curl -qfsSL --retry 3 "$sources/$file" -o "$file"
    grep -F "  $file" cache/SHA256SUMS | sha256sum -c -
  done
  mkdir part-01
  cd part-01
  cp ../cache/public/SHA256SUMS .
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file; do
    curl -qfsSL --retry 3 --create-dirs "$pilot/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Then run offline.

```sh
export NOTICES4_CACHE="$w/cache" BIND_W30_4_PUBLIC="$w"
python3 -B "$p/test_wave30part4.py" -v
python3 -B "$p/test_bind_w30_4.py" -v
```

The tests validate the two-case pilot, all eleven source rows and thirteen
configuration rows. The pilot contains fetchlog and genromfs, both outside
this part. Positive bindings use synthetic target links with the real
extracted notices. The reviewer test uses the pilot's four sets of base
flags and 18 shared input records, including both loader configuration
files. No private campaign records are needed.

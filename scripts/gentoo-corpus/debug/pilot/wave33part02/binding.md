# Bind wave 33 part 02 notices to private captures

Use Python 3.11+, PyArrow 17+ and zstandard 0.22+ in a trusted Bald checkout.
Run from the repository root. Keep the capture snapshot, ownership draft,
selection, extracted bytes, output and diagnostics private and outside Git.
Use completed, immutable inputs. The binder works offline.

## Prepare public inputs separately

The [committed extractor](README.md) checks the nine archives, Gentoo files
and license texts for seven exact CPVs. On a connected machine, use an empty
scratch directory and anonymous curl. Omit the fetch step for a populated cache.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave33part02
w=$(mktemp -d)
python3 -B "$p/extract_wave33part02.py" --fetch "$w/cache" "$w/seed"
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
curl -qfsSL --retry 3 "$base/objects.parquet" -o "$w/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/objects.parquet" | sha256sum -c -
```

The object index is for [ownership review](../../review-owners.md). The
extractor pins the [sources release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
and [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01).
Take the public inputs offline. Recreate the extraction once in a new
directory, then reuse it read-only for `--work`.

```sh
python3 -B "$p/extract_wave33part02.py" "$w/cache" "$w/extracted"
```

Keep `owners.json`, `provenance.json` and `sources/wave33part02/` together.
The binder checks both JSON files against their exact SHA-256 pins and
the notice reviewer verifies every selected excerpt and license text.

## Select a private batch

Set `batch` to a private directory on the capture machine. Use this layout
for each selected CPV, replacing its slash with two underscores.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/app-admin__gam-server-0.1.10-r3/
    status
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
```

Use the original `review_owners.py` draft with empty approval maps. If
creating one locally, repeat `--cpv` for the desired targets.

```sh
python3 -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --cpv app-admin/gam-server-0.1.10-r3 --release-objects "$w/objects.parquet" \
  --out "$batch/draft.json"
```

Use this exact UTF-8 CSV header.

```csv
cpv,case_id,capture_sha256,record,output
```

Copy each selection from `packages[cpv].candidates`. The key is the SHA-256
of the **original capture JSON bytes**. Copy the 24-character lowercase hex
`case_id`, JSON basename including the suffix, and verbatim output path.
Quote commas with CSV quoting. Case IDs can recur across distinct records.
Select at most one of those records. IDs and digests must be unique across
the selection, and filenames must be unique within a CPV. Other
CPVs are counted and skipped without reading their captures.
At least one in-part row is required.

```sh
out=$batch/bound-w33-02
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$out" || status=$?
test "$status" -le 1
python3 -m json.tool "$out/gaps.json"
```

Use a new destination in an existing private directory outside both input
trees. Exit 2 rejects invalid inputs or a staging failure. Exit 1 installs a
private draft with open notice issues. Exit 0 means the mechanical notice
checks passed. **Every draft still requires human review.**

## Inspect the evidence

* `evidence.json` binds the selection to the hashes of the CSV, draft,
  extractor outputs, installed inventory and effective metadata. The
  [notice reviewer](../../review-notices.md) calls its raw digest lookup
  `packages[cpv].approved`. This carries the candidate identity, original
  input and response paths, hashes, owner suggestions and resolution
  evidence. It grants no role or approval. Every `redistributable` is false.
* `recipes.json` and `base-recipes.json` project captured terms for notice
  review only. Absent effective or installed RESTRICT stays unknown. An
  explicit `""` records an observed empty restriction. A prior target
  installation or a different snapshot cannot fill missing values.
  Conflicting observations and `fetch`, `mirror` or `bindist` block binding.
* `gaps.json` includes the notice review, warnings, unselected targets,
  source members without excerpts, and `unknown_restrict` by owner and
  target. Check `shared_owners` and `uncovered` for affected
  `[target, capture_sha256, group, path]` entries. Supply independent
  attribution, texts and installed evidence for shared owners. Check every
  generated-file hint, alternative and exception. Follow the [source
  notes](README.md) and `provenance.json` back to the original bytes.
* `notice-stage/` contains draft notices and `LICENSES.md`. To repeat the
  notice check, use the following command. Omit `--public-part` because
  that option pins a different manifest.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$out/evidence.json" \
  --out "$batch/repeat" > "$batch/review.json" || test "$?" -eq 1
```

The binder rederives each selected candidate from the raw GNU link and
installed owners, including direct response files, and checks the exact
Portage build directory. Probes, failed or incomplete links, edited choices
and ambiguous, unresolved or cross-target owners fail. A present build
status must be zero. Effective LICENSE must match the extracted target.
Recorded `A` and `USE` must match the archive basenames and one of the ten
indexed configurations for this part. Missing status, `A` or `USE` produce
warnings. The global ownership checksum needs all draft CPVs. A subset
reports `snapshot_checked: false` and still verifies each selected record,
metadata file and owner observation.

Independently verify the build, response expansion, object bytes, ownership,
actual linked source members, patches, generated files, replays, privacy,
license obligations and rights. This step never evaluates captured commands,
recomputes the release intersection or publishes anything.

## Offline tests

For the full tests also install GNU readelf. To cache the rest of the public
pilot on the connected machine, use the same `w` and `base` as above.

```sh
part=$base/gentoo-debug/recovery-20261230/w001/part-01
mkdir "$w/part-01"
(
  cd "$w/part-01"
  cp "$w/cache/pilot/SHA256SUMS" .
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file; do
    curl -qfsSL --retry 3 --create-dirs "$part/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Run offline with the public cache, verified part and root object index.
Omit the variables to run just the small fixtures.

```sh
WAVE33PART02_CACHE="$w/cache" WAVE33PART02_PUBLIC="$w" python3 -B "$p/test_bind_w33_02.py" -v
WAVE33PART02_CACHE="$w/cache" python3 -B "$p/test_wave33part02.py" -v
```

The pilot contains fetchlog and genromfs. Neither is a target here.
Tests validate the original shard separately, exercise both reviewers
with public shared input metadata, and bind synthetic capture records
for all seven targets to the real extraction. No private batch is needed.

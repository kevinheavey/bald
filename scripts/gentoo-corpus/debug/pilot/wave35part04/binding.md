# Bind wave 35 part 04 notices to private captures

Run from the Bald checkout with Python 3.11+, PyArrow 17+ and zstandard
0.22+. Keep all captures, drafts, diagnostics and output in private scratch
outside Git and public staging. The binder runs offline on a completed,
immutable snapshot. It never executes a captured command or an ebuild.

## Prepare the public files

Use [this part's extractor](README.md) and curl on a connected machine.
Skip the fetch when the cache is already populated. Use anonymous HTTPS.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part04
w=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$w/cache" "$w/seed"
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
curl -qfsSL --retry 3 "$base/objects.parquet" -o "$w/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/objects.parquet" | sha256sum -c -
```

The root object index is for [ownership review](../../review-owners.md).
The extractor pins the [source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
and the [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01).
Take the populated cache offline and extract into a new directory.

```sh
python3 -B "$p/extract.py" "$w/cache" "$w/extracted"
```

Pass the **extractor output directory** as `--work`. Keep `owners.json`,
`members.json` and `sources/wave35part04/` together. The binder verifies
the [two pinned output hashes](README.md#private-output-sha-256-values).
The notice reviewer verifies every selected excerpt and license text.

## Bind a local selection

Set `batch` to a private batch directory. The inputs may also live separately.
Replace the slash in each exact CPV with two underscores for the directory.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/dev-tex__catdvi-0.14-r2/
    status
    archives
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
```

Use the original, unedited `review_owners.py` draft with empty approval
maps. To make a fresh draft, repeat `--cpv` for the desired packages.

```sh
python3 -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --cpv dev-tex/catdvi-0.14-r2 --release-objects "$w/objects.parquet" \
  --out "$batch/draft.json"
```

Select rows from `packages[cpv].candidates` in UTF-8 CSV with this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

Use the 24 lowercase hex digits of `case_id`, the candidate key (SHA-256 of
the **original JSON bytes**), the record basename including `.json` and the
verbatim output path. Quote commas as CSV. A normalized case ID may identify
several raw captures. Choose one. Selected IDs and hashes must be unique,
and record names must be unique within each CPV. At least one row must
match this part. The binder counts and skips other CPVs without opening
their capture directories.

```sh
out=$batch/bound-w35-04
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$out" || status=$?
test "$status" -le 1
python3 -m json.tool "$out/gaps.json"
```

Choose a new destination under an existing private parent. Exit 2 rejects
invalid inputs, an existing destination or a staging error. Exit 1 writes
a draft with notice or restriction issues. Exit 0 means the mechanical
notice checks passed. **Every draft requires independent review.**

## What to check

* `evidence.json` binds the CSV, ownership draft, extractor indexes,
  installed inventory, effective flags and selected raw records by hash.
  The [notice reader](../../review-notices.md) uses `packages[cpv].approved`
  to select those hashes. Each row retains input and response file
  spellings, digests, suggested owners and resolution evidence. There is
  no role decision. Every `redistributable` stays false.
* `recipes.json` and `base-recipes.json` project captured fields for notice
  review. An explicit empty RESTRICT stays `""`. A missing key stays
  absent, even with a previous target installation or a known observation
  for another consumer. Per-target observations use JSON null for missing
  RESTRICT. A null in the original capture is invalid.
  A target-owned path outside the build root needs an actual installed
  row. Check `source_gaps[cpv].installed_inputs` against `installed_target`
  in the package evidence. If that installation lacks RESTRICT, the review
  projections omit it even when the compile observation has a value.
* `gaps.json` lists `issues`, `warnings`, `unknown_restrict` by owner and
  target, and `uncovered` paths as `[target, capture_sha256, group, path]`.
  Check generated-file suggestions and supply separate evidence for
  `shared_owners`. A subset of the draft cannot reproduce its global
  inventory checksum. In that case `snapshot_checked` is false and the
  selected records and observations are still checked.
* Inspect `source_gaps` for missing compile fields, unselected code, patches
  without excerpts and additional inherited eclasses. Follow the [package
  notes](README.md#matching-to-a-build) for exceptions and omitted material.
  The configurations in each package's `source` are possible matches when
  A or USE is missing. Compare them to the actual prepared tree.
* `notice-stage/` holds draft attachments. To repeat the notice check use
  the command below. Omit `--public-part` because it pins an older pilot.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$out/evidence.json" \
  --out "$batch/repeat" > "$batch/repeat.json" || test "$?" -eq 1
```

The binder rederives each selected GNU link candidate and checks the exact
Portage directory, input assignments, direct response arguments and visible
output option. It rejects probes, incomplete or failed links, conflicting or
unresolved owners, cross-target assignments and links without a target-owned
ordinary input. A recorded build status must be zero. Missing status warns.
Recorded CFLAGS and CXXFLAGS must select `-O0` and debug information.

The effective LICENSE must match the extracted owner. Recorded A and USE
must match a single indexed configuration together. PNMixer has variants
with and without `test`. Each observation in an optional `archives` file must
name the same pinned distfile. A nonempty installed `target_distfiles`
list must match it too. Conflicting terms and `fetch`, `mirror` or
`bindist` restrictions block binding. Independently check all build roles,
object bytes, response expansion, generated files, archive membership,
ownership, replay, privacy, source obligations and redistribution rights.
The binder does not recompute the release intersection or publish anything.

## Offline tests

Small fixtures run with `python3 -B "$p/test_bind_w35_04.py" -v`. For all
tests install GNU patch and readelf. On the connected machine also cache
the complete pilot and the three comparison indexes alongside the verified
root object index. The tests verify those indexes against pilot provenance.

```sh
part=$base/gentoo-debug/recovery-20261230/w001/part-01
mkdir "$w/part-01"
(
  cd "$w/part-01"
  curl -qfsSL --retry 3 "$part/SHA256SUMS" -o SHA256SUMS
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r digest file; do
    curl -qfsSL --retry 3 --create-dirs "$part/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
for file in packages.parquet licenses.parquet invocations.parquet; do
  curl -qfsSL --retry 3 "$base/$file" -o "$w/$file"
done
```

Run offline from the checkout root.

```sh
python3 -B "$p/test_wave35part04.py" "$w/cache" -v
WAVE35PART04_CACHE="$w/cache" WAVE35PART04_PUBLIC="$w" WAVE35PART04_RELEASE="$w" \
  python3 -B "$p/test_bind_w35_04.py" -v
```

The pilot covers fetchlog and genromfs. Tests verify it separately and
use 18 shared input observations in a synthetic link through both reviewer
CLIs. The release comparison uses working directories and output names
from 38 probes and 14 compile links. Those builds used LLD. All five
assigned targets use synthetic raw GNU records with real extracted notices.
No public case supplies a private decision.

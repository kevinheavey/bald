# Bind wave 35 part 02 notices to private captures

Run from the Bald root with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
Use a trusted checkout and immutable, completed captures. Keep the cache,
raw inputs, extracted notices, diagnostics and output in private scratch
outside Git. The binder reads local files only. No step grants approval.

## Prepare the public inputs separately

The [committed extractor](README.md) checks the [source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
and [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01).
On a connected machine, populate an empty cache anonymously. The root object
index is for the ownership reviewer. Skip these downloads for existing
verified inputs.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part02
w=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$w/cache" "$w/seed"
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
curl -qfsSL --retry 3 "$base/objects.parquet" -o "$w/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/objects.parquet" | sha256sum -c -
```

Recreate the extraction offline in a new directory. Use that directory
for `--work`. Keep `owners.json`, `members.json` and `sources/` together.
The binder pins both JSON files by raw SHA-256. The notice reviewer checks
every selected excerpt and license text against the pinned references.

```sh
python3 -B "$p/extract.py" "$w/cache" "$w/extracted"
```

## Select private links offline

Set `batch` to a private batch directory on the capture machine. Supply the
original [ownership draft](../../review-owners.md) with empty approval maps.
For example, the GNOME Dictionary layout is

```text
$batch/
  draft.json
  candidates.csv
  recaptured/app-dicts__gnome-dictionary-40.0-r1/
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
    status
    archives
```

To make a fresh draft, repeat `--cpv` for every target in the batch.
Use the dataset root's `objects.parquet`.

```sh
python3 -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --cpv app-dicts/gnome-dictionary-40.0-r1 --release-objects "$w/objects.parquet" \
  --out "$batch/draft.json"
```

Select the desired links in UTF-8 CSV with exactly this header.

```csv
cpv,case_id,capture_sha256,record,output
```

Copy the exact CPV including revision, 24 lowercase hex case ID, candidate
key (64 lowercase hex SHA-256 of the original JSON bytes), record basename
including `.json` and verbatim output from `packages[cpv].candidates`.
Quote commas using CSV rules. A normalized case ID can recur across raw
records. Select one specific record per case ID and digest, and use each
filename once per CPV. Other CPVs are counted and skipped without needing
their capture trees. At least one row must select this part.

Choose a new output in an existing private parent outside the input trees.

```sh
out=$batch/bound-w35-02
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$out" || status=$?
test "$status" -le 1
python3 -m json.tool "$out/gaps.json"
```

| Exit | Result |
| --- | --- |
| 2 | Invalid input, staging failure or used destination. No new draft is installed. |
| 1 | Private draft with unresolved notice or restriction issues. |
| 0 | The mechanical notice checks passed. Review all warnings and source gaps. |

The binder hashes the selected records, installed inventory and effective
metadata before parsing. It regenerates each GNU link candidate, including
response files and owner suggestions. It rejects probes, failed or incomplete
links, edited decisions, ambiguous or cross-target owners and links without
an ordinary target-owned input. It checks visible output arguments without
opening guest paths. Verify response expansion separately.

A recorded `status` must be zero. Missing status produces a warning.
Each observation in `archives`, when present, must name the same pinned
distfile. Effective LICENSE must match the source expression. Recorded
`A` and `USE` must match the archive basename and one complete indexed
configuration. Missing values produce warnings. GNOME Dictionary, pangomm
and GogglesMM each have variants with and without `test`. DFArc and
xoscope each have one configuration. Recorded C and C++ flags must meet
the [debug metadata checks](../../review-metadata.md). Compare any
`INHERITED` differences with the candidate eclasses in `members.json`.

## Inspect the draft

* `evidence.json` binds the CSV, draft, extractor and metadata hashes.
  The [notice reviewer](../../review-notices.md) uses `packages[cpv].approved`
  as its raw digest lookup. The entries retain exact input and response
  paths, hashes and resolution evidence. There is no role or ownership
  attestation. Every `redistributable` is false.
* `recipes.json` and `base-recipes.json` project only notice review fields.
  Missing RESTRICT stays absent. An observed empty string stays `""`.
  A previous installation cannot supply the compile's restriction. For a
  shared owner, one missing observation keeps the combined value unknown.
  Per-target `observations` in the evidence record missing values as null.
  Conflicting terms and `fetch`, `mirror` or `bindist` block binding.
* `gaps.json` lists `issues`, `warnings`, `unknown_restrict` by owner and
  target, `shared_owners` and `uncovered` paths grouped by owner as
  `[target, capture_sha256, group, path]`. Inspect `unselected_targets` and
  `unselected_code` alongside the [source notes](README.md). A subset of
  draft CPVs has `snapshot_checked` false because the global checksum
  needs every installed inventory. Individual selected observations are
  still checked.
* `notice-stage/` contains draft attachments and `LICENSES.md`. Repeat
  the review below without `--public-part`, which pins an older manifest.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$out/evidence.json" \
  --out "$batch/repeat" > "$batch/repeat.json" || test "$?" -eq 1
```

Check shared notices, restrictions, generator hints, actual linked members,
build history, patches, assets, exceptions and corresponding source duties
independently. The binder does not authenticate a capture, read object
blobs, recompute release matches, inspect DWARF, replay links or determine
redistribution rights. Keep every draft private.

## Reproduce the tests

The fixture tests run with `python3 -B "$p/test_bind_w35_02.py" -v`.
For all integration tests install GNU readelf and cache the full public
pilot alongside the public inputs above on the connected machine.

```sh
part=gentoo-debug/recovery-20261230/w001/part-01
mkdir "$w/part-01"
(
  cd "$w/part-01"
  curl -qfsSL --retry 3 "$base/$part/SHA256SUMS" -o SHA256SUMS
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file; do
    curl -qfsSL --retry 3 --create-dirs "$base/$part/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Run offline with those local paths.

```sh
WAVE35PART02_CACHE="$w/cache" WAVE35PART02_PUBLIC="$w" python3 -B "$p/test_bind_w35_02.py" -v
python3 -B "$p/test_wave35part02.py" "$w/cache" -v
```

The pilot contains fetchlog and genromfs. Neither is a target here. The
tests verify those cases separately, use public shared-file metadata with
a synthetic link, and exercise both reviewer CLIs. Synthetic records for
the five targets cover all eight USE configurations with the real notices.

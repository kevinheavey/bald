# Wave 35 part 05 private capture binding

Run from the Bald root with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
The binder reads local files only. Keep the immutable captures, draft,
selection, notices, reports and diagnostics in private scratch outside Git.
Use a new output directory in an existing private parent for every run.

## Prepare the public inputs

The [committed extractor](README.md) covers HomeBank, EditorConfig Geany,
SANE, Qtractor and Window Maker. It pins [the source release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
and compares five license texts against [the pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01).
The pilot's two targets are fetchlog and genromfs. Neither supplies a capture
for this part.

On a connected machine, populate a public cache anonymously. The root
object index is for the ownership reviewer and the integration test.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave35part05
w=$(mktemp -d)
python3 -B "$p/extract.py" --fetch "$w/cache" "$w/seed"
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
curl -qfsSL --retry 3 "$base/objects.parquet" -o "$w/objects.parquet"
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $w/objects.parquet" | sha256sum -c -
```

With the cache offline, run the extractor once. Pass **its output directory**
as `--work`. Keep `owners.json`, `members.json` and `sources/wave35part05/`
together. The binder pins both JSON files by SHA-256. The notice reviewer
checks every selected upstream excerpt and license text against those pins.

```sh
python3 -B "$p/extract.py" "$w/cache" "$w/extracted"
```

## Bind a local selection

Set `batch` to a completed private batch. The example shows one package.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/dev-util__editorconfig-geany-0.2.1/
    status
    archives
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
```

Use the original [ownership draft](../../review-owners.md) with empty
approval maps. To create one locally, repeat `--cpv` for each desired target.

```sh
python3 -B "$d/review_owners.py" --captures "$batch/recaptured" \
  --cpv dev-util/editorconfig-geany-0.2.1 --release-objects "$w/objects.parquet" \
  --out "$batch/draft.json"
```

Use the exact UTF-8 CSV header below. Select individual rows from
`packages[cpv].candidates`. The key hashes the original link JSON bytes.
Copy the exact category/package-version, 24 lowercase hex case ID, 64
lowercase hex digest, JSON basename including its suffix, and verbatim
output. Use CSV quoting for commas. Two records can share a case ID.
Select only one. Repeated selected case IDs, digests or filenames within
a package fail. Other CPVs are counted and skipped without opening their
capture directories. At least one in-part row must bind.

```csv
cpv,case_id,capture_sha256,record,output
```

```sh
out="$batch/bound-w35-05"
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$out" || status=$?
test "$status" -le 1
python3 -m json.tool "$out/gaps.json"
```

* **2** rejects invalid evidence, an existing destination or a staging error.
* **1** writes a private draft with unresolved notice or restriction issues.
* **0** means the mechanical notice checks passed. **Human review is still required.**

The binder verifies the raw record, installed inventory and effective
metadata digests. It recomputes the ownership candidate, including the case
ID, original path spellings, response files and owner suggestions. It rejects
probes, failed or incomplete GNU links, missing target inputs, unresolved
or conflicting owners, edited decisions and blocked `fetch`, `mirror` or
`bindist` terms. It checks the installed target when present. A compile
can leave a previous installation or none at all.

The effective LICENSE must match the extracted expression. Captured `A`
must list all pinned archive basenames, including both Window Maker files.
Captured USE must match a complete indexed variant. SANE and Qtractor each
have two. Missing `A`, USE, status or compiler flags produce warnings.
When present, status must be zero, compiler flags must select a debug build
and repeated `archives` lines must agree. Verify actual producers separately.

## Read the private result

* `evidence.json` links the draft and CSV hashes, source pins, capture hashes,
  per-target observations and suggested owners. `packages[cpv].approved`
  is the [notice reviewer's](../../review-notices.md) selection key. No role
  or approval is issued. Every `redistributable` stays false.
* `recipes.json` and `base-recipes.json` project captured fields for notice
  review only. An explicit empty RESTRICT is preserved. A missing compile
  or installed-owner value stays unknown, even with a known value in a
  different observation. See `unknown_restrict` by owner and target.
* `gaps.json` records issues, warnings, `shared_owners`, and `uncovered`
  rows of `[target, capture_sha256, group, path]`. A mixed draft can lack
  other packages' inventories. In that case `snapshot_checked` is false
  and each selected candidate and observation is still checked.
* `source_gaps` carries the extractor's archive review lists and SANE exception
  markers. Inspect the [source notes](README.md) and warnings, including
  eSCL license compatibility, Qtractor's VST3 terms and artwork attribution.
  Verify actual linked members, generated files, every shared owner,
  response expansion, patches and corresponding source delivery separately.
  The binder does not inspect store blobs, replay links or clear rights.
* `notice-stage/` contains draft attachments. To repeat the review, omit
  `--public-part` because that option pins a different manifest.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --sources "$w/extracted/sources" --evidence "$out/evidence.json" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --out "$batch/repeated-notices" > "$batch/repeated-review.json" || test "$?" -eq 1
```

## Offline tests

For the full integration test, also prepare a complete public pilot on
the connected machine. Verify its manifest before using its file list.

```sh
part=$base/gentoo-debug/recovery-20261230/w001/part-01
mkdir "$w/part-01"
(
  cd "$w/part-01"
  curl -qfsSL --retry 3 "$part/SHA256SUMS" -o SHA256SUMS
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file; do
    curl -qfsSL --retry 3 --create-dirs "$part/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Run offline with GCC, GNU ld.bfd, readelf and zstd installed. Without the
cache argument the suite runs the small synthetic guard tests only.
`BIND_W35_05_PUBLIC` enables the complete pilot and root index check.

```sh
python3 -B "$p/test_wave35part05.py" "$w/cache" -v
BIND_W35_05_PUBLIC="$w" python3 -B "$p/test_bind_w35_05.py" "$w/cache" -v
```

The fixtures exercise all five owners with real extracted notices, both
reviewer CLIs, and a tiny GNU link through the capture shim with a simulated
Portage working directory. They do not establish any private package build.

# Bind wave 30 part 5 notices to private links

Run from the Bald root with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
Use a completed, immutable batch and private scratch outside Git. Keep all
capture paths, drafts, selections, diagnostics and outputs local. Binding
and tests read local files only. They do not execute package code.

## Prepare the public inputs separately

Use the [committed extractor](README.md) for all 11 targets. On a connected
machine with curl, populate a cache using the public revision pins below.
Skip this step if the cache is already available.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave30part5
w=$(mktemp -d)
python3 -B "$p/extract_wave30part5.py" --fetch "$w/cache" "$w/seed"
```

The extractor verifies archive sizes and SHA-256s against `targets.json`
from [the source index](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394).
It checks the [public pilot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e/gentoo-debug/recovery-20261230/w001/part-01)
manifest before using its BSD, GPL-2, GPL-3, LGPL-2.1 and LGPL-3 texts.
LGPL-2 comes from liblockfile.

Take the cache offline. Set `w` to the directory containing `cache/` and use
a fresh destination.

```sh
python3 -B "$p/extract_wave30part5.py" "$w/cache" "$w/extracted"
```

Pass the **extractor output** as `--work`. Keep `owners.json` beside the
`wave30part5/` subtree. The binder pins the original index bytes, checks
the committed recipe and verifies every selected file against the index.

## Select the private captures

Set `batch` to the private directory with this layout. The CSV and the
original, unedited [ownership draft](../../review-owners.md) can also live
separately. Only selected targets need local package directories.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<package-version>/
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
```

Use this exact UTF-8 CSV header.

```csv
cpv,case_id,capture_sha256,record,output
```

For each desired link copy the exact CPV including revision, 24-digit
lowercase hex case ID, candidate key (SHA-256 of the original record bytes),
record basename including `.json` and verbatim output from
`packages[cpv].candidates`. Quote commas as CSV. A normalized case ID can
recur across different raw captures. Select only one. Case IDs and digests
must be unique across the selection, and filenames unique within each
package. The binder counts rows outside this part separately and requires
at least one matching row.

```sh
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$w/bound" || status=$?
test "$status" -le 1
python3 -m json.tool "$w/bound/gaps.json"
```

Use a new output directory under an existing private parent.

* **Exit 2** rejects invalid evidence or a staging error. Check the local
  diagnostic. The binder leaves existing destinations alone.
* **Exit 1** leaves a private draft with gaps. Inspect `issues`,
  `unknown_restrict` and `shared_owners`. For each affected owner,
  `uncovered` gives the target CPV, raw digest, input group and exact path.
  Shared owners still need independent attribution and license evidence.
* **Exit 0** means the mechanical notice checks found no issues. Always
  inspect `warnings`, including source exceptions, generator suggestions,
  missing flags and response file expansion.

The binder hashes installed, effective and raw link JSON, checks the installed
target, rejects probes and incomplete GNU links, and requires a target-owned
input beyond any response files. It regenerates the whole ownership
candidate including input and response paths. It checks all used
owners' observations against the appropriate captured terms. Conflicts,
unresolved owners, cross-target assignments and `fetch`, `mirror` or `bindist`
restrictions block binding. Missing RESTRICT stays unknown, even when a
previous installation reports an empty value. An explicit empty string is
recorded. Captured A and USE, when present, must match the pinned archive and
one of the 13 indexed configurations. The binder also checks `status` and
`archives` if present. For a subset of a larger draft, the global snapshot
cannot be recomputed without the other installed inventories.

`evidence.json` records input hashes, selection and ownership suggestions.
The `approved` key is the [notice reviewer's](../../review-notices.md) lookup
by raw digest. No role or review decision is assigned. `recipes.json` and
`base-recipes.json` project only notice-related metadata. Every owner remains
`redistributable: false` and `review_required` stays true. To reproduce the
`notice-stage/` draft independently, omit the reviewer's older `--public-part`
pin and use the same sources.

```sh
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$w/bound/recipes.json" --base-recipes "$w/bound/base-recipes.json" \
  --sources "$w/extracted" --evidence "$w/bound/evidence.json" \
  --out "$w/repeat" > "$w/repeat.json" || test "$?" -eq 1
```

Check the [target-specific exceptions](README.md), especially the restricted
oto tables, libdbx Wine origins, component grants and generated files.
Independently verify actual linked sources, patches, ownership, missing
restrictions, stored bytes, replay, private data and redistribution rights.
This step cannot establish any of those or authorize publication.

## Offline tests

For integration, also install GNU readelf. On the connected machine, prepare
these public fixtures next to `cache/`. Use the corpus **root**
`objects.parquet` for the ownership reviewer.

```sh
base=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
part=$base/gentoo-debug/recovery-20261230/w001/part-01
src=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
curl -qfsSL "$src/sources.parquet" -o "$w/sources.parquet"
curl -qfsSL "$src/configurations.parquet" -o "$w/configurations.parquet"
curl -qfsSL "$base/objects.parquet" -o "$w/objects.parquet"
mkdir "$w/part-01"
(
  cd "$w/part-01"
  curl -qfsSL "$part/SHA256SUMS" -o SHA256SUMS
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash file
  do
    curl -qfsSL --create-dirs "$part/$file" -o "$file"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Run offline with the populated directory. Omit `BIND_W30_5` for the small
capture-only tests.

```sh
python3 -B "$p/test_wave30part5.py" --integration "$w/cache"
BIND_W30_5="$w" python3 -B "$p/test_bind_w30_5.py" -v
```

The tests verify the three indexes, pilot and extracted notices. The pilot
covers fetchlog and genromfs only. The 11 matching capture layouts are
synthetic fixtures. No public case is reassigned to a target.

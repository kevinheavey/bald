# Bind wave 32 part 06 captures to draft notices

Run from the Bald checkout with Python 3.11+, PyArrow 17+ and zstandard.
Keep the capture snapshot, selections, extracted sources, results and logs
on the private machine outside Git. Use immutable inputs and a new output
directory for each attempt. The adapter makes no network requests.

## Stage the source evidence

Use [the recipe](README.md) from Gentoo32Attribution06
`8e27b90b945a922a75e974360c058dcb51ece27b`. The adapter pins its
`targets.json` and the exact bytes of both generated JSON files.
On a separate connected machine, populate a fresh cache with the recipe's
`--fetch` command. Only public inputs are needed. Transfer the cache to
the private machine. Preserve the paths below.

| Under the cache | Contents |
| --- | --- |
| `distfiles/HH/NAME` | All nine archives named by `file` in `targets.json` |
| `gentoo/licenses/` | MIT and LGPL-2 |
| `public/` | The pilot's SHA256SUMS and notices/{GPL-2,GPL-3,LGPL-2.1}.txt |

Here and below, set `cache` and `private` to absolute directories. Run
the following **offline**. The new `--work` input is the extractor's
output root containing `owners.json`, `members.json` and the complete
`wave32part06/` subtree. Leave all three unchanged. The notice reviewer
checks each selected excerpt and license text against its pinned digest.

```sh
umask 077
debug=scripts/gentoo-corpus/debug
p=$debug/pilot/wave32part06
work=$private/extracted-06
python -B "$p/extract_wave32part06.py" "$cache" "$work"
```

## Select links from the private batch

Supply the **unedited** [ownership draft](../../review-owners.md) including
its snapshot. For each target, `--captures "$private/recaptured"` reads
`CATEGORY__PF/effective.json`, `CATEGORY__PF/records/installed.json` and
`CATEGORY__PF/records/links-bfd/*.json` under that root. Keep the original
filenames and bytes. A restored public replay JSON cannot stand in for a
raw capture.

Use the exact UTF-8 CSV header below. Take each selected row from the
draft's `packages[cpv].candidates[capture_sha256]`. Use the record basename,
the full lowercase raw SHA-256 key, the 24-hex case ID and the verbatim
output. Quote fields with commas according to CSV rules.

```csv
cpv,case_id,capture_sha256,record,output
```

The CSV selects individual links, including multiple links per CPV. Rows
outside the nine exact CPVs are counted and ignored. No match, duplicate
selected IDs, hashes or filenames within a package, unsafe paths and
inconsistent evidence fail the run. Only selected CPVs need to be present.
For a mixed draft the adapter checks selected packages' installed and
effective hashes, recomputes each candidate including every input and
response path, and checks each used owner's observation. It can also
recompute the whole snapshot when every draft CPV is selected. See
`snapshot_checked` in the output. It does not verify release membership.

```sh
out=$private/bound-06
python -B "$p/bind_captures.py" \
  --captures "$private/recaptured" --draft "$private/draft.json" \
  --candidates "$private/candidates.csv" --work "$work" --out "$out"
```

* Exit 2 means invalid input or an I/O error. No new review directory
  is installed. The parent directory must exist.
* Exit 1 installs a private draft with notice issues. Expect this when
  any shared inputs need attribution. Resolve every issue before proceeding.
* Exit 0 means the notice reviewer found no mechanical issues. The draft
  still requires human review. Every redistribution decision stays false.

## Inspect the result

`gaps.json` records selections by CPV and digest, capture metadata hashes,
per-target LICENSE and RESTRICT observations, shared owners, unresolved
paths, possible generators, absent archive lists and source members without
selected lines. If present, the compile-phase A must name the pinned archive.
An absent RESTRICT stays unknown. A verified empty expression stays empty.
Conflicting installed observations fail. Check the raw path evidence in
the ownership draft, especially build-root guesses and generated files.

`notice-evidence.json` contains only selected target evidence and the terms
of actual shared owners. The notice reader requires a lookup called
`packages[cpv].approved`. Each digest maps only to `input_owners`.
There are no roles, ownership attestations or pack approvals. The two
recipe arrays project captured notice fields only. Merge shared attribution
and full recipe evidence independently after checking installed versions,
restrictions and sources. Never invent a value for missing evidence.

Inspect `notice-draft.json` for issues, warnings and `uncovered` paths
grouped by owner. The adapter already ran [review_notices.py](../../review-notices.md)
into `notice-stage/`. To repeat the review offline, use another fresh path
and keep stdout private. Omit `--public-part` because that fallback pins a
different pilot.

```sh
python -B "$debug/review_notices.py" --captures "$private/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$work" --evidence "$out/notice-evidence.json" \
  --out "$private/repeat-06" > "$private/repeat-06.json"
```

Check archive provenance, patch effects, linked files, exceptions,
alternatives, attribution completeness, corresponding source and privacy
separately. The adapter does not inspect stored objects, replay links,
determine rights or publish anything.

## Reproduce the tests

`python -B "$p/test_bind_06.py" -v` runs local fixture checks. For all
tests, also install GNU readelf and zstd. Add both release indexes and the
complete pilot to the recipe cache. The following optional **public-only**
commands run on the connected machine, after the recipe's `--fetch` step.

```sh
h=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
d=$h/resolve/74401795299e7be1654b8dd0f72a8b41ab0f639e
s=$h-sources/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394
part=$d/gentoo-debug/recovery-20261230/w001/part-01
(
  set -e
  cd "$cache"
  curl -qfsSL "$d/objects.parquet" -o objects.parquet
  curl -qfsSL "$s/sources.parquet" -o sources.parquet
  cd public
  echo 'a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd  SHA256SUMS' | sha256sum -c -
  while read -r hash name; do
    test -f "$name" || curl -qfsSL --create-dirs "$part/$name" -o "$name"
  done < SHA256SUMS
  sha256sum -c SHA256SUMS
)
```

Run the integration checks offline.

```sh
python -B "$p/test_wave32part06.py" --integration "$cache"
BIND06_CACHE="$cache" python -B "$p/test_bind_06.py" -v
```

The tests verify all nine source tuples, exercise the extractor and
compare a separate notice review. The public pilot contains fetchlog and
genromfs. The tests validate its shard and recover both links using the
checkout's fetcher, then project published fields into temporary capture
layouts. They retain the original CPVs and leave unavailable installed
restrictions unknown. Separate test fixtures exercise part 06 bindings.
Neither test recovers private raw bytes or certifies the private batch.

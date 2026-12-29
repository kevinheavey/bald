# Bind wave 32 part 07 to private captures

Run from the Bald checkout with Python 3.11+, PyArrow 17+ and zstandard.
Keep the inputs, diagnostics and entire output outside Git on the review
machine. Use a completed, immutable batch. This step runs offline and never
assigns a role, clears a package, builds a target or executes a capture.

## Prepare the inputs

Use the [part 07 extractor](https://github.com/kevinheavey/bald/tree/3d2d5a2c4ba3e181ec76518099befaf0ea159e22/scripts/gentoo-corpus/debug/pilot/wave32part07)
from `3d2d5a2c4ba3e181ec76518099befaf0ea159e22`. For an initial download on
a connected staging machine use its `--fetch` command with an empty cache.
Transfer only public material to the offline machine. The cache holds
`kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394` and pilot texts from
`kheavey/gentoo-linker-corpus` at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`,
`gentoo-debug/recovery-20261230/w001/part-01`.

Set `private` to an absolute local scratch path. Use the original
[review_owners.py draft](../../review-owners.md) before any edits. The
`--work` directory is the extractor's output. Both JSON files must be
byte-identical to the pinned results for all nine targets. Only the selected
owners' text and excerpt files are read.

```text
$private/
  cache/<revision>/...
  extracted/                      --work
    archives.json
    evidence.json
    sources/wave32part07/...
  recaptured/                     --captures
    <category>__<pf>/
      effective.json
      records/installed.json
      records/links-bfd/<record>
  draft.json                      --draft
  candidates.csv                  --candidates
```

The UTF-8 CSV must start with this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

Select one row per desired link from the draft's `packages[cpv].candidates`.
Use its 64-hex key (SHA-256 of the original JSON bytes), 24-hex case ID,
record basename including `.json`, and exact output spelling. Preserve CSV
quoting. Multiple links per target are allowed. The adapter skips other
parts' CPVs and requires at least one part 07 row. It rejects duplicate
selected hashes or case IDs. A CSV subset needs only the selected targets'
capture directories.

## Stage offline

If the batch already has a draft, keep that original. To create a fresh
one for a completed capture, use the verified dataset root object index
described below and repeat `--cpv` for the targets in the batch. For
example, a batch containing only netmask uses the following command.

```sh
umask 077
python -B scripts/gentoo-corpus/debug/review_owners.py \
  --captures "$private/recaptured" --cpv net-misc/netmask-2.5.0 \
  --release-objects "$private/objects.parquet" --out "$private/draft.json"
```

After selecting the CSV rows, run the extractor and adapter.

```sh
set -eu
umask 077
debug=scripts/gentoo-corpus/debug
p=$debug/pilot/wave32part07
work="$private/extracted"
out="$private/bound07"
python -B "$p/extract07.py" "$private/cache" "$work"
python -B "$p/bind_captures.py" --captures "$private/recaptured" \
  --draft "$private/draft.json" --candidates "$private/candidates.csv" \
  --work "$work" --out "$out"
```

Use a fresh output path for each command. Reuse an existing verified
extraction by omitting the first Python command. Exit 2 rejects inconsistent
inputs or a used destination. Exit 0 means a **private draft** was written.
Inspect all of the following before incorporating any part of it.

* `evidence.json` selects exact raw hashes under the notice reviewer's
  required `packages[cpv].approved` key. It carries path-to-owner suggestions
  for inputs and response files. There are no role or approval decisions.
  Every `redistributable` value is false.
* `recipes.json` and `base-recipes.json` are private notice-review inputs
  from captured effective fields and observed installed terms. Obtain
  complete packaging recipes separately through [metadata review](../../review-metadata.md).
* `gaps.json` identifies skipped CPVs, missing compile archive lists,
  unmarked source members, possible generators, target-specific review notes
  and shared owners needing their own attribution, texts and restrictions.
  Check each archive digest against the actual build distfile. When present,
  compile `A` must name the single pinned archive. A filename alone cannot
  establish which bytes were built.
* `notice-stage/` and `notice-draft.json` come from
  [review_notices.py](../../review-notices.md). Its `uncovered` entries
  locate affected paths by owner, target, raw hash and input group. Resolve
  the issues and warnings separately. The reviewer's optional public part
  pins a different manifest, so the adapter uses explicit verified texts.

The adapter rechecks raw record bytes, GNU link identity, metadata hashes,
installed target, candidate suggestions and owner observations. With all
draft targets selected it also recomputes the draft snapshot. Otherwise
`whole_snapshot_checked` is false because other inventories may be absent.
Unresolved or conflicting owners, changed terms, missing target LICENSE or
RESTRICT, and fetch, mirror or bindist restrictions stop binding. A missing
installed RESTRICT remains unknown even if another capture has an empty
value. Verify build-root and generator guesses, archive and patch coverage,
license alternatives, exceptions and shared inputs independently. This
step does not verify stored objects, debug producers, replay or legal rights.

To repeat only the notice stage, run the following in the same shell.
The reviewer exits 1 for a draft with issues, including uncovered shared
owners, and 2 for invalid input.

```sh
status=0
python -B "$debug/review_notices.py" --captures "$private/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$work/sources" --evidence "$out/evidence.json" \
  --out "$private/recheck07" > "$private/recheck07.json" || status=$?
test "$status" -le 1
cmp "$out/notice-draft.json" "$private/recheck07.json"
```

## Tests

Run `python -B "$p/test_bind_07.py" -v` for local record checks. To run
all tests offline supply the extractor cache, the complete public pilot
directory at the revision above and the **dataset root** objects.parquet
at that revision (SHA-256
`0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42`).
The pilot test also uses GNU readelf and zstd.

```sh
ATTR07_CACHE="$private/cache" BIND07_PILOT="$private/part-01" \
  BIND07_OBJECTS="$private/objects.parquet" python -B "$p/test_bind_07.py" -v
```

The pilot publishes fetchlog and genromfs. Tests validate its manifest,
indexes and packs, restore both cases locally and project public fields
into temporary test records with those same CPVs. They must be excluded
from part 07. The part 07 joins use real pinned sources and local capture
fixtures. The pilot omits the original raw links and complete private
`installed.json` snapshots.

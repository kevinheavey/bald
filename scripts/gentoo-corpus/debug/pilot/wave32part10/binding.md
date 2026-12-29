# Bind wave 32 part 10 captures for private notice review

Use Python 3.11+ with PyArrow 17+ and zstandard in the reviewer's local
environment. Keep the inputs immutable and the entire run outside Git.
The adapter reads local files only. It never builds a package or runs
a captured command.

## Inputs

Set `PRIVATE` to the local batch directory. Keep the original, unedited
[ownership draft](../../review-owners.md) and the coordinator's selection
beside the captures. Pass the **recaptured directory** to `--captures`.

```text
$PRIVATE/
  draft.json
  candidates.csv
  recaptured/<category>__<pf>/
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
    archives                         if retained
    status                           if retained
```

The UTF-8 CSV header must be exactly
`cpv,case_id,capture_sha256,record,output`. Use the exact CPV, the
24-hex `build-dataset.py` case ID, the lowercase SHA-256 of the **original
JSON bytes**, the draft record basename including `.json` and the original
output spelling. Use CSV quoting as needed. Select one or more records for
any subset of the nine CPVs. Other CPVs in a mixed CSV are counted and
skipped. Draft candidates absent from the CSV are never selected. Duplicate
selections, ambiguous raw digests or an empty intersection fail.

### Prepare the public evidence separately

The source recipe is `Gentoo32Attribution10` at
`85cda5fb458c9155da6d265ad44a17b27cc0eb26`. If absent, restore just its
files in a clean worktree for preparation and testing. Keep them unstaged.

```sh
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave32part10
pin=85cda5fb458c9155da6d265ad44a17b27cc0eb26
git fetch --no-tags origin refs/heads/codex/ready/corpus/Gentoo32Attribution10
git restore --worktree --source="$pin" -- "$p/extract10.py" "$p/targets.json" "$p/test_wave32part10.py"
```

Set `PUBLIC` to a fresh directory outside Git. Only this cache preparation
needs anonymous network access and curl.

```sh
umask 077
python3 -B "$p/extract10.py" --fetch "$PUBLIC/cache" "$PUBLIC/preflight"
```

The extractor checks `kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394` and the GPL-2 and LGPL-2.1
texts in `kheavey/gentoo-linker-corpus` at
`74401795299e7be1654b8dd0f72a8b41ab0f639e`, under
`gentoo-debug/recovery-20261230/w001/part-01`. The public pilot has other
targets. Its published records cannot replace local captures.

## Offline staging

Run from the repository root. With the verified cache available locally,
create a fresh run. If the exact extractor output is already available,
point `work` there and omit the extraction. The binder needs only its
`evidence.json` (SHA-256
`458cd62687214ee86ba91802da77da1922f176bbd3ee7bf20cc917fd35de8470`)
and the referenced files under `sources/wave32part10/`.

```sh
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave32part10
run=$(mktemp -d "$PRIVATE/bind10.XXXXXXXX")
work=$run/work
python3 -B "$p/extract10.py" "$PUBLIC/cache" "$work"
python3 -B "$p/bind_captures.py" \
  --captures "$PRIVATE/recaptured" --draft "$PRIVATE/draft.json" \
  --candidates "$PRIVATE/candidates.csv" --work "$work" --out "$run/bound"
```

Stop on any error. Use a new output directory for each attempt. Inspect
`bound/gaps.json` and `bound/evidence.json` privately, then stage the draft
with the [notice reviewer](../../review-notices.md). Keep the explicit
texts from the extractor. The reviewer's optional public fallback pins
another release.

```sh
python3 -B "$d/review_notices.py" \
  --captures "$PRIVATE/recaptured" --sources "$work/sources" \
  --recipes "$run/bound/recipes.json" --base-recipes "$run/bound/base-recipes.json" \
  --evidence "$run/bound/evidence.json" --out "$run/notice-stage" \
  > "$run/notice-draft.json"
```

The reviewer returns 1 for outstanding issues, expected with shared owners,
and 2 on input or I/O errors. Discard partial output after errors. Even a
zero exit requires review. Keep all excerpts, paths, drafts and staged
attachments private.

## What the checks establish

* The binder compares installed and effective byte digests to the draft,
  checks the installed target and rederives each selected GNU link's ID,
  target identity, inputs, response files and owner suggestions. It checks
  the global snapshot when the draft's entire package set is present.
  A subset verifies its own records and observations independently without
  requiring other packages' inventories.
* Effective LICENSE must match the pinned owner. The captured `A` must name
  its one archive. Any retained compile observations must agree and status
  must indicate success. Matching a basename cannot prove which bytes were
  built. Check archive hashes, ebuilds, patches, generated files and actual
  linked inputs independently.
* Missing effective RESTRICT, unresolved owners, conflicting terms and
  fetch, mirror or bindist restrictions block binding. Shared owners use
  installed observations only. Missing installed RESTRICT remains unknown.
  The two recipe arrays project capture evidence for notice review only.
  They are incomplete for packing.
* `evidence.json` uses the reviewer's required `packages[cpv].approved`
  key solely to pass a digest and input-owner map. It supplies no roles
  or approvals. All redistribution flags are false. `gaps.json` retains
  the selected identities, archive pins, excerpt gaps and exceptions.
  Each shared owner lacks separate upstream and license text evidence.
  Its `uses` identify target, raw digest, input group and exact path.
  `generator_hints` marks suggested generators needing confirmation.
  Review all assignments, including build-root guesses, against the private
  draft. Check actual terms and corresponding sources before any decision.

## Tests

Run `python3 -B "$p/test_bind_10.py" -v` for local fixtures. For all checks
also set `BIND10_PILOT` to the complete pinned part directory and
`BIND10_OBJECTS` to the same revision's **root** `objects.parquet` (SHA-256
`0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42`).
The offline pilot check requires GNU readelf and zstd.

```sh
ATTR10_CACHE="$PUBLIC/cache" BIND10_PILOT="$PUBLIC/pilot" \
  BIND10_OBJECTS="$PUBLIC/objects.parquet" python3 -B "$p/test_bind_10.py" -v
```

The tests exercise the real extractor and reviewers with temporary
private-format fixtures. They validate the public shard and reconstruct
its two public cases for ownership checks only. No private part 10
records, rebuilds, replay measurements or permission decisions are tested.

# Private capture binding for wave 30 part 3

Run from the Bald root with Python 3.11+, PyArrow 17+ and zstandard 0.22+.
Keep captures, CSVs, diagnostics, drafts and staged files in private scratch
outside Git. The binder reads local files only. Use immutable, completed
inputs. Nothing here approves a case, an owner or redistribution.

## Prepare the notices

Follow the [committed extractor instructions](wave30part3.md) to populate
a public cache separately. The extractor uses
`kheavey/gentoo-linker-corpus-sources@d816a027f196fc4fa25e17e3fa50815deac0e394`
and the manifest for `gentoo-debug/recovery-20261230/w001/part-01` in
`kheavey/gentoo-linker-corpus@74401795299e7be1654b8dd0f72a8b41ab0f639e`.

With `cache` set to that offline cache and `scratch` to a private parent
directory, use a fresh destination.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave30part3
w=$(mktemp -d "$scratch/bind30-3.XXXXXXXX")
python3 -B "$p/extract_wave30part3.py" "$cache" "$w/extracted"
```

`--work` takes the **extractor output directory**. Keep
`sources/wave30part3/` beside the original `owners.json` with SHA-256
`36584c8f5b750f6f4038459771a2214e6c64eda1b4e7ca82e3d31e3ff6175c63`.
That pin covers all eleven CPVs, both revisions, archive and excerpt
provenance, text hashes and review notes. The notice reviewer verifies
the selected excerpt and license text bytes during staging.

## Select private records

Set `batch` to the local batch. Supply the unedited output of
[review_owners.py](../../review-owners.md) as `--draft`. The layout is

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

Use the exact UTF-8 CSV header below.

```csv
cpv,case_id,capture_sha256,record,output
```

Select rows from `packages[cpv].candidates[capture_sha256]`. Use the exact
category and PF including revision, the 24 lowercase hex case ID, the
64 lowercase hex SHA-256 of the original JSON bytes, the record basename
including `.json` and the verbatim output. Quote commas as CSV. A canonical
case ID can recur across captures. Select it only once. Duplicate selected
digests or filenames within a CPV also fail. Mixed batches can include
other CPVs without supplying their local trees. At least one selected row
must match this part.

```sh
status=0
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$w/extracted" --out "$w/bound" || status=$?
test "$status" -le 1
python3 -m json.tool "$w/bound/gaps.json"
```

* **2** rejects invalid inputs, an existing output path or a staging error.
  Use a new directory under an existing private parent.
* **1** writes a draft with outstanding notice issues. Check every unknown
  restriction and obtain separate evidence for shared owners.
* **0** writes a draft with no mechanical notice issues. Review the warnings
  and source exceptions even on this path.

The binder checks metadata hashes and the installed target. A recorded
build status must be zero. It verifies each raw link hash, checks GNU link
eligibility and rejects probes, then recomputes the entire ownership
candidate including the case ID, response files and path evidence.
Conflicting, unresolved or cross-target owners fail. Each link needs a
target-owned input. Direct `@file` spellings must match in order. The binder
checks visible output arguments without opening response paths on the host.
Check the actual response expansion separately.

Effective LICENSE must match the pinned expression. A recorded compile
archive list `A` must match the single expected basename. A compile may have
no installed target. When present, the old target's LICENSE and any common
RESTRICT and USE observations must agree with the compile. The extractor
does not pin USE. Compare captured flags with the build and source
configuration separately. Missing status, A or USE produces a warning.

The binder checks each used owner's LICENSE and RESTRICT against the draft
observation. Conflicting known restrictions and `fetch`, `mirror` or
`bindist` block binding. Missing RESTRICT remains unknown. Only a recorded
empty string means explicitly empty. A previous install or another target's
inventory cannot fill a missing value. When every draft CPV is selected,
the binder also recomputes the global snapshot checksum. For subsets it
reports `snapshot_checked: false` and verifies selected evidence individually.

## Inspect the private output

* `evidence.json` retains selected provenance, owner observations, input
  hashes and suggestions, raw record identities and the draft, CSV and
  extractor hashes. The notice reader requires the selection key
  `packages[cpv].approved`. No roles are assigned. Every owner has
  `redistributable: false`.
* `gaps.json` includes the notice review, `outside_part_rows`,
  `unselected_targets`, `generator_hints`, `shared_owners` and the target
  snapshots missing each owner's RESTRICT in `unknown_restrict`.
  `uncovered` groups affected `[target, capture_sha256, group, path]` entries
  by owner. Check all suggestions, including generated loader files.
* `recipes.json` and `base-recipes.json` contain selected fields for notice
  review only. `notice-stage/` holds the staged text. To repeat that step
  independently, omit `--public-part` because the reviewer pins an older
  manifest. Exit 1 again means open issues.

```sh
b=$w/bound
python3 -B "$d/review_notices.py" --captures "$batch/recaptured" \
  --recipes "$b/recipes.json" --base-recipes "$b/base-recipes.json" \
  --sources "$w/extracted/sources" --evidence "$b/evidence.json" \
  --out "$w/repeat" > "$w/repeat.json" || test "$?" -eq 1
```

Verify objects, linked archive members, generators, patches, replay and
privacy independently. Trace PJProject's bundled components, Dibbler's
generated parsers and libidn2's Unicode tables before narrowing the drafts.
Check all source obligations, exceptions and rights with the coordinator.

## Offline tests

Run `python3 -B "$p/test_bind_w30_3.py" -v` for the small fixtures.
For the full run, also install GNU readelf and stage these public files
from the revisions above. Preserve their paths and verify the hashes.

* Put the source dataset's root `sources.parquet` and
  `configurations.parquet` alongside `$cache/SHA256SUMS`.
* Set `part` to the complete public pilot including its pack and manifest.
  Its SHA256SUMS digest is
  `a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd`.
* Set `objects` to the corpus **root** `objects.parquet` with SHA-256
  `0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42`.

```sh
WAVE30_CACHE="$cache" BIND30_3_PART="$part" BIND30_3_OBJECTS="$objects" \
  python3 -B "$p/test_bind_w30_3.py" -v
WAVE30_CACHE="$cache" python3 -B "$p/test_wave30part3.py" -v
```

The pilot contains fetchlog and genromfs. Tests validate that shard and
exercise the link checks with reconstructed fields at those original CPVs.
Neither belongs to this selection. Separate temporary capture fixtures bind
the eleven real source drafts and exercise both reviewer CLIs. Public rows
cannot recover the original private JSON hashes or attest any private build.

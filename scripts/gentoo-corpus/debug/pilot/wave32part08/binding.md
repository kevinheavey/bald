# Bind wave32part08 captures for notice review

Use Python 3.11+ with PyArrow 17+ and zstandard 0.22+. Run from the
repository root with the [ownership](../../review-owners.md) and
[notice](../../review-notices.md) reviewers in the same checkout.
Keep the batch, work directory and all results private and outside Git.
Use immutable inputs. The adapter runs offline and never invokes a build.

## Stage locally

Use the [Attribution08 recipe](README.md) at
`8268f91cb3daf9f226828bf7c2458ec989df0855`. Its `targets.json` must be
beside the adapter. If the recipe hasn't landed, restore only its files
from the locally fetched tip in an isolated worktree.

```sh
p=scripts/gentoo-corpus/debug/pilot/wave32part08
git restore --worktree --source=8268f91cb3daf9f226828bf7c2458ec989df0855 -- \
  "$p/README.md" "$p/targets.json" "$p/extract.py" "$p/test_wave32part08.py"
```

Set `mirror` to an offline copy of the required files in
[kheavey/gentoo-linker-corpus-sources](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus-sources/tree/d816a027f196fc4fa25e17e3fa50815deac0e394)
at `d816a027f196fc4fa25e17e3fa50815deac0e394`. Preserve paths for
`SHA256SUMS`, all nine archives in `targets.json`, each matching
`gentoo/category/package/{PF.ebuild,Manifest}` and the seven texts in
`gentoo/licenses/{BSD,BSD-2,GPL-2,GPL-3,LGPL-2,LGPL-2.1,LGPL-3}`.
Set `batch` to the existing private batch and `scratch` to a private parent
directory. Use the original draft before editing any review fields.

```text
$batch/
  draft.json
  candidates.csv
  recaptured/<category>__<pf>/
    effective.json
    records/installed.json
    records/links-bfd/<record>.json
```

Use the exact CSV header below. A row selects one draft candidate by
exact CPV and lower-case SHA-256 of the original link file bytes. Copy
the candidate's case ID, record basename including `.json`, and output
verbatim. Quote CSV fields as needed. The CSV can select several records
per package, omit packages or include other parts. Only the nine pinned
CPVs are in scope. Select each digest and canonical case ID at most once.

```csv
cpv,case_id,capture_sha256,record,output
```

```sh
set -eu
umask 077
p=scripts/gentoo-corpus/debug/pilot/wave32part08
run=$(mktemp -d "$scratch/capture08.XXXXXXXX")
python3 -B "$p/extract.py" "$run/work" --mirror "$mirror"
python3 -B "$p/bind_captures.py" --captures "$batch/recaptured" \
  --draft "$batch/draft.json" --candidates "$batch/candidates.csv" \
  --work "$run/work" --out "$run/bound"
```

`--work` is the unchanged extractor output. Keep `owners.json`
(SHA-256 `b41d20436dc95fef3b65de84783d72969dc20ac98c616dd42d63554a6b0d90f1`),
`members.json` and the full `sources/` tree together. The adapter checks
the recipe pin, the owner manifest, each selected member inventory and
the bytes of all notices and license texts used. Supply all texts locally.
The reviewer's optional `--public-part` pins an older manifest.

## Inspect the private draft

Exit 0 creates a new mode-0700 directory. Invalid selection, changed
evidence or an existing destination fails with exit 2. No in-scope rows
is an error. Keep the output parent available and use a fresh name.

* `evidence.json` contains only selected targets and their owners. The
  reviewer's required `packages[cpv].approved` key selects raw digests
  and verbatim input and response-file owner maps. It has no roles or
  attestations. Every owner has `redistributable: false`.
* `recipes.json` and `base-recipes.json` contain the captured fields
  needed for notice review. Packaging requires separate complete recipes.
* `gaps.json` links selected rows and hashes to source inventories,
  exceptions, missing archive lists, build helpers, generated-file hints
  and member gaps. For each shared owner check the observations, issues,
  missing RESTRICT list and uncovered `[target, digest, group, path]` entries.
* `notice-stage/` and `notice-draft.json` come from the notice reviewer.
  Inspect issues, warnings and uncovered paths even on adapter success.
  Shared owners still need independent attribution and license texts.

The adapter rechecks both metadata hashes and recomputes the link case ID,
package identity, eligibility and original owner suggestions. It rejects
unknown or inconsistent owners, stale paths, missing target RESTRICT,
conflicting terms and fetch, mirror or bindist restrictions. It compares
effective LICENSE and any captured A to the pinned source recipe. If the
target also appears in installed packages, its recorded terms must agree.
Missing installed RESTRICT stays unknown, including when another capture
has an explicit empty string. `snapshot_checked` is true when every CPV
in the draft is selected and the whole snapshot digest was recomputed.
For a subset, only the selected evidence is verified.

To repeat the notice step independently, use another fresh directory.
Reviewer exit 1 indicates outstanding issues such as missing base notices.

```sh
b="$run/bound"
python3 -B scripts/gentoo-corpus/debug/review_notices.py \
  --recipes "$b/recipes.json" --base-recipes "$b/base-recipes.json" \
  --captures "$batch/recaptured" --sources "$run/work/sources" \
  --evidence "$b/evidence.json" --out "$run/recheck" > "$run/recheck.json"
```

Verify build-root and generated-file suggestions, actual linked sources,
patches, terms, exceptions and redistribution rights independently. This
step does not verify object bytes, replay links, scan for sensitive data,
clear a package or produce an approval.

## Offline tests

Also stage `sources.parquet` in the mirror. From
[kheavey/gentoo-linker-corpus](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/74401795299e7be1654b8dd0f72a8b41ab0f639e)
at `74401795299e7be1654b8dd0f72a8b41ab0f639e`, set `pilot` to the
complete `gentoo-debug/recovery-20261230/w001/part-01` and `objects`
to the dataset root `objects.parquet`. Install GNU readelf and zstd.
Without these environment variables only the local controls run.

```sh
WAVE32PART08_MIRROR="$mirror" CAPTURE08_PILOT="$pilot" \
  CAPTURE08_OBJECTS="$objects" python3 -B "$p/test_bind_08.py" -v
```

The public pilot contains fetchlog and genromfs. Its two restored cases
exercise mixed-batch filtering and cannot supply private capture hashes.
The in-scope tests use temporary link fixtures, the real nine-source
extractor output and both review tools. No private capture is included.

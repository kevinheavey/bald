# Bind private captures for wave 32 part 02

Use Python 3.11+, PyArrow 17+ and zstandard on a machine with the private
batch. Keep all inputs and outputs outside Git. Treat inputs as immutable.
This adapter uses the [nine-target recipe](README.md) from
`Gentoo32Attribution02` at `6268f378b2a72c3cf999a0e7bd8c090fdb286c60`.
Keep its original files alongside the adapter.

## Inputs

Set `private` to a private batch directory, `cache` to the populated
[extractor cache](README.md) and `public` to the local public indexes.
Run from the checkout root.

```text
$private/
  recaptured/<category>__<pf>/
    effective.json
    records/installed.json
    records/links-bfd/<record>
  ownership.json
  candidates.csv
$public/
  objects.parquet
```

Use the unedited [ownership draft](../../review-owners.md). To make a
new one offline, repeat `--cpv` for the batch. This example uses one
package. Use the **release root** objects index at corpus revision
`74401795299e7be1654b8dd0f72a8b41ab0f639e`.

```sh
set -eu
umask 077
d=scripts/gentoo-corpus/debug
p=$d/pilot/wave32part02
echo "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42  $public/objects.parquet" | sha256sum -c -
python -B "$d/review_owners.py" --captures "$private/recaptured" \
  --cpv net-misc/balance-3.57-r1 --release-objects "$public/objects.parquet" \
  --out "$private/ownership.json"
```

Supply the selected rows as UTF-8 CSV with this exact header.

```csv
cpv,case_id,capture_sha256,record,output
```

For each selection use the exact CPV and take the raw capture
SHA-256 from the key under `packages[cpv].candidates`. Copy `case_id`,
`record` (basename including `.json`) and `output` verbatim from that
entry. Quote CSV fields as needed. Other CPVs are skipped. At least one
in-part row is required. Each selected digest and case ID must be unique.
Multiple links per target and subsets of the draft are supported.

## Stage offline

The [extractor](extract_wave32part02.py) reads the cached archives,
Gentoo LGPL-2 text and pilot texts. See the recipe for the separate
anonymous cache preparation step. Use a fresh directory for extraction.
Reuse that read-only result as `--work` across batches.

```sh
work=$private/work
out=$private/bound
python -B "$p/extract_wave32part02.py" "$cache" "$work"
status=0
python -B "$p/bind_captures.py" --captures "$private/recaptured" \
  --draft "$private/ownership.json" --candidates "$private/candidates.csv" \
  --work "$work" --out "$out" || status=$?
if [ "$status" -gt 1 ]; then exit "$status"; fi
printf 'Binding exit %s\n' "$status"
```

The adapter pins `targets.json`, `$work/owners.json` and
`$work/inventory.json`. The notice reviewer checks the selected files
under `$work/wave32part02/` by digest. Keep the inventory for full member
paths, missing excerpts, terms and credit markers.

Exit 2 rejects invalid inputs, conflicting evidence or an existing
destination. Exit 1 installs a private draft with gaps. Exit 0 means the
mechanical checks found no blocking gaps. Both drafts require human review.

* `evidence.json` binds selected rows to the input and response paths,
  archive pins, and hashes of the ownership draft, installed records and
  effective flags. The notice reviewer's required `approved` key selects
  raw digests only. No role, approval or redistribution right is granted.
* `recipes.json` and `base-recipes.json` contain just the observed terms
  needed by the reviewer. They are insufficient for packing.
* `gaps.json` lists shared owners and unresolved paths with their evidence,
  unknown or blocking RESTRICT and missing compile archive lists. Shared
  owners need separate installed notice evidence. Missing restrictions
  stay unknown. An explicit empty string records observed empty RESTRICT.
* `draft.json` is the [notice reviewer](../../review-notices.md) result.
  Inspect issues, uncovered paths, exceptions and warnings. Keep
  `notice-stage/` private with the draft.

To repeat the notice step independently, use a fresh output path.
Exit 1 from this step reports reviewer issues.

```sh
python -B "$d/review_notices.py" --captures "$private/recaptured" \
  --recipes "$out/recipes.json" --base-recipes "$out/base-recipes.json" \
  --sources "$work" --evidence "$out/evidence.json" \
  --out "$private/repeat" > "$private/repeat.json" || test "$?" -eq 1
cmp "$out/draft.json" "$private/repeat.json"
```

The adapter rederives selected candidates with `review_owners.py`,
including the canonical case ID, ownership suggestions and observations.
It checks the Portage working directory and any captured package identity.
When the selected CPVs cover the draft it also recomputes the snapshot
from the draft body and installed inventory. With a subset,
`snapshot_checked` is false and unrelated package directories are unused.
If present, effective `A` must name the single pinned archive. This check
cannot establish which sources, patches or generated files contributed to
the objects. Verify all ownership suggestions, especially generated files,
license exceptions, distribution restrictions and corresponding sources
independently. No object inspection, replay or publication is performed.

## Tests

For all tests, also place the complete
`gentoo-debug/recovery-20261230/w001/part-01` from the corpus revision
above at `$public/part-01`, and the release `sources.parquet` from
`kheavey/gentoo-linker-corpus-sources` at
`d816a027f196fc4fa25e17e3fa50815deac0e394` at `$public/sources.parquet`.
The public integration needs GNU readelf and zstd.

```sh
WAVE32PART02_CACHE="$cache" WAVE32PART02_PUBLIC="$public" \
  python -B "$p/test_bind_02.py" -v
```

Without those variables only the fixture checks run. Integration verifies
the nine real source rows and excerpts, validates the shard and restores
its fetchlog and genromfs cases as out-of-part controls. Positive binding
tests use temporary capture fixtures. Public records cannot stand in for
private links or installed evidence.

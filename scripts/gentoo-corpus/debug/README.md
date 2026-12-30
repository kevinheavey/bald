# Producing Gentoo debug linker inputs

A debug case records a pre-strip GNU ld invocation and all the inputs needed
to replay it. The target runs through `ebuild clean compile`. We check direct
objects for DWARF and compare a new GNU ld output with the recorded bytes.
Package installation, program startup and test-suite results are separate
measurements.

## Which files came from the runs?

The [pinned public snapshot](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/2cf700850e0605ffdb6b6132b232f3a59a8f7925/gentoo-debug)
has 406 parts, 4,834 distinct package versions and 16,437 cases. The three
worker directories below preserve actual scripts, exact package lists and
build order from that snapshot. [restore_worker.py](restore_worker.py)
combines each directory with the [shared files](workers/common), checks
every byte against its original part manifest and downloads just the other
inputs needed to run preparation. The three SHA256SUMS digests are pinned
in the script. The [capture shim](../ld-capture.py) and [collector](../collect.py)
are pinned by the parts to Bald `f15fd196e30a6a5f5f352730675f6e95a00b7712`.

| Worker | Published path under gentoo-debug | What was run |
| --- | --- | --- |
| [wave](workers/wave/run.sh) | wave-20261228-c/g03 | 28 targets in three batches, 89 retained links |
| [ghc](workers/ghc/run.sh) | recovery-20261229-b/w010/part-01 | GHC 9.8.4-r1 and four Haskell targets, five retained links |
| [recovery](workers/recovery/run.sh) | recovery-20261230/w001/part-01 | fetchlog and genromfs, two retained links |

The other parts have their own recipes. Use the matching part's README,
provenance and build files for exact reproduction. The original host
coordinator, private decisions and upload shell history were unavailable.
[Selection](select_debug.py), [dispatch](coordinator.py), [single-target
execution](worker.sh) and [upload](publish_debug.py) below are new drivers for
the repository's existing planner and review tools. The worker counts and
limits shown for a new campaign are examples. No historical host log or
private approval is implied.

## Prepare a disposable build host

Use x86-64 Linux, a dedicated unprivileged user, rootless Docker with the
vfs storage driver, cgroup limits, GNU tar, curl, zstd, GNU readelf, patchelf,
util-linux and bubblewrap with nested user namespaces. Use Bash, Python 3.12
or newer and a private filesystem outside Git. Keep credentials, Docker
mounts and the publishing account off the workers. Review the pinned
scripts before running them. Never run configure, install, deps, capture
or compile scripts directly on the host.

Run these blocks from the Bald checkout in the same shell.

```bash
set -euo pipefail
umask 077
D="$PWD/scripts/gentoo-corpus/debug"
work=$(mktemp -d)
uv venv --python 3.13 "$work/env"
source "$work/env/bin/activate"
uv pip install pyarrow zstandard pyelftools duckdb
rev=2cf700850e0605ffdb6b6132b232f3a59a8f7925
src=d816a027f196fc4fa25e17e3fa50815deac0e394
release=40f33a94d8b040ddd770db6f50aab95fea256127
hub=https://huggingface.co/datasets/kheavey/gentoo-linker-corpus
base=856d1ed53415d68899494d9f240c66e08892ae1942998cd78337d65631590843
pack=10f973f39de98d2f0b75c40f7f8d33f9e47397b85a4cc92b59595853a8351e7b
curl -qfsSL --retry 3 "$hub/resolve/$release/data/pack-00004.tar" -o "$work/runtime-pack.tar"
echo "$pack  $work/runtime-pack.tar" | sha256sum -c -
tar -xOf "$work/runtime-pack.tar" "$base.zst" | zstd -dc --long=27 > "$work/base.tar"
echo "$base  $work/base.tar" | sha256sum -c -
mkdir "$work/base"
tar --no-same-owner -xf "$work/base.tar" -C "$work/base"
python "$D/prepare_reference.py" "$work"
```

The runtime came from stage3-amd64-openrc-20261206T170153Z with the release
upgrade to glibc 2.43-r7, profile default/linux/amd64/23.0, GCC
16.2.1_p20260926 and binutils 2.47. Substituting a fresh stage3 changes
link inputs. Keep the unpacked replay base immutable. The build filter
depends on the order of the verified tar members. It drops the original tree
and writable state. Each preparation checks the Gentoo tree archive at
`57dec8dc002a965c647f8d7acd4ffb459e7a31fc`.

## Reproduce the recorded batches

The published rebuild commands are `python3 build/prepare.py` and
`bash build/run.sh` from the part directory. The following stages fresh
directories with the exact scripts. The historical workers expect ordinary
read permissions inside the guest, so set the inner umask only within these
private directories. Preparation uses the network. Building uses
`docker create --network none` without host mounts.

```bash
for worker in wave ghc recovery; do
    python "$D/restore_worker.py" "$worker" "$work/staged-$worker"
    (
        cd "$work/staged-$worker"
        cp --reflink=auto ../base.tar .
        umask 022
        python3 build/prepare.py
    )
done
for worker in wave ghc recovery; do
    (cd "$work/staged-$worker" && umask 022 && bash build/run.sh)
done
```

The [wave run](workers/wave/run.sh) calls the following commands at
different points in the same guest. Numbers are **one-based lines** in
[packages](workers/wave/packages). Rows 14 and 30 were outside these
batches. Do not sort the file or execute this excerpt again.

```bash
bash build/batch.sh 1 6 18 20 23 19 10 9 21 3 7 11 29 26
# After installing the release GPKG metadata and images
bash build/batch.sh 17 16 13 5 4 2 8 12 15 22
# After six source dependencies were merged
bash build/batch.sh 25 24 28 27
```

* [Wave preparation](workers/wave/prepare.py) retrieves compressed GPKG
  ranges by offset and size, decompresses them and checks the raw hashes.
  [install.sh](workers/wave/install.sh) restores the VDB and images and runs
  ldconfig. The last stage runs `timeout 180 ebuild ... clean merge` for the
  X11 and build prerequisites. The target timeout is 360 seconds. The
  historical batch loop continues on failures. Inspect each `raw/N/status`,
  log and exact target before accepting anything.
* [Haskell preparation](workers/ghc/prepare.py) checks runtime ranges and
  stages distfiles. [deps.sh](workers/ghc/deps.sh) builds dos2unix, runs
  `emaint binhost --fix`, installs GHC with `--usepkgonly` and alternates
  pinned source and binary dependencies. Preserve this order. The guest
  exports `HCFLAGS="-O0 -g"` for targets. Dependency optimization can differ.
* [Recovery](workers/recovery/capture.sh) records the compile-phase archive
  list and overrides MAKEFLAGS for fetchlog so a trailing optimization
  switch does not win. The shim uses BFD mode, C/C++ flags start with
  `-O0 -g -pipe` and MAKEOPTS is `-j4`. Check the actual producer strings.
  Both recovery and GHC save `recaptured/category__PF`. Copy the whole
  capture before reusing a guest. Rebuilds can change timestamps and names.

Use a fresh directory after interruption. Historical scripts can leave
stopped containers, images and large build trees. Remove only the specific
containers and images you created after preserving evidence. The staging
subset has a full original SHA256SUMS but omits unrelated outputs. Run a
full `sha256sum -c SHA256SUMS` on a complete unmodified part.

## Select and dispatch a new campaign

[Inventory](inventory-coverage.md) checks all public invocation indexes and
subtracts any already published exact CPV. Keep one ledger per campaign
on a local disk. Supply `--in-flight reserved.txt` to select_debug.py if
another campaign holds CPVs, one exact version per line. Refresh the
inventory pin for a new run. Stop if the release inputs or tree have changed.

```bash
python "$D/inventory.py" --revision "$rev" --sources-revision "$src" \
    --cache "$work/cache" --out "$work/gaps"
python "$D/select_debug.py" --inventory "$work/gaps" --release "$work/release" \
    --workers 8 --out "$work/queue"
python "$D/plan.py" status --out "$work/queue" --worker w001
python "$D/coordinator.py" --queue "$work/queue" --release "$work/release" \
    --cache "$work/dist-cache" --archive "$work/base.tar" --base "$work/base" \
    --tree "$work/staged-recovery/tree" --out "$work/attempts" --jobs 2 --limit 1
```

At the pin above, 4,526 CPVs had no debug case. Requiring a completed
release build and a successful link other than probes, relocatable links
and /dev/null left 4,033. The [planner](queue-plan.md) assigned 2,523,
held 25 for restriction review and set aside 1,485 with source gaps.
It prioritizes shipped links per second and balances estimated seconds.
These counts describe the reconstructed selection. Read `restricted.csv`
and `source-gaps.csv` separately. No eligibility rule grants upload rights.

Each lane claims one CPV at a time. `--jobs` bounds concurrent lanes and
`--limit` caps attempts **per lane per invocation**. Start small and budget
for four compiler jobs per guest, vfs copies, tmpfs replay and the shared
cache. Use `--worker w001` to narrow the run. The controller checks sources
by SHA-256 and copies only the CPV's archives and helpers into a new guest.
`--offline` requires a warm cache. This first pass uses the base dependencies.
Route failures through [dependency triage](retry-triage.md) and
[retry planning](retry-plan.md), then apply the appropriate
[package-specific setup](retries/) in a separate guest. Never substitute
a different version to fill a missing dependency.

A job writes private files under `attempts/WORKER/ATTEMPT/category__PF/`.
Completion requires a successful capture and [checked replay](check_capture.md).
Failures retain diagnostics and do not silently requeue. A controller crash
leaves the claim active. Use `plan.py resume` to read it, stop any surviving
guest, inspect its outputs and settle that exact attempt. For example, with
CPV and attempt from the receipt, to retry a confirmed failed attempt after
correcting the cause, run

```bash
python "$D/plan.py" failed --out "$work/queue" --worker w001 --cpv "$cpv" --attempt "$attempt"
python "$D/plan.py" retry  --out "$work/queue" --worker w001 --cpv "$cpv" --attempt "$attempt"
```

Skip the first command for an already failed job. Repeat the coordinator
command to consume pending jobs. Never run independent copies of claims.db.

## Review and generate notices

For one successful attempt, set `cpv` and `job` from its claim and path.
Work on an immutable copy. The coordinator's `replay-review.json` binds
each successful reference output to the SHA-256 of the original record.
Only the direct object gate and reference comparison have passed at this
point. For multiple targets repeat `--cpv`, collect one directory per CPV
and concatenate the review arrays, rejecting duplicate record digests.

```bash
review=$(mktemp -d "$work/review.XXXXXX")
cd "$review"
mkdir recaptured distfiles
cp -a "$job/corpus" "recaptured/${cpv//\//__}"
cp "$job/replay-review.json" .
python "$D/review_owners.py" --captures recaptured --cpv "$cpv" \
    --release-objects "$work/release/objects.parquet" --out draft.json
python "$D/effective_restrictions.py" --captures recaptured --cpv "$cpv" --out terms.json
```

[Check the roles](role-evidence.md), each input owner (including response
files), installed restrictions, effective flags, licenses, exceptions and
corresponding sources. Resolve missing data using [base evidence](base-evidence.md)
and [source checks](sources.md). Keep a private selection.json with the
packages map and owners list from [review-metadata.md](review-metadata.md).
Use [review-notices.md](review-notices.md) to prepare notice-evidence.json
from that selection and hashed upstream files under extracted/. Include
the full applicable copyright, license and exception texts. The source
index alone cannot establish permission. Place any verified Gentoo mirror
archives under distfiles/ by basename.

```bash
python "$D/review_metadata.py" --template "$work/template" --captures recaptured \
    --review selection.json --tree "$work/staged-recovery/tree.tgz" \
    --release-packages "$work/release/packages.parquet" \
    --source-index "$work/release/src/sources.parquet" --distfiles distfiles \
    --build "$work/example/build" --out reviewed > metadata-files.json
python "$D/review_notices.py" --recipes reviewed/recipes.json \
    --base-recipes reviewed/base-recipes.json --captures recaptured \
    --sources extracted --evidence notice-evidence.json \
    --out notice-stage > private-draft.json
python "$D/assemble_metadata.py" --metadata reviewed --metadata-files metadata-files.json \
    --notices notice-stage --draft private-draft.json --out assembled > assembled-files.json
python "$D/attachment_review.py" --metadata assembled --review assembled-files.json \
    --source-index "$work/release/src/sources.parquet" --distfiles distfiles
```

Use the actual build scripts for the selected run. The example build
directory above matches the base-only recovery recipe. Document any
overrides with `--public-build-note` and include the reviewed dependency
recipes for specialized builds. The strict packer and validator target
the recovery format. Earlier wave formats need their own review.

Notice generation deliberately leaves clearance false. Stop on any issue.
Inspect the generated LICENSES.md, notices and staged scripts. Complete
a copy of draft.json as edited.json following [review-owners.md](review-owners.md).
Use the exact original snapshots throughout.

```bash
python "$D/review_owners.py" --captures recaptured --cpv "$cpv" \
    --release-objects "$work/release/objects.parquet" --review edited.json --out fragment.json
```

Build approval.json from fragment.json, the inspected assembled-files.json
as `files`, and the verified `stage` and `toolchain` strings. Prepare
private-host.json for every host as described in the
[pack contract](pack-contract.md). Never stage the private decisions,
host values, logs, credentials or raw stores. On any scan hit, withhold
the case and investigate. Do not edit captured bytes to hide a hit.

```bash
python "$D/producer_gate.py" --captures recaptured --approval approval.json > gate.json
python "$D/pack.py" --captures recaptured --approval approval.json \
    --replays replay-review.json --metadata assembled --needles private-host.json \
    --distfiles distfiles --source-index "$work/release/src/sources.parquet" --out part-01
(cd part-01 && sha256sum -c SHA256SUMS)
```

A diagnostic pack with `publishable: false` must stay private. Inspect the
ledger and exclusions. Retain the SHA-256 of SHA256SUMS independently
after review and freeze the public directory.

## Verify the published example

This read-only sequence works without running Docker. The template and
example come from prepare_reference.py. Use a fresh demo directory.

```bash
cd "$work"
part=gentoo-debug/recovery-20261230/w001/part-01
digest=a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd
indexes=(--release-sources "$work/release/src/sources.parquet" --release-objects "$work/release/objects.parquet")
(cd example && sha256sum -c SHA256SUMS)
python "$D/validate.py" example --manifest-sha256 "$digest" "${indexes[@]}"
python "$D/../fetch-case.py" --base example --out demo \
    bb311c99aa2137f9fbe9ab06 5e7f4d5a755d58cf2caead42
unshare -Ur python "$D/../replay.py" --base "$work/base" --store "$work/demo/store" \
    --scratch "$work/demo/tmp" --linker ref-bfd --compare-bytes --jobs 1 demo/cases
python "$D/publication_plan.py" example "$part" --published "$rev" \
    --manifest-sha256 "$digest" "${indexes[@]}" > verified.json
```

At the pinned revision this verified two packages, two direct objects,
20 objects in total, two identical GNU ld replays and all 405 other
invocation indexes. The [attachment regression](assemble-metadata.md)
also reconstructs the review inputs and compares every notice digest.

```bash
cd "$D"
export DEBUG_WORK="$work" ASSEMBLY_PILOT="$work/example" ASSEMBLY_TEMPLATE="$work/template"
export ASSEMBLY_TREE="$work/staged-recovery/tree" ASSEMBLY_SOURCES="$work/release/src/sources.parquet"
python -B -m unittest test_production test_queue_plan test_check_capture_replay \
    test_assemble_metadata test_pack_recovery test_validate_shard test_publication_plan
```

## Publish one new approved part

Use a separate trusted publisher with the reviewed read-only snapshot and
verified indexes. Install huggingface_hub there. Use the Hub's local login
only for the write. Never put tokens on command lines, in Git or in build
environments. Set `shard` to the approved part, `manifest` to the independently
reviewed digest and `destination` to a new path of the form
`gentoo-debug/recovery-YYYYMMDD/wNNN/part-NN`. Use the same `indexes` array
as above. This is the replacement publishing procedure.

```bash
parent=$(curl -qfsSL https://huggingface.co/api/datasets/kheavey/gentoo-linker-corpus/revision/main?expand=sha |
    python -c 'import json,sys; print(json.load(sys.stdin)["sha"])')
args=("$shard" "$destination" --expected-upstream "$parent" --manifest-sha256 "$manifest" "${indexes[@]}")
python "$D/publish_debug.py" "${args[@]}" > "$work/preflight.json"
```

Check the proposed file list, total bytes, case IDs and CPVs. Serialize
publication across hosts. Only the following command writes to the Hub.

```bash
python "$D/publish_debug.py" "${args[@]}" --publish > "$work/published.json"
```

The driver repeats validation, checks for collisions and submits only the
manifest-bound files in one commit with the expected parent. A moved HEAD
requires a new review. Save the returned commit immediately. The read-back
checks every remote byte and all other indexes at that exact commit.
If the write succeeded but verification failed, rerun publication_plan.py
with `--published` and the returned commit before attempting another write.
If the response was lost, inspect the remote destination first. Preserve
the private audit trail outside the dataset and Git.

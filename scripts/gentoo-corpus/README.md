# Gentoo linker corpus scripts

For the **debug corpus**, see the [production scripts and runbook](debug/README.md)
for the recorded workers, parallel dispatch, notice review and publication.

These scripts implement the [Gentoo ELF linker corpus plan](../../clanker-docs/gentoo-linker-corpus.md).
They build Gentoo packages in disposable roots, capture every link with all of its
inputs, check that each capture replays, and assemble the public dataset. All
bulk data stays outside Git, under a work directory (`/root/gentoo-corpus` by
default).

| Script | Runs | Purpose |
| --- | --- | --- |
| `ld-capture.py` | in build roots | linker shim: selects LLD or GNU ld, records the invocation, stores inputs by SHA-256 |
| `build-one.sh` | in build roots | installs dependencies, builds one package with LLD, retries with GNU ld |
| `install-deps.py` | in build roots | dependency install with Portage's USE suggestions applied |
| `collect.py` | in build roots | installed packages, input owners, the package's ELF build IDs |
| `select-packages.py` | in the base root | one version per category/package, with reasons for the rest |
| `run-builds.py` | host | schedules builds in overlay roots under systemd-nspawn |
| `replay.py` | host | restores cases into an empty bubblewrap sandbox and relinks them |
| `relink.py` | host | relinks many packages' saved links with a new Bald and lists what got worse |
| `check-inputs.py` | host | lists packages whose saved links are missing or incomplete |
| `rebuild.py` | host | builds packages again, with Bald as the only linker or to save their inputs |
| `rebuild-one.sh` | in build roots | one such build, and a loader check of the installed files |
| `wrap-linkers.sh` | in build roots | routes linkers that dependencies brought to the shim |
| `discover-tests.py` | host | finds candidate suites in cached sources and matches program names to links |
| `run-tests.py` | host | plans and runs paired package builds and test phases |
| `test-one.sh` | in build roots | compiles the package and runs its tests, retaining harness files |
| `tests-table.py` | host | writes one row per package attempt with separate results for both linkers |
| `replay-results.sh` | host | reference-replays every finished package |
| `backfill-records.py` | host | updates records captured by an older shim |
| `build-dataset.py` | host | Parquet indexes, tar packs, dataset card, licenses |
| `build-sources.py` | host | corresponding sources for copyleft packages (separate dataset) |
| `fetch-case.py` | anywhere | downloads cases from the published dataset by HTTP range requests |

## Set up a host

Needs root, systemd-nspawn (`systemd-container`), bubblewrap, patchelf, zstd,
uv and about 300 GB of free disk for a pilot.

1. Download and verify a stage3 and a Gentoo repository snapshot
   (`releases/amd64/autobuilds/latest-stage3-amd64-openrc.txt`,
   `snapshots/gentoo-latest.tar.xz` and their signatures).
2. Extract the stage3 to `WORK/base` and the snapshot to
   `WORK/base/var/db/repos/gentoo`. Record `metadata/timestamp.commit`.
3. Append the corpus settings to `WORK/base/etc/portage/make.conf`:
   `ACCEPT_LICENSE="-* @FREE"`, `FEATURES="getbinpkg buildpkg -news parallel-fetch"`,
   `--binpkg-respect-use=y --with-bdeps=y` and the shared `DISTDIR` and `PKGDIR`.
   Do not enable `binpkg-request-signature`: locally built dependency packages
   are unsigned. The binhost's own packages are still verified
   (`verify-signature = true` in `binrepos.conf`). Set that file's `location`
   to `/var/cache/binpkgs/binhost-gentoo` so downloaded dependencies land in the
   shared `PKGDIR` mount and survive the job (the smoke check reinstalls them).
4. In the base, run `getuto` and install `llvm-core/lld`, `app-portage/portage-utils`
   and `app-portage/gentoolkit` from the binhost.
5. Install the shim. `run-builds.py` copies the in-root scripts to
   `/usr/lib/corpus/`, but the symlinks and permissions are made once:
   - link `ld`, `ld.bfd`, `ld.lld` and `x86_64-pc-linux-gnu-ld` to
     `/usr/lib/corpus/ld-capture` in both `/usr/libexec/gcc/x86_64-pc-linux-gnu/16/`
     and `/usr/local/bin/`;
   - write `SANDBOX_WRITE="/corpus/"` to `/etc/sandbox.d/90corpus`;
   - create `/corpus/{records,store,hcache}`. Make them and the 256
     two-hex-digit subdirectories of `WORK/store` and `/corpus/hcache` mode
     1777, because builds run as the `portage` user.

6. Copy `base-portage/` over `WORK/base/etc/portage/` (`cp -r`). It holds the
   few per-package fixes the stage3's GCC needs: GHC 9.0.2 (needed by the
   stable Haskell packages) gets two source patches, `-Wno-error=` flags and a
   serial `make`. Leave out `package.use/corpus-qt-desktop` until the main run
   has finished: it is for a last pass over the Qt/KDE packages whose
   dependencies did not resolve with the profile's USE (`run-builds.py
   --packages`, after moving their first results aside).

## Build, replay, assemble

```sh
systemd-nspawn -q --register=no -D WORK/base python3 /usr/lib/corpus/select-packages.py \
    > WORK/results/selection.jsonl
systemd-run --user --scope -p MemoryMax=200G \
    scripts/gentoo-corpus/run-builds.py --results WORK/pilot --sample 300 --workers 24 --jobs 8
scripts/gentoo-corpus/replay-results.sh WORK/pilot
scripts/gentoo-corpus/build-dataset.py --results WORK/pilot --out WORK/dataset \
    --tree-commit COMMIT
scripts/gentoo-corpus/build-sources.py --dataset WORK/dataset --results WORK/pilot \
    --out WORK/dataset-sources --tree-commit COMMIT
```

`run-builds.py` resumes: finished packages (`done.json`) are skipped. Stop a run
with `systemctl --user stop UNIT.scope`. Then unmount anything left under
`WORK/jobs/` and delete it.

## Recheck with a new Bald

Relinking what was saved is much cheaper than building the packages again.

```sh
scripts/gentoo-corpus/relink.py --linker target/release/bald \
    --llvm-plugin /usr/lib/llvm-23/lib/LLVMgold.so \
    --source WORK/full=WORK/store --source WORK/inputs=WORK/inputs-store \
    --sample 6000 --out WORK/recheck/COMMIT.jsonl
```

- `--sample 6000` takes a few minutes and suits everyday changes. `--shipped`
  runs the links of installed programs and libraries. Without either, every
  link is run: 380,359 in about two hours on 96 cores. The
  [last full run](../../clanker-docs/gentoo-linker-corpus.md#relinking-everything-2026-12-25)
  lists the failures that are not Bald's.
- Run it as root. Otherwise every link makes its own network namespace, and
  deleting thousands of those stalls the host's networking.
- `--baseline OLD.jsonl` reports only what got worse since an earlier run.
  Keep the file of the last full run for this.
- `--llvm-plugin` is needed by the ROCm packages, whose GPU links hold LLVM 23
  bitcode. Those links are also the slowest.
- A passing run shows that Bald still links everything. It does not run the
  results. Use `rebuild.py bald`, `smoke-check.py` or `run-tests.py` for that.
- The published dataset holds the same kind of records. `fetch-case.py`
  downloads single cases from it.

Add packages, or replace incomplete records, in two steps:

```sh
scripts/gentoo-corpus/check-inputs.py --source WORK/full=WORK/store \
    --packages-file built.txt > missing.txt
scripts/gentoo-corpus/rebuild.py inputs --packages-file missing.txt \
    --store WORK/inputs-store --results WORK/inputs
```

A package that has some records may still be incomplete: a build that fails
halfway leaves the links it got to. `check-inputs.py` and `relink.py` go by
whether the build finished.

`rebuild.py bald --bald target/release/bald --results DIR --packages ...`
builds and installs packages with Bald as the only linker. It compares the
installed ELF files with the reference build's and runs `ldd -r` on them.

Pass `--portage portage-old-c` for old C packages that GCC 16 rejects. It adds
`-std=gnu17 -fpermissive`. `sci-libs/pastix` cannot be captured: its Fortran
modules fail to build now and then, even with one job.

Inputs captured here may belong to packages that do not allow redistribution.
Only `build-dataset.py`, which checks licenses, decides what can be published.

## Smoke-check the outputs

```sh
scripts/gentoo-corpus/smoke-check.py --results WORK/full --linker /path/to/bald --workers 4
scripts/gentoo-corpus/smoke-loop.sh WORK/full /path/to/bald 4   # rerun every 15 min during a build run
```

Each build keeps its installed target as a binpkg (`records/target-pkg`, only
when it ships linked ELF files, at most 512 MiB). The base's binhost cache
lives in the shared `WORK/binpkgs/binhost-gentoo`, so dependency binpkgs stay
around too; `smoke-check.py` fetches any that predate it from the official
binhost by version and USE. Per package it relinks the installed outputs with
the reference linker and with `--linker`, rebuilds the runtime root from
binpkgs (only the packages providing the target's required sonames, and
theirs in turn, from the indexes' `PROVIDES`/`REQUIRES`; libraries loaded with
`dlopen` and data files from dependencies are not there), runs each program with `--version` and `--help` and loads each
library with `RTLD_NOW`, read-only and offline, and compares exit status and
output between the two arms. Differences are rerun with the reference outputs
to tell linker differences from flaky programs. Results go to
`pkgs/*/smoke-LABEL.json`. Use the separate paired run below for package tests.

`build-dataset.py` publishes these runtime roots (`runtime.parquet`): the base
root as one tar object, the same dependency binpkgs (`runtime_plan` in
`smoke-check.py`) and the target binpkg, plus the reference arm's probe
results, so `tools/runtime-root.py` reruns the check from the dataset alone.
`build-sources.py` then covers every package in a published root, the base
root's included. Keep `WORK/binpkgs` (including `binhost-gentoo`) until the
dataset is built: the official binhost drops old versions.

## Run paired package tests

Start from the full build records and the same pinned Gentoo tree. By
default `run-tests.py` draws a stratified sample of 250 packages from those
with a test flag or test phase. A package must have a successful full
build, links and installed ELF output. An applicable or unresolved
`RESTRICT=test` excludes it. The optional scan checks for upstream tests
in packages that lack the Gentoo markers.

```sh
scripts=scripts/gentoo-corpus
uv run "$scripts/discover-tests.py" --dataset DATASET \
    --tree WORK/base-userns/var/db/repos/gentoo \
    --distfiles WORK/distfiles --distfiles WORK/sources \
    --limit-mib 192 --out WORK/upstream.jsonl
python3 "$scripts/run-tests.py" --root WORK --full WORK/full \
    --upstream WORK/upstream.jsonl --plan --all > WORK/test-plan.jsonl
```

`DATASET` needs aligned `invocations.parquet` and `bald-replays.parquet`.
Discovery reads build files smaller than 1 MiB from one cached source
archive per version. It checks the size and supported digests against the
Manifest, ignores common vendored directories, and never executes the build
files. The default archive limit is 64 MiB. Different caches can change
which versions have a single candidate archive. Keep the index with the
run. The plans use exact package versions.

To inspect Go packages separately, pass `--go-packages FILE` to the
discovery command with one reviewed, fully versioned package per line.
This mode accepts only packages inheriting `go-module`. It ignores
separate `-deps.tar.*` and `-vendor.tar.*` archives and looks for
`func Test...` declarations in the root module. Build tags and generated
tests can change the runtime set. This only plans candidates. If a
package lacks a test phase, keep any added recipe with the results.
For the offline controls we used `ego test -json -count=1 -p 2 -parallel 2
-timeout 8m -ldflags=-linkmode=external ./...` in both guests. Check the
captured `.test` outputs to establish that external linking occurred.
The reader counts completed top-level Go tests once per package. A separate
report includes package failures such as a sibling that failed to build.
A package with only skipped tests does not establish execution.

The Rust reader checks verbose libtest output against the summary of each
harness before accepting padded names, doctests and repeated names. The
first occurrence has the prefix `cargo:` and the second `cargo[2]:`.
The reader recognizes specific logger prefixes when stderr splits a
name from its verdict. It requires the complete result block and
agreement with all summary counts.
For older logs with no block boundaries it can recover simple result
lines only. The runner retains the last 2,000,000 bytes for diagnostics.
When the log is longer, the runner saves selected Rust, Lua and Go result
lines and LLVM lit and GoogleTest summaries in `test.cases`. It discards
this file if it would exceed the same limit. Either limit can cause
undercounting. Compare the captured summaries and test phase exit separately.

When an ebuild uses `cargo nextest run`, preserve that command and
enable JUnit output in the active profile. For example, the following
setting in `.config/nextest.toml` works for the default profile.

```toml
[profile.default.junit]
path = "junit.xml"
```

Keep the existing profile settings and record this change on both
arms. The collector reads the XML inside the build tree. Changing the
driver to `cargo test` can alter process isolation. In pkgcraft-tools,
28 cases had working directory errors under the shared process on each
arm. All 182 passed under the packaged nextest driver.

For Catch, the collector separates case outcomes from assertion counts.
It accepts a mixed pass and failure footer only when both rows reconcile.
If a Makefile runs Cargo and Catch, Rust test names and the Catch summary
can both be present in one phase. Lua script results are recorded per
interpreter where the driver prints a completion marker. Compression
smoke tests may only report a number of operations. Do not treat those
operations as individually identified passes.

A complete GoogleTest log can yield names when the start and end counts
match and the per-test results agree with the summary. Truncated logs
can still supply aggregate counts through the separate summary file.
An inventory of tests or a list of disabled tests gives no evidence that
any of them ran.

For c-capnproto and zimg the runner requests GoogleTest XML. Each uses
one Automake test program. A complete report with matching totals and
distinct executed cases replaces the successful outer result. A failed
outer result remains visible. In Highlight, count only the paths the
regression scripts explicitly mark as passed or failed. The Nim driver
leaves out one of the files in the distribution.

The libvpx Makefile runs GoogleTest shards in parallel. To recover case
names from interleaved output, the reader requires every shard exactly
once, matching start and end counts, a distinct launch and timed verdict
for every case, and totals that agree with the shard summaries.

If a fatal Python exit interrupts verbose pytest before JUnit is written,
the reader can recover individual verdicts from a single short session
with explicit xunit1 settings. It accepts simple unambiguous node names
on the same line as the result. It leaves out interrupted cases, parameters
and interleaved output. Such a partial run keeps its nonzero exit.

Some package drivers report counts at a different level. The CUnit
tables in Cyrus IMAP, Mosquitto and openrsync count test cases. The
CUnit self-test counts assertions. GPS regression comparisons can run
more than once per file. Keep their invocation counts separate from
named outcomes. A bmake test recipe only gains a verdict when the
comparison loop reports its final result.

| `test_selection` | Evidence |
| --- | --- |
| `gentoo` | Gentoo offers a test flag or phase. |
| `linked` | An Automake `TESTS` entry matches the basename of a successful full-build test link that Bald replayed successfully. |
| `declaration` | An upstream build file or a reviewed Go module declares tests. |
| `make-target` | A Makefile has a possible test target. Opt in with `--include-make-targets` on the runner. |
| `link-hint` | A test-path link lacks a matching declaration. Opt in with `--include-test-links` on both discovery and the runner. |

A declaration can be conditional. The basename can match a helper. Neither
establishes execution. `--plan` prints JSONL without creating results,
installing dependencies or starting builds. Choose `--all`, `--sample N`
or `--packages category/name ...`. This Bash example runs only the strongest
additions. Set `BALD` to the binary path and `BALD_COMMIT` to its source
revision.

```bash
set -e
mapfile -t packages < <(jq -r 'select(.test_selection == "linked") | .cp' WORK/test-plan.jsonl)
((${#packages[@]} > 0))
python3 "$scripts/run-tests.py" \
    --root WORK --full WORK/full --layers WORK/test-layers \
    --results WORK/paired --bald "$BALD" --upstream WORK/upstream.jsonl \
    --packages "${packages[@]}"
uv run "$scripts/tests-table.py" WORK/paired WORK/paired.parquet \
    --run upstream-linked --selection "Matched Automake program names" \
    --bald-commit "$BALD_COMMIT"
```

Use a fresh results directory for each run. Resume with the same binary,
root and settings. The runner reuses `sample.jsonl` and rejects a different
explicit package list. Each concurrent runner needs its own layer store.
Both builds start with the same dependencies and use the same linker
name and flags. `--test-seconds` limits each test phase. `--timeout` also
covers compilation, so budget for both. The private test phase drops the
Make load ceiling to keep CTest from waiting on other jobs. Parallelism
still follows the job limit.

Each test guest gets its own network namespace with only loopback. This
keeps local socket tests on the two sides from contending for the same
port. Cache the package's sources and any additional test data first.
Dependency staging still follows the normal build policy. The guest checks
its network devices before disabling Portage's nested network sandbox for
the package under test. An unprivileged user namespace can prevent the
nested sandbox from bringing up its own loopback.

### Reading a row

- Check both build and first test exits. Check `*_nspawn_exit` for
  collection errors. A failed container can leave a test exit on disk
  even if saving the results failed. A `same` verdict means the comparison
  found no new Bald failure. Both suites can fail, one can be skipped,
  and a phase can do no work. Check `test_transitions` for named changes in
  both directions, including skipped and missing cases. `reports_differ`
  compares the separate harness summaries.
- Count evidence per arm. `named` requires a named pass or failure.
  `reported` has other evidence of execution. `compile-check`,
  `skipped-only`, `empty`, `phase-only` and `not-run` do not establish that
  a test ran. A truncated log can leave an active suite unverified.
- Inspect `*_failure_despite_zero` even after a successful phase.
  `*_harness_reports` keeps JSON summaries in their original units. A
  package may report files, groups and assertions for the same work.
  Avoid adding these to each other or to named counts. `*_ctest` only
  gives a breakdown for a consistent CTest summary. Disabled and skipped
  entries do not count as passes. CTest includes executables that did
  not start in its failure count. The `*_ctest_not_run` column isolates
  that subset. If none started, the phase alone gives no execution
  evidence. The collector matches distinct names across builds, even if
  discovery assigned them different numbers. Numbers disambiguate repeated
  names. A concurrent log line may separate a padded name and its result.
  The parser accepts a single split pass only when the file log agrees
  and all schedule counts reconcile. Octave reports with `partial` set
  cover only the files completed before the driver stopped. Curb can
  print a Test::Unit summary on SIGTERM. The collector marks that summary
  and isolated failure records as `partial`. Check the phase exit too.
- Named results take the worst status for a repeated identifier. For
  example, pytest's JUnit XML can include expected failures as skips and
  non-strict unexpected passes as passes. Read the pytest summary for the
  original categories. A parameterized name can change between runs.
  For GCC, compare the merged DejaGNU results by suite and board. For
  glibc, compare each ABI separately. The outcome digests include names,
  statuses and repetitions while ignoring completion order.
- The runner repeats a reference pass that fails under Bald, a comparable
  increase in reported failures, or a zero-to-error phase change. Read
  `*_retest_exit`, `*_retest_counts`, `*_retest_reports` and
  `*_retest_nspawn_exit` for the second attempt. Only fresh structured
  reports are collected on retries. A timeout, an incomplete collection,
  a skipped suspect or a missing result can make a retry `inconclusive`.
  Inspect the two original arms and their retests before attributing a
  difference to a linker.
- `tests-table.py --append` preserves previous rows and leaves missing
  fields null. Use the run labels when comparing revisions.

## Capture notes

- The shim adds `--dependency-file` to every link. For a failed link without a
  dependency file, it reruns LLD with `--reproduce`, or GNU ld with `--trace`,
  to list what was read.
- Every symlink met while resolving an input path is recorded, including
  directory links such as `/lib64 -> usr/lib64`. Replay recreates them after the
  regular files.
- Thin archive members are added as inputs. Response files are stored, and they
  are expanded to find the output path and `-plugin` arguments. GNU ld loads
  GCC's LTO plugin, so it is stored as an input too.
- Replay runs the linker from a bundle under `/corpus-tool` whose interpreter is
  patched with patchelf. It does not use `ld.so --library-path`: Bald reads
  `/proc/self/cmdline`, which would then include the loader's arguments.
- When Bald needs LLVM bitcode support, pass `--llvm-plugin /path/to/LLVMgold.so`
  to `replay.py` with `--linker /path/to/bald`. Use a trusted plugin compatible
  with the host and the input bitcode version. The runner resolves dependencies
  with `ldd` and includes the plugin and its libraries in the read-only tool
  bundle. This covers host and AMDGPU links. Reference LLD uses its own LLVM.
- GCC LTO and offload inputs (`.gnu.lto_*` and `.gnu.offload_lto_*` sections) can start the plugin, so
  the shim records `COLLECT_GCC`, `COLLECT_GCC_OPTIONS` and `COLLECT_LTO_WRAPPER`, and
  `replay.py` binds the driver, `lto-wrapper`, `lto1`, `as`, `make` and their libraries
  from `--base` into the sandbox. The compiler path and offload settings
  matter. GCC can discard an explicit target from `COLLECT_GCC_OPTIONS`,
  passing it through `OFFLOAD_TARGET_NAMES` instead. A missing device
  compiler is fatal for a requested target, even on a host without a GPU.
  Earlier captures may lack those variables. Compare the reference replay
  before interpreting a change in link status. The assembler shim captures
  `.incbin` operands when it is available. Its `-B` path must precede
  a final `-dumpdir`. GCC 16 can otherwise include that extra path in
  the filename for the LTO wrapper arguments under `-save-temps`.
  Successful links can also depend on a pre-existing directory for
  intermediate dumps. The replay creates the parent of the GCC dump
  prefix inside the guest, even when the executable goes elsewhere.
- When testing GCC itself, some links use a compiler built inside the test
  job. The reference arm preserves its drivers, plugin, wrapper and LTO
  compiler under `ref/gcc-root/`. For a local replay, merge that tree into
  a private copy of the corresponding `--base`, preserving paths and modes.
  Empty testsuite directories matter because the driver paths contain
  `../..`. Keep the executable files private. They are separate from the
  small test summaries. A missing compiler can otherwise look like a linker
  failure. Check the reference replay on the same inputs.

## Gentoo debug format 2

A debug shard contains new debug objects and references to unchanged release inputs.
Use the shard's bundled `tools/fetch-case.py` or this directory's updated
`fetch-case.py`. Older readers assume every pack is local to the shard.

In `objects.parquet`, paths under `data/` resolve against the shard. Paths under
`release/data/` resolve against the [pinned release](https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/tree/40f33a94d8b040ddd770db6f50aab95fea256127)
after removing `release/`. The offset and stored size refer to the compressed
bytes in that pack. The digest is SHA-256 of the uncompressed input.
`references.json` identifies the release indexes, dependency owners, license
expressions and the earlier debug evidence for generated linker configuration.
Use the paths in `invocations.parquet` for replay, since release paths may be aliases.

The first fetch needs network access to the release even for a local shard.
Use a fresh output directory for each shard. Keep the resulting store and cases
for offline replay. For example, from the repository root run

```sh
scripts/gentoo-corpus/fetch-case.py \
  --base https://huggingface.co/datasets/kheavey/gentoo-linker-corpus/resolve/8a89fa80bd121a1afb4096149596169183e28e0c/gentoo-debug/recovery-20261230-r/w001/part-01 \
  --out /tmp/gentoo-debug-example 8138cbc08eafdd1107d1a671
```

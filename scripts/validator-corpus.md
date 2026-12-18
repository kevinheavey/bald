# Validator corpus and replay costs

These Linux x86-64 harnesses keep the seven benchmark workloads separate from local
probes. Keep raw records, snapshots and reports outside Git. They may include
private build data. No command below downloads a corpus.

The original Mold suite measures scalability separately from the Linux
x86-64 V1 application checks. See the [exit criteria](../clanker-docs/translation-validation-plan.md#linux-x86-64-v1-exit-criteria)
and [fresh Cargo build](#check-the-native-links-in-a-fresh-cargo-build)
for the local campaign.

Every completed report includes a `scorecard`. It counts pinned sequences and
their constituent links separately. `--baseline previous.json` compares the
same captures and fails on lost coverage, different pins or missing measurements.
`--reduce-history` tries shorter predecessor lists and saves `reduced_argv`
only if the same pinned output still fails with the same contradiction.

## Inventory a provisioned benchmark host

```sh
python3 scripts/validator-corpus.py --inputs /path/to/corpus/bench \
    --workload clang-release --json /tmp/corpus.json
```

Omit `--workload` to check all seven. The source of truth is the published
[Mold inventory](large_cpp_corpus.py). With no inputs or captures the command
writes the seven pinned rows as unmeasured and exits 2. File suffixes are hints
only. A provisioned run verifies all pinned file hashes for each requested
workload. An unavailable or stale requested workload fails the run. The option
survey covers the outer response file only. It highlights likely blockers and
does not reconstruct a link. Rankings count a program once across build modes,
then prioritize possible changes to resolution and runtime bytes over debug
metadata and availability. Even a complete inventory establishes no semantic
coverage.

## Link and validate the seven benchmark workloads

See the [per-workload results](../clanker-docs/translation-validation-plan.md#original-mold-workload-results)
for verified images, stale-input controls and remaining work.

Use a trusted prepared corpus from [the preparation script](prepare-large-cpp-corpus.py)
and the [snapshot tool](../crates/bald-validate-capture/README.md).
Choose a scratch filesystem with room for one sealed workload and its output.
The gate runs one workload at a time and never executes a linked image.

```sh
python3 scripts/validator-corpus.py --inputs /path/to/corpus/bench \
    --linker "$bald" --snapshot "$snapshot" --validator "$validator" \
    --timeout 1800 --runs 3 --json /tmp/validation.json
```

The default requires all seven. Repeat `--workload` to diagnose a subset.
Unselected rows stay unmeasured. A missing workload, failed capture, unsupported
result, contradiction, failed control or measurement failure makes the command
fail. The JSON report separates the inventory, validator verdict, costs,
control and overall result for each workload. `requested` and
`workload_results` give the denominator and outcomes of this invocation.
A report containing `in_progress` is an incomplete checkpoint. The harness
saves completed rows before starting each subsequent workload.

To prepare just the workloads you check, run
`scripts/prepare-large-cpp-corpus.py --download --workload NAME` (see
[BENCHMARKS.md](../clanker-docs/BENCHMARKS.md#large-c-corpus)): workloads
published in bald-artifacts download on their own, without Zenodo.

Without a prepared corpus, replace `--inputs /path/to/corpus/bench` with
`--archive /path/to/bench.tar.gz`. This reads the archive once per selected
workload. For a single workload, `--archive - --workload clang-release` reads
the archive from standard input. The script extracts just that workload under
`TMPDIR`, checks the size and MD5 of the complete compressed stream and
verifies all extracted files against the repository's SHA-256 pins before
invoking the linker. Allow space for the extracted files, their independent
snapshot and two copies of the linked image during sealing.

The gate uses the [Mold comparison driver](../clanker-docs/BENCHMARKS.md)
`ld.lld --no-incremental @rsp --no-fork -o FRESH_PATH`. It retains the
original response files byte for byte. The wrapper requests a cold link,
disables forking and redirects output. Each observed input, including
responses, must resolve to a file with its pinned digest in this workload.
The Rust validator replays the sealed link without consulting the original
filesystem. For the control, the harness changes a startup instruction in
`Scrt1.o` or `crti.o`, pins the resulting inputs separately and requires
a contradiction for an unrelocated byte. The output and build ID stay intact.

Reports retain digests and diagnostics. Temporary snapshots disappear after
the check. The miniature integration test below exercises the same gate
with synthetic pins and supplies no benchmark coverage.

The [corpus workflow](../.github/workflows/validator-corpus.yml) runs on
a dedicated Linux x86-64 runner labeled `bald-validator-corpus`. Set
the repository variable `BALD_VALIDATOR_CORPUS` to the prepared, read-only
`bench` directory on that runner to enable its weekly schedule. Dispatch
manually only on main. Provide the Rust build dependencies, Python 3.11
or newer, GNU time and writable temporary space for the largest workload,
its output and the sealed copy. The workflow retains the JSON report
including completed rows on interruption. An unconfigured or skipped
workflow provides no application evidence.

For one workload without the dedicated runner, dispatch the
[streamed workflow](../.github/workflows/validator-stream.yml) on main.

```sh
gh workflow run validator-stream.yml --ref main -f workload=clang-release
```

A workload published in bald-artifacts (the Clang, ClickHouse, Godot,
PyTorch and TensorFlow ones) is fetched alone from there and checked
against its pins. Any other
dispatch reads the entire 27 GB archive from Zenodo on a GitHub-hosted
runner, and only the selected workload is extracted. The job checks the pins
and stale-input control described above and uploads the JSON report.
The other six rows remain unmeasured. Large debug links can exceed the
hosted runner's memory or temporary space.

## Seal one compiler probe

Build the [snapshot harness and validator](../crates/bald-validate-capture/README.md).
Use only trusted captures. This operation runs the recorded compiler and a
selected linker. The pin identifies the compiler record, not its historical
SDK or files. As in [captured applications](bench-captured-apps.py), the harness
replaces linker selection and output with a temporary probe. It retains all
other compiler arguments. Use a prebuilt object link with explicit supported
linker options. An ordinary compiler capture with unsupported plugin arguments
can be blocked.

```sh
python3 scripts/capture-validator-app.py --compiler-capture "$record" --pin "$record_sha256" \
    --snapshot "$snapshot" --driver "$ld" --destination "$new_directory" >"$pin_file"
```

The [linker shim](capture-linker-invocation.py) records the exact final command.
The Rust snapshot tool seals that link before compiler cleanup. The probe checks
the records and output digest agree, moves the snapshot, replays it, and prints
its SHA-256 pin. Preserve this pin separately. For an existing final linker
record with the original inputs and output still present, use the snapshot
tool's `import` command directly. A benchmark report from which the original
output was deleted cannot recover that image.

## Measure validation separately from linking

```sh
python3 scripts/validator-corpus.py --validator "$validator" --runs 5 \
    --capture app "$new_directory" "$(cat "$pin_file")" --json /tmp/costs.json
```

Repeat `--capture` with distinct labels. Only the Rust verdict establishes
semantic coverage. A contradiction, unsupported verdict, missing evidence,
timeout, inconsistent exit or exceeded budget fails the command. The separate
workload ledger stays unmeasured unless its pinned inputs were supplied.
Use `--runs 0` to skip measurement.

Some hosted replacements need [earlier checked images](../crates/bald-validate/README.md#hosted-gnu-replacements)
to account for retired bytes. Supply their independently trusted pins
with `--after NAME DIR SHA256` in chronological order for each affected
capture. For example, to measure a second replacement after the first one,
run the following command.

```sh
python3 scripts/validator-corpus.py --validator "$validator" --runs 5 \
    --capture app "$second" "$second_pin" --after app "$cold" "$cold_pin" \
    --after app "$first" "$first_pin" --json /tmp/history-costs.json
```

All prior checks run inside the same timed validator process. The report
records their pins and byte counts in the `history` array. The top-level
`replay_bytes` includes the whole chain. Contribution counts refer to the
requested image. A failing predecessor blocks that image and never counts
as a detected error in the requested output.

Each capture has an untimed check, then N fresh processes for wall time using
[bench_exec](bench_exec.py), then N more with GNU time for peak RSS. The
interval includes snapshot integrity checks, replay and validation. Unsupported
timings measure only the work before rejection. `replay_bytes` counts the
manifest, all blobs hashed in lookup order including repeats, and the image.
`unique_blob_bytes` deduplicates by digest. `contribution_bytes` is the
validator's coverage count including BSS. None of these measures disk traffic.
Set `--max-ms` for the median and `--max-rss-kib` for the largest peak only
after measuring on the target host. Limits require at least three samples.

```sh
BALD_INTERNAL_TEST_GC_LINKER="$ld" BALD_INTERNAL_TEST_SNAPSHOT="$snapshot" \
    BALD_INTERNAL_TEST_VALIDATOR="$validator" python3 scripts/test_validator_corpus.py
```

## Exercise the project’s three Linux floor programs

```sh
python3 scripts/verify-validator-floors.py --linker "$ld" --snapshot "$snapshot" \
    --validator "$validator" --cc musl-gcc --runs 5 --json /tmp/floors.json
```

Repeat `--cc` for additional SDKs. Each program builds with `-O2 -pthread`
and a static, nonincremental native link without the GCC plugin. The script
compares the new compiler probe against the original link, runs the good
program with one thread, and checks its frozen image after the temporary
link inputs disappear. Three re-pinned negative controls change a worker
instruction, change code from the selected libc member and redirect a real
`pthread_create` call to `pthread_join`. Only the unmodified snapshot is timed.
Use `--runs 0` for the same checks without GNU time. These programs are
separate from the seven application workloads.

Add `--edits` for eleven more frozen links per program. The harness changes the
exit status to expose a leaf constant, a dependency and finally a new object.
Each stage starts a fresh compiler and linker against the same executable and
cache. It requires a cold link, no-op, leaf patch, dependency patch, full
fallback on the new object, another dependency patch and a restart no-op.
It then moves the dependency twice, restarts and restores the original
body. Each replay includes all earlier captures since the last full link.
Every image must run with the expected exit and pass replay after removal of
the original objects and executable. Route diagnostics establish which code
ran, independently of the Rust verdict. Seven re-pinned stale images must
contradict current inputs. Other controls change the forwarding jump,
retired code, CRT frame label and unwind search table independently.
The validator must reject a writable
`PT_GNU_RELRO` header on the cold image, including when the compiler adds
`-z relro`. A capture without an explicit layout must remain unsupported
and a false nonincremental claim must contradict the GOT size.

The incremental command profile here uses the GNU driver, static inputs,
`--incremental --eh-frame-hdr`, the driver’s default native plugin options,
no section GC and an
unstripped executable with the checked CRT marker pair. It checks packed
text and the incremental GOT reserve. The history covers patches, fallback
and re-placement on the three project programs only.

## Capture a Rust panic probe, a Cargo CLI or the Bald self-link

These local runs require trusted workspace code, Linux x86-64, GNU tools and
the offline dependencies for the requested package. Build the validator and
snapshot example first. Keep several GiB free for the full self-link. The
first command builds a standalone Rust program with the standard library,
runs its normal and caught-panic paths and checks that a destructor runs
exactly once on each. It uses a literal build ID so that the
`hosted_rust` test can check targeted changes to code, exception tables,
unwind records, the personality function pointer and import versions.

```sh
python3 scripts/capture-validator-cargo.py --package validator-std --linker "$ld" \
    --snapshot "$snapshot" --validator "$validator" --destination /tmp/std-link --json /tmp/std.json
python3 scripts/capture-validator-cargo.py --package bald-lto-build --linker "$ld" \
    --snapshot "$snapshot" --validator "$validator" --destination /tmp/cli-link --json /tmp/cli.json
python3 scripts/capture-validator-cargo.py --package bald \
    --snapshot "$snapshot" --validator "$validator" --destination /tmp/bald-link --json /tmp/bald.json
```

Omitting `--linker` for `bald` bootstraps the driver locally. Supply a trusted
Bald executable to skip that build. Cargo uses the locked dev profile with
debug information and Cargo incremental compilation disabled, retaining
default features. Only the requested final link uses the capture shim. The
`cc` driver selects Bald as `ld.bfd` with the GCC linker plugin, linker
incremental mode and fork disabled. Dependency and build-script links remain
outside the claim. Use a dedicated `--target-dir` to reuse scratch builds.

The harness checks the Cargo artifact against the sealed image, executes
`--version` and replays after moving the snapshot. For the self-link it also
compares a small executable produced by both linkers and checks the exit
status. Keep running [selfhost.sh](selfhost.sh) for the separate release
comparison. These probes cannot turn an unsupported verdict into verified
coverage.
Exit 2 retains the unsupported capture, pin and measured cost up to the
blocker. Replay later with `--replay-capture` and the report's `pin` field.

## Check the native links in a fresh Cargo build

With the locked dependencies already cached, run

```sh
python3 scripts/verify-validator-cargo-build.py --package bald-lto-build \
    --linker "$ld" --snapshot "$snapshot" --validator "$validator" \
    --json /tmp/cli-executables.json
```

The driver starts with an empty target directory, uses the dev profile
with incremental compilation and debug information disabled, and invokes
the supplied Bald in GNU mode. It pairs each Cargo build script,
proc-macro library and final application with one independently sealed
link. The output digest must match the published Cargo artifact. Every
executable must reject two independently pinned changes to the object
defining Rust `main`. Every proc macro must reject three changes to its
compiler metadata, declaration count and declaration pointer, one at a
time. The JSON report records these checks under each native link.
Cargo executes build scripts and loads macros before this offline check,
so use trusted sources. Compiler code generation remains trusted.

Use `--package bald-elf` to exercise all three artifact kinds. The same
command accepts `--package bald`. These larger builds need several GiB
of free space. Any unsupported native link makes the overall command fail.
Temporary snapshots are removed on exit. For a reusable capture of just
the final application use the preceding section.

## Follow a shared Rust dependency and a derive macro through rebuilds

Run this campaign on Linux x86-64 with the same tools and cached
dependencies as the fresh build. It copies the workspace sources to a
temporary directory and executes trusted build scripts, macros and tools.
Cargo metadata locates the locked `serde_derive` source offline. A Cargo
path override selects a private copy for every stage, including the cold
build. The registry cache and the workspace lockfile remain untouched.

```sh
python3 scripts/verify-validator-cargo-graph.py --linker "$ld" \
    --snapshot "$snapshot" --validator "$validator" --json /tmp/graph.json
```

Allow several GiB for scratch space. Bald needs a filesystem that permits
in-place edits. If the default temporary directory uses OverlayFS, add
`--output-dir /dev/shm` on a host with executable tmpfs and enough space.
Only the temporary incremental outputs move there.

The first build requests `bald-validate`, `link_snapshot`, `bald-bench`
and `bald-elf-equiv` together. Every native link, including both
`serde_derive` and `bytemuck_derive`, needs a verified capture and
independently pinned negative controls. The harness checks Cargo's
freshness flags against the observed links and published file digests.

| Stage | Required Cargo rebuild |
| --- | --- |
| Cold | All native artifacts |
| No change | None |
| Change the placement witness diagnostic in the CLI | Only `bald-validate` |
| Change a digest diagnostic in `bald-validate-capture` | Four Rust libraries, then `bald-validate` and `link_snapshot` |
| Change the generated Serde type diagnostic | `serde_derive`, six Rust libraries, then `bald-bench`, `bald-validate` and `link_snapshot` |
| Restore the derive source | Same rebuild, with the exact pre-macro image and archive digests |
| Restart without changes | None |

The CLI edit preserves the byte length of the Rust format string. A change
in length can change the formatter specialization and the required archive
members. This stage requires a replacement with just one changed object.

The macro changes the expected type from `struct` to `record` in the
generated deserializer. Passing JSON `null` to the benchmark plan reader
and both capture readers must produce the current diagnostic for `Plan`
or `Manifest`. The capture readers receive the correct digest so they
reach deserialization. The unrelated derive and `bald-elf-equiv` stay
cached throughout both edits.

The report separates Cargo's full links from Bald's incremental histories.
The latter reuse the captured object and archive bytes under stable names
and check the complete lookup sequence. Each consumer must report the
current diagnostic when run. A full fallback clears the prior placement
evidence. A null link must leave the image unchanged. The harness tests
each changed image against its predecessor. For the macro edit and its
reversal it also substitutes one previous input at a time in the current
Cargo links. These include the macro's code and compiler metadata,
the benchmark's own generated code and its support archive, and the
capture archive in both consumers. Each resealed capture must produce
a contradiction. These mismatched captures are checked offline and
never executed.

The `serde_derive` history also replays the original export script under
a stable path. Only one codegen unit and `rmeta.o` may change on each
macro transition. A fresh rustc loads every checked plugin with the
matching `serde` archive from the benchmark capture. The resulting probe
must report `struct Probe`, then `record Probe`, then `struct Probe` again.
The probe itself uses the system linker and serves as a behavior check.
The report records full fallbacks separately from fast relinks.

Add `--commit-crash` with a test-hook linker to replay the shared
archive edit across both consumers in publication order. The deep
workflow uses the following build.

```sh
cargo build --locked --profile ci-test -p bald-elf -p bald-env \
    --no-default-features --features bald-env/test-hooks
python3 scripts/verify-validator-cargo-graph.py --commit-crash \
    --linker target/ci-test/bald-elf --snapshot "$snapshot" \
    --validator "$validator" --json /tmp/graph-recovery.json
```

The ten additional publications appear under `recovery`. Both applications
start with the old archive. The CLI already contains its private edit.
After publishing the CLI with the new archive, the harness interrupts
`link_snapshot` just before Bald commits its cache. It requires SIGABRT,
seals the changed image with the same driver and input observations, and
validates it before another linker process can repair it. The next link
must decline the cache, perform a full link with identical inputs and
reject the pre-edit image. A null link follows. Reversing the archive
edit must then replace `link_snapshot` incrementally. Both programs must
restart without relinking. Every step checks each published executable's
digest and diagnostic, including while they use different archive versions.
This tests Bald's individual publications from trusted Cargo captures.
Cargo itself is never interrupted and no atomic update across applications
is assumed.

The Rust compiler and Cargo remain trusted. This checks the native links
and their observed inputs. It does not prove code generation, macro
expansion or the correctness of the build scheduler.

## Exercise incremental final links from a Cargo capture

Start from your own local `bald-lto-build` or `bald` capture above. Keep the
trusted driver, matching source tree, Rust toolchain, offline Cargo cache
and SDK. Use a new work directory on the same filesystem as the snapshot.
These commands build and run executables. Never use imported captures
or a work directory from someone else.

```sh
pin=$(python3 -c 'import json; print(json.load(open("/tmp/cli.json"))["pin"])')
python3 scripts/verify-validator-cargo-edits.py --package bald-lto-build \
    --capture /tmp/cli-link --pin "$pin" --linker "$ld" --snapshot "$snapshot" \
    --validator "$validator" --work /tmp/cli-edits --stale-controls
```

For the self-link choose `--package bald`, its capture and pin, another work
directory and the original driver matching the manifest digest. Provide
that driver explicitly to both commands to keep it after the first capture.
Reserve several GiB for Bald's output, cache, snapshots and replay memory.
On OverlayFS the linker can decline to replace the live image in place.
Use `--output-dir /path/on/ext4/new-directory` to keep the executable and
its cache on a filesystem that supports replacement while leaving captures
on a different volume. A sufficiently large tmpfs works too. Choose a
new directory outside the capture and work trees. Use the same directory
when resuming. Frozen replay never needs that directory.
Use `--through original`, `cold`, `noop`, `leaf` or `dependency` to stop at a
checkpoint. Add `--resume` to recheck the completed stages and continue.

The first check replays the original Cargo link. The edit series is a
separate test of the final linker. It rebuilds the binary crate into one
object, keeping the compiler support objects, other libraries, SDK lookups
and argument order. It runs a cold incremental link and a no-op, changes
the displayed package version, changes one dependency's diagnostic or
Binutils version, then repeats the link in a new process. Native members
of the dependency must reproduce exactly before the edit. The driver
checks every output's behavior. For Bald it also compares a small program
linked by both the original and the newly built linker.

Add `--grow-leaf` to increase the version string by 32 bytes. Keep
the same option on resume. Replay reads this choice from the pinned
history. After a replacement, validation uses the initial incremental
capture to recover the released read-only slot length. It checks the
old bytes against the original contribution and checks the larger live
copy using its own anchors, extent and bytes. The local positive case
uses `bald-lto-build`.

For separate function addition and removal histories, introduce a
non-inlined Rust helper on one side of the version edit. By default both
directions require a replacement and exactly one more or one fewer live
unwind record.
Use the same edit options on resume. Frozen replay gets the direction from
the pinned history and checks the frame-count change again.

```sh
for direction in add remove; do
    python3 scripts/verify-validator-cargo-edits.py --package bald-lto-build \
        --capture /tmp/cli-link --pin "$pin" --linker "$ld" --snapshot "$snapshot" \
        --validator "$validator" --work "/tmp/cli-$direction" --stale-controls \
        --edit-function "$direction" || exit 1
done
```

The separate fallback case uses `--edit-function add --through leaf
--expect-function-fallback`. It requires a recorded decline, a verified
full link with the same change in unwind count, and a stale-image rejection.
Continuing beyond the leaf also requires a stale dependency rejection
and an actual incremental edit in the history. If both edits fall back,
the images may pass individually while the campaign still fails. The
report records a separate replacement decline reason when available.
Supply the expected fallback option again on replay or resume.
For frozen replay the history already records the function edit direction.
A later dependency replacement takes its baseline from the full leaf.

Each stage stores a sealed capture. The first incremental capture keeps an
independent copy of all active inputs. Later snapshots share equal blobs
by hard link. The default profile requires the restart to take the no-op
route. On a constrained filesystem `--share-inputs` also hard-links the
original inputs, saving one copy. The harness reserves those links for
all stages and stale controls before the cold link. Setup changes inode
change times once. Publication checks that the active frozen inputs keep
the same inode and timestamps between links. Avoid deleting or moving
individual stages until the history is complete. This constrained profile
allows a full restart only with an explicit fast-relink decline and records
the reason in the report.

Keep the snapshots immutable. The `history.json` report retains pins,
link routes, runtime checks and the separate Rust verdicts. The optional
`--stale-controls` checks each verified edit against its predecessor's
image. Exit 2 indicates unsupported coverage. A failed runtime check,
contradiction on a genuine image or missed control fails the campaign.
Use `--runs N` to add wall-time and peak-RSS samples to each replay.

For a Bald dependency replacement and a subsequent no-op, the harness
appends `--after COLD_DIR COLD_SHA256` to `--replay-capture`, including for
the stale dependency control. Rust checks the initial incremental link
first to account for any retired atoms in the merged pool. The report
includes the cold pin and counts both snapshots in replay bytes, time
and peak memory. A growing or structural leaf replacement also supplies
the cold capture while that baseline remains in use, including on the
small CLI. A full fallback must stand alone. A dependency replacement
after a full leaf uses the leaf as its baseline.

### Replay an existing history

Record the SHA-256 digest of `history.json` at collection time and retain
it independently. To replay later, copy the original capture, that history
and its sealed stage directories. Use the trusted digests for the history
and original capture. The following command requires only the validator
and Python harness. It never invokes Cargo, a linker or a saved executable.

```sh
python3 scripts/verify-validator-cargo-edits.py --package bald \
    --capture /tmp/bald-link --pin "$original_pin" --work /tmp/bald-edits \
    --validator "$validator" --replay-only "$history_pin" --json /tmp/replay.json
```

Before running the Rust checker, replay verifies the history digest
and all stage pins in the requested prefix. It also checks the transitions
between incremental publications. The recorded command, driver and ordered
lookups must stay fixed. Only `main.o` may change on the leaf edit and
only the named rlib on the dependency edit. Each must change the output.
A no-op must preserve the entire manifest. A recorded full restart may
change the output with identical inputs. The driver reports which path
it took. These comparisons cannot recover that fact from the image alone.

Current histories also record all four prepared object and archive digests.
Older histories without them permit comparing the changed operand and the
surrounding unchanged records only. Replay leaves `history.json` unchanged
and writes any requested report outside the captures. Use `--through` to replay a prefix.
Adding `--stale-controls` creates temporary hard links beside the work
directory and changes inode change times, so reserve that option for
completed histories in a writable location.

### Profile a continuous Linux replay

For an incremental sequence with trusted pins, measure all stages in
one validator process. Give the final capture first, followed by its
predecessors in chronological order. For example, from the workspace root

```sh
cargo run --release --locked -p bald-validate --example profile_history -- \
    "$work/restart" "$restart_pin" --after "$work/cold" "$cold_pin" \
    --after "$work/noop" "$noop_pin" --after "$work/leaf" "$leaf_pin" \
    --after "$work/dependency" "$dependency_pin" > profile.json
```

Use the history harness above to check the order and allowed input
changes. The example checks the supplied captures and prints JSON only
after the whole sequence passes. It separates loading from validation,
drops each output image and retains inputs for checked reuse. Linux
`VmHWM` is a cumulative process peak. The RSS samples after dropping the
last inputs and then the history include allocator retention. They do
not measure live Rust allocations. Run separately from linker timings.

### Repeat the Bald self-link on a dedicated runner

Build the three release tools above and the `profile_history` example.
The [scale harness](verify-validator-scale.py) captures one application
and uses it for three repetitions of both function addition and removal.
Each trial checks a dependency edit, two stale images and restart before
profiling the continuous replay. Summaries group observations by actual
link route. Scratch usage counts retained filesystem blocks shared by
hard links once per prefix. Temporary build peaks can be higher.

```sh
python3 scripts/verify-validator-scale.py --linker "$bald" --snapshot "$snapshot" \
    --validator "$validator" --profiler target/release/examples/profile_history \
    --scratch "$scratch" --json /tmp/scale.json
```

On OverlayFS keep the large build and sealed captures on `--scratch` and
pass `--output-scratch /dev/shm` for the live image and incremental cache
if that volume is executable and has enough space. Each trial uses a fresh
directory there. The retained total includes both volumes, counting shared
files once. Per-stage prefix sizes still count only the sealed captures.

Use `--package bald-lto-build --repetitions 2` for a smaller rehearsal.
The [weekly workflow](../.github/workflows/validator-scale.yml) requires
the dedicated corpus runner and repository variable `BALD_VALIDATOR_SCALE`
set to `true`. Scheduling budgets still need repeated measurements there.

## Follow a native archive through two Cargo binaries

```sh
python3 scripts/verify-validator-cargo-native.py --linker "$bald" --snapshot "$snapshot" \
    --validator "$validator" --commit-crash --json /tmp/native-pair.json
```

This isolated Cargo package has a build script that compiles two C
objects into one archive. Check all native links and cached outputs,
edit one C function and undo the change. The sealed archive consumed
by each binary must match the build script's output. Pairing either
new executable with its old archive must fail. The optional
`--commit-crash` needs a linker with test hooks. It interrupts publication
of the second binary after updating the first. The harness checks both
binaries at each boundary, including the interrupted and recovered images.

## Validate a Cargo workspace rebuild

This command reuses [the benchmark fixture](bench-cargo-workspace.py)
with Clang, Cargo's test profile, debug information and incremental Rust
compilation. Each Bald invocation requests a full link. The default run
uses two targets. Use 16 to match the benchmark's default scale.

```sh
python3 scripts/verify-validator-cargo-workspace.py --linker "$ld" \
    --snapshot "$snapshot" --validator "$validator" --targets 16 --jobs 2 \
    --json /tmp/cargo-workspace.json
```

The harness checks a clean build, two edits to target zero and two edits
to the shared library. Every target must print the current result. Local
edits must leave the other binaries unchanged. Each rebuilt artifact must
match a sealed final link and pass replay. The same inputs paired with the
previous executable must give a contradiction after re-pinning. With 16
targets this checks 50 links and 34 stale outputs. Temporary snapshots
are removed after each stage. The JSON report records the verdicts and
digests, without retaining input files.

## Capture ripgrep in dev and release profiles

Use the published `ripgrep-14.1.1.crate` archive and the locked Linux
dependencies from crates.io. The script checks the archive against the
[benchmark checksum](prepare-linux-cross.py) before extraction. It
keeps ripgrep's Cargo profiles, debug settings and default features,
and checks a Unicode match and a no-match exit in each binary. After a
verified replay, it tests two separately pinned changes to the object
defining `main`. One changes an instruction byte. The other changes the
PC-relative addend for the Rust entry point. The original executable
and build ID stay intact. Both stale input pairs must contradict the
corresponding code or relocation check.

With an empty Cargo cache, prepare the dependencies once in a scratch
directory. The capture itself runs offline.

```sh
work=$(mktemp -d)
crate="$work/ripgrep-14.1.1.crate"
curl -fLsS https://static.crates.io/crates/ripgrep/ripgrep-14.1.1.crate -o "$crate"
echo "f77b8032dc584527975f34aa5a897d0ef5a785573fda778771a614ff9da501d9  $crate" | sha256sum -c - &&
    tar -xf "$crate" -C "$work" &&
    cargo fetch --locked --target x86_64-unknown-linux-gnu \
        --manifest-path "$work/ripgrep-14.1.1/Cargo.toml"
```

```sh
python3 scripts/capture-validator-cargo.py --package ripgrep --ripgrep-crate "$crate" \
    --linker "$ld" --snapshot "$snapshot" --validator "$validator" --runs 0 \
    --destination "$work/dev" --json "$work/dev.json"
python3 scripts/capture-validator-cargo.py --package ripgrep --ripgrep-crate "$crate" --release \
    --linker "$ld" --snapshot "$snapshot" --validator "$validator" --runs 0 \
    --destination "$work/release" --json "$work/release.json"
```

### Verify every native link across ripgrep edits

Use the same pinned archive, Cargo cache and tools as above. The [campaign](verify-validator-ripgrep.py)
runs trusted code in a temporary source tree. It uses Cargo's path override
for a private copy of the locked `grep-cli` crate. The dev run sets
`CARGO_INCREMENTAL=1` so Cargo uses incremental code generation even in CI.
This keeps unrelated codegen units stable across dependency edits.
The ordinary release run keeps incremental compilation off. Allow several
GiB of temporary space. Add `--output-dir /dev/shm` if the default directory
uses OverlayFS and the host has executable tmpfs.

```sh
tools=(--linker "$ld" --snapshot "$snapshot" --validator "$validator" --ripgrep-crate "$crate")
python3 scripts/verify-validator-ripgrep.py "${tools[@]}" --json "$work/rg-dev.json"
python3 scripts/verify-validator-ripgrep.py "${tools[@]}" --release --json "$work/rg-release.json"
```

Each profile starts with six build scripts and `rg`. A no-op must invoke
no linker. The campaign edits a missing-pattern diagnostic, changes
`grep-cli` to interpret `1K` as 1,000 bytes, then restores those edits in
reverse order and repeats the unchanged build. Only `rg` should relink on
each edit. Dependency changes must also rebuild the `grep_cli` and `grep`
archives. Each reversal must reproduce the corresponding Cargo image.

The separate incremental history uses the same captured inputs. The harness
removes the changing compiler session suffix from dev codegen unit filenames,
checks that the names remain distinct, and verifies every input digest and
lookup in order. Dev edits require a patch or replacement. Release can fall
back to a full link with a recorded reason. When available, the
`replacement` field also gives the first specific decision and reason.
For example, all four release edits in the Linux trial changed 15 inputs
and exceeded the 1 MiB inspection limit. The fallback links still receive
the full validator and stale-image checks. A restored incremental image can
have a different layout from the cold image. Each unchanged restart must
preserve its immediate predecessor byte for byte.

Both histories check a Unicode match, a miss, the CLI diagnostic and directory
searches of 1,000, 1,010 and 1,025 byte files. The middle file must disappear
only during the dependency edit. Replays must reject stale executables, a
separately substituted previous `grep_cli` archive and individual entry
instruction and pointer mutations. Non-allocated DWARF remains excluded.

## Check removal of a live weak alias

```sh
python3 scripts/verify-validator-archive-alias.py --linker "$ld" --validator "$validator"
```

This companion to [the static GC cycle](verify-static-gc-cycle.py) exercises
`ordered_archive(live_loser=True)` with both GNU and LLD drivers. An edit
pulls in `weak.a` by calling `weak`, then jumps to `pick`. The strong alias
wins even while both bodies are live. The next edit removes both references.
The unchanged `_start` still calls `strong` directly.

In the original case, `entry.o` has no emitted local symbol. The reachability
record uses a shared unknown-owner sentinel, so the incremental planner
cannot use that owner to prove that `_start` keeps `strong` alive. A separate
check detects the surviving use and forces a full link. The companion
requires this specific guarded fallback. The original cycle retains its
stricter replacement assertion, which still fails on this case.

The second history adds only `.file "entry.s"` to identify the entry
object. Both edits then require replacement. The companion compares each
image to a fresh BFD link, executes both and checks the published ELF with
the Rust validator using saved inputs and preceding images. A jump to the
losing definition must fail. After replacement, changing the retired archive
marker byte in `.bald.rodata` must also fail.

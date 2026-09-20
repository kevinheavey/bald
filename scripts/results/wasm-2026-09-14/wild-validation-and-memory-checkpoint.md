# Wild comparison: validation and memory checkpoint

This is an intermediate checkpoint, not completion of the all-workloads goal.
The latest completed optimized screen, source `4434cbb3`, leads Wild on **41/54**
comparable rows and LLD on **56/56**. Thirteen Wild gaps remain. Later close wins
have not received the required 16-sample confirmation.

The preceding [layout checkpoint](wild-layout-and-validation.md) led Wild on
36/54 rows. The input captures, runtime contracts, pinned comparators, and runner
remain unchanged. Wild is source `bfc64fd6da2812351e9b4047613cb2dbadcfa936`, invoked
with `-flavor wasm --no-fork` and `WILD_EXPERIMENTAL_PLATFORMS=1`. LLD is the pinned
Emsdk LLVM 22 binary. Reld source `92436c0a983b0828de445ddc86945cf35c90831f` rejects
the Wasm flavor, so it has no comparable timing result.

## Measurement and validation

All primary and ordinary screens use eight elapsed/instruction samples and two
RSS samples, CPUs 24–31, and the performance governor with restoration. Builds,
training, correctness suites, profiling, and record compression are kept outside
acceptance timing. The instruction guard is 3% against the before binary recorded
in each manifest. Bald output hashes must match; cross-linker checks use runtime
and section contracts. The two unsupported Wild archive rows remain untimed.

PGO uses the existing fixed training corpus and retained unchanged function
profiles. Exact large acceptance fixtures, ripgrep, and pulldown remain held out.
No global PGO profile was promoted. The latest optimized binary SHA-256 is
`006507d558510dfa99e4ba90910f0cba17cfd4294aceb7a3c29c159f46213b11`.
Its before binary is source `9053eaeb`, SHA-256
`069a0f59d9996dbe125c25c80b41dde4195d5ef3dda881f6131ad18f10d5c39e`.
The latest primary screen improves 22/56 before timings and has maximum instruction
ratio 1.021496. The earlier binary remains a useful performance reference because
several one-worker rows regressed in elapsed time despite similar instructions.

The optimized source passed 185 integration tests (nine skipped), 46 wasm32 GC
checks, 46 memory64 GC checks, and 2,694 malformed-input comparisons with zero
failures. Unit tests include full-validator differential tests and malformed
relocation, alias, lifetime, and archive-selection checks.

## Changes and rejected experiments

Committed changes include common-operator dispatch, caller participation in
automatically sized one-shot pools, compact validation descriptors, sharded
archive provider names, bounded integer-body validation, compact relocation
records, and process-local huge-page advice. Specialized relocation builders
removed instruction regressions introduced by the initial compact-array parser.

Source `314a6c15` reuses archive provider name IDs for ordinary definition selection
and retains the existing conflict/diagnostic fallback. Source `9eb5f4e9` reuses
already started workers for final validation. Source `4434cbb3` validates ordinary
stripped DWARF relocation lists without storing them; unsupported, unordered,
and repeated-target lists retain the full decoder. The optimized ripgrep row
improves 55.955 → 53.394 ms with one worker and 38.735 → 36.432 ms with eight,
while reducing peak RSS by roughly 9–10 MiB.

The initial memory PGO build failed the instruction guard (maximum 1.075972).
The first specialized parser narrowly failed it (1.031170); preserving encoded
offset widths repaired that checkpoint (1.029203). The initial parallel-GC PGO
build also failed (1.031262) and was removed. Broader heap-page advice and
byte-balanced code-emission batches were rejected for lack of elapsed-time gain.
Their records remain in the archive.

After the optimized checkpoint, `96e22292` materializes large static reachability
lists after marking, and `49132a17` bounds parallel GC tasks by worker capacity.
Both passed their ordinary screens, output hashes, instruction guards, and full
correctness suites (70 and 71 unit tests respectively). They have not yet received
an optimized full-matrix comparison at this checkpoint. Bitmap reuse is the next
uncommitted experiment and is not an accepted result in this report.

## Remaining gaps in the latest optimized primary screen

Times are median milliseconds. Thread count 0 denotes automatic selection.

| Workload | Threads | Bald | Wild |
| --- | ---: | ---: | ---: |
| large-code-below | 8 | 24.667 | 22.987 |
| large-code-above | 8 | 30.226 | 29.334 |
| large-code-archive-tail | 8 | 39.260 | 28.974 |
| dense | 8 | 11.185 | 10.301 |
| debug-stripped | 8 | 11.546 | 11.215 |
| rust-pulldown-cmark | 8 | 12.697 | 10.311 |
| rust-ripgrep | 1 | 53.394 | 47.940 |
| rust-ripgrep | 8 | 36.432 | 26.231 |
| large-code-above | 0 | 31.926 | 30.514 |
| large-code-archive-tail | 2 | 49.161 | 44.136 |
| large-code-archive-tail | 0 | 41.379 | 30.596 |
| rust-ripgrep | 2 | 44.846 | 38.898 |
| rust-ripgrep | 0 | 35.952 | 27.123 |

## Frozen evidence

[Measurement archive](https://github.com/kevinheavey/bald/blob/715e18aaa8ceda45b9c44fb422f972f864b3ed17/scripts/results/wasm-2026-09-14/wild-validation-and-memory-checkpoint-records.tar.gz):
34,188,177 bytes, SHA-256
`772d7e2193068d883ec8294cd6df1c757b07db32e68b4a00e57723927a132e55`.
[Archive audit](wild-validation-and-memory-checkpoint-audit.json) verifies 82
measurement records containing 1,032 measured rows, including repeated and
rejected experiments; this is not a count of distinct workloads.

The archive contains manifests, commands, sample/counter arrays, output hashes,
source commits/patches, correctness logs, retained experiment profiles, and the
collection script. It excludes executables, compiler build trees, raw stacks,
raw profiles, and duplicate input binaries. Benchmark inputs remain in the
September 13 input archives referenced by the preceding report. Failed instruction
guards are explicitly listed in the audit and are not accepted checkpoints.

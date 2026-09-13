# WebAssembly competitive matrix, 2026-09-13

The checked-core metadata-tail candidate at `85b06ae3` leads the fastest
measured reference in 41 of 42 initial screening conditions. The remaining
eight-worker JSON64 screen loses; a 32-pair repeat leads by median but remains
inconsistent. This is broad measured progress, **not** a robust universal
leadership claim. Caller-participation experiments are separate from this baseline.

## Build and measurement contract

AMD EPYC 9454P (48 physical cores/96 logical CPUs); Linux; affinity CPUs24–31
for LTO and worker sweeps, CPUs24–25 for native and Wild. Explicit budgets match
across linkers. Default rows remove both thread flags and RAYON_NUM_THREADS;
they do not imply eight workers (Bald retains workload-based automatic sizing).
CPUs24–31 span two L3 domains; topology may contribute to wide-row variation,
but this campaign does not establish causation.

Bald uses the standalone `tail-pgo-package/bin/bald-wasm`, fresh held-out Rust
PGO, host ThinLTO/IR-PGO LLVM22, and the pristine LLVM sources recorded in
[the candidate report](checked-core-metadata-tail.md). WASI uses the same Rust
binaries with its producer-matched `wasi-tail-pgo-package` backend. The default
repository-wide profile is unchanged; these results require the documented
experimental package/profile. Unified-CLI functionality is checked separately,
not a measured latency claim here.

`lld` is producer SDK22 (WASI SDK33 where appropriate); `lld-rpmalloc` is that
same binary with rpmalloc preloaded; `lld23` is the September 10 LLVM23 development
snapshot, not a final LLVM23 release. Native rows compare stock SDK and LLVM23;
LTO rows additionally include allocator-tuned SDK. Full-LTO partitions remain
one for all arms. Wild includes current HEAD and release0.10.0, with `--no-fork`
so timing includes actual linking.

Measurements use the existing whole-process helper: fresh output each run,
alternating paired order, separate elapsed/instruction samples and RSS samples.
Warm/thread screens use eight pairs per metric; native/Wild six; fresh/cold LTO
three (WASI warm five). Two warmups and two RSS samples normally; thread screen
one RSS, C++ cold one preflight warmup. These are screens, not 128-block campaigns.
Raw commands, all samples and output hashes are retained in the companion archive.

Runtime oracles and requested exports pass across references. Prior/current Bald
outputs are byte-identical. SDK/tuned-SDK outputs match. Warm cache bytes/mtimes,
and captured input/archive hashes are checked. Cold arms have separate caches;
fresh LTO has no persistent cache. Conditional-export-corrected baselines are
used: earlier missing-fflush results are not acceptance evidence. WASI passes
both Node and Wasmtime. Memory is not uniformly best: JSON ThinLTO uses roughly
218–220MiB versus stock SDK's 200–202MiB (tuned SDK is similar to Bald).

## Initial screens

Speedup is fastest-reference median divided by Bald median. This reports
every screen row, including the loss; it does not select the best repeat.

| Group | Condition | Bald ms | Fastest reference | Reference ms | Speedup |
| --- | --- | ---: | --- | ---: | ---: |
| Warm | emscripten-cpp-thin | 43.455 | lld-rpmalloc | 46.359 | 1.067× |
| Warm | emscripten-lua-64-thin | 32.757 | lld-rpmalloc | 34.009 | 1.038× |
| Warm | emscripten-zlib-64-thin | 18.996 | lld-rpmalloc | 24.987 | 1.315× |
| Warm | emscripten-json-32-thin | 50.712 | lld | 53.938 | 1.064× |
| Warm | emscripten-json-64-thin | 51.243 | lld-rpmalloc | 54.783 | 1.069× |
| Warm | emscripten-sqlite-32-thin | 33.830 | lld-rpmalloc | 37.007 | 1.094× |
| Workers | emscripten-cpp-thin 2 | 44.621 | lld-rpmalloc | 48.418 | 1.085× |
| Workers | emscripten-cpp-thin 8 | 43.655 | lld-rpmalloc | 48.172 | 1.103× |
| Workers | emscripten-cpp-thin default | 41.819 | lld | 49.135 | 1.175× |
| Workers | emscripten-json-32-thin 2 | 54.676 | lld-rpmalloc | 55.265 | 1.011× |
| Workers | emscripten-json-32-thin 8 | 57.873 | lld-rpmalloc | 63.850 | 1.103× |
| Workers | emscripten-json-32-thin default | 51.120 | lld-rpmalloc | 56.544 | 1.106× |
| Workers | emscripten-json-64-thin 2 | 54.017 | lld-rpmalloc | 56.086 | 1.038× |
| Workers | emscripten-json-64-thin 8 | 57.150 | lld-rpmalloc | 54.814 | 0.959× |
| Workers | emscripten-json-64-thin default | 51.313 | lld-rpmalloc | 56.931 | 1.109× |
| Native/partial | emscripten-json-32-native | 25.337 | lld | 52.654 | 2.078× |
| Native/partial | emscripten-json-64-native | 25.677 | lld | 49.201 | 1.916× |
| Native/partial | emscripten-lua-32-native | 12.627 | lld | 41.403 | 3.279× |
| Native/partial | emscripten-lua-64-native | 13.045 | lld | 42.957 | 3.293× |
| Native/partial | emscripten-zlib-32-native | 8.119 | lld | 37.897 | 4.668× |
| Native/partial | emscripten-zlib-64-native | 8.292 | lld | 39.714 | 4.789× |
| Native/partial | wasi-lua-32-native | 10.895 | lld23 | 29.540 | 2.711× |
| Native/partial | wasi-zlib-32-native | 5.617 | lld23 | 25.928 | 4.616× |
| Native/partial | partial-final-emscripten-lua-32-native | 4.974 | lld | 7.950 | 1.599× |
| Native/partial | partial-final-emscripten-zlib-64-native | 2.535 | lld | 5.849 | 2.307× |
| Native/partial | rust-pulldown-cmark-native | 18.147 | lld | 32.413 | 1.786× |
| Fresh Ems | emscripten-lua-64-full 4 | 1975.791 | lld-rpmalloc | 2213.582 | 1.120× |
| Fresh Ems | emscripten-lua-64-thin 4 | 803.469 | lld-rpmalloc | 950.116 | 1.183× |
| Fresh Ems | emscripten-zlib-64-full 4 | 376.254 | lld-rpmalloc | 615.571 | 1.636× |
| Fresh Ems | emscripten-zlib-64-thin 4 | 160.991 | lld | 269.975 | 1.677× |
| Fresh Ems | emscripten-json-32-full 4 | 1955.216 | lld-rpmalloc | 2306.762 | 1.180× |
| Fresh Ems | emscripten-json-32-thin 4 | 1180.273 | lld-rpmalloc | 1249.656 | 1.059× |
| Fresh Ems | emscripten-json-64-full 4 | 1958.430 | lld-rpmalloc | 2310.778 | 1.180× |
| Fresh Ems | emscripten-json-64-thin 4 | 1186.238 | lld-rpmalloc | 1276.296 | 1.076× |
| Fresh Ems | emscripten-sqlite-32-native 4 | 19.280 | lld-rpmalloc | 43.539 | 2.258× |
| Fresh Ems | emscripten-sqlite-32-full 4 | 5522.378 | lld-rpmalloc | 6174.358 | 1.118× |
| Fresh Ems | emscripten-sqlite-32-thin 4 | 6506.045 | lld-rpmalloc | 7015.324 | 1.078× |
| WASI | full fresh | 2542.317 | lld23 | 3055.393 | 1.202× |
| WASI | thin cold | 1473.965 | lld23 | 1919.653 | 1.302× |
| WASI | thin warm | 766.002 | lld23 | 1091.895 | 1.425× |
| C++ | C++ cold 4 | 651.628 | lld-rpmalloc | 731.210 | 1.122× |
| Wild subset | zlib | 4.853 | wild-head | 6.136 | 1.264× |

Screen wins: 41 / 42

## Focused follow-ups

Four earlier close rows received 32 pairs per metric, two warmups/RSS samples:
JSON32/2 workers: 53.721ms vs tuned55.661ms (26/32 paired wins);
JSON32/4: 51.200 vs52.668 (26/32);
JSON64/2: 53.750 vs55.881 (23/32);
SQLite32/4: 33.342 vs36.668 (26/32).
These are additional evidence, not substituted into the initial table.

The newly losing JSON64/8 row received its own 32-pair repeat:
Bald55.856ms, SDK57.053ms, tunedSDK61.888ms.
Paired wins are only19/32 against SDK and21/32 against tuned.
Both the losing screen and this noisy median lead remain open evidence;
a stronger scheduling result is needed to call the wide-worker condition settled.

## Wild's comparable subset

The no-debug, stack-first, unmerged-data WASI zlib case is
Bald4.853ms, SDK25.625ms, WildHEAD6.136ms, Wild0.10.0 6.831ms.
Wild0.10.0 rejects the HEAD spelling `--no-merge-data-segments`; the rejected
command is excluded from timing. Omit that spelling only for the release:
its [tagged layout implementation](https://github.com/wild-linker/wild/blob/0.10.0/libwild/src/wasm.rs#L1977)
and [writer](https://github.com/wild-linker/wild/blob/0.10.0/libwild/src/wasm_writer.rs#L241)
emit one output segment per selected input segment. Runtime/debug-policy
checks pass. GC and output sizes differ and are recorded; equal segment counts
are not required. Unsupported Wild/Zig workloads are compatibility gaps,
not timed wins, and this one shared subset is not broad Wild coverage.

## Artifacts

`competitive-tail-matrix-records.tar.gz` includes all nine measurement reports,
scratch orchestration helpers, raw logs, Wild release preflight/rejection records,
package manifests/fingerprints, and cross-state integrity audit. The candidate's
retained Rust profile, source key and training identity are already archived in
`checked-core-metadata-tail-records.tar.gz`. Scratch helpers reuse the existing
measurement/runtime implementation; no production benchmark framework is added.


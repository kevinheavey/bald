# WebAssembly competitive acceptance, 2026-09-13

All **42 tested conditions lead** against the references run for those conditions.
The added allocator-tuned native comparison also leads in all11 conditions.
This is a clean sweep of this documented, single-host optimized-package matrix,
not proof of universal/world-wide leadership or unmeasured object formats.

Follow-up: the [expanded Wild comparison](../wasm-2026-09-13/wild-coverage.md)
finds losses outside this matrix's single Wild/zlib workload. These historical
measurements stand, but they do not establish comprehensive leadership over Wild.

## What is accepted

Emscripten uses `guid-pgo-package`: the caller-participating Rust binary and the
optional LLVM GUID-reuse patch, both with fresh matched profiles.
WASI uses `wasi-caller-pgo-package`: the same Rust binary, its producer-matched
pristine WASI LLVM backend and the previously accepted matching host profile.
The GUID patch is deliberately Emscripten-only. Default/unprofiled builds and
the repository-wide PGO profile are not silently promoted by these results.

The earlier stock/LLVM23 native rows are reused because the current Rust
executable is byte-identical and native-object links do not load the changed
LLVM backend. A contemporaneous current-Bald-versus-tuned-SDK supplement checks
the current executable separately; do not mix its samples with older rows.
Fresh Emscripten comparisons rerun stock and tuned SDK (the closest references);
the earlier LLVM23 fresh results remain in
[the prior matrix](competitive-tail-matrix.md), not relabeled as a new run.
LLVM23 is rechecked for warm links, WASI and cold C++; native stock/LLVM23
evidence uses the identical executable as described above.

Hardware: AMD EPYC9454P,48 cores/96 threads; Linux; CPUs24–31 for LTO/worker/CLI
checks, CPUs24–25 for native and Wild. Explicit worker budgets match across
linkers. Default rows remove thread overrides and RAYON_NUM_THREADS, retaining
automatic sizing (they do not imply eight workers). No governor, application
optimization level, full-LTO partition count or validation requirement changes.
Files are warm; fresh/cold describes compilation/cache state, not a disk-cache purge.

`lld` is the matching producer SDK; `lld-rpmalloc` preloads rpmalloc into that
same binary. `lld23` is the September10 development snapshot, not a final
LLVM23 release. Wild uses both HEAD and release0.10.0 with `--no-fork`.
Its comparable no-debug/stack-first/unmerged-data contract and the release's
unsupported flag spelling are documented in the prior matrix. Different GC
and output layout are recorded, not mistaken for byte-equivalent linker output.
Unsupported workloads are compatibility gaps, not timed wins.

## Every primary condition

Speedup is reference median divided by Bald median, within the same screen.
Warm/worker screens use eight pairs per metric; native/Wild six. Fresh Ems
uses three pairs per metric, one warmup/RSS and the two closest reference arms
to avoid repeating long compilation unnecessarily. WASI uses three fresh/cold
pairs or five warm pairs, two warmups/RSS; C++ cold uses three pairs.
The11-case native allocator supplement uses three pairs and one warmup/RSS.
Instructions and elapsed time are separate paired measurements with alternating
order, fresh output each time and whole-process completion. All hardware
instruction counters run100% of their enabled time.

| Group | Condition | Bald ms | Fastest reference in screen | Reference ms | Speedup |
| --- | --- | ---: | --- | ---: | ---: |
| Warm | emscripten-cpp-thin | 38.976 | lld-rpmalloc | 45.790 | 1.175× |
| Warm | emscripten-lua-64-thin | 31.475 | lld-rpmalloc | 34.370 | 1.092× |
| Warm | emscripten-zlib-64-thin | 17.141 | lld-rpmalloc | 24.911 | 1.453× |
| Warm | emscripten-json-32-thin | 46.126 | lld-rpmalloc | 52.736 | 1.143× |
| Warm | emscripten-json-64-thin | 47.562 | lld-rpmalloc | 53.981 | 1.135× |
| Warm | emscripten-sqlite-32-thin | 31.692 | lld-rpmalloc | 36.309 | 1.146× |
| Workers | emscripten-cpp-thin 2 | 41.426 | lld-rpmalloc | 48.061 | 1.160× |
| Workers | emscripten-cpp-thin 8 | 41.465 | lld | 47.615 | 1.148× |
| Workers | emscripten-cpp-thin default | 41.305 | lld-rpmalloc | 50.066 | 1.212× |
| Workers | emscripten-json-32-thin 2 | 50.326 | lld-rpmalloc | 55.426 | 1.101× |
| Workers | emscripten-json-32-thin 8 | 51.194 | lld-rpmalloc | 55.256 | 1.079× |
| Workers | emscripten-json-32-thin default | 48.424 | lld-rpmalloc | 56.136 | 1.159× |
| Workers | emscripten-json-64-thin 2 | 50.841 | lld-rpmalloc | 55.842 | 1.098× |
| Workers | emscripten-json-64-thin 8 | 48.769 | lld-rpmalloc | 55.159 | 1.131× |
| Workers | emscripten-json-64-thin default | 48.160 | lld-rpmalloc | 56.794 | 1.179× |
| Native | emscripten-json-32-native | 24.768 | lld | 57.867 | 2.336× |
| Native | emscripten-json-64-native | 25.099 | lld | 58.698 | 2.339× |
| Native | emscripten-lua-32-native | 11.835 | lld | 41.294 | 3.489× |
| Native | emscripten-lua-64-native | 12.466 | lld | 42.831 | 3.436× |
| Native | emscripten-zlib-32-native | 7.574 | lld | 38.143 | 5.036× |
| Native | emscripten-zlib-64-native | 7.813 | lld | 39.635 | 5.073× |
| Native | wasi-lua-32-native | 10.351 | lld23 | 29.495 | 2.850× |
| Native | wasi-zlib-32-native | 5.409 | lld23 | 26.059 | 4.818× |
| Native | partial-final-emscripten-lua-32-native | 4.965 | lld | 7.935 | 1.598× |
| Native | partial-final-emscripten-zlib-64-native | 2.539 | lld | 5.889 | 2.320× |
| Native | rust-pulldown-cmark-native | 17.008 | lld | 32.145 | 1.890× |
| Fresh Ems | emscripten-lua-64-full 4 | 1973.761 | lld-rpmalloc | 2214.277 | 1.122× |
| Fresh Ems | emscripten-lua-64-thin 4 | 812.610 | lld-rpmalloc | 942.969 | 1.160× |
| Fresh Ems | emscripten-zlib-64-full 4 | 386.398 | lld-rpmalloc | 621.807 | 1.609× |
| Fresh Ems | emscripten-zlib-64-thin 4 | 170.725 | lld-rpmalloc | 259.219 | 1.518× |
| Fresh Ems | emscripten-json-32-full 4 | 1948.469 | lld-rpmalloc | 2306.809 | 1.184× |
| Fresh Ems | emscripten-json-32-thin 4 | 1188.127 | lld-rpmalloc | 1255.638 | 1.057× |
| Fresh Ems | emscripten-json-64-full 4 | 1974.709 | lld-rpmalloc | 2324.671 | 1.177× |
| Fresh Ems | emscripten-json-64-thin 4 | 1198.801 | lld-rpmalloc | 1276.752 | 1.065× |
| Fresh Ems | emscripten-sqlite-32-native 4 | 17.533 | lld-rpmalloc | 45.983 | 2.623× |
| Fresh Ems | emscripten-sqlite-32-full 4 | 5521.791 | lld-rpmalloc | 6153.118 | 1.114× |
| Fresh Ems | emscripten-sqlite-32-thin 4 | 6481.467 | lld-rpmalloc | 6977.269 | 1.076× |
| WASI | full fresh | 2538.104 | lld23 | 3056.034 | 1.204× |
| WASI | thin cold | 1472.319 | lld23 | 1930.872 | 1.311× |
| WASI | thin warm | 775.614 | lld23 | 1091.350 | 1.407× |
| C++ | C++ cold 4 | 645.725 | lld-rpmalloc | 731.807 | 1.133× |
| Wild subset | zlib | 4.582 | wild-head | 6.338 | 1.383× |

## Close-row confirmation and retained losses

Eight-worker JSON64 is now48.769ms versus tuned55.159ms in its primary screen.
The dedicated32-pair confirmation is49.771ms versus SDK56.089/tuned55.094ms:
30/32 and29/32 paired wins, with median paired ratios0.869 and0.897.
The earlier losing and noisy batches, including the insufficient per-module
hashing prototype, remain in [the GUID-reuse report](llvm-guid-reuse.md).
Adaptive CPU frequency materially affects these short links; slow samples
were not discarded. No routine128-block campaign was used.

## Additional checks and tradeoffs

The11 tuned-native rows all lead. Examples (current Bald versus tuned SDK):
JSON32 25.656/45.819ms; zlib64 8.130/37.524ms; WASI zlib5.553/25.338ms;
partial→final zlib2.482/6.644ms; Rust pulldown-cmark17.285/32.075ms.
Each output matches that linker's previously runtime/export-validated bytes,
and input hashes remain unchanged.

Eight paired standalone/unified CLI comparisons pass exact output/cache checks.
Most absolute differences are small; the smallest partial link is2.567 versus
2.829ms. The initial zlib batch is unusually slow in both arms
(25.343/23.250ms), so it is retained and followed by a contemporaneous
four-arm check: standalone16.479ms, unified17.251ms, SDK24.448ms,
tunedSDK24.553ms. Neither entry point is substituted for the other in primary
latency results.

A same-Rust, pristine-versus-new-LLVM fresh-link A/B uses three pairs per metric,
one warmup/RSS, no persistent cache and exact output bytes:

| Fresh case | Before ms | Current ms |
| --- | ---: | ---: |
| zlib64 full | 375.348 | 374.658 |
| zlib64 thin | 150.745 | 152.420 |
| JSON32 thin | 1178.968 | 1183.743 |
| C++ thin | 618.881 | 604.348 |

The small +1.1% and +0.4% medians remain visible; this is not a claim of zero
before/after regressions. Competitive leads remain. Memory is not universally
lowest either: for example C++ cold is about152MiB versus stock SDK138MiB,
though below tuned SDK170MiB. Latency leadership does not imply an RSS sweep.

177 integration tests pass (nine skips), plus39 Wasm units,12 LLVM adapter units,
nine SDK source/identity tests, strict clippy, package relocation/strict-selection
checks and52 isolated links without host LLVM. Five additional legacy-worker
tests run separately instead of accepting their packaged-layout skips:
module-local aliases, internalization/empty modules, shared memory64/partial
output, mixed definition order and duplicate resolution. All pass. The new
IR-spelling/wrapping test additionally checks both reference and candidate across
wasm32/64 full/ThinLTO and cold/warm caches.

Runtime and requested exports pass for primary application comparisons;
before/after Bald outputs match exactly, including corrected conditional exports.
SDK and allocator-tuned SDK outputs match. Warm cache hashes/mtimes and
input/archive hashes remain unchanged. A final audit independently confirms
fresh-or-cold versus warm ThinLTO output hashes per linker across all six Ems
cases and WASI. WASI runtime checks pass in both Node and Wasmtime.

## Reproduction and artifacts

Code: caller participation `5bb07644`; GUID reuse `6d7e0334`;
SDK checkout-isolation fix `ad8252b6`.
The matched Rust source key/profile and LLVM patch/profile hashes are in the
[caller](caller-participation.md) and [GUID](llvm-guid-reuse.md) reports and their
archives. Build the documented optimized configuration; ordinary Cargo release
or an untuned SDK is not the artifact measured here.

Final packages on this host:

- `/tmp/bald-wasm-hostlto.CvvsHG/guid-pgo-package` (Emscripten).
- `/tmp/bald-wasm-hostlto.CvvsHG/wasi-caller-pgo-package` (WASI).

`competitive-guid-matrix-records.tar.gz` contains all primary and supplementary
raw samples/commands, runtime/export/cache checks, complete package fingerprints,
the independent cross-state audit, test logs and scratch replay helpers.
No new production benchmark framework is introduced.

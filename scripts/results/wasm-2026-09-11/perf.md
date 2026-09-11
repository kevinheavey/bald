# WebAssembly archive-resolution performance

Baseline: commit `eb250835`, preserved package
`target/dist/bald-wasm-emscripten-4.0.14-llvm22`.
Updated package: `target/dist/bald-wasm-emscripten-perf`.
Both use the same paired LLVM 22 backend and Emscripten 4.0.14 compiler.
The JSON reports record executable and package-manifest hashes, CPU, kernel,
exact linker arguments, every sample, output sizes, and runtime verification.

## Change

Archive extraction previously rebuilt COMDAT selection, native definitions,
signature variants, and undefined symbols after every extracted member.
The native C++ profile spent approximately half its cycles hashing names,
with additional symbol-table allocation costs.

Extraction now accumulates COMDAT selection and native symbol presence only
for newly appended objects. It still chooses the earliest eligible archive
member, and performs full definition/signature validation at archive closure
and before LTO code generation. Retiring generated LTO objects clears the cache
and reselects COMDATs so native definitions can become eligible again.
Existing archive parsing, full symbol resolution, and LLVM code generation
remain shared with the existing implementation.

## Measurement method

The machine was quiet; builds and regression tests completed before the
recorded benchmark series. Runs were sequential: native before/after, then
full LTO before/after, then ThinLTO before/after. Each fixture uses five
alternating bald/LLD instruction samples, followed by five separately timed,
uninstrumented alternating samples. Both linkers are warmed up first.
Wall time includes process startup and worker children. Compiler execution,
Binaryen, and Node are excluded. Outputs are deleted before every sample;
input files are warm and there is no persistent ThinLTO cache.

Both tools receive the same SDK inputs and arguments within each comparison.
Both resulting programs are postprocessed by Emscripten and executed in Node.
LTO runs verify selection of the packaged backend. Bald's Rayon pool and ThinLTO job limits remain two
(`RAYON_NUM_THREADS=2`, `--thinlto-jobs=2`). Neither linker receives a general
`--threads` override in the SDK runs: LLD retains its default general thread
count. Thus the LLD timings describe these SDK invocations, not equally sized
thread pools. Other SDK steps are configured for two workers.
These are small SDK integration fixtures, not a representative large-application
benchmark or a measurement of total compilation time.

To repeat one SDK comparison (omit `--lto` for native):

```sh
RAYON_NUM_THREADS=2 python3 scripts/test-wasm-emscripten.py \
  --sdk /tmp/bald-wasm-emsdk \
  --linker target/dist/bald-wasm-emscripten-perf/bin/bald-wasm \
  --lto thin --instructions /tmp/wasm-thin-perf.json --samples 5
```

Use `--case cpp --linker-threads 2` for the controlled native C++ thread check.

## Results

Times are medians in milliseconds. Instruction reductions compare bald before/after.

### Native

| Fixture | Before ms | After ms | LLD ms (after run) | Instruction reduction |
| --- | ---: | ---: | ---: | ---: |
| c | 22.8 | 19.9 | 49.2 | 1.187× |
| em_js | 20.1 | 19.6 | 48.9 | 1.117× |
| cpp | 229.2 | 52.6 | 58.7 | 6.834× |
| archive | 20.6 | 20.1 | 51.0 | 1.119× |
| exceptions | 239.7 | 64.9 | 55.2 | 4.801× |
| memory64_c | 23.1 | 20.6 | 50.1 | 1.197× |
| pthread_tls | 34.3 | 24.4 | 53.1 | 1.605× |
| cpp_memory64 | 228.5 | 53.7 | 58.6 | 6.802× |
| archive_memory64 | 20.2 | 20.3 | 52.5 | 1.118× |
| exceptions_memory64 | 234.4 | 65.3 | 66.3 | 4.770× |
| pthread_tls_memory64 | 35.5 | 24.4 | 54.1 | 1.611× |

Raw samples: [before](perf-native-before.json), [after](perf-native-after.json).

### Full

| Fixture | Before ms | After ms | LLD ms (after run) | Instruction reduction |
| --- | ---: | ---: | ---: | ---: |
| c | 709.9 | 703.3 | 295.8 | 1.000× |
| em_js | 709.6 | 704.5 | 299.2 | 1.001× |
| cpp | 2098.3 | 2097.9 | 1261.7 | 1.004× |
| archive | 707.1 | 706.8 | 297.9 | 1.000× |
| exceptions | 2251.0 | 2226.9 | 1346.7 | 1.003× |
| memory64_c | 712.2 | 713.1 | 304.4 | 1.000× |
| pthread_tls | 876.8 | 877.0 | 413.8 | 1.001× |
| cpp_memory64 | 2122.2 | 2104.7 | 1261.1 | 1.003× |
| archive_memory64 | 714.0 | 712.3 | 303.6 | 1.000× |
| exceptions_memory64 | 2265.7 | 2252.4 | 1359.2 | 1.003× |
| pthread_tls_memory64 | 889.0 | 885.7 | 415.9 | 1.002× |

Raw samples: [before](perf-full-before.json), [after](perf-full-after.json).

### Thin

| Fixture | Before ms | After ms | LLD ms (after run) | Instruction reduction |
| --- | ---: | ---: | ---: | ---: |
| c | 723.4 | 720.1 | 266.0 | 1.001× |
| em_js | 718.3 | 718.5 | 264.6 | 1.001× |
| cpp | 1776.4 | 1765.6 | 921.0 | 1.003× |
| archive | 708.1 | 719.8 | 264.4 | 1.001× |
| exceptions | 1896.0 | 1887.0 | 994.3 | 1.003× |
| memory64_c | 721.4 | 729.3 | 267.7 | 1.000× |
| pthread_tls | 846.5 | 840.7 | 351.4 | 1.001× |
| cpp_memory64 | 1788.4 | 1778.2 | 924.2 | 1.003× |
| archive_memory64 | 726.0 | 719.4 | 262.3 | 1.000× |
| exceptions_memory64 | 1904.6 | 1892.7 | 997.3 | 1.003× |
| pthread_tls_memory64 | 848.8 | 847.0 | 349.4 | 1.002× |

Raw samples: [before](perf-thin-before.json), [after](perf-thin-after.json).

### Equal-thread native C++ check

With `--threads=2` supplied to both linkers and nine samples per metric,
bald falls from 214.1 ms to 50.1 ms (4.27× faster). LLD takes 52.4 ms in the
after run. Instructions fall from 2.033 billion to 297.5 million, compared
with LLD's 280.2 million. This supports near parity on this small C++ fixture,
not a general claim that bald is faster than LLD.

Raw samples: [before](perf-native-threads2-before.json),
[after](perf-native-threads2-after.json).

Full and ThinLTO instruction reductions are below 0.4%; their elapsed-time
differences are small and do not establish a meaningful LTO improvement.

## Validation

All 146 linker regression tests pass, including the new archived-COMDAT
coverage and existing archive encounter-order, weak/strong resolution,
signature-variant, wrap, and LTO tests. Nine Rust unit tests, clippy,
formatting, Python syntax checks, and whitespace checks pass. The archived-COMDAT,
archive encounter-order, and full/ThinLTO lazy-archive tests also pass through
the unified bald executable.

The SDK matrix covers 11 fixtures in native/full/ThinLTO modes, for both the
baseline and updated bald packages, with LLD runtime verification in each run.
All 33 updated cases pass, and all corresponding bald output sizes are unchanged.
All measured instruction counters report 100% running time.

## Remaining LTO profile

A separate full-LTO C++ vector/iostream reproduction, executed successfully in
Node, was sampled with `perf record -e cycles:u` after benchmarking.
There were no lost samples. Of sampled user cycles, 50.59% were in libLLVM
inside the worker, 30.70% in libLLVM inside bald's main process, 8.71% in libc
inside bald, 6.02% in libc inside the worker, and 2.14% in bald's executable.
These are sample proportions, not wall-time phase measurements.
[Profile summary](perf-full-profile.txt).

The main process's hot symbols include LLVM bitstream reading, allocation,
and metadata tracking. Source inspection shows that
`bald_llvm_lto::Session::metadata` creates a libLTO module to read its symbols;
lazy bitcode archive discovery calls it, and selected members are parsed again
when added. This makes reducing eager/repeated metadata parsing a concrete next
investigation. The samples do not establish how much of the remaining gap
against LLD that change would remove.

The worker still owns LLVM optimization/code generation, while bald owns archive
selection and final linking; this optimization does not change that division.

# Reuse each Wasm relocation's resolved target

Baseline: `000f99f9`, packaged as `target/dist/bald-wasm-borrowed-layout`.
New package: `target/dist/bald-wasm-relocation-target`.

Ordinary symbol relocations previously resolved the same input reference twice
while patching: once to retrieve its value, then again for validation and
adjustment. The patch loop now computes the optional target once and reuses it.
Type-index relocations still do not resolve a symbol. Early-handled dynamic
relocations retain their existing path. No persistent cache or allocation is
added; resolution policy, relocation arithmetic, and output order are unchanged.

Seven samples per instruction/time metric, CPUs 0 and 1, two linker threads,
warm inputs, fresh outputs. Retired user instructions and uninstrumented elapsed
time are measured separately. Builds/tests finished before measurement. SDK
timings exclude compilation, Binaryen, and Node.

| Input | Instructions before → after | Change | Median ms before → after |
| --- | ---: | ---: | ---: |
| sparse | 91,007,808 → 90,981,689 | -0.03% | 12.37 → 12.35 |
| dense | 182,084,722 → 177,795,167 | -2.36% | 20.92 → 20.59 |
| no_gc | 179,286,705 → 174,992,039 | -2.40% | 20.80 → 20.68 |
| dense_stripped | 169,295,044 → 164,994,954 | -2.54% | 19.70 → 19.43 |
| dense_compressed | 221,827,445 → 217,533,298 | -1.94% | 25.19 → 24.95 |
| SDK cpp | 236,110,650 → 233,490,441 | -1.11% | 31.99 → 31.59 |
| SDK exceptions | 342,513,167 → 338,877,975 | -1.06% | 43.64 → 43.68 |

Synthetic inputs contain four objects with 2,000 functions/data items each.
Sparse GC reaches nine functions per object; dense GC reaches all 2,000;
no_gc retains everything with the sparse entry. dense_stripped uses dense GC
with `--strip-all`; dense_compressed adds `--compress-relocations --emit-relocs`.
All five outputs are byte-identical before/after and execute with the expected
result in Node. Instruction counters ran 100% for all synthetic samples.

Dense fixtures improve about 2–2.5% in instructions; SDK cases improve about
1.1%. Sparse behavior is unchanged. Timing differences are small, including
an essentially unchanged SDK exceptions result, so these observations do not
establish a broad elapsed-time speedup. The adjacent JSON includes one separate
peak-RSS observation per synthetic binary/case, not a repeated memory benchmark.

Validation: nine Wasm unit tests; all 147 regressions; 33 SDK cases across native
objects, full LTO, and ThinLTO plus two signature checks; four unified-driver
type/table, debug, dynamic-import, and compressed-function-offset relocation
tests; clippy, formatting, Python compilation, and diff checks.

Reproduce synthetic measurements with:

```sh
taskset -c 0,1 python3 scripts/results/wasm-2026-09-11/relocation-target.py
```

SDK measurements use `scripts/test-wasm-emscripten.py --sdk /tmp/bald-wasm-emsdk`
with each package's `bin/bald-wasm`, `--samples 7 --case cpp --case exceptions
--linker-threads 2`, and `--instructions` pointing at the respective report,
under `taskset -c 0,1 env RAYON_NUM_THREADS=2`.
Raw samples and binary hashes are in adjacent `relocation-target*.json` files.

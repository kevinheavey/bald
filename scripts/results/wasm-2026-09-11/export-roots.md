# Index explicit Wasm exports and resolve only selected roots

Baseline: `de641b67`, packaged as `target/dist/bald-wasm-chunk-context`.
New package: `target/dist/bald-wasm-export-roots`.

Root selection previously resolved every eligible input symbol even when no
export or retention rule used the result. It now checks those rules first.
For object-level explicit exports, the linker previously searched the complete
symbol list for each function index. Objects with such exports now build one
function-index-to-first-symbol table, including imported function indices.
The table includes aliases skipped by the separate root scan, preserving the
previous first-match policy. Objects without explicit exports allocate no table.
Definition resolution, root queue order, and final output layout are unchanged.

Seven samples per instruction/time metric, CPUs 0 and 1, two linker threads,
warm inputs, fresh outputs. Retired user instructions and uninstrumented elapsed
time are measured separately. Builds/tests finished before measurement. SDK
timings exclude compilation, Binaryen, and Node.

| Input | Instructions before → after | Change | Median ms before → after |
| --- | ---: | ---: | ---: |
| exports_128_per_object | 16,009,500 → 15,440,095 | -3.56% | 2.72 → 2.69 |
| exports_512_per_object | 69,560,417 → 61,735,520 | -11.25% | 8.18 → 7.71 |
| exports_2048_per_object | 375,899,207 → 256,503,181 | -31.76% | 37.29 → 28.68 |
| SDK cpp | 233,394,882 → 231,509,542 | -0.81% | 31.71 → 31.41 |
| SDK exceptions | 338,645,528 → 336,448,803 | -0.65% | 43.82 → 43.47 |

Synthetic fixtures contain four objects, each defining 128, 512, or 2,048
functions with Clang's `export_name` attribute, plus data used by those functions.
An exported entry calls the final function in each object's chain. All three
outputs are byte-identical before/after and execute with the expected result in
Node. Instruction counters ran 100% for all synthetic samples.

At 2,048 explicit exports per object, elapsed time improves about 23% and
instructions about 32%. Smaller cases improve less; SDK instruction counts
improve 0.6–0.8%, with small timing differences. These are combined-change fixture
results, not a universal speedup or an isolated measurement of each change.
Adjacent JSON includes one separate peak-RSS observation per synthetic binary
and case, not a repeated memory benchmark. Temporary index storage scales with
function count only for objects that carry explicit exports.

Validation: nine Wasm unit tests; all 149 regressions; 33 SDK cases across native
objects, full LTO, and ThinLTO plus two signature checks; three unified-driver
explicit-alias, weak-export liveness, and debug-name tests; clippy, formatting,
Python compilation, and diff checks. The new explicit-export regression has two
aliases for one function: the first weak alias resolves to a strong definition
in another object, while the second names the original body. It checks both
runtime results and passes against baseline and new bald binaries.

Reproduce export-heavy measurements with:

```sh
taskset -c 0,1 python3 scripts/results/wasm-2026-09-11/export-roots.py
```

SDK measurements use `scripts/test-wasm-emscripten.py --sdk /tmp/bald-wasm-emsdk`
with each package's `bin/bald-wasm`, `--samples 7 --case cpp --case exceptions
--linker-threads 2`, and `--instructions` pointing at the respective report,
under `taskset -c 0,1 env RAYON_NUM_THREADS=2`.
Raw samples and binary hashes are in adjacent `export-roots*.json` files.

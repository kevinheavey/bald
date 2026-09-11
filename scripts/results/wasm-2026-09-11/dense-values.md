# Indexed WebAssembly symbol values

Baseline: `39fe8061`, packaged as `target/dist/bald-wasm-dense-live`.
New package: `target/dist/bald-wasm-dense-values`.

Final Wasm symbol values use the shared `RaggedTable` already used for Mach-O
symbol mappings and placements. The Wasm wrapper indexes stable object/symbol
coordinates directly, removing tuple hashing from value assignment, relocation
patching, exports, and retained relocation metadata. `Option<u64>` preserves the
distinction between missing values and zero (including undefined weak data).
The table is created after archive extraction, LTO, and synthetic input creation.
Relocation arithmetic and output ordering are unchanged.

Seven samples per instruction/time metric, CPUs 0 and 1, two linker threads,
warm inputs, fresh outputs. Retired user instructions and uninstrumented elapsed
time are measured separately. All counters ran 100%; no competing build/test
jobs ran during measurements. SDK timings exclude compilation, Binaryen, and Node.

| Input | Instructions before → after | Change | Median ms before → after |
| --- | ---: | ---: | ---: |
| sparse | 90,766,119 → 90,736,491 | -0.03% | 12.18 → 12.25 |
| dense | 438,458,481 → 423,144,328 | -3.49% | 37.05 → 35.27 |
| no_gc | 431,402,450 → 416,080,717 | -3.55% | 36.76 → 34.90 |
| SDK cpp | 260,448,487 → 257,037,478 | -1.31% | 33.32 → 33.01 |
| SDK exceptions | 393,939,702 → 386,901,195 | -1.79% | 46.82 → 46.44 |

Synthetic inputs contain four objects with 2,000 functions/data items each.
Sparse GC reaches nine functions per object; dense GC reaches all 2,000;
no_gc retains everything with the sparse entry. Outputs are byte-identical
before/after and execute with the expected result in Node. Dense and disabled-GC
fixtures link about 5% faster; sparse performance is unchanged. SDK instruction
reductions are modest, and sub-millisecond timing changes should not be treated
as a broad speedup claim.

Storage now reserves an `Option<u64>` for every input symbol, including dead
symbols, rather than allocating hash entries only for assigned values. On this
64-bit host that is 16 bytes per symbol plus row offsets. A separate single
`/usr/bin/time` peak-RSS observation for each synthetic fixture was:

- sparse: 13,772 → 13,776 KiB
- dense: 17,612 → 16,848 KiB
- no_gc: 17,616 → 17,616 KiB

These coarse memory observations show no material increase on these fixtures;
they do not establish memory behavior for arbitrarily large, mostly dead inputs.

Validation: nine Wasm unit tests; all 146 regressions; 33 SDK cases across native
objects, full LTO, and ThinLTO plus two signature checks; unified-driver weak
undefined, retained-relocation, and debug-relocation tests; clippy, formatting,
Python compilation, and diff checks.

Reproduce the synthetic measurements with:

```sh
taskset -c 0,1 python3 scripts/results/wasm-2026-09-11/dense-values.py
```

SDK measurements use `scripts/test-wasm-emscripten.py --sdk /tmp/bald-wasm-emsdk`
with each package's `bin/bald-wasm`, `--samples 7 --case cpp --case exceptions
--linker-threads 2`, and `--instructions` pointing at the respective report,
under `taskset -c 0,1 env RAYON_NUM_THREADS=2`.
Raw samples and binary hashes are in adjacent `dense-values*.json` files.

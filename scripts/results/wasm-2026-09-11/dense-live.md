# Shared dense liveness for WebAssembly

Baseline: `5687108e`, packaged as `target/dist/bald-wasm-interned-strings-final`.
New package: `target/dist/bald-wasm-dense-live`.

Wasm live code, data, and symbol sets now use the existing shared ragged table
storage instead of hashing object/item pairs. Mach-O and Wasm share the table's
mark-once operation. A `RaggedSet` records successful insertions for iteration;
Mach-O retains its existing storage footprint without recording positions.
Wasm still sorts functions, data, and symbols before assigning output layout.
Format-specific roots, relocation edges, and ELF's parallel atomic GC are unchanged.

Storage is one byte per possible position plus the recorded live positions and
row offsets. This trades allocation proportional only to live entries for cheap
dense membership; the sparse case below checks a mostly discarded input.

Seven samples per metric, CPUs 0 and 1, two linker threads, warm inputs, fresh
outputs. Instruction counts and uninstrumented elapsed time are measured
separately; all instruction counters ran 100%. Builds/tests finished before
measurement. SDK timings exclude compilation, Binaryen, and execution.

| Input | Instructions before → after | Change | Median ms before → after |
| --- | ---: | ---: | ---: |
| sparse | 90,852,183 → 90,768,895 | -0.09% | 12.04 → 12.06 |
| dense | 458,170,137 → 438,459,445 | -4.30% | 38.89 → 36.92 |
| no_gc | 462,506,196 → 431,408,034 | -6.72% | 39.35 → 36.74 |
| SDK cpp | 264,788,646 → 260,420,310 | -1.65% | 33.84 → 33.62 |
| SDK exceptions | 402,296,346 → 394,281,946 | -1.99% | 47.94 → 47.49 |

The synthetic fixture contains four objects, each with 2,000 functions and data
items. Sparse GC reaches nine functions per object; dense GC reaches all 2,000;
no_gc uses the sparse entry with collection disabled. All three outputs are
byte-identical before/after and execute with the expected result in Node.
Sparse timing is unchanged; dense and disabled-GC cases improve. SDK instruction
counts improve modestly; sub-millisecond timing differences are small relative
to sample variation. These are fixture results, not a general speedup claim.

Validation: 146 Wasm regressions; 33 Emscripten cases across native, full LTO,
and ThinLTO plus two signature checks; three unified-driver GC/COMDAT/reporting
tests; 16 shared-table/Mach-O/Wasm unit tests; clippy, formatting, and diff checks.
Mach-O's reachability unit tests run here; native macOS execution was unavailable.

Reproduce synthetic measurements with:

```sh
taskset -c 0,1 python3 scripts/results/wasm-2026-09-11/dense-live.py
```

SDK measurements use `scripts/test-wasm-emscripten.py --sdk /tmp/bald-wasm-emsdk`
with each package's `bin/bald-wasm`, `--samples 7 --case cpp --case exceptions
--linker-threads 2`, and `--instructions` pointing at the respective report,
under `taskset -c 0,1 env RAYON_NUM_THREADS=2`.
Raw samples and binary hashes are in the adjacent `dense-live*.json` reports.

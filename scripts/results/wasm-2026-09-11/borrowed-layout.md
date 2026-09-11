# Borrowed Wasm data-layout sort keys

Baseline: `7c99dbff`, packaged as `target/dist/bald-wasm-layout-index`.
New package: `target/dist/bald-wasm-borrowed-layout`.

The data-layout sort now borrows each section name instead of cloning a String
on every key evaluation. Names already live in the immutable input objects for
the entire sort. The key still orders TLS first, then non-BSS/BSS, section name,
object index, and data index. String and str lexicographic ordering is identical;
no new data structure or allocation is introduced.

Seven samples per instruction/time metric, CPUs 0 and 1, two linker threads,
warm inputs, fresh outputs. Retired user instructions and uninstrumented elapsed
time are measured separately. Builds/tests finished before measurement. SDK
timings exclude compilation, Binaryen, and Node.

| Input | Instructions before → after | Change | Median ms before → after |
| --- | ---: | ---: | ---: |
| sparse | 91,051,305 → 90,998,703 | -0.06% | 12.37 → 12.37 |
| dense | 219,919,975 → 182,095,535 | -17.20% | 23.13 → 20.89 |
| no_gc | 212,881,432 → 179,297,275 | -15.78% | 23.00 → 20.92 |
| dense_stripped | 207,131,054 → 169,289,551 | -18.27% | 21.85 → 19.52 |
| dense_compressed | 259,658,170 → 221,824,136 | -14.57% | 27.39 → 25.19 |
| SDK cpp | 237,817,166 → 236,083,017 | -0.73% | 31.82 → 31.76 |
| SDK exceptions | 347,160,093 → 342,486,721 | -1.35% | 44.23 → 43.78 |

Synthetic inputs contain four objects with 2,000 functions/data items each.
Sparse GC reaches nine functions per object; dense GC reaches all 2,000;
no_gc retains everything with the sparse entry. dense_stripped uses dense GC
with `--strip-all`; dense_compressed adds `--compress-relocations --emit-relocs`.
All five outputs are byte-identical before/after and execute with the expected
result in Node. Instruction counters ran 100% for all synthetic samples.

Data-heavy fixtures improve 8–11% in elapsed time and 15–18% in instructions.
Sparse behavior is unchanged. SDK instructions improve 0.7–1.3%, with small
timing changes. These are fixture results, not a universal speedup claim.
The adjacent JSON also includes one separate peak-RSS observation per synthetic
binary/case; it is not a repeated memory benchmark.

Validation: nine Wasm unit tests; all 147 regressions; 33 SDK cases across native
objects, full LTO, and ThinLTO plus two signature checks; three unified-driver
data/BSS merging, named-section-boundary, and memory64 shared-TLS tests; clippy,
formatting, Python compilation, and diff checks.

Reproduce synthetic measurements with:

```sh
taskset -c 0,1 python3 scripts/results/wasm-2026-09-11/borrowed-layout.py
```

SDK measurements use `scripts/test-wasm-emscripten.py --sdk /tmp/bald-wasm-emsdk`
with each package's `bin/bald-wasm`, `--samples 7 --case cpp --case exceptions
--linker-threads 2`, and `--instructions` pointing at the respective report,
under `taskset -c 0,1 env RAYON_NUM_THREADS=2`.
Raw samples and binary hashes are in adjacent `borrowed-layout*.json` files.

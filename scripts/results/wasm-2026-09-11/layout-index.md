# Shared indexed Wasm layout coordinates

Baseline: `32b64d83`, packaged as `target/dist/bald-wasm-function-index`.
New package: `target/dist/bald-wasm-layout-index`.

Wasm data addresses and function code locations now reuse the shared
`RaggedTable`, already used for Mach-O placement data and Wasm function IDs.
This removes object/item tuple hashing from layout assignment, data-relative
relocations, function-offset relocations, and retained relocation emission.
Optional entries preserve the distinction between missing coordinates and zero.
Compression still builds its replacement locations separately before replacing
the original table; relocation arithmetic and output order are unchanged.

Seven samples per instruction/time metric, CPUs 0 and 1, two linker threads,
warm inputs, fresh outputs. Retired user instructions and uninstrumented elapsed
time are measured separately. Builds/tests finished before measurement. SDK
timings exclude compilation, Binaryen, and Node.

| Input | Instructions before → after | Change | Median ms before → after |
| --- | ---: | ---: | ---: |
| sparse | 91,058,101 → 91,063,630 | +0.01% | 23.81 → 24.00 |
| dense | 235,717,277 → 219,923,283 | -6.70% | 24.76 → 23.21 |
| no_gc | 228,654,430 → 212,885,524 | -6.90% | 24.25 → 22.78 |
| dense_stripped | 222,920,864 → 207,117,265 | -7.09% | 23.39 → 21.95 |
| dense_compressed | 286,801,905 → 259,652,980 | -9.47% | 30.55 → 27.52 |
| SDK cpp | 239,465,101 → 237,826,459 | -0.68% | 32.42 → 31.89 |
| SDK exceptions | 350,364,356 → 347,108,204 | -0.93% | 44.43 → 44.36 |

Synthetic inputs contain four objects with 2,000 functions/data items each.
Sparse GC reaches nine functions per object; dense GC reaches all 2,000;
no_gc retains everything with the sparse entry. dense_stripped uses dense GC
with `--strip-all`; dense_compressed adds `--compress-relocations --emit-relocs`.
All five outputs are byte-identical before/after and execute with the expected
result in Node. Instruction counters ran 100% for all synthetic samples.

Dense cases improve about 6% in elapsed time and 7% in instructions; compressed
output with retained relocations improves about 10% in time and 9% in
instructions. SDK instructions improve 0.7–0.9%; timing changes there are small.
Sparse instructions are essentially unchanged, with about 0.2 ms higher median
time. Absolute sparse timings differ from earlier reports; compare paired
samples here rather than elapsed times across separate runs. These measurements
are fixture results, not a universal speedup claim.

The tables reserve one optional entry per possible input item instead of hash
entries only for live items, so mostly-dead inputs trade additional dense
storage for direct lookup. Separate single `/usr/bin/time` peak-RSS observations:

- sparse: 13,776 → 13,772 KiB
- dense: 16,852 → 16,080 KiB
- no_gc: 16,852 → 16,080 KiB
- dense_stripped: 16,848 → 15,308 KiB
- dense_compressed: 19,920 → 19,152 KiB

These coarse memory samples decrease on dense fixtures and are unchanged on the
sparse fixture; they do not bound memory for arbitrary input distributions.

Validation: nine Wasm unit tests; all 147 regressions; 33 SDK cases across native
objects, full LTO, and ThinLTO plus two signature checks; three unified-driver
compressed-function-offset, retained-relocation, and compressed-PIC tests;
clippy, formatting, Python compilation, and diff checks.

Reproduce synthetic measurements with:

```sh
taskset -c 0,1 python3 scripts/results/wasm-2026-09-11/layout-index.py
```

SDK measurements use `scripts/test-wasm-emscripten.py --sdk /tmp/bald-wasm-emsdk`
with each package's `bin/bald-wasm`, `--samples 7 --case cpp --case exceptions
--linker-threads 2`, and `--instructions` pointing at the respective report,
under `taskset -c 0,1 env RAYON_NUM_THREADS=2`.
Raw samples and binary hashes are in adjacent `layout-index*.json` files.

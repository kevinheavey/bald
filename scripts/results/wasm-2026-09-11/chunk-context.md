# Pass Wasm data-chunk identity into relocation patching

Baseline: `d8a32921`, packaged as `target/dist/bald-wasm-relocation-target`.
New package: `target/dist/bald-wasm-chunk-context`.

The patch caller already knows whether it is handling code, a custom section,
or a particular data chunk. It now supplies the optional data index directly.
Previously, every dynamic absolute data relocation searched the object's data
chunks by pointer identity to verify its context; every local-relative data
relocation searched again to find its containing chunk. Reusing the known index
removes these scans without additional allocation or caching. Code/custom calls
supply None; the existing outside-data errors remain. Relocation arithmetic and
output layout are unchanged.

Seven samples per instruction/time metric, CPUs 0 and 1, two linker threads,
warm inputs, fresh outputs. Retired user instructions and uninstrumented elapsed
time are measured separately. Builds/tests finished before measurement. SDK
timings exclude compilation, Binaryen, and Node.

| Input | Instructions before → after | Change | Median ms before → after |
| --- | ---: | ---: | ---: |
| shared_64_chunks_per_object | 13,033,864 → 12,111,899 | -7.07% | 2.30 → 2.22 |
| shared_512_chunks_per_object | 145,760,403 → 94,345,551 | -35.27% | 14.92 → 10.29 |
| shared_2048_chunks_per_object | 1,192,368,013 → 382,736,337 | -67.90% | 111.47 → 39.05 |
| SDK cpp | 233,500,520 → 233,387,386 | -0.05% | 31.72 → 31.64 |
| SDK exceptions | 338,879,742 → 338,599,964 | -0.08% | 43.78 → 43.73 |

Shared fixtures contain four PIC objects, each with 64, 512, or 2,048 pointer
arrays in separate data chunks, plus a static target integer. Every array has
16 pointers requiring dynamic data relocation. The link uses `--shared
--no-gc-sections`; hidden visibility avoids unrelated dynamic symbol imports.
Node instantiates each module at a nonzero memory base, applies data relocations,
and checks a result reading the first and last arrays in all four objects.
All three outputs are byte-identical before/after and return 336. Instruction
counters ran 100% for all synthetic samples.

At 2,048 pointer chunks per object, elapsed time improves about 65% (2.85x) and
instructions about 68%. The 512-chunk case improves about 31% in time; the small
case improves only a few percent. This is a targeted shared-data workload, not
a general linker speedup. Ordinary SDK controls are essentially unchanged.
Adjacent JSON includes one separate peak-RSS observation per synthetic binary
and case; it is not a repeated memory benchmark.

Validation: nine Wasm unit tests; all 148 regressions; 33 SDK cases across native
objects, full LTO, and ThinLTO plus two signature checks; three unified-driver
local-relative, non-PIC rejection, and memory64 shared-library tests; clippy,
formatting, Python compilation, and diff checks. The new local-relative test
uses two relocation offsets within a chunk whose output order differs from its
input order, with and without retained relocations. It passes with both baseline
and new bald binaries, and LLVM's reference linker.

Reproduce shared measurements with:

```sh
taskset -c 0,1 python3 scripts/results/wasm-2026-09-11/chunk-context.py
```

SDK measurements use `scripts/test-wasm-emscripten.py --sdk /tmp/bald-wasm-emsdk`
with each package's `bin/bald-wasm`, `--samples 7 --case cpp --case exceptions
--linker-threads 2`, and `--instructions` pointing at the respective report,
under `taskset -c 0,1 env RAYON_NUM_THREADS=2`.
Raw samples and binary hashes are in adjacent `chunk-context*.json` files.

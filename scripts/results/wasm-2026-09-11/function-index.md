# Shared function indexing and single-pass Wasm name emission

Baseline: `48e6c544`, packaged as `target/dist/bald-wasm-dense-values`.
New package: `target/dist/bald-wasm-function-index`.

Wasm function IDs now use the shared `RaggedTable` rather than a hash map keyed
by object/function coordinates. Output layout still follows the same sorted
live-function list. Name emission previously searched an object's full symbol
list once for every live function, causing quadratic symbol scanning in large
objects. It now visits symbols once and consults the indexed function table.
The first alias still supplies the fallback name, explicit debug names override
it, and functions absent from the live table contribute no names. BTreeMap
output ordering is unchanged; name insertion itself remains logarithmic.

Seven samples per instruction/time metric, CPUs 0 and 1, two linker threads,
warm inputs, fresh outputs. Retired user instructions and uninstrumented elapsed
time are measured separately. All counters ran 100%; builds/tests finished
before measurement. SDK timings exclude compilation, Binaryen, and Node.

| Input | Instructions before → after | Change | Median ms before → after |
| --- | ---: | ---: | ---: |
| sparse | 90,732,995 → 91,056,739 | +0.36% | 21.85 → 22.06 |
| dense | 423,138,353 → 235,720,416 | -44.29% | 35.14 → 24.89 |
| no_gc | 416,093,709 → 228,664,861 | -45.04% | 35.04 → 24.70 |
| dense_stripped | 226,897,044 → 222,922,864 | -1.75% | 23.95 → 23.30 |
| SDK cpp | 257,031,535 → 239,458,331 | -6.84% | 33.33 → 32.29 |
| SDK exceptions | 386,867,681 → 350,424,427 | -9.42% | 46.62 → 44.31 |

Synthetic inputs contain four objects with 2,000 functions/data items each.
Sparse GC reaches nine functions per object; dense GC reaches all 2,000;
no_gc retains everything with the sparse entry. dense_stripped uses dense GC
with `--strip-all`. All four outputs are byte-identical before/after and execute
with the expected result in Node.

Dense named fixtures improve about 29% in elapsed time and 44–45% in instructions.
The stripped control improves only about 2% in instructions, supporting repeated
name scans as the dominant cost removed here. SDK cases improve 6.8–9.4% in
instructions and 3–5% in elapsed time. These are fixture results, not universal
speedup claims. Sparse instructions increase 0.36%, with about 0.2 ms higher
median time: a full symbol pass can cost slightly more when almost nothing lives.
Its absolute timing differs from earlier reports; compare the paired samples
in this report rather than elapsed times across separate runs.

Function-ID storage is eight bytes per possible function on this host plus row
offsets, rather than hash entries only for live functions. Separate single
`/usr/bin/time` peak-RSS observations were:

- sparse: 13,776 → 13,776 KiB
- dense: 16,848 → 16,848 KiB
- no_gc: 17,612 → 16,848 KiB
- dense_stripped: 16,848 → 16,848 KiB

These coarse observations show no increase on these fixtures, not a general
memory bound for arbitrary input distributions.

Validation: nine Wasm unit tests; all 147 regressions; 33 SDK cases across native
objects, full LTO, and ThinLTO plus two signature checks; three unified-driver
name/retained-relocation/debug-relocation tests; clippy, formatting, Python
compilation, and diff checks. The new name regression reads the emitted name
subsection and checks alias precedence, debug override, and dead-function
omission. It passes against both the baseline and new binary.

Reproduce synthetic measurements with:

```sh
taskset -c 0,1 python3 scripts/results/wasm-2026-09-11/function-index.py
```

SDK measurements use `scripts/test-wasm-emscripten.py --sdk /tmp/bald-wasm-emsdk`
with each package's `bin/bald-wasm`, `--samples 7 --case cpp --case exceptions
--linker-threads 2`, and `--instructions` pointing at the respective report,
under `taskset -c 0,1 env RAYON_NUM_THREADS=2`.
Raw samples and binary hashes are in adjacent `function-index*.json` files.

# Parser speed follow-up

Subsequent [final-link optimizations](application-final-speed.md) reduce
string-lookup and segment-name allocation costs while preserving these outputs.

Measured 2026-09-12 with the parser changes on top of `68f8d3e7`, using
the production release profile. Direct links improve by 1.1–2.4% in elapsed
time and 1.7–4.2% in user-mode instructions across all eight applications.
Every same-policy partial and final output is byte-identical to the baseline,
preserving the [previous size savings](application-size.md), including JSON64's
27,500 raw bytes and 6,574 Brotli bytes. This pass introduces no further size
reduction.

The parser handles one-byte u32 encodings inline, reuses the last relocation's
validated chunk when possible, and checks already ordered relocation ranges
without allocating and sorting a separate range vector. Arbitrary relocation
order, overlap detection, body boundaries, and malformed LEB checks remain
covered by regression tests.

## Measurements

The [partial/final raw results](application-parser-speed.json) compare the old
binary with explicit data merging against the optimized binary with the smaller
default output. The [direct raw results](application-parser-direct-speed.json)
compare identical final-link arguments across those binaries. Both contain
all samples, commands, input/library hashes, binary hashes, and machine details.
The baseline binary hash matches the [previous speed report](application-link-speed.json).

Each case uses CPUs 24/25, two linker threads, three warmups, 51 timing samples,
nine separate instruction samples, and randomized A/B/A-control ordering.
Counters report 100% coverage. Measurements exclude compilation, driver startup,
Binaryen, compression and execution. Partial combined time sums the two stages;
it is not whole-build time. Integration checks ran concurrently on CPUs 26–28,
outside the benchmark affinity; shared host resources are still a source of noise.

Percent change versus baseline; negative means faster or fewer instructions:

| Application | Partial combined time | Partial combined instructions | Direct time | Direct instructions |
|---|---:|---:|---:|---:|
| Emscripten JSON32 | -1.13% | -0.65% | -2.38% | -1.75% |
| Emscripten JSON64 | -1.12% | -0.58% | -2.42% | -1.69% |
| Emscripten Lua32 | -0.36% | -1.08% | -1.34% | -3.39% |
| Emscripten Lua64 | -0.91% | -0.98% | -1.12% | -3.28% |
| Emscripten zlib32 | -0.09% | -2.20% | -1.48% | -4.23% |
| Emscripten zlib64 | +0.23% | -2.21% | -1.29% | -4.15% |
| WASI Lua32 | -0.62% | -0.28% | -1.41% | -2.98% |
| WASI zlib32 | -0.14% | -0.66% | -1.14% | -3.29% |

Combined instructions are now below the old merged-policy baseline in every
case. Combined timing no longer shows the previous consistent 0.9–2.5%
slowdown. Small timing changes should be treated as inconclusive: zlib64's
+0.23% is smaller than its A/A control difference of +0.86%. Maximum absolute
A/A combined differences are 0.86% time and 0.013% instructions; direct controls
differ by at most 0.17% time and 0.066% instructions.

This does not prove every stage is speed-neutral. Final links of the more
granular partial objects still take 0.36–4.45% longer for Lua/zlib and retire
2.33–3.98% more instructions; faster partial processing offsets that work in
the combined instruction totals. JSON final stages improve. There is no claim
about LTO, cold caches, other thread counts, or universal zero regression.

## Validation

- `cargo test -p bald-wasm --lib`: 26 passed, including exhaustive short-u32
  decoder/cursor comparisons, relocation chunk boundaries, reverse order,
  empty chunks, and a pairwise overlap oracle.
- `python3 scripts/test-bench-wasm-partial-size.py`: eight passed, including
  direct capture and rejection of changed same-policy bytes in both routes.
- `python3 scripts/test-wasm.py target/release/bald-wasm`: 164 tests,
  155 passed and nine LLVM-worker-dependent skips.
- `python3 scripts/test-wasm-malformed.py --linker target/release/bald-wasm
  --reference /usr/bin/wasm-ld-18 --directory /tmp/bald-wasm-parser-malformed-20260912`:
  2,694 cases, zero bald failures; reference observations are separate.
- Release build, crate formatting and diff checks pass.

## Reproduction

Keep a production baseline binary from `68f8d3e7`, then build the candidate
with `cargo build --release -p bald-wasm`. Reuse the acceptance directory
described in the size report and choose unused scratch directories:

```sh
taskset -c 24,25 python3 scripts/bench-wasm-partial-size.py \
  --applications /tmp/bald-wasm-size.IxeoAI/applications \
  --linker target/release/bald-wasm --before /path/to/bald-wasm-before \
  --directory /tmp/parser-partial-run --report /tmp/parser-partial.json \
  --samples 51 --counters 9
taskset -c 24,25 python3 scripts/bench-wasm-partial-size.py \
  --applications /tmp/bald-wasm-size.IxeoAI/applications \
  --linker target/release/bald-wasm --before /path/to/bald-wasm-before --direct \
  --directory /tmp/parser-direct-run --report /tmp/parser-direct.json \
  --samples 51 --counters 9
```

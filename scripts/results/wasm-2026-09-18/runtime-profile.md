# Wasm runtime profile — 2026-09-18

Measured commit `120751bf` on an AMD EPYC 9454P (48 cores / 96 logical CPUs),
Linux x86-64, rustc 1.97.1. Binary: `cargo build --release --locked -p bald-wasm`,
ThinLTO, one codegen unit, no PGO. This profiles the production Wasm engine via
its standalone executable, excluding the unified CLI's dispatch.

## Findings

`wasmparser` is a meaningful runtime cost, but these profiles do not identify
it as the dominant bottleneck across applications. Its own named symbols
account for approximately 8–20% of sampled user CPU cycles with automatic
threading. The complete validation path, including Bald's instruction-walking
code and calls into wasmparser, accounts for 17–30%. These percentages overlap;
they must not be added. They are CPU shares, not fractions of elapsed time.

| Captured application | Median link ms | Output MiB | wasmparser self CPU | Input parsing CPU | Validation CPU |
| --- | ---: | ---: | ---: | ---: | ---: |
| wasi-zlib | 7.61 | 0.09 | 19.7% | 16.7% | 30.2% |
| rust-pulldown-cmark | 17.39 | 0.46 | 15.5% | 24.8% | 21.9% |
| rust-ripgrep | 41.26 | 4.00 | 10.9% | 10.8% | 20.0% |
| app-emscripten-json-32-native | 22.44 | 0.97 | 7.7% | 13.2% | 17.2% |

Input parsing includes Bald's metadata and relocation decoding; it is not a
measurement of wasmparser alone. Input parsing and validation are disjoint
stack-attribution categories. The wasmparser self column cuts across both.

Other substantial costs:

- **C++ JSON:** names/metadata and demangling account for 43.3% of CPU. Demangler
  parsing and copying dominate several of the hottest individual functions.
- **Rust ripgrep:** reachability accounts for 26.3%, including `Graph::enqueue`
  and `chase`; validation accounts for 20.0%. Synchronization is also visible.
- **WASI zlib:** validation (30.2%) and resolution (23.8%) exceed input parsing
  (16.7%). Bald's `validate_operators` alone accounts for 15.5%.
- **Rust pulldown-cmark:** input parsing (24.8%) and validation (21.9%) both matter;
  relocation filtering/decoding, UTF-8 handling, and layout also consume CPU.

These observations support optimizing measured call sites and validation work,
not replacing wasmparser based on its compile time. Inlining obscures some
library work inside Bald-owned symbols, so the self percentages are symbol
attribution estimates, not a precise accounting of every instruction originally
written in wasmparser. No alternative parser was benchmarked, so this does not
establish whether wasmparser is faster or slower than another implementation.

## Measurement and limitations

Each case uses retained native object/archive inputs from the standard Wasm
benchmark manifest. Application compilation and LTO input generation are outside
the measurement. Sources/filesystem caches are warm; each link launches a fresh
process and creates a fresh output. There are three warmups and 31 uninstrumented
wall-clock samples per case/thread mode. Timings include process startup,
validation, output publication, and exit. All recorded outputs were checked for
stable hashes, and all manifest runtime checks passed. Inputs, search-path
libraries, the manifest, and executable are fingerprinted in the JSON report.

CPU profiles run separately, repeating each link for approximately three seconds
of uninstrumented-equivalent work. `perf` samples user cycles every 2,000,000
cycles, with 16 KiB DWARF stacks. The summaries weight samples by event period,
exclude the Python launcher, disable inline expansion, and demangle Rust symbols
with `llvm-cxxfilt`. Categories use function owners, not generic type arguments.
Raw perf/decode logs reported no lost samples or errors. Some stacks can still
be incomplete, and sampling/profiling overhead changes scheduling; treat shares
as approximate. Automatic-mode profiles contain 1,224–7,532 samples.

One-thread controls are also retained in JSON. Their median links are 7.53 ms
(zlib), 19.43 ms (pulldown-cmark), 52.16 ms (ripgrep), and 29.84 ms (C++ JSON).
The modes were measured sequentially, not as a randomized paired experiment;
these are diagnostic controls, not precise threading speedup claims.

Single-run Chrome phase traces are retained with the raw artifacts. They group
input discovery with parsing and sometimes overlap names with validation. The
existing `link` trace also ends before final publication and any remaining
validation in the facade, so its total is not the whole-process wall time.
The CPU profiles, not subtraction of those traces, provide the validation shares.

## Reproduction

The manifest and captures are external retained artifacts, not vendored inputs.
On this host:

```sh
cargo build --release --locked -p bald-wasm
python3 scripts/profile-wasm-runtime.py \
  --manifest /tmp/bald-wasm-standard-suite/manifest.json \
  --binary target/release/bald-wasm \
  --directory /tmp/new-wasm-runtime-profile \
  --case wasi-zlib --case rust-pulldown-cmark --case rust-ripgrep \
  --case app-emscripten-json-32-native
```

The script refuses to reuse an output directory. Raw samples, per-run times,
commands, traces, logs, and output hashes are retained at
`/tmp/bald-runtime-profile-20260918`. The checked-in
[runtime-profile.json](runtime-profile.json) contains the compact results and
input fingerprints; large perf data and application binaries remain external.

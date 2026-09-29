# Core-module framing replacement

Baseline: d96be9f6 (production behavior from fb93af88). Candidate adds
bald-wasm-sections and routes lazy archive scans and shared-library framing
through it. The new crate has 155 physical src lines, reusing the existing
bald-wasm-binary reader. It replaces the general Parser/Payload path covered by
the earlier 1,380-line parser.rs review slice; this is a functionality comparison,
not a claim that 1,380 upstream lines have been deleted. Other consumers retain
wasmparser, including type-only validation's internal parser.

The new reader borrows section data and names, allocates nothing on successful
framing, checks lengths/counts/order and skips opaque bodies in one loop. It
accepts complete core modules only. Components are explicitly unsupported;
unknown section IDs below 128 remain bounded and subject to consumer policy.
Diagnostics retain input-file context but need not reproduce upstream wording.

## Isolated framing

Pinned to CPU 24, optimized Cargo bench profile. Four warmup pairs, then 31
alternating-order samples. Both methods consume the same bytes and produce the
same section checksum. The baseline is the *previous production archive path*,
including its optimized bulk body scan and Parser::skip_section, rather than an
artificially slow per-body baseline. No builds/tests ran during timing.
Raw sorted sample vectors are in [framing-bench.txt](framing-bench.txt).

| Fixture | Previous ns | Bald ns | Speedup |
| --- | ---: | ---: | ---: |
| Small object | 223.0 | 44.9 | 4.97x |
| 4,096 functions | 11,088.5 | 7,783.4 | 1.42x |
| 128 large bodies | 1,127.8 | 959.0 | 1.18x |
| 4 MiB data | 219.4 | 52.8 | 4.15x |

These measure framing, not decoding all data bytes or linking a whole program.
Reproduce with cargo bench -p bald-wasm-sections --bench framing, preferably
pinning the benchmark process on an otherwise idle host.

## Application final links

51 elapsed samples, 11 instruction-counter samples, three RSS samples, randomized
A/B/A control, warm filesystem and fresh output files. Compilation, tests and
runtime execution stayed outside measurement. Before/after binary and input
hashes, environment and raw samples are in [results.json](results.json).
All eight outputs are byte-identical to the baseline; all 18 application runtime
checks passed ([runtime-checks.json](runtime-checks.json)).

| Case | Candidate elapsed change | Repeated baseline elapsed change | Instructions change |
| --- | ---: | ---: | ---: |
| wasi-zlib-auto | -2.61% | -1.06% | -1.89% |
| wasi-zlib-1 | -2.10% | -0.60% | -1.99% |
| rust-pulldown-cmark-auto | +1.97% | -1.50% | -0.64% |
| rust-pulldown-cmark-1 | -3.18% | -3.03% | -0.68% |
| rust-ripgrep-auto | +0.10% | +0.89% | -0.15% |
| rust-ripgrep-1 | -0.95% | -3.84% | -0.23% |
| app-emscripten-json-32-native-auto | -0.52% | -1.12% | -0.30% |
| app-emscripten-json-32-native-1 | +3.27% | +3.93% | -0.32% |

Whole-link instruction reductions are about 0.15–2%. Elapsed differences are of
similar magnitude to control drift, so this run does not establish a reliable
whole-link elapsed speedup. No cold-build speedup is claimed.

Command:

    python3 scripts/bench-wasm-final.py \
      --capture-report /tmp/bald-wasmparser-experiment/captures.json \
      --before /tmp/bald-wasm-sections/before-bald-wasm \
      --linker /tmp/bald-wasm-sections/after-bald-wasm \
      --directory /tmp/bald-wasm-sections/measurement \
      --samples 51 --counters 11 --rss-samples 3

## Correctness

- Ten Rust tests across sections, archive and DSO crates passed. The new tests
  compare framing acceptance and section IDs/ranges/bytes with wasmparser across
  exhaustive single-byte substitutions of small fixtures, truncations, every
  pair of seven-bit section IDs, count mismatches and malformed scalar lengths.
  They also check custom-data borrowing and terminal iterator errors.
- Differential libFuzzer target wasm_sections: 5,676,985 executions in 61 seconds,
  no acceptance or successful-section-range mismatches. Fixed-header arbitrary
  bytes and raw core modules both exercise the new parser against wasmparser.
- Integration: 186 tests, nine skipped; GC suites: 46 per memory width; five
  link-contract tests; 2,694 malformed cases; Emscripten main-linker partial/DSO
  runtime tests all passed.
- Strict Clippy, Windows cross check, fuzz workspace check, formatting and the
  343-crate size limit passed. The new crate's wasmparser dependency is dev-only.
- CI runs the new differential tests and the differential fuzz target.

The standalone framer deliberately does not validate vector item contents or
function semantics. Consumers still perform the metadata/interface checks they
need. Its iterator must be exhausted to check end-of-module counts.

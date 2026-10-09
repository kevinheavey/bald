# Direct packed value-type codec

Baseline: 64922a6a. Candidate adds bald-wasm-value-types (101 physical src lines)
and reexports its codec from bald-wasm-types. The old path parsed ValType via
wasmparser, converted it via wasm-encoder into a temporary Vec, then reparsed the
canonical reference encoding to obtain Bald's packed integer. The new path reads
supported encodings directly, with no allocation on successful decoding.

This replaces that value/global/table-element codec boundary, not the entire
upstream type implementation. Recursive-group parsing, recursive type validation
and instruction decoding still use wasmparser's types. No claim is made that
all their shared supporting source can now be deleted from the fork.

Numeric/SIMD values and supported abstract/indexed references retain their
canonical encoding, nullability, mutability and byte consumption on success.
Shared, exact and continuation references remain unsupported. Indexed references
accept legal padding, with at most five bytes and an index below 1,000,000.
Abstract heap-type opcodes remain single-byte. Errors abort parsing; their cursor
positions and wording need not reproduce the previous decoder. Remapping now
also explicitly rejects destination indices outside the packed codec's limit.

## Codec microbenchmark

Pinned to CPU 24, optimized Cargo bench profile. Four warmup pairs and 31
alternating-order samples. Both methods decode the same global type and return
the same packed value and consumed length. The baseline is the exact previous
production implementation retained in tests/support, including its allocation
and reencoding. No tests/builds ran during measurement.
Raw sample vectors are in [values-bench.txt](values-bench.txt).

| Encoding | Previous ns | Bald ns | Speedup |
| --- | ---: | ---: | ---: |
| Scalar | 31.99 | 9.53 | 3.36x |
| Nullable abstract reference | 70.07 | 9.89 | 7.08x |
| Non-null abstract reference | 69.76 | 9.84 | 7.09x |
| Small concrete index | 79.88 | 10.38 | 7.70x |
| Padded concrete index | 80.36 | 15.93 | 5.04x |
| Large concrete index | 85.97 | 13.10 | 6.56x |

Reproduce with cargo bench -p bald-wasm-value-types --bench values. These numbers
measure the codec call, not overall linking or all forms of upstream type parsing.

## Application final links

51 elapsed samples, 11 instruction-counter samples and three RSS samples per
configuration; randomized A/B/A control; warm filesystem; fresh output files.
Compilation, tests and application execution were outside the measurement.
[results.json](results.json) records binaries, inputs, environment and raw samples.
All eight outputs are byte-identical to baseline, and all 18 runtime checks passed
([runtime-checks.json](runtime-checks.json)).

| Case | Candidate elapsed change | Repeated baseline elapsed change | Instructions change |
| --- | ---: | ---: | ---: |
| wasi-zlib-auto | -1.56% | +4.30% | -0.232% |
| wasi-zlib-1 | +2.28% | +3.37% | -0.155% |
| rust-pulldown-cmark-auto | +0.38% | +2.99% | -0.063% |
| rust-pulldown-cmark-1 | +1.69% | +4.69% | -0.065% |
| rust-ripgrep-auto | -0.27% | -0.45% | -0.124% |
| rust-ripgrep-1 | -1.84% | -3.30% | -0.041% |
| app-emscripten-json-32-native-auto | -0.79% | -0.47% | -0.040% |
| app-emscripten-json-32-native-1 | -11.80% | -10.43% | -0.052% |

Whole-link instruction changes are small. Elapsed changes are not attributable
reliably to this codec: for example the apparent single-thread JSON improvement
also appears in the unchanged repeated baseline. No whole-link elapsed or cold
build speedup is claimed.

Command:

    python3 scripts/bench-wasm-final.py \
      --capture-report /tmp/bald-wasmparser-experiment/captures.json \
      --before /tmp/bald-wasm-values/before-bald-wasm \
      --linker /tmp/bald-wasm-values/after-bald-wasm \
      --directory /tmp/bald-wasm-values/measurement \
      --samples 51 --counters 11 --rss-samples 3

## Validation

- Eleven Rust tests across value-types and types passed. New differential tests
  exhaust all one/two-byte inputs, heap-index boundaries and padding, all final
  bytes of a five-byte s33, and 100,000 deterministic long inputs both raw and
  with forced reference prefixes. Acceptance, packed values and successful
  cursor positions match the previous codec. Canonical output round trips and
  remapping preserve nullability/mutability; invalid destination indices fail.
- Differential fuzz target wasm_values: 3,569,547 executions in 61 seconds,
  no mismatch. It compares both value/global paths against the previous codec,
  plus forced indexed-reference prefixes.
- Integration: 186 tests, nine skipped; 46 GC tests per memory width; five
  link-contract tests; 2,694 malformed cases; Emscripten partial/main-linker DSO
  runtime tests all passed.
- Strict Clippy, Windows cross check, fuzz workspace check, formatting and the
  344-crate size limit passed. Upstream parser/encoder are dev-only dependencies
  of the new crate. The production codec still uses Bald's existing byte reader.
- CI includes the new codec tests and the new differential fuzz target.

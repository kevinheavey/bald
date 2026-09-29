# Direct function-body relocation scanning

Baseline: `0b59bd63`. `bald-wasm-instructions` adds 426 physical source lines.
`bald-wasm-code-relocs` no longer depends directly on wasmparser, wasm-encoder
or bald-wasm-types. The new scanner reports original operand spans to the
existing type/symbol/segment bounds, relocation matching and overlap checks.

It replaces Operator construction, generic reencoding to count type references,
and a second per-instruction operand walk. It reuses Bald's binary primitives
and packed value codec, skips branch/catch operands without vectors, and only
allocates its control-frame stack for nested control flow. Callback dispatch is
static. No full-program or operand-stack validation is added.

This is the function-body relocation path, not removal of the whole upstream
instruction implementation. DSO interface readers still use wasmparser, including
its initializer readers; recursive types and their checks also remain upstream.
No exact number of deletable upstream lines or cold-build speedup is claimed.

## Compatibility

The scanner preserves the previous decoder's immediate grammar, opcode holes,
control-frame rules and size limits, including legacy exceptions. It preserves
existing support/rejection of descriptor, continuation and shared-atomic
instructions. Local types retain the broader encoding grammar of the previous
body reader. Missing final end instructions and invalid operand stacks are not
newly rejected: those are outside the existing relocation-scanning contract.

Differential fuzzing found two cases, now permanent regressions: ref.get_desc
has an unsigned type-index operand and remains rejected by this relocation
path; br_on_cast's old raw two-s33 walk behaves specially when the first heap
uses a shared/exact prefix. That rare operand walk is preserved explicitly,
including its reference-count check and byte offsets. Ordinary instructions
are scanned directly once.

## Component benchmark

Release executable pinned to CPU 24, four warmup pairs and 31 alternating
samples, 100 body scans per sample. Each body repeats a pattern 1,024 times.
Both paths collect the same relocation operands; the old path is retained as a
development-only oracle. [Raw samples](scan-bench.txt).

| Body pattern | Previous µs | Candidate µs | Speedup |
| --- | ---: | ---: | ---: |
| scalar | 55.26 | 4.89 | 11.30× |
| memory | 52.63 | 7.50 | 7.01× |
| simd | 35.30 | 4.08 | 8.65× |
| atomic | 62.06 | 7.76 | 8.00× |
| control | 75.36 | 9.83 | 7.67× |
| references | 70.82 | 28.65 | 2.47× |

## Valid instruction-heavy whole links

`scripts/bench-wasm-elements.py --workload instructions` reuses the existing
GC fixture builder and timing harness. Each function creates/drops a GC object,
then repeats a scalar, control or SIMD pattern 100,000 times and returns 42.
The GC type exercises the modern-object relocation-scanning path. These are
synthetic stress workloads, not ordinary application speedup estimates.

CPU 24, one linker thread, 31 randomized A/B/A elapsed samples, three separate
RSS samples and a warm filesystem. All nine baseline/candidate/control outputs
are byte-identical within each case and execute successfully in Node.
[Raw results](instruction-heavy.json).

| Case | Baseline ms | Candidate ms | Repeated baseline ms | Speedup |
| --- | ---: | ---: | ---: | ---: |
| scalar-body | 7.41 | 2.62 | 7.40 | 2.83× |
| control-body | 9.89 | 2.95 | 9.89 | 3.36× |
| simd-body | 6.30 | 3.34 | 6.30 | 1.88× |

Peak RSS stays around 12–14 MiB; the SIMD RSS variation also appears in the
unchanged repeated baseline. There is no demonstrated systematic increase.

## Captured application links

Eight zlib, pulldown-cmark, ripgrep and Emscripten JSON final links, with auto
and single-thread configurations. Identical immutable inputs, 51 elapsed
samples, 11 instruction-counter samples, three RSS samples, randomized A/B/A
control. Builds, tests and fuzzing finished before timing. Commands, hashes,
affinity, environment and samples are in [results.json](results.json).

| Case | Candidate elapsed change | Repeated baseline elapsed change | Instructions change |
| --- | ---: | ---: | ---: |
| wasi-zlib-auto | +1.12% | +2.13% | -0.101% |
| wasi-zlib-1 | -2.02% | +0.91% | -0.004% |
| rust-pulldown-cmark-auto | -0.80% | +3.04% | -0.022% |
| rust-pulldown-cmark-1 | +3.28% | +3.63% | +0.000% |
| rust-ripgrep-auto | +0.12% | -0.55% | +0.153% |
| rust-ripgrep-1 | -0.85% | +1.79% | -0.002% |
| app-emscripten-json-32-native-auto | +0.74% | +1.81% | +0.007% |
| app-emscripten-json-32-native-1 | -5.89% | -3.88% | -0.002% |

Ordinary application instruction counts barely change and elapsed results are
noisy; no general application speedup is claimed. The scanner is only invoked
for modern types or runtime data/element segments, preserving the existing
selection policy. All eight outputs match baseline and all 18 runtime checks
passed ([runtime-checks.json](runtime-checks.json)).

## Validation

- Differential acceptance and exact operand spans for all first-byte opcodes,
  all FB/FC/FD/FE subopcodes through 512, truncations and mutated immediates.
- Explicit local-type, padded-index, control-frame, descriptor and shared/exact
  cast regressions; 15 existing object parser tests.
- Final differential fuzz run: 2,190,064 inputs in 91 seconds, max length 1,024,
  no failures. A preceding run before the frame-storage optimization also
  passed 2,243,323 inputs. `wasm_instructions` is registered in CI.
- 186 integration tests (9 skipped), 46 GC tests in each memory width, five
  linker-contract tests and 2,694 malformed-input cases passed.
- Targeted Clippy, Windows compilation and locked fuzz-workspace checks passed.
  All 346 first-party crates satisfy the 1,000-source-line limit.

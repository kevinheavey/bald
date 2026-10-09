# Element initializer pipeline

Baseline: `7f4bb06f`. Candidate replaces `bald-wasm-types::elements` with
`bald-wasm-const-expr` (288 physical source lines). It directly decodes supported
constant instructions, records type/function/global references, checks bounds,
binds symbols and emits remapped elements. No repeated wasmparser walks or
generic wasm-encoder reencoding remain in this path. Global initializers,
recursive types and ordinary function instruction decoding still use upstream
code. This is a pipeline replacement, not a claim that shared upstream source
files can now be deleted.

Binary reads and LEB writes reuse `bald-wasm-binary`; heap operands reuse the
existing packed codec through `bald-wasm-value-types::read_heap`. Accepted syntax
and emitted bytes match the prior implementation. No operand-stack or full
program validation is introduced.

## Component benchmark

`cargo bench -p bald-wasm-const-expr --bench expressions`; executable pinned to
CPU 24. Four warmup pairs, 31 alternating old/new samples, 10,000 expressions
per sample. Previous production implementation retained as the oracle.
[Raw samples](expressions-bench.txt) include per-expression nanoseconds.

| Expression | Decode/check/bind/emit speedup | Emission-only speedup |
| --- | ---: | ---: |
| function | 6.40× | 4.84× |
| null | 6.39× | 15.47× |
| arithmetic | 8.37× | 25.37× |
| simd | 4.70× | 21.07× |
| gc_references | 5.87× | 7.46× |

The inline Expression object is 40 bytes rather than 48. Plain function references
need no byte-buffer allocation. Complex expressions retain heap-allocated bytes
and reference metadata; the inline size alone does not measure total memory.

## Element-heavy whole links

`scripts/bench-wasm-elements.py` reuses the GC integration-test object builders.
Each valid object has 100,000 passive GC initializers and an exported function
that reads the first element and returns 42. CPU 24, one linker thread, warm
filesystem, 31 randomized A/B/A samples and three separate peak-RSS samples.
All three outputs per case are byte-identical and execute successfully in Node.
[Raw results](elements-results.json).

| Case | Baseline ms | Candidate ms | Repeated baseline ms | Speedup | Baseline / candidate peak RSS MiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| structs | 39.81 | 10.29 | 39.91 | 3.87× | 28.29 / 32.29 |
| arrays | 67.14 | 12.29 | 67.23 | 5.46× | 33.04 / 32.29 |

These intentionally element-heavy workloads isolate this change; they are not
representative of typical LLVM-generated applications. Recording references costs
about 4 MiB additional peak RSS for the struct workload (100,000 expressions).
The array workload showed no increase. Reference vectors start with capacity one
to avoid paying for four records for the common single-reference initializer.

## Captured application final links

Eight existing zlib, pulldown-cmark, ripgrep and Emscripten JSON cases, with auto
and single-thread configurations. Same immutable inputs, 51 elapsed samples,
11 instruction-counter samples, three RSS samples and randomized A/B/A control.
Builds, fuzzing and application execution were outside timing. Binary/input hashes,
affinity, commands, environment and samples are in [results.json](results.json).

| Case | Candidate elapsed change | Repeated baseline elapsed change | Instructions change |
| --- | ---: | ---: | ---: |
| wasi-zlib-auto | -3.52% | -1.43% | -0.152% |
| wasi-zlib-1 | +2.17% | +4.60% | -0.074% |
| rust-pulldown-cmark-auto | -1.06% | +0.53% | -0.013% |
| rust-pulldown-cmark-1 | +1.10% | +1.61% | -0.029% |
| rust-ripgrep-auto | -0.40% | -0.40% | -0.080% |
| rust-ripgrep-1 | +0.60% | +2.41% | -0.011% |
| app-emscripten-json-32-native-auto | -1.98% | -1.74% | +0.008% |
| app-emscripten-json-32-native-1 | -0.09% | -0.86% | -0.006% |

Ordinary application changes are small and elapsed results overlap control noise;
no general application or cold release-build speedup is claimed. All eight output
hashes match baseline and all 18 application runtime checks pass
([runtime-checks.json](runtime-checks.json)).

## Correctness

- Differential fixtures cover every supported opcode, truncation, padding,
  integer extremes, floating/SIMD bits, index bounds, binding and width-changing
  remapping; exhaustive two-byte prefixes and 20,000 deterministic longer inputs.
- Coverage-guided differential fuzzing: 2,155,342 executions in 61 seconds,
  no failures, maximum input length 512; target `wasm_const_expr` added to CI.
- 186 integration tests (9 skipped); 46 GC tests in each memory width;
  five linker-contract tests; Emscripten DSO/partial-link interoperability.
- 2,694 malformed-input cases, zero failures; targeted Rust tests and Clippy;
  Windows target check and locked fuzz-workspace check passed.
- All 345 first-party crates satisfy the 1,000-source-line rule.

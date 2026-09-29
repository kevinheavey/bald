# Shared global and element initializer decoding

Baseline: `218b8323`. Global scanning now uses `bald-wasm-const-expr`, sharing
instruction dispatch with element initializers. Its two wasmparser integer
reads are replaced by Bald's existing i64 reader and a bounded i33 reader built
on the existing signed-LEB primitive. `bald-wasm-parse` no longer directly
depends on wasmparser. The shared crate has 401 physical source lines.

Global initializers were already scanned and remapped mostly by Bald. This
change removes the remaining parser calls and duplicate instruction dispatch;
it does not replace a large upstream subsystem or eliminate the workspace's
wasmparser dependency. Existing global relocation patching, symbol resolution,
reachability and final/partial-link remapping are reused unchanged. Original
initializer bytes, padding and reference offsets are preserved without copying.

The scanner dispatches directly to statically selected consumers. Globals record
reference spans and omit literal emission; elements produce canonical bytes and
record their rewritten operand spans. No intermediate instruction object or
virtual dispatch is needed. The two existing instruction policies remain intact,
including global rejection of SIMD constants. No operand-stack validation or
optional validation setting is introduced.

## Compatibility finding

Differential tests exposed a legacy wasmparser `read_var_s33` quirk: five-byte
negative encodings yielded unsigned bits which the global scanner classified as
u32 type indices. `Reader::i33` returns the correctly signed integer; the global
scanner explicitly preserves the prior classification and later bounds checks.
The regression test includes `d0 ff ff ff ff 7f 0b`, which must retain a type
reference to u32::MAX rather than silently become reference-free. This keeps the
existing acceptance boundary, including malformed-input behavior.

## Component measurements

Release benchmark executables pinned to CPU 24, four warmup pairs and 31
alternating samples of 10,000 scans each. The old global scanner is retained as
an independent oracle. [Raw global samples](globals-bench.txt).

| Global initializer | Previous ns | Candidate ns | Speedup |
| --- | ---: | ---: | ---: |
| i32 | 10.004 | 10.004 | 1.000× |
| i64 | 16.312 | 15.796 | 1.033× |
| null | 6.794 | 5.002 | 1.358× |
| function | 16.240 | 16.564 | 0.980× |
| gc | 23.812 | 25.777 | 0.924× |

Global scanning is mostly neutral. Null scanning improves; the mixed-GC case is
about 2 ns slower, so this is not a universal scanner speedup. Sharing the
instruction walker must also preserve the already-fast element path. The same
benchmark was run before, after and with the unchanged baseline again; the
`median_current_ns` fields refer to Bald in all three binaries, while their
`median_previous_ns` fields refer to the older wasmparser implementation.
[Before](elements-before.txt), [after](elements-after.txt),
[repeated baseline](elements-control.txt).

| Element decode/check/bind/emit | Baseline ns | Candidate ns | Repeated baseline ns |
| --- | ---: | ---: | ---: |
| function | 39.34 | 39.42 | 39.42 |
| null | 60.48 | 58.13 | 60.73 |
| arithmetic | 67.63 | 65.53 | 67.81 |
| simd | 81.99 | 82.33 | 82.00 |
| gc_references | 148.72 | 148.39 | 149.06 |

## Captured application links

Eight existing zlib, pulldown-cmark, ripgrep and Emscripten JSON cases in auto
and single-thread configurations. Identical immutable inputs, 51 elapsed
samples, 11 instruction-counter samples, three RSS samples, randomized A/B/A
control and warm filesystem. Builds, tests and fuzzing completed before timing.
Binary/input hashes, affinity, environment and raw samples are in
[results.json](results.json).

| Case | Candidate elapsed change | Repeated baseline elapsed change | Instructions change |
| --- | ---: | ---: | ---: |
| wasi-zlib-auto | +3.13% | +5.90% | -0.122% |
| wasi-zlib-1 | +2.11% | +0.13% | -0.105% |
| rust-pulldown-cmark-auto | +0.44% | -3.51% | -0.336% |
| rust-pulldown-cmark-1 | -1.76% | -2.57% | -0.327% |
| rust-ripgrep-auto | -1.12% | -1.28% | -0.224% |
| rust-ripgrep-1 | -2.95% | -17.26% | -0.336% |
| app-emscripten-json-32-native-auto | -1.76% | -1.41% | -0.187% |
| app-emscripten-json-32-native-1 | +0.14% | +4.15% | -0.178% |

All eight outputs are byte-identical to baseline; all 18 application runtime
checks passed ([runtime-checks.json](runtime-checks.json)). Changes in whole-link
instructions are small; elapsed changes overlap control noise. No general
whole-link elapsed or cold release-build speedup is claimed.

## Validation

- Old/new global scanner comparisons cover all two-byte prefixes, integer and
  signed-33 boundaries, malformed/truncated encodings, padded reference spans,
  nonzero reader offsets and every supported instruction family.
- Existing element differential tests pass after moving to the shared walker.
- Extended `wasm_const_expr` fuzz target checks both pipelines: 1,615,392 runs
  in 61 seconds, no failures in the final run, maximum input length 512.
- 186 linker integration tests (9 skipped), 46 GC tests in each memory width,
  five linker-contract tests and 2,694 malformed-input cases passed.
- 12 binary primitive, seven initializer and 15 object parser tests passed;
  targeted Clippy, Windows compilation and locked fuzz-workspace checks passed.
- All 345 first-party crates remain within the 1,000-source-line limit.

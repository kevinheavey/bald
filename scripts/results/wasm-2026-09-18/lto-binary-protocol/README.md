# Binary LTO transport

Worker requests and output-range records now use explicit little-endian binary
fields. The configured C entry point borrows the request and original bitcode;
the C++ decoder borrows strings and ordered resolution bytes from the request.
Named resolutions use an LLVM DenseMap with borrowed keys. No bytemuck dependency
or host structure layout is required. The Rust protocol crate has 139 src lines
and reuses `bald-binary-read` for checked output-range decoding.

JSON worker parsing, serde request derives, base32 resolutions and the packed
capability are deleted. The static installation manifest remains JSON. Worker
protocol is 2, configured C ABI is v3; installed helpers must be rebuilt. See
`crates/bald-lto-protocol/README.md` for the format and lifetime contract.

Validation:

- LLVM 18 worker and LLVM 22 worker/shared library build successfully.
- Six focused Rust unit/integration tests pass (worker output ranges and protocol).
- LLVM 22 integration checks full/ThinLTO, wasm32/64, repeated embedded calls,
  subprocess output equivalence, cache reuse, truncated requests, invalid
  resolution counts/bits, and metadata agreement with libLTO.
- LLVM 18 native worker regression passes, including mixed native/IR resolution.
- Wasm LTO-focused suite: 25 tests, 16 passed and 9 skipped for unavailable
  capabilities in the LLVM 18 configuration.
- LLVM 22 package relocation/runtime tests pass for both linker entry points,
  full/ThinLTO, wasm32/64, partial output, bundled ranges and output preservation.
- Strict Clippy for changed Rust crates, Windows GNU cross-check, fuzz workspace
  check, and all 349 crates' size limits pass.

The local source-built LLVM 22 SDK omits its revision from the producer string.
For the metadata test, a compiler wrapper sets LLVM_OVERRIDE_PRODUCER=22.0.0git
only in the Clang child, preserving explicit mismatch-test overrides. The normal
package tests use unmodified Clang and exercise the metadata fallback as needed.

## Decode benchmark

Run `taskset -c 24 python3 scripts/results/wasm-2026-09-18/lto-binary-protocol/bench.py`.
The fixture has 1,000 modules and 1,000 resolutions each. It compares LLVM 18's
JSON DOM parse with the new binary decoder, including destruction. Ordered JSON
uses the previous best representation (a base32 string), not a numeric array.
The JSON side excludes subsequent field validation and base32 conversion, while
the binary decoder validates its fields and resolution bytes. This is a
conservative comparison of request decoding, not end-to-end link speed.

There are 31 retained paired samples after warm-up, 10 decodes per sample,
alternating order on CPU 24. File reads, encoding, and LLVM compilation are
outside the timer. CSV columns are previous JSON and binary microseconds.

| Resolutions | JSON median | Binary median | Decode speedup | JSON bytes | Binary bytes |
|---|---:|---:|---:|---:|---:|
| Ordered | 4.396 ms | 0.546 ms | 8.05× | 1,066,849 | 1,039,860 |
| Named | 280.034 ms | 40.621 ms | 6.89× | 14,955,849 | 14,929,860 |

No whole-link speedup is inferred from these synthetic decoder measurements.

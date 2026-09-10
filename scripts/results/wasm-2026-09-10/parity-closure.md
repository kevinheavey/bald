# WebAssembly parity audit closure — 2026-09-10

The previously enumerated implementation gaps have been implemented. See
[the parity record](../../../crates/bald-wasm/PARITY.md) and
[the worker setup](../../../crates/bald-wasm/README.md#llvm-resolution-worker).
This records tested feature coverage, not universal application compatibility.

## Validation

- 140 integration tests for each entry point, with LLVM differential checks,
  runtime execution, partial-link interchange and output-reader verification.
- New SDK LLVM 22 comparisons cover distributed ThinLTO indexes/imports, path
  replacement, cache policy, partitions, saved IR/native objects, duplicate
  controls, wrapping, retained relocations and data object forms.
- The LLVM 18 resolution worker builds from source. Distributed tests compile
  the emitted indexes with the matching Clang and execute the final native link.
- Eleven direct Emscripten checks and nine partial-link programs pass, including
  memory64 C/C++, native exceptions, pthread TLS and signature recovery.
- C WASI libc and two Rust target programs pass through partial links.
- Real Emscripten dlopen with pthread TLS dependencies passes in both widths,
  using bald for partial side libraries and the main executable.
- Seven Wasm unit tests, two shared reproducer tests and clippy pass.

Both pinned LLVM linkers emit invalid retained relocation offsets in the
compressed memory64 fixture, including when read by the SDK's own LLVM 22
reader. Runtime comparison remains enabled; bald's retained records pass the
reader check. LLVM's function-only wrapping contract is retained.

## Retired user instructions

512-object fixtures, three alternating samples per linker, full counter running
time, warm inputs and fresh outputs. Counts include bald's output validation.
These are native-object links; they do not measure the optional LTO worker.
No wall-clock claim is made on the busy host.

| Fixture | bald median | LLVM 18 median | bald / LLVM | Output bytes bald / LLVM |
| --- | ---: | ---: | ---: | ---: |
| Static | 20,528,360 | 47,349,499 | 0.434 | 7,725 / 7,732 |
| Shared library with shared memory and TLS | 35,609,059 | 56,596,699 | 0.629 | 20,317 / 20,237 |

Relative to the earlier output-layout milestone, bald's counts increased by
about 4.8% and 5.2% respectively as the additional resolution and output paths
were added. Output sizes for these fixtures stayed the same. The current counts
are about 56.6% and 37.1% below the reference.

Raw samples and binary/toolchain identities:
[static](parity-static-instructions.json), [TLS](parity-tls-instructions.json).

Release binary SHA-256: `3e67caadb55130f0c071eb94e13016d8d852eeeea814da15dfa5863b25bbebc7`.

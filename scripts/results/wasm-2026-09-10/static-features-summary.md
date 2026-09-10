# Static wasm32 features: validation and instruction counts

The expanded static backend uses the existing LLVM full/ThinLTO pipeline, input/archive storage, worker pools, binary helpers and type interning. All link code runs in bald; LLD is only the comparison oracle.

## Validation

- 41 integration cases passed through standalone `bald-wasm` and unified `bald --wasm` (82 case runs).
- Seven real-toolchain cases passed through each binary: C WASI libc allocation/stdio; Rust WASI std/allocator; Rust core-module allocator; Emscripten C, EM_JS, C++ vector/iostream, and native exceptions.
- Full/ThinLTO tests include lazy mixed native/bitcode archives, LLVM backend options and repeated ThinLTO cache use.
- Two-object DWARF verified with `llvm-dwarfdump --verify`; stripping tests preserve runtime behavior.
- Shared/parser unit tests and warning-free Clippy passed. CI includes the toolchain checks.

Tools: system LLVM 18.1.3, Rust 1.97.1, Node 20.20.0, Emscripten 4.0.14. Common-symbol metadata has a constructed fixture because system LLVM predates it. Single-thread TLS and GC retention of named sections are checked against expected behavior; system LLD 18 has gaps in those cases. The newer SDK linker also produced the expected TLS result.

## Instructions

Five alternating samples per linker/size, whole-process `instructions:u`, warmed inputs and fresh outputs. Every counter ran 100% of its enabled time. This is a synthetic call-chain corpus with dead functions, not a wall-time or broad application performance claim. Full output validation is included; LTO is not exercised by the benchmark.

| Objects | bald median | LLD median | Fewer instructions |
| ---: | ---: | ---: | ---: |
| 16 | 988,859 | 22,305,838 | 95.6% |
| 128 | 5,087,668 | 27,944,407 | 81.8% |
| 512 | 19,079,859 | 47,360,698 | 59.7% |

The 512-object bald median increased from 16,469,346 in the reuse-only baseline to 19,079,859 (15.9% more). The expanded metadata/symbol handling adds work even with stripping. This regression is recorded rather than hidden behind the comparison with LLD.

The final raw counters, output sizes, tool versions and binary SHA-256 are in `static-features-final-instructions.json`. `static-features-instructions.json` is the earlier run before the final global-initializer correction.

## Scope

The implemented contract is static wasm32. Memory64, shared-memory threads, dynamic/relocatable output, multiple/custom tables, GC/reference-type objects and passive input segments remain outside that contract. The backend is experimental; tested examples do not establish arbitrary application compatibility.

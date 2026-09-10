# PIE main executable milestone

`--pie` / `-pie` now uses the shared-library relocation, GOT, dependency,
metadata and PIC LTO pipeline. PIE preserves the requested entry point and
export policy, binds its own definitions locally, and supports defined or
imported memory. Heap/stack bounds and the stack pointer come from the loader.
Local GOT entries initialize at instantiation before allocator callbacks;
data pointer fixups and constructors remain explicit loader calls. The same
start-function fix also applies to shared output.

PIC base globals declared mutable by some SDK objects are normalized to the
immutable ABI, including in partial output. Synthetic module-relative addresses
such as `__dso_handle` include the loaded base. Dynamic TLS, shared-memory PIC,
as-needed/search-path policies and broader object-model support remain open.

## Validation

- 84 integration tests pass through both standalone and unified ci-test binaries.
  PIE cases cover entry/export behavior, local binding at different load bases,
  compression, GOT initialization before loader callbacks, module handles,
  imported heap/stack bounds, LTO, partial links and incompatible output modes.
- 104 real-toolchain workload runs pass: both entrypoints, directly and through
  partial linking, with 12 C WASI/Rust/Emscripten static workloads, six SDK-hosted
  dynamic cases and eight bald-hosted dynamic cases in each configuration.
  All 56 dynamic runs were repeated successfully after the final change to
  initialize local GOT values only in the start function.
- Bald-linked Emscripten MAIN_MODULE=2 programs pass in wasm32 and memory64/table64:
  dlopen/dlsym, weak imports in direct loads, automatic dependency chains with SDK
  and bald providers, startup dependencies, constructors, allocation and stdio.
- Seven unit tests, clippy with warnings denied, formatting and diff checks pass.
  CI now exercises bald-linked main modules through both entrypoints and link paths.

Emscripten 4.0.14 is the pinned acceptance SDK. Its existing unresolved weak-import
limitation during recursive dependency loading remains documented in
[the preceding milestone](dependencies.md); these results do not remove it.

## Retired instructions

Five alternating whole-process `instructions:u` samples, with warm native inputs
and fresh output. Bald output validation is included; loader execution is outside
measurement. The PIE fixture links a 512-object PIC call/data chain to a shared
provider, imports memory, and is instantiated and checked before sampling.

| Workload | Bald instructions | LLD instructions | Bald bytes | LLD bytes |
| --- | ---: | ---: | ---: | ---: |
| PIE chain + shared provider, 512 objects | 32,436,445 | 55,091,896 | 20,235 | 20,164 |
| Static chain, 512 objects | 19,351,601 | 47,356,452 | 7,771 | 7,732 |

PIE uses 41.12% fewer instructions than LLD in this fixture, with 71 additional
output bytes. The unchanged static fixture is within 0.07% of the preceding
milestone's 19,338,850 instructions and has identical output size. All counters
ran at 100%. These measurements do not establish elapsed-time speedups.

Raw samples, flags, tool versions and the verified release binary hash are in
[PIE results](pie-instructions.json) and [static results](pie-default-instructions.json).
The remaining parity work is tracked in [PARITY.md](../../../crates/bald-wasm/PARITY.md).

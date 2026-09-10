# Shared memory and per-thread TLS

Implemented shared wasm32 memory imports/definitions, passive data segments,
atomic once-only startup, retained TLS templates, and TLS allocation metadata
with `__wasm_init_tls`. Existing symbol resolution, data layout, relocation,
LTO, and binary encoders are reused.

## Validation

- 53 integration cases pass through standalone release and unified ci-test
  entry points, including shared-memory instantiation, concurrent worker
  updates, independent TLS allocations, template reuse, full/ThinLTO, compression,
  and feature-policy diagnostics.
- Eight real-toolchain workloads pass through each entry point: C WASI libc,
  Rust WASI std, Rust bare wasm, Emscripten C, EM_JS, C++ standard library,
  native exceptions, and pthread creation/join with initialized and BSS TLS.
- Five unit tests pass; Clippy passes with warnings denied; diff checks pass.

## Instruction counts

Median of five whole-process `instructions:u` samples. All counters ran 100% of
sample time. Inputs were warm and outputs fresh; bald includes output validation.
The workload uses native objects, without LTO. These measurements make no
elapsed-time claim.

The static call chain matches earlier reports. The shared variant adds one live
volatile initialized integer per object and enables atomics/bulk-memory during
compilation. Compare linkers within each workload; differences between workloads
also include those extra data loads, symbols, and relocations.

| Workload | Objects | bald instructions | LLD instructions | bald module bytes | LLD module bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Static call chain | 16 | 969,872 | 22,283,755 | 328 | 289 |
| Static call chain | 128 | 5,098,025 | 27,948,729 | 2,011 | 1,972 |
| Static call chain | 512 | 19,111,722 | 47,375,788 | 7,771 | 7,732 |
| Shared memory + live data | 16 | 1,295,398 | 22,568,046 | 892 | 562 |
| Shared memory + live data | 128 | 7,460,311 | 29,806,429 | 5,603 | 3,479 |
| Shared memory + live data | 512 | 28,965,759 | 54,581,286 | 22,500 | 13,463 |

At 512 objects, the shared workload uses 46.93% fewer linker instructions than
LLD. Its module is 22,500 bytes versus LLD's 13,463: bald currently preserves
separate data segments and emits initialization/drop instructions for each.
Segment merging and BSS output-size optimization remain open.

The static workload uses 19,111,722 instructions versus the previous stage's
19,116,004 (a 0.02% difference), with identical module size.

Raw samples, binary hashes, and toolchain versions are in
[static results](threads-default-instructions.json) and
[shared results](shared-memory-instructions.json).

Full parity remains unfinished; see `crates/bald-wasm/PARITY.md` for memory64,
shared-library, relocatable-output, and other outstanding work.

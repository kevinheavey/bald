# Memory64 and table64 milestone

The backend now supports wasm64 native and LTO inputs, 64-bit memory layout and
limits, address globals, LLVM relocation forms 14–19, 22, 24 and 25, and their
compression. Shared-memory startup and per-thread TLS use the same runtime
emitter with the selected address width. Newer LLVM table64 objects are handled
alongside the older table32 wasm64 ABI. Existing parsing, symbol resolution,
layout, LTO and binary codecs are reused.

## Validation

- 60 integration cases pass through standalone release and unified ci-test
  entry points. New cases cover data/function pointers, stack layout,
  constructors, PIC/GOT imports, high address bits, full/ThinLTO archives, shared
  TLS, imported memory, and rejection of mixed widths and wasm32 overflow.
- Addresses above 4 GiB are validated and inspected without allocating a >4-GiB
  host memory. Ordinary-sized memory64 programs execute in Node.
- Twelve real-toolchain workloads pass through each entry point: C WASI libc,
  two Rust targets, five Emscripten wasm32 programs, and four Emscripten memory64
  programs covering libc allocation/stdio, C++ vector/iostream, native exceptions,
  and pthread creation/join with independent initialized/BSS TLS.
- Seven unit tests pass, including 64-bit codec boundaries and relocation
  compression. Clippy passes with warnings denied; diff checks pass.

System LLVM 18 is the differential oracle for ordinary memory64 fixtures. Its
linker crashes on shared-memory64 TLS relocation compression, so that compressed
fixture checks expected runtime behavior directly and retains the uncompressed
LLD comparison. Emscripten 4.0.14's newer table64 ABI is tested with its bundled
Node 24.19.0; ordinary fixtures run with system Node 20's memory64 flag.

## Instruction counts

Median of five whole-process `instructions:u` samples; all counters ran 100% of
sample time. Inputs were warm and outputs fresh. bald includes output validation.
These native-object workloads do not use LTO and imply no elapsed-time claim.

The wasm32 workload matches the previous call-chain benchmark. The wasm64
variant uses C `long` parameters/results, live volatile 64-bit data per object,
shared memory and a 16-MiB maximum. Compare linkers within each workload; the
variants perform different work.

| Workload | Objects | bald instructions | LLD instructions | bald module bytes | LLD module bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| wasm32 call chain | 16 | 976,363 | 22,286,513 | 328 | 289 |
| wasm32 call chain | 128 | 5,133,730 | 27,959,328 | 2,011 | 1,972 |
| wasm32 call chain | 512 | 19,265,067 | 47,361,661 | 7,771 | 7,732 |
| wasm64 shared data | 16 | 1,327,061 | 22,629,057 | 1,046 | 709 |
| wasm64 shared data | 128 | 7,693,828 | 30,088,042 | 6,764 | 4,632 |
| wasm64 shared data | 512 | 29,879,019 | 55,695,877 | 27,117 | 18,072 |

At 512 objects, the wasm32 workload increases from 19,111,722 to 19,265,067
instructions (0.80%) with unchanged output size. The wasm64/shared-data workload
uses 46.35% fewer linker instructions than LLD, but emits a larger module:
27,117 bytes versus 18,072. Separate data segments and their initialization/drop
instructions remain an output-size cost; segment merging and BSS optimization
are tracked as unfinished work.

Raw samples, compiler/linker versions, binary hashes and link flags are in
[wasm32 results](memory64-default-instructions.json) and
[wasm64 results](memory64-shared-instructions.json).

Full wasm-ld parity remains unfinished. Dynamic libraries, relocatable output,
multiple/custom tables, GC types and other gaps are tracked in
`crates/bald-wasm/PARITY.md`.

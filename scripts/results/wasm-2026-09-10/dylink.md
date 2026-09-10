# Shared-library output milestone

`--shared` now produces wasm32/wasm64 side modules with `dylink.0` allocation and
weak-import metadata, imported memory/table bases and stack pointer, exported
relative data addresses, and `__wasm_apply_data_relocs`. The fixup function
initializes local GOT globals and stored data/function pointers. It recomputes
addresses from symbols and addends, so calling it again is idempotent.

Default-visible addresses resolve through loader GOT entries, allowing data
symbol preemption; local and hidden addresses use module bases. Data is merged
into a single active segment based on the imported memory base. Memory64 handles
both the legacy table32 `__table_base32` import and the newer table64 ABI.

Input parsing, archive selection, symbol resolution, layout, type interning,
relocation encoding, compression and metadata emission remain shared with the
existing linker. Shared and partial LTO use the existing generic PIC codegen
path; ordinary final links retain their static codegen mode.

## Validation

- 76 regression cases pass through standalone release and unified ci-test entry
  points. Shared cases compare applicable behavior with LLVM 18: two different
  load addresses, constructors, external and local data/function pointers,
  data-symbol preemption, allocation alignment, pointer addends, repeated fixups,
  weak imports, full/ThinLTO, partial-link input, compression, and memory64.
- Both entry points pass twelve existing real-toolchain workloads directly and
  through partial links: C WASI libc, two Rust targets, and nine Emscripten
  workloads covering C, EM_JS, C++, exceptions, pthread TLS and memory64/table64.
- Emscripten 4.0.14 dlopen/dlsym/dlclose tests pass for wasm32 and memory64/table64
  side modules, directly and through partial links, on both entry points. They
  cover host data/function imports, weak unresolved symbols, stored pointers and
  constructors. The main executable and its loader use the original SDK linker;
  bald links the side module. CI includes all four combinations.
- Seven unit tests pass. Clippy with warnings denied, formatting and diff checks
  pass. Invalid non-PIC input leaves an existing output file intact.

## Instruction counts

Five alternating whole-process `instructions:u` samples per linker and object
count. Native inputs are warm, outputs fresh, and bald's output validation is
included. No elapsed-time claim is made on the busy machine.

The shared-library workload adds a live volatile data symbol to each function
in the call chain and compiles with PIC and hidden visibility. Both outputs are
loaded at a nonzero memory base and executed before measurement. Loader execution
is outside the measured process. The static workload is the unchanged call-chain
baseline; compare linkers within each workload.

| Workload | Objects | bald instructions | LLD instructions | bald bytes | LLD bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Shared PIC data | 16 | 1,410,408 | 22,568,559 | 887 | 784 |
| Shared PIC data | 128 | 8,309,629 | 29,922,299 | 5,263 | 5,158 |
| Shared PIC data | 512 | 32,113,112 | 55,105,429 | 20,240 | 20,135 |
| Static call chain | 16 | 982,952 | 22,285,131 | 328 | 289 |
| Static call chain | 128 | 5,153,913 | 27,969,119 | 2,011 | 1,972 |
| Static call chain | 512 | 19,317,569 | 47,352,378 | 7,771 | 7,732 |

All counters ran for 100% of each sample. At 512 objects, shared output uses
41.72% fewer instructions than LLD, with 105 additional output bytes. Static
linking changes from 19,317,144 to 19,317,569 instructions (0.0022%), with
unchanged output size. These samples do not establish an elapsed-time speedup.

Raw samples, flags, toolchain versions and binary hashes are in
[shared-library results](dylink-instructions.json) and
[static baseline results](dylink-default-instructions.json).

## Remaining scope

This implements shared output, not full dynamic-linking parity. Shared-library
inputs and dependency records, dynamic main executables, runtime search paths,
dynamic TLS and shared-memory side modules remain unsupported. Broader loaders,
applications, metadata forms and option combinations also need coverage. The
remaining work is tracked in [PARITY.md](../../../crates/bald-wasm/PARITY.md).

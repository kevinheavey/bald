# Relocatable output milestone

`-r` / `--relocatable` now emits LLVM WebAssembly objects for subsequent bald or
wasm-ld links. Partial output reuses input/archive selection, COMDAT resolution,
LTO, type interning, binary codecs, relocation encoding and metadata emission.
It preserves undefined import policy, symbolic relocations and addends,
constructors, COMDAT groups, retained data, TLS and custom/debug sections.
Both wasm32 and wasm64 are supported, including PIC GOT accesses and table64.

The object reader also accepts LLD's defined-memory partial objects and recognizes
TLS carried on data symbols when LLD omits the segment flag. The writer preserves
the legacy implicit-table ABI and emits symbols before constructor metadata for
LLVM compatibility. Partial objects receive both metadata and Wasm validation
before atomic output publication.

## Validation

- 69 regression cases pass on standalone release and unified ci-test entry
  points. Round trips cover mixed bald/LLD partial-link chains, late resolution,
  weak overrides, C++ COMDATs, constructors, function pointers, archives,
  full/ThinLTO, PIC GOT, wasm32/wasm64 TLS, export aliases, retained data and
  strip options. Unsupported final layout options leave prior output intact.
- Twelve real-toolchain workloads pass both directly and through a partial link
  on both entry points: C WASI libc, two Rust targets, and nine Emscripten cases
  spanning C, EM_JS, C++, exceptions, pthread TLS, memory64 and table64.
  CI now runs these partial-link paths alongside direct links.
- Seven unit tests pass; clippy passes with warnings denied.

The toolchain wrapper is an acceptance-test harness for the exercised compiler
argument forms, not a new product entry point. These workloads are evidence of
interoperability, not universal application or SDK compatibility.

## Instruction counts

Five alternating whole-process `instructions:u` samples per linker and input
size, using warm native inputs and fresh output files. bald includes output
validation. No elapsed-time claim is made on the busy host.

The partial benchmark measures only `-r --strip-debug`; the LLD final link and
runtime result check happen outside the measured process. Partial output retains
dead functions and symbolic metadata, whereas the final-link benchmark removes
dead code and strips metadata. Compare linkers within each mode.

| Mode | Objects | bald instructions | LLD instructions | bald bytes | LLD bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Final | 16 | 981,643 | 22,290,833 | 328 | 289 |
| Final | 128 | 5,149,366 | 27,965,315 | 2,011 | 1,972 |
| Final | 512 | 19,317,144 | 47,359,276 | 7,771 | 7,732 |
| Partial | 16 | 1,175,297 | 22,422,540 | 977 | 1,122 |
| Partial | 128 | 6,806,312 | 28,892,488 | 6,912 | 8,567 |
| Partial | 512 | 28,421,261 | 51,126,681 | 28,799 | 36,214 |

All counters ran for 100% of the sample. At 512 objects, partial linking uses
44.41% fewer instructions than LLD. Final linking increases from 19,265,067 to
19,317,144 instructions (0.27%) compared with the preceding milestone, with
unchanged output size.

Raw samples, versions, flags and binary hashes are in
[final-link results](partial-default-instructions.json) and
[partial-link results](relocatable-instructions.json).

Full parity remains open. Partial-link GC, additional object forms and broader
debug metadata support remain; dynamic libraries are the next major milestone.
See [the parity tracker](../../../crates/bald-wasm/PARITY.md).

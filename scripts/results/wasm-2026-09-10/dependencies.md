# Shared-library dependency milestone

Shared output can now consume `dylink.0` libraries. The linker validates each
module, reads its exported function/global/tag interface and dynamic metadata,
and checks live undefined references against the selected provider. It does not
copy the dependency's code or data into the output. Dependencies are emitted by
basename in input order for the runtime loader.

Explicit native definitions take precedence over shared providers. A shared
provider satisfies a reference before the existing lazy archive selection stage.
Shared links search each `-L` directory for `libNAME.so` before `libNAME.a`;
`-l:FILE` selects an exact filename. Repeated references to the same library are
deduplicated, while different files with the same basename are rejected.

Dependency parsing reuses wasmparser validation and bald's binary readers.
Loading still uses the shared input storage/mapping path. Ordinary objects avoid
shared-library filename processing. Partial-link test drivers pass dependencies
to the final link rather than trying to merge them into an intermediate object.

Testing also exposed a table-width issue: table-free wasm64 code acquired an
unnecessary table32 import. Final and partial output now preserve the absence of
a table, allowing those libraries to load into either table32 or table64 hosts.

## Validation

- 80 integration cases pass through release standalone and unified ci-test entry
  points. New cases cover explicit library paths, `-l` search, exact filenames,
  repeated libraries, native overrides, archive selection, type/width mismatches,
  malformed libraries and preservation of existing output on errors.
- Six real Emscripten loader cases pass per entry point, directly and through
  partial links: existing wasm32/memory64 side modules plus dependency chains in
  each width with both SDK-linked and bald-linked providers. The host names only
  the dependent module; `dylink.0` triggers provider loading. Constructors and
  cross-library data/function pointers produce the expected result.
- The twelve existing C WASI, Rust and Emscripten acceptance workloads pass per
  entry point through both direct and partial links. Seven unit tests pass;
  clippy with warnings denied, formatting and diff checks pass.

The pinned Emscripten 4.0.14 loader loses its current weak-import set while
recursively loading dependencies. The equivalent SDK-linked chain also fails
with an unresolved weak symbol. Weak imports remain tested in direct loads;
recursive chain fixtures omit those unresolved weak references. This is a loader
coverage limitation, not a claim that the combined case works.

## Instruction counts

Five alternating whole-process `instructions:u` samples per linker and object
count, with warm native inputs and fresh output. bald's validation is included;
loader execution is outside measurement. The shared benchmark consumes one
shared library defining the end of a live PIC call/data chain. Both outputs are
instantiated with that provider and checked before sampling. The static workload
is the unchanged baseline. No elapsed-time performance claim is made.

| Workload | Objects | bald instructions | LLD instructions | bald bytes | LLD bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| PIC chain + shared provider | 16 | 1,469,392 | 22,634,311 | 882 | 813 |
| PIC chain + shared provider | 128 | 8,389,584 | 29,946,603 | 5,258 | 5,187 |
| PIC chain + shared provider | 512 | 32,384,561 | 55,147,541 | 20,235 | 20,164 |
| Static call chain | 16 | 983,145 | 22,280,457 | 328 | 289 |
| Static call chain | 128 | 5,159,310 | 27,996,843 | 2,011 | 1,972 |
| Static call chain | 512 | 19,338,850 | 47,356,762 | 7,771 | 7,732 |

All counters ran for 100% of each sample. At 512 objects, the dependency link
uses 41.28% fewer instructions than LLD, with 71 additional output bytes. The
static baseline changes from 19,317,569 to 19,338,850 instructions (0.11%),
with unchanged output size. These samples do not establish elapsed-time speedups.

Raw samples, compiler/linker versions, flags and binary hashes are in
[dependency results](dependency-instructions.json) and
[static results](dependency-default-instructions.json).

Full parity remains open. Shared-library inputs currently require shared output;
dynamic main executables, as-needed/search-path policies, dynamic TLS and further
object-model work remain in [PARITY.md](../../../crates/bald-wasm/PARITY.md).

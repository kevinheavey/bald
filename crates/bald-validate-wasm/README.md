# Checking a static Wasm link

Supply the original direct objects, the one requested function export and
the output module. Choose the runtime layout and garbage collection policy
from the actual invocation. The example uses these inputs without running
the compiler, linker or linked module.

```sh
cargo build --locked --release -p bald-validate-wasm --example validate-wasm
target/release/examples/validate-wasm bald gc entry app.wasm main.o helpers.o
```

For a `-mwasm64` link, add `--memory64` before the runtime argument.
The Rust API exposes `validate` for wasm32 and `validate64` for memory64.

The runtime argument selects `bald`, `incremental` (Bald with reserved space)
or `lld` (tested with LLVM 18). Next select `gc` or `no-gc`. Use
`--no-entry` and a single `--export` with the default memory layout. Exit
status 0 means verified, 1 means a contradiction and 2 means an unsupported
input or invocation.

## What is checked

* The repository's [wasmparser fork](../../third-party/wasmparser/BALD-PATCH.md)
  reads and type-checks every module. The validator independently checks the
  link using strong definitions, import names and signatures, linking
  symbol indices, code-section offsets and original function bodies.
* Every direct call has a five-byte unsigned LEB and exactly one
  `R_WASM_FUNCTION_INDEX_LEB` record. Its input operand must identify
  the same local definition or import as the relocation. Even discarded
  functions must have a complete inventory.
* Follow calls from the exported function, or retain all definitions
  when GC is disabled. A proposed name-to-index mapping must account for
  exactly those functions with the correct signatures, call targets and
  unchanged bytes between fields. The type table may reorder signatures.
  No unused or duplicate output types are allowed. A no-GC module also
  needs the empty synthetic constructor, excluded from the input counts.
* The module exports only the requested function and memory. The profile
  determines the page count, presence and value of the stack pointer and
  its mutability. Incremental outputs also need the exact section order,
  three zero-filled reservations, a padded data segment count and NOP
  padding immediately before each body's final end opcode. Each published
  image is checked from the current objects, independent of cache contents.
* Each memory import and the exported memory must have the requested
  address width. For memory64 each object must import the 64-bit linear
  memory, and a synthetic stack pointer must be an i64 when present.
  Direct calls still have 32-bit function indices.
* A wasm32 link may include a separate object defining one read-only byte
  array. A single live `R_WASM_MEMORY_ADDR_SLEB` must reference that symbol
  with zero addend. The validator checks its full five-byte `i32.const`
  operand, the active segment's offset and every initialized byte, including
  unused tails. The ABI fixes the base at 65536 for Bald and 1024 for LLD.
  Coverage includes the address field and the bytes of the array.

The caller supplies the complete trusted invocation and objects. The
profile covers unstripped wasm32 and memory64 with i32 and i64 signatures,
integer operations, unsigned byte loads from the sole memory and direct
calls. The optional wasm32 array must span one `.rodata.<symbol>` segment
of 1 to 32768 bytes with alignment at most 1024. The profile excludes
other initialized data, unresolved imports, indirect calls, user globals,
weak symbols, COMDATs, archives and compressed relocation operands. Producer
and target feature annotations and the module display name are outside the
claim. The native code generator and source-level semantics remain trusted.

## Reproduce the checks

With Clang 18, Node with memory64 support (tested with Node 24), wasm-ld
and the multi-format Bald binary available, run the integration tests.
They check type-correct wrong calls, changed exports, input records,
address width, stale outputs and incremental reservations. The array test
changes an initializer in place and then grows it across the one-byte LEB
length boundary. It also checks a coordinated mutation of the address and
the segment offset that would preserve the bytes seen by the program.

```sh
BALD_TEST_LINKER="$PWD/target/release/bald" \
  cargo test --locked --release -p bald-validate-wasm -- --include-ignored
```

For a real C implementation, supply the
[Debian zlib archive](https://deb.debian.org/debian/pool/main/z/zlib/zlib_1.3.dfsg+really1.3.1.orig.tar.gz).
The harness checks its SHA-256, compiles Adler-32 with a small wrapper, checks
four cold links and five incremental stages, then compares Node's results
with Python's zlib at nine input sizes. The last source change uses
`adler32_z` directly. Both implementations return the same checksums but
the old image has an extra live function. Repeat with `--memory64` and a
fresh destination for the wasm64 variant. Node passes the buffer pointer
as a BigInt for that variant.

```sh
python3 scripts/verify-validator-wasm.py --zlib /path/to/zlib.tar.gz \
  --linker target/release/bald --validator target/release/examples/validate-wasm \
  --destination /path/to/new-directory
```

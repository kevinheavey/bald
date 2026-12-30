# WebAssembly linker parity

The goal is feature parity with `wasm-ld`; accepting a flag without its
behavior does not count. This file records how parity is validated and where
bald differs from the reference linkers: wasm-ld 23 (the pinned Rust
toolchain's `rust-lld`) and, for the SDK acceptance suites, the LLVM 22
`wasm-ld` pinned by Emscripten 4.0.14 (revision `1cc84bcc`).

| Area | Validation |
| --- | --- |
| Static wasm32 and memory64 | C/C++, Rust, WASI and Emscripten acceptance programs |
| Tables and object forms | Differential LLVM object fixtures and mixed partial-link consumers |
| Symbol policies | Input-order, pointer, native/full/ThinLTO and partial cases |
| Output optimization | Reader, DWARF and runtime checks; imported memory starts nonzero |
| Retained metadata | LLVM reader and DWARF verifier; memory64 and shared cases |
| Runtime linking | Emscripten dlopen/dlsym, direct and partial libraries/hosts |
| Shared memory and TLS | Pthread workers, dependency libraries, both address widths |
| LTO controls | Matching LLVM helper; distributed backend round trip (see [LTO.md](LTO.md)) |
| Reporting and replay | Actual output offsets and extracted replay with removed original inputs |
| GC and typed references | Extension beyond wasm-ld 23; direct/partial/compressed runtime fixtures, both widths |

## Validation

The `wasm_links` tests compare applicable cases with wasm-ld 23. Where wasm-ld 23 is known to be wrong, the test checks
expected behavior directly: common-symbol metadata, named-section retention,
`export_name` aliases and a second stage in partial output (wasm-ld 23 corrupts
the name section partially linking its own `-r` output, then crashes reading
it), the `--emit-relocs` symbol table of a GOT.func reference, and custom
function-offset metadata after compression (also checked against uncompressed
wasm-ld output).
The `gc_*` modules of `crates/bald/tests/wasm_links` cover the GC extension. Commands for these and the
suites below are in [TESTING.md](TESTING.md).

Toolchain and runtime acceptance covers:

- C with WASI libc and Rust (`wasm32-wasip1`, `wasm32-unknown-unknown`; Rust
  1.96.0 and 1.97.1) under Node and Wasmtime, direct and through an
  intermediate relocatable object.
- Emscripten C, `EM_JS`, C++ standard library, native exceptions and pthread
  TLS, in wasm32 and memory64/table64, with and without full/ThinLTO.
- Emscripten `dlopen`/`dlsym` of shared libraries and PIE hosts in both widths,
  with bald- and SDK-linked libraries and hosts, dependency chains,
  constructors, `$ORIGIN` lookup, symbolic binding, and shared-memory
  libraries with two pthread workers and imported TLS.
- SQLite 3.50.4 (native, debug, full LTO, ThinLTO), and zlib 1.3.2, Lua 5.5.1
  and nlohmann/json 3.12.0 across both entry points, direct/partial links,
  both widths, debug and optimization levels and full/ThinLTO.
- WASI SDK 33 Lua, including LTO and the upstream Lua 5.5.1 portable/soft test
  suite, under Node and Wasmtime.
- A seeded resolution corpus across archive orders, weak/strong selection,
  wrapping and partial objects exchanged with LLD, in both widths and
  native/full/ThinLTO.
- A bounded malformed-object/archive corpus.
- Package relocation and isolation, including Ubuntu 22.04/glibc 2.35 and Wine.

These are acceptance workloads, not a claim that every project works.

### Output kind

`-r` and `--shared` each remain active once seen. The last of `--pie` and
`--no-pie` determines whether PIE is active. An active PIE conflicts with
either of the first two flags. With both present, wasm-ld reports the shared
conflict first, then the relocatable conflict, subject to the error limit.
For example, `-r --shared --pie --no-pie` produces a relocatable PIC object
with both the `linking` and `dylink.0` custom sections.

Lean verifies the empty request, each transition and arbitrary histories of
the four flags against Aeneas translations of the Rust code. The link-policy
proof checks both PIE conflicts alongside the other output restrictions. The executable comparison exercises the argument
spellings, scans the linked files' custom sections, imports and exports, and
checks the diagnostics on rejection.

```sh
scripts/check-wasm-kind-aeneas.sh /path/to/aeneas
cargo build --no-default-features -p bald-wasm --bin bald-wasm
python3 scripts/verify-wasm-output-kinds.py --linker target/debug/bald-wasm
```

The runner uses `clang`, `llvm-ar`, `obj2yaml` and `wasm-ld` on PATH and accepts
`--reference PATH`. LLVM 22 warns that PIC is experimental. The shared
comparison uses `--experimental-pic` to suppress that warning. Bald follows
the pinned LLVM 23 behavior for bare `--shared` and `--pie`, including with
`--fatal-warnings`.

### Positional filenames on Unix

Bald accepts `--` to end option parsing. Subsequent tokens name files, even
when they begin with a dash or contain non-UTF-8 bytes. LLVM 23 rejects the
separator itself. To compare artifacts with wasm-ld, pass the same files with
a `./` prefix.

The parser regression test mixes a native filename, a literal filename with
the same transport spelling, and tokens named `--end-lib` and
`--no-whole-archive`. It checks their order and the static, whole-archive,
and lazy input modes inherited at the separator.

[NativeHex](../../verification/aeneas/NativeHex.lean) checks how the transport
decodes byte payloads. [NativePositions](../../verification/aeneas/NativePositions.lean)
checks which native file arguments were consumed, including the case where
a literal argument looks like a native token. Run both with

```sh
scripts/check-crates-aeneas.py --format args /path/to/aeneas native-argv
```

### Entry-point selection

The last entry option wins. Both `--no-entry` and an empty `--entry=`
disable the entry. Without either option, executables and PIE use `_start`,
shared libraries use `__wasm_call_ctors`, and relocatable outputs have no
entry. A nonempty explicit name on a relocatable link is an error.

Lean checks the selected name and the relocatable-entry diagnostic for
arbitrary output-mode changes and every valid UTF-8 operand. Parser tests exercise the ordering of raw argument pairs,
including when a separate operand looks like an option. The LLVM comparison
above checks the exports and diagnostics of wasm32 and wasm64 links, including
a hidden entry defined only in an archive member.

With one dash, a flag-only spelling that starts with `-e` can instead be
a joined entry operand. For example, `-export-dynamic=bad` selects a symbol
named `xport-dynamic=bad`. With two dashes, `--export-dynamic=bad` is an
unknown argument. This distinction also affects the other flag names starting with `-e`.
The value-taking `-entry` and `-export` aliases accept explicit operands.

### Section garbage collection and its report

The last collection switch and the last reporting switch take effect independently.
Final links collect by default. Relocatable links retain sections by default and
reject an explicit request to collect. When collection is disabled,
`--print-gc-sections` produces no text. The module can then go to stdout, and an
unchanged incremental link can reuse its output. An active report is emitted on
each invocation.

[RuntimeHistory](../../verification/aeneas/RuntimeHistory.lean) proves how
collection and reporting reach the backend after any output-mode history.
The [bitmap proofs](../../clanker-docs/aeneas.md#webassembly-gc-bitmaps)
cover any number of objects and late roots. Inserting a root twice leaves
the count unchanged on the second insertion. Lookups agree with the sorted
positions used by layout, including lookups outside the object.

The executable comparison checks a retained caller and callee, a discarded
function, removal messages, binary stdout, and cache reuse on wasm32 and wasm64.
A larger wasm32 fixture links two 8,193-function objects and an exported root.
With GC enabled it retains 68 callees in each object, spanning full, sparse,
and empty bitmap words. With GC disabled it retains every function. Both switch
orders are checked against LLVM for removal messages, function order, and
function bodies with Bald configured for one and four workers. The LLVM 22
comparison skips the synthetic stack-pointer removal message, which LLVM 22
omits. The LLVM 23 comparison checks the entire report.

### Stripping and link-time output checks

`--compress-relocations` changes instruction offsets and requires either
`--strip-debug` or `--strip-all`. A relocatable object cannot compress
relocations even when debug information is stripped. With `-r --compress-relocations`
both errors are reported. With `--error-limit=1` the first error is followed
by the truncation message. These checks run after the `--version` early exit.

The output resolver also checks the output path, explicit table import and
export, entry point, garbage collection, forced undefined symbols, shared
memory and explicit bases against the requested output kind. Lean checks
acceptance and all applicable output conflicts for every combination of the
mode and request flags. For successful resolutions it checks the kind, table
and stripping policy passed to the linker. A separate proof checks the two
compression diagnostics and their order at every error limit.

The LLVM comparison exercises combined failures, missing output paths and
flags that cancel earlier requests. For successful links it compares function
body bytes and the presence of the name and debug sections, including when
`-S` follows `-s`. The fixture contains a call relocation whose encoding
shrinks under compression.
[LLVM Wasm output checks](https://github.com/llvm/llvm-project/blob/0a5579eb649d3634a9c30ac873300cc2944fa070/lld/wasm/Driver.cpp#L775-L821)

### Indirect function tables

Table requests are resolved in two stages. PIC and relocatable configurations
require an imported ABI table when the program uses one. They reject explicit
exports, and relocatable configurations also reject `--growable-table`.
These configuration errors are visible under `--version`. For an ordinary
executable, the conflict between explicit import and export is checked only
when linking. Cooperative threading requests an export for a defined table.
Imported tables have no maximum and table flags never export them.

The output-kind runner also compares wasm32 and wasm64 table imports,
exports, minimums and maximums, both with and without a live indirect call.
It exercises cooperative threading on references that support the flag. In
ordinary relocatable objects, the requested base reserves the prefix, and
each distinct address-taken function occupies a slot. An active element
segment starts at that base. Relative table relocations encode the offset
within the segment. The runner inspects the patched function bodies and
relinks the resulting objects with both linkers at a different base. The
option matrix covers `-r --shared` with and without an indirect call. The
address-taken cross-link fixture uses ordinary `-r` because LLVM 23 crashes
when producing its `-r --shared` variant.

The output-kind Lean suite checks table policy, error ordering and slot
coordinates using wider arithmetic for every base, slot count and offset in
both table widths. Linked fixtures exercise the mapping from functions to slots.

### Threading and configuration errors

LLVM 23 supports single-threaded output, shared linear memory, or cooperative
threading. Passing both threading flags is a configuration error, including
with `--version`. Help exits before this check. By comparison, shared memory
in a relocatable object is a link-time error, so `-r --shared-memory --version`
succeeds. Cooperative threading exports a defined ABI table when the module
uses it, while an imported table stays private.

A malformed final numeric memory operand reports its original spelling. A
malformed page size also fails the allowed-size check. The driver reports
numeric errors first, then table, memory export and threading conflicts.
One `--error-limit` covers this sequence. Zero prints every error, and a
positive limit prints a truncation message only if another error exists.

Lean checks threading selection, table visibility and configuration conflict
order for every combination of the corresponding request bits and every error
limit. A separate proof checks the numeric error sequence for all combinations
of malformed fields, invalid page size and conflicting fixed maximum. The
combined budget proof takes a numeric prefix of any length that fits with
the interface errors in a machine-sized buffer.
The differential runners compare the combined diagnostics and the emitted
table and memory descriptors on wasm32 and wasm64.
[LLVM Wasm configuration](https://github.com/llvm/llvm-project/blob/0a5579eb649d3634a9c30ac873300cc2944fa070/lld/wasm/Driver.cpp#L634-L770)

### Memory import and export names

For `--import-memory` and `--export-memory`, the last named spelling wins
even if a bare flag follows it. Import names split at the first comma.
Without a comma, the module name is `env`. Empty names are explicit values.
For example, `--import-memory=host,heap --export-memory=public` imports
`host.heap` and re-exports the same memory as `public`.

Executables and PIEs export a defined memory as `memory` by default. An
imported memory needs an explicit export request. Relocatable output omits
memory exports. Shared output imports memory and rejects any explicit memory
export, including with `--version`. A help request bypasses this check.
When table and memory requests conflict, wasm-ld reports table errors first
and applies one error limit across both.

Lean checks arbitrary import and export flag histories, all output kinds,
and the order and limit of configuration errors. It checks the split at
the first comma and the preservation of the module and field bytes when
the options become owned. Native tests also check allocation identity.
The output-kind runner compares the linked memory imports and exports in both
address widths and all five output kinds, including empty names, Unicode names
and re-exports. A Node test supplies the imported memory and checks that the
re-export refers to that same object.

### Linear-memory options

The parser keeps the last operand of each of `--initial-heap`, `--initial-memory`,
`--max-memory` and `--page-size`. For example, `--page-size=0 --page-size=1`
selects one-byte pages. `--no-growable-memory --max-memory=131072 --max-memory=0`
selects a fixed maximum because the final zero clears the explicit limit.
LLD reads these numbers as signed decimal 64-bit integers before assigning them to
unsigned byte counts. For example, `--initial-heap=-8` passes the signed parser. With one-byte pages, the value reaches layout
and earns a heap-size diagnostic. `-0` is accepted as zero.
[LLVM integer option reader](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/Common/Args.cpp)
and [Wasm configuration](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/lld/wasm/Driver.cpp#L634-L644).

Lean relates the winning memory options to page counts computed over
natural numbers for every 64-bit heap base, heap size, initial size and
maximum. Both address widths, both page sizes, shared memory and PIC are
covered. A wasm32 one-byte-page count must fit in a `u32`. The descriptor
proof checks the flags, optional page exponent and each variable-length
integer on the actual writer. It includes the longest valid descriptor.
The proof starts at the layout's heap base. Object placement has separate tests.

Run the proofs and compare the linked memory descriptors from the repository root.

```sh
scripts/check-wasm-limits-aeneas.sh /path/to/aeneas
scripts/check-wasm-aeneas.sh /path/to/aeneas
cargo build --no-default-features -p bald-wasm --bin bald-wasm
python3 scripts/verify-wasm-memory-options.py --linker target/debug/bald-wasm
```

The comparison uses `clang`, `obj2yaml` and `wasm-ld` on PATH. Pass
`--reference PATH` to select another `wasm-ld`. It covers imported and
defined memory in executables, relocatable files, shared libraries and PIEs,
as well as numeric diagnostics and information requests.

## Known differences

- **Local `NO_STRIP`.** Bald retains local symbols marked `NO_STRIP` under
  garbage collection, including stripped output and partial-to-final links.
  wasm-ld drops them.
- **Compressed addresses from 2 GiB.** With `--compress-relocations`,
  wasm-ld 23 writes a wasm32 address of 2 GiB or more as a positive
  `i32.const`, which is out of range, so the module does not validate. Bald
  writes the negative constant, as uncompressed code does.
- **Code offsets in a map file.** wasm-ld 23's map gives code offsets
  without the code section's header; Bald's are offsets in the file.
- **Compressed code with retained relocations.** With
  `--compress-relocations --emit-relocs`, both reference linkers emit
  unreadable relocations, in wasm32 and memory64 output alike ("relocations
  not in offset order"), so the case is checked against bald's reader and
  runtime results. Bald's relocations follow the compressed instructions.
- **Discarded-function debug relocations.** Retained relocations omit the
  tombstoned debug records of discarded functions.
- **Debug information of replaced definitions.** wasm-ld 23 relocates an
  object's `R_WASM_FUNCTION_OFFSET_I32` debug records through the symbol
  that won, so a weak definition a strong one replaced, a `--wrap`ped
  definition, or a definition a signature-mismatch stub replaced describes
  the replacing code with its own length, overlapping other functions. Bald
  relocates them against the object's own body, or the tombstone where it
  is not emitted.
- **Disallowed features in partial output.** wasm-ld 23 writes only used
  (`+`) features into `-r` output, so code that disallows a feature (Clang's
  `-shared-mem` for thread-locals compiled without atomics) links with it
  after a partial link. Bald also writes the `-` features no input uses.
- **Dependencies of stub libraries before LTO.** wasm-ld 24 loads the bitcode
  archive members a stub library lists as dependencies of any symbol not yet
  defined, also when nothing refers to that symbol. Bald loads them only for
  imports the link makes. Emscripten's LTO links therefore keep fewer unused
  functions, exports and imports (such as `_emscripten_timeout` and
  `_setitimer_js`).
- **Target architecture in `dylink.0`.** wasm-ld 24 records `wasm32` or
  `wasm64` in a new subsection, 6. Bald follows wasm-ld 23 and does not write
  it; Emscripten 7.0.5 loads modules without it, and Bald links against
  libraries that have it.
- **TLS lost by LTO.** Without `--shared-memory`, LTO can leave a thread-local
  variable in a ThinLTO module or `--lto-partitions` part without functions.
  LLVM then forgets the `atomics` feature there and emits ordinary data, which
  other objects still address as TLS. wasm-ld 23 links that into a module that
  reads the wrong address. Bald then generates the LTO code once more with
  atomics and bulk memory, as it always does with `--shared-memory`.
- **Exceptions in LTO code.** Clang's driver does not tell the linker of
  `-fwasm-exceptions`, and without `-mllvm -wasm-enable-eh` LLVM silently
  compiles bitcode's `try` blocks into calls that never catch. wasm-ld 23 needs
  the option. Bald sets it when bitcode names `__gxx_wasm_personality_v0`,
  unless the option is given.
- **Used symbols and `--lto-partitions`.** Splitting leaves a module's list of
  used symbols in one part, which wasm-ld 23 ignores for definitions in the
  others, so it collects them, such as entries between `__start_` and
  `__stop_`. Bald keeps them.
- **Tables in LTO code with assembly.** LLVM leaves out the function table's
  symbol when a bitcode module has file-scope assembly, and wasm-ld 23 rejects
  the generated object if it has another table. Bald adds the missing
  symbol, only for `__indirect_function_table`.
- **Assembly data in bitcode.** LLVM's symbol table calls data that bitcode's
  file-scope assembly defines a function. wasm-ld 23 reports "symbol type
  mismatch" when a native object refers to it before the bitcode; Bald links
  either order.
- **PIC TLS without shared memory.** wasm-ld 23 accepts thread-local data in
  `--pie` and `--shared` output without `--shared-memory` but computes wrong
  addresses, so Bald accepts it and differs on purpose. wasm-ld 23 (LLD
  23.1.1):
  - merges the TLS data into the single active `.data` segment, then resolves
    `R_WASM_MEMORY_ADDR_TLS_SLEB` to the symbol's offset within that merged
    segment instead of within the TLS block, while `__tls_base` already holds
    the block's offset, so code reads `__tls_base` plus both offsets;
  - defines `__tls_base` as an immutable `i32.const` of the block's offset,
    without `__memory_base`, so even correct offsets miss at a nonzero memory
    base (with `-mextended-const` it keeps `.tdata` a separate segment and the
    offsets are right, but `__tls_base` is still that constant);
  - makes an internal TLS GOT entry (`sym@GOT@TLS`) an immutable constant
    without `__memory_base` instead of the variable's address.

  Bald keeps wasm-ld's layout (TLS in the one PIC data segment) and its
  `--shared-memory` ABI for the rest: TLS relocations are offsets within the
  TLS block, `__tls_base` is a mutable global that
  `__wasm_apply_global_relocs` (the start function) sets to `__memory_base`
  plus the block's offset, and a TLS GOT entry is set there to the variable's
  address, like any data GOT entry. A shared library's own TLS variables get
  such internal entries even with default visibility: no loader convention
  resolves a `GOT.mem` import for TLS in a module without threads. A main
  module and side modules each find
  their own TLS in their own data, with no thread-time initialization: there
  is no `__wasm_init_tls`, `__tls_size` or `__tls_align`, as without shared
  memory in wasm-ld.
- **`--why-extract` row order.** When an archive comes before the input that
  refers to its members, wasm-ld lists a member a nested extraction pulled in
  before the extraction that caused it; Bald lists them in the order they
  were caused. The rows themselves are the same.
- **wasm64 function tables.** wasm-ld 23 makes the function table 64-bit
  (and imports it so in PIC output) for every wasm64 link. Objects from Clang
  releases with the table32 ABI (Clang 18 here) still index it with an `i32`
  in `call_indirect`, where a table64 takes an `i64`, so that output is not
  valid. Bald keeps a table32
  for such code (with the `__table_base32` import in PIC output) and makes
  a table64 for every other link, which is where the two agree. A table32
  import alone does not count: newer LLVM still writes one into objects that
  take function addresses only in data.
- **`__rodata_start` at address 0.** wasm-ld 23 (LLD 23.1.1) takes a
  `.rodata` segment that starts at address 0 as no start yet, so when the
  output has more than one `.rodata` segment it sets `__rodata_start` to the
  second one's address and leaves the first outside the bounds. Bald bounds
  every `.rodata` segment and gives 0 (reachable with
  `--pie --no-merge-data-segments`, where addresses count from `__memory_base`).
- **Data at the null address.** With `-z stack-size=0` and no `--global-base`, wasm-ld 23
  (LLD 23.1.5) starts data, thread-locals and the heap at address 0, so a pointer to the first variable
  is null. Bald starts them at 16. A module without any of these keeps a memory of no pages.
- **Merged strings in PIC output without merged segments.** With `-shared` or
  `--pie` and `--no-merge-data-segments`, wasm-ld 23 counts the offset of a string in
  a merged string segment twice in code that takes its address, so it reads a
  later string or none. Bald's address is the string's.
- **Definitions of what threads start with.** With shared memory, both refuse
  a program that defines `__wasm_init_tls`, `__tls_base`, `__tls_size` or
  `__tls_align`. wasm-ld ignores weak definitions and uses its own, but Bald
  refuses those too.
- **Weak functions with native and bitcode signatures.** When a weak
  function's bitcode definition comes before a native one with another
  signature, wasm-ld 23 keeps the bitcode definition and its output is
  invalid: the native callers call it with their own signature. Bald keeps
  the native definition and sends the bitcode module's calls to a typed trap
  stub.
- **Calls that extract a definition of another signature.** When a direct
  call meets a lazy archive member or `--start-lib` object that defines the
  name with another signature, wasm-ld 23 extracts it without checking the
  signature: it does not warn, and its module does not validate, unless
  such calls happen to balance the stack. Bald warns "function signature
  mismatch" and sends the call to a typed trap stub, as it does when the
  definition comes first (`calls_that_extract_a_mismatched_definition_trap`).
- **One signature-mismatch stub per calling object.** When several objects
  call a function with the same mismatched signature, wasm-ld 23 makes one
  `signature_mismatch:` stub for that signature; Bald makes one in each
  calling object. Every stub traps, so only function indices and size differ.
  wasm-ld 23 also makes its stubs in the iteration order of a hash map keyed
  by symbol name (`SymbolTable::handleSymbolVariants`), which Bald does not
  reproduce: Bald orders them by calling object. In `-r` output Bald
  places them after the calling object's functions, where wasm-ld places
  them first.
- **Constructors in the linker's own exports.** When nothing calls or exports
  `__wasm_call_ctors`, each exported function runs the constructors first.
  wasm-ld 23 does this for its own `__wasm_apply_data_relocs` and
  `__wasm_init_tls` too. Constructors then run before data has its addresses, where
  a call through a pointer traps and the module never starts, and again for
  each new thread, where they use address 0 for its thread-locals. Bald exports
  these two as they are.
- **Data addresses of a trap stub in PIC output.** A stub has no table slot,
  so a function pointer in data that binds to one is null, as wasm-ld 23
  writes it outside PIC and in a stub's GOT entry. In PIC data wasm-ld 23's
  `__wasm_apply_data_relocs` stores `__table_base` plus 0 instead, the first
  slot of the module, so a call through the pointer runs an unrelated
  function. Bald stores null there too.
- **Names of imports that calls bypass under `ignore-all`.** In PIC output
  with `--unresolved-symbols=ignore-all`, wasm-ld 23 imports a missing
  function and sends direct calls to `undefined_stub`, as Bald does, but its
  name section lists the import under the stub's index, out of order. Bald
  names the import at its own index. With `--emit-relocs` in an executable,
  wasm-ld 23 also writes such a symbol as an undefined function with no
  import, which readers reject ("invalid function symbol index"); Bald
  writes the stub's symbol.
- **Addresses of missing functions under `ignore-all`.** In an executable
  linked with `--unresolved-symbols=ignore-all` or
  `--warn-unresolved-symbols`, wasm-ld 23 gives a missing function a table slot holding its trapping stub if a relocation takes the
  function's address before any call to it is scanned, and a null address
  otherwise. Bald's is always null; a call through either traps.
- **Two names of one imported function.** If two declarations have the same
  `import_module`, `import_name` and type, both linkers make one import.
  wasm-ld 23 gives each name a table entry of its own, so pointers to the one
  function compare unequal. In Bald it has one entry and one address, as a
  defined function with two names has in both linkers. A loader that supplies
  the address still fills in a `GOT.func` import for each name.
- **Trap stubs that only data refers to.** When the mismatched call itself is
  collected but data in the same object holds the function's address, both
  linkers store null. Bald also keeps the stub's body, which nothing calls.
- **Module-relative references to a shared library's symbols.** When a
  library on the command line supplies the symbol, wasm-ld 23 writes 0 for
  code that takes a thread-local variable's offset in this module's own TLS
  block (`-fPIC` code for a variable it also defines `inline`, with the
  library first), so the access reads other data. Bald rejects the link. For a
  hidden function's `R_WASM_TABLE_INDEX_REL_*` relocation, wasm-ld writes a null
  address or reports an error; Bald gives the imported function a slot in the
  module's own table. If the function isn't hidden, Bald reports an error, as
  other modules see another address. Compilers don't emit that.
- **Module-relative code for an absolute symbol.** In PIC output wasm-ld 23
  writes the symbol's address, to which the code adds `__memory_base`. Bald
  rejects the link. LLVM emits no absolute symbols.
- **Relative table index of a missing function.** In an executable,
  `__table_base` plus the `R_WASM_TABLE_INDEX_REL_*` field of a hidden weak
  function that nothing defines is null. wasm-ld 23 writes 0 in the field, and the sum
  names the first function in the table. Clang reads such an address from a
  global, so only assembly code is affected.
- **Missing hidden symbols** in PIC output or under `--unresolved-symbols=import-dynamic`. Nothing outside the module can
  supply a hidden symbol. When the options allow it to be missing, wasm-ld 23
  still imports it from `env` or the GOT, or gives a function the address
  `__table_base` and a pointer to data `__memory_base`. It rejects code that takes the address of missing data
  through `R_WASM_MEMORY_ADDR_REL_SLEB`. For hidden references, Bald's address is
  null. Both reject a self-relative pointer in PIC data
  (`R_WASM_MEMORY_ADDR_LOCREL_*`) to a missing or absolute symbol, whose
  distance depends on `__memory_base`. Other references to the same function find the import, as with wasm-ld.
- **Hidden weak definitions after a shared library.** When a library on the
  command line defines a name before a weak definition of it, wasm-ld 23
  keeps the library's, also over a hidden one (a C++ inline function or
  variable under `-fvisibility=hidden`), whose module-relative address it
  then writes as null. Bald keeps the hidden definition, as both linkers do
  when the library comes last, and any weak definition that another object
  or bitcode file refers to as hidden, or that `-r` output reaches at a
  module-relative address. That includes thread-local variables, which Clang
  addresses within the module for all targets but Emscripten; bitcode does
  not show it, so Bald generates such LTO code again with the definition
  kept. Without `--shared-memory` it also keeps thread-local definitions that
  no code refers to, as they could not be imported. A hidden reference that
  only calls the function leaves no trace in `-r` output, so there both use
  the library's.
- **Import attributes of a library's function.** wasm-ld 23 rejects
  references that disagree on an import module or name if it meets both
  before the shared library that defines the function. Bald imports the
  library's function for both, as wasm-ld does in any other order.
- **Order of imported functions after garbage collection.** wasm-ld 23
  imports a function where any input object first names it, even in collected
  code. Bald's executables order imports by the first live reference, which
  avoids scanning every object's symbols. Imports bind by name, so only
  indices and bytes differ.
- **Order of imported tables and globals in final links.** wasm-ld 23 lists
  imported tables other than the indirect function table, and imported
  globals other than the loader's bases and the GOT, among the function and
  tag imports in symbol-table order. Bald lists such tables after the memory
  and such globals after the functions and tags, and the imports of a shared
  library's weak globals after its other imported globals. Only hand-written
  assembly imports them, and each kind keeps its own indices, so only the
  bytes of the import section differ. Partial links follow wasm-ld's order.
- **Weak globals, tags and tables of a shared library.** As wasm-ld 23
  does, Bald imports a shared library's live public weak globals, tags and
  tables as well as defining and exporting them, for the loader to
  override, while code uses the definitions. wasm-ld's name section names a global's definition twice,
  under the definition's index, and leaves its import unnamed, so LLVM's
  tools reject the module; Bald names each at its own index. With
  `-r --shared`, wasm-ld 23 also imports weak functions, globals and tags,
  and points the relocated calls at the function's import while its symbol
  table gives the definition's index; Bald's partial output imports none of
  them, which a final shared link adds.
- **GOT entries from debug relocations under `--no-gc-sections`.** Without
  garbage collection, wasm-ld 23 scans the relocations of custom sections
  such as `.debug_info` for GOT entries, so a shared library imports a
  `GOT.mem` global for each preemptible data symbol that only debug
  information addresses, even under `--strip-debug`. It skips them under
  garbage collection, as Bald always does. The extra imports go unused.
- **GOT entries in partial output.** For `-fPIC` objects that address
  their own preemptible data or functions through the GOT, wasm-ld 23's
  `-r` output defines an internal global for each entry. Each global holds
  the static address or table slot, and a function entry gets an element
  segment. Bald keeps the `GOT.mem` and `GOT.func` imports. The code's
  `R_WASM_GLOBAL_INDEX_LEB` relocations name the data or function symbol,
  so the next link makes its own GOT entries either way. Only the bytes of
  the partial output differ.
- **Segment flags in partial and `--emit-relocs` output.** wasm-ld 23
  writes every output segment's `linking` flags as zero, dropping the
  `STRINGS`, `TLS` and `RETAIN` flags of its inputs. Bald keeps them, so a
  later link can still merge the strings. wasm-ld finds TLS by the `.tdata`
  name, and keeps retained data by its symbol's `NO_STRIP`, so relinking
  its own output loses only the string merging.
- **Undefined thread-local symbols in partial output.** wasm-ld 23 rejects
  `-r` when code accesses a thread-local variable that another object
  defines ("relocation R_WASM_MEMORY_ADDR_TLS_SLEB cannot be used against
  an undefined symbol"), as it does in a final link. Bald keeps the
  relocation for the final link, where both linkers resolve it.
- **`--wrap` without a wrapper.** If nothing defines `__wrap_NAME`, PIC output with
  `--unresolved-symbols=ignore-all` imports it in Bald. In wasm-ld 23, calls to it trap.
  With `--no-gc-sections`, wasm-ld counts the debug sections that describe `NAME` as references to
  the wrapper, and reports it as undefined. Bald counts only code and data.
- **`__real_` functions in archives.** wasm-ld 23's `--wrap=NAME` loads an archive member that
  defines `__real_NAME`, although `--wrap` replaces that definition with `NAME`. Bald does not
  load it. If only an unloaded member defines `NAME`, a call to `__real_NAME` runs an arbitrary
  function in wasm-ld's output and traps in Bald's.
- **Undefined exception tags as warnings.** With `--warn-unresolved-symbols`
  and no definition of `__cpp_exception`, wasm-ld 23 writes a module that no
  engine accepts. Bald still reports the error, since nothing can stand in for a tag.
- **4 GiB of 1-byte pages.** `--page-size=1 --max-memory=4294967296` needs a
  page count that does not fit in a wasm32 limit. wasm-ld 23 writes the module anyway. Bald rejects it, and
  gives shared memory without a maximum one page less than 4 GiB.
- **`--wrap` of a referenced data symbol.** wasm-ld 23 moves the
  references to an undefined `__wrap_` function. A final link without PIC
  then crashes or fails. In PIC output it links, but each GOT reference to
  the data becomes a `GOT.func` import for the wrapper, a table slot in
  place of an address. Bald rejects the link ("--wrap requires a function
  symbol"). With no reference to the data, the wrap changes nothing in
  either linker.
- **Undefined symbols nothing refers to, without garbage collection.**
  Under `--no-gc-sections`, wasm-ld 23 treats every undefined symbol in an
  input's symbol table as used. Examples are a function called only from a
  discarded COMDAT copy (an inline function that inlined differently in
  another object), or the original of a `--wrap`ped function. It reports
  the symbol as undefined, or imports it under `--allow-undefined` and
  `--import-undefined`. Bald counts only references from code and data it
  keeps, so it links without the error or the unused import, as wasm-ld
  does under `--gc-sections`.
- **Discarded COMDAT copies without garbage collection.** Under
  `--no-gc-sections`, and in `-r` output, wasm-ld 23 still writes the data segments and function
  bodies of COMDAT copies it discarded, such as a template static member or
  an inline function defined in several objects. With garbage collection it
  still does so for segments marked as retained, such as Swift's
  `__swift_reflection_version`. Nothing addresses or calls
  them. Bald leaves them out,
  so later data addresses and function indices differ.
- **COMDAT data under `--emit-relocs`.** The `linking` section can list an output
  segment in only one COMDAT. wasm-ld 23 merges the data of several into `.data`
  and loses all but one (LLD #134809). Bald gives each its own segment, so the order of
  the data and its padding differ, and with them the size of small-paged memory.
- **Section-offset relocations under `--emit-relocs --gc-sections`.**
  wasm-ld 23 leaves out retained `R_WASM_SECTION_OFFSET_I32` relocations
  (debug sections referring to `.debug_str`, `.debug_line` and the like) when
  garbage collection runs, though it keeps them without it. Bald keeps them,
  with values that match the written bytes.
- **GOT import of an unextracted weak data symbol.** When a weak data
  reference addressed through the GOT (`-fPIC` code, imported with
  `--unresolved-symbols=import-dynamic` or in PIC output) names a definition
  that an archive member or `--start-lib` object offers but nothing
  extracts, wasm-ld 23 imports the entry from `GOT.func`, the module for
  function table slots: the name is still a lazy symbol, which it does not
  take for data (`ImportSection::writeBody`). Bald imports it from
  `GOT.mem`, as it does for other undefined data.
- **Cooperative threading.** In PIC output, wasm-ld 23 sets TLS GOT entries only in
  `__wasm_init_tls` and stores TLS-held pointers relative to
  `__init_tls_base`, the main thread's block; Bald also sets the main
  thread's GOT entries at startup and stores each thread's pointers in its
  own block.
- **Main-thread pointers to imported symbols.** Without PIC, a thread-local
  pointer can hold the address of a symbol that
  `--unresolved-symbols=import-dynamic` imports from the GOT. wasm-ld 23 leaves
  it null in the main thread, for which nothing calls `__wasm_init_tls`; Bald's
  `__wasm_init_memory` stores it, with cooperative threading and shared memory.
- **Cooperative threading in wasm64.** wasm-ld 23 gives `__wasm_set_tls_base`
  and `__wasm_get_tls_base` `i32` values in wasm64 output too, so it rejects
  objects that pass the TLS base as an `i64` pointer, and Clang 23's
  wasm64-wasip3 objects, which declare an `i32` result but use it as `i64`,
  make it write an invalid module. Bald gives both functions pointer-width
  values, `(i64) -> void` and `() -> i64`, and reports another declaration as
  wasm-ld's "function signature mismatch"; Clang 23's wasm64-wasip3 objects
  need a compiler that declares them so (`test_cooperative_threading_wasm64`).
- **`-r --shared` with data.** wasm-ld 23 crashes; Bald writes the same
  output as without data, plus its memory alignment.
- **Malformed input.** Overlapping relocations, out-of-range unsigned memory
  offsets and memory64 addresses too wide for 32 bits are errors; wasm-ld
  truncates the addresses.
- **GC and typed-reference objects.** wasm-ld 23 rejects these objects
  ("file has unmodeled reference or GC types"), so there is no reference
  behavior to match.

## Not parity requirements

- `-r --gc-sections` and `--as-needed`: both reference linkers reject them.
- Name subsections beyond module, function, global and data names, which is
  what the LLVM 22
  [metadata writer](https://github.com/llvm/llvm-project/blob/1cc84bcc08f723a6ba9d845c3fed1777547f45f9/lld/wasm/SyntheticSections.cpp)
  emits. See also its
  [input reader](https://github.com/llvm/llvm-project/blob/1cc84bcc08f723a6ba9d845c3fed1777547f45f9/lld/wasm/InputFiles.cpp).
- Emscripten 4.0.14 loader limitations: it mishandles unresolved weak imports
  during recursive dependency loading, even for SDK-linked libraries, and does
  not search rpaths before runtime initialization. Direct weak imports and
  explicit `locateFile` routing are tested instead.
  [Startup dependency search](../bald-test-support-python/tests/wasm_acceptance/emscripten/startup.rs)
- WASI memory64 applications: WASI SDK 33 has no wasm64 sysroot. The
  resolution corpus covers freestanding memory64 code.

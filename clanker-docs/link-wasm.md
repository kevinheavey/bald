# The Lean WebAssembly linker

This linker is being built by the [WebAssembly streams](lean-linker-roadmap.md#webassembly-streams-20-to-25).
So far it can write and read every table of a finished module, and it knows
what [each relocation type](link-wasm-reloc.md) means.

```sh
scripts/check-lean-formats.py --format wasm
```

## Writing tables

| Module | Work |
| --- | --- |
| `WasmLinkTablesCodec` | Descriptions of binary formats that both write and read, LEB128 numbers and names |
| `WasmLinkTablesItems` | The entries of each section, and constant expressions |
| `WasmLinkTablesParts` | Bytes divided into numbered sections or subsections |
| `WasmLinkTables` | `encode` and `decode` for a whole module |
| `WasmLinkTablesCustom` | The `name`, `dylink.0`, `target_features` and `producers` sections |
| `WasmLinkTablesTypes` | One list of function types from those of all input files |

Each format is a `Codec` or `Block`: a writer, a reader, a test for the
values that can be written, and a proof that the reader gives back what was
written. Larger formats are put together from smaller ones and get their
proof the same way. The main results are:

- `encode_exact`: if `encode m` gives some bytes, `decode` gives `m` for
  them. This needs no assumption about `m`. `encode` returns an
  error if the format has no room for something, such as an index above 32 bits.
- `Block.among_exact`: a written custom section is found among the module's
  custom sections with the same contents. `view_exact` states it for the
  `dylink.0` section of a finished file.
- `expression_exact`: the instructions of an offset or initial value can be
  read back from the module's bytes.
- `mergeTypes_exact`: each input type stands in the output at its new index,
  and no type is there twice. `call_indirect` compares types, so both are needed.

The reader also accepts what other tools write, such as padded numbers. It
rejects unknown, repeated and misplaced sections.

### Choices

- An element segment is written with bare function indices if its type is
  `ref func` (`functionType`) and every entry is a `functionRef`. Engines without reference
  types read only that form. Such segments are read with that type, as
  the current WebAssembly specification defines them.
- `dylink.0` has to be the first custom section and `metadata.code.*`
  sections have to follow it. `encode` puts these where they belong, puts
  the others last, and returns an error for a different order. The original
  place of a custom section is not kept, so this does not suit `-r` output,
  where relocation sections count the sections before them.
- The number of data segments is written only if one is passive.
  `memory.init` and `data.drop` do nothing useful with the other kinds.
- Types with recursion groups, subtypes, structures or arrays are not
  supported, nor are tables with an initial value. `Module` has no place for them.

### Tests

[The test](../verification/wasm_link_tables.py) links C and C++ with LLD and
Bald: static, shared, threaded, with exceptions and for wasm64. It
reads each module, writes it again, and compares both files in Node
and `obj2yaml`. It also checks that no module cut off within a section
is accepted, and runs a module that was written from nothing.
Wasm64 modules only run in Node 24 or later, which CI has.

## Programs

[The corpus](../verification/wasm_link_programs.py) has 62 cases. Clang or rustc runs each link, as it would
for a user, once with LLD 23 from the pinned Rust toolchain and once
with Bald. Each program then runs in Node. Its output and exit status
must match a recorded file, and its imports and exports must have the
same names with every linker.

| Names | Contents |
| --- | --- |
| `c-*` | C without a library: data, tables, archives, weak symbols, host imports, custom sections, `-r`, wasm64, and options that change the layout |
| `reject-*` | Links that must fail, with the name that the error must give |
| `wasi-*` | C with wasi-libc, as a command and as a reactor |
| `cxx-*` | C++ with libc++, and exceptions across files |
| `rust-*` | `wasm32-wasip1` programs, a panic, `cdylib`, `staticlib` and crates with C code |
| `threads-*` | Shared memory and thread-locals in C, and `std::thread` on `wasm32-wasip1-threads` |
| `shared-*` | A main and a side module that use each other's functions and data |

```sh
apt-get install wasi-libc libc++-18-dev-wasm32 libc++abi-18-dev-wasm32 libclang-rt-18-dev-wasm32
rustup target add wasm32-unknown-unknown wasm32-wasip1 wasm32-wasip1-threads
python3 verification/wasm_link_programs.py                          # LLD and Bald
python3 verification/wasm_link_programs.py --linker lean=PATH --only c-files
python3 verification/wasm_link_programs.py --only wasi- --keep DIRECTORY
```

`--linker` adds a linker, which must accept what the drivers pass. `--keep`
leaves files for the readers and checkers. For each link it has the
arguments in `CASE/LINKER/link-N/command.json`, beside copies of the
inputs and output. Running the arguments there again gives the same bytes.

A few facts about the tools shaped the cases:

- rustc puts `-flavor wasm` before the other arguments.
- Clang 18's wasm64 objects call through 32-bit table indices, and LLD 23
  always makes a 64-bit table, so the result is invalid. These cases
  compile Clang's LLVM IR with the pinned Rust's `llc`.
- Node 22 has no 64-bit tables. The test then links the wasm64 cases without
  running them, and says so. CI uses Node 24.
- Ubuntu's libc++abi for WASI has no exceptions. `cxx/throw_runtime.cc`
  supplies the few functions that throwing and catching need.
- Clang can run a simple constructor at compile time. The variables that
  test constructor order are volatile to prevent it.

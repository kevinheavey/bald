# The Lean WebAssembly linker

This linker is being built by the [WebAssembly streams](lean-linker-roadmap.md#webassembly-streams-20-to-25).
So far it can write and read every table of a finished module.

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

# WebAssembly relocations in the Lean linker

[`WasmLinkReloc`](../verification/WasmLinkReloc.lean) gives the formula, field
and range of each R_WASM relocation type. It covers all 28 types that
Bald accepts, for wasm32 and wasm64. The writer and the checkers of the
WebAssembly linker should share this table.

## Use it

Describe a field with a `Request`: its type, target, addend and `Meaning`,
which holds the addresses and indices from the finished module.

- `Request.fill` gives the bytes to store, or an error.
- `Request.check` says whether bytes from another linker hold the right number.
  It also accepts the short forms that `--compress-relocations` writes.

[`fill_sound` and `Request.check_sound`](../verification/WasmLinkRelocProofs.lean) prove
that a field accepted by either one reads back as the number of the formula.
A filled field has the reserved length. The caller supplies the `Meaning`, so its
values must come from the layout. Nothing here patches the bytes around a
field.

## Types

S is the address of a data symbol, A the addend and P the address of the field.
Slots are places in the indirect function table. MB, TB and TLS are the memory
base, the table base and the start of the thread-local block. "Wide" types
are the 64-bit forms.

| Types | Wide types | Number | Range |
| --- | --- | --- | --- |
| FUNCTION_INDEX_LEB, FUNCTION_INDEX_I32, TYPE_INDEX_LEB, TAG_INDEX_LEB, TABLE_NUMBER_LEB | | Output index | Exact |
| GLOBAL_INDEX_LEB, GLOBAL_INDEX_I32 | | Index of the global, or of the global that holds the address of a function or data symbol | Exact |
| TABLE_INDEX_SLEB, TABLE_INDEX_I32 | TABLE_INDEX_SLEB64, TABLE_INDEX_I64 | Slot | Pointer |
| TABLE_INDEX_REL_SLEB | TABLE_INDEX_REL_SLEB64 | Slot - TB | Pointer |
| MEMORY_ADDR_LEB | MEMORY_ADDR_LEB64 | S + A | Exact |
| MEMORY_ADDR_SLEB, MEMORY_ADDR_I32 | MEMORY_ADDR_SLEB64, MEMORY_ADDR_I64 | S + A | Pointer |
| MEMORY_ADDR_REL_SLEB | MEMORY_ADDR_REL_SLEB64 | S + A - MB | Pointer |
| MEMORY_ADDR_TLS_SLEB | MEMORY_ADDR_TLS_SLEB64 | S + A - TLS | Pointer |
| MEMORY_ADDR_LOCREL_I32 | MEMORY_ADDR_LOCREL_I64 | S + A - P | Pointer |
| FUNCTION_OFFSET_I32 | FUNCTION_OFFSET_I64 | Offset of the function's body, after its size, in the code section's contents, plus A | Exact |
| SECTION_OFFSET_I32 | | Offset of the input's part in the joined custom section, plus A | Exact |

The addend is always in the relocation record. What the field held before has
no effect.

**Fields.** I32 and I64 fields are little-endian. LEB fields always take 5 bytes, or
10 for the wide types, so filling one in moves nothing. A type index is written
unsigned, but block types and heap types read it as signed. Both readings give the same
index (`index_signed`). This only holds for a padded field. With `--compress-relocations`
the linker writes a type index as a signed number ([`WasmLinkFill`](../verification/WasmLinkFill.lean)):
64 in the fewest unsigned bytes is 0x40, which means "no type" in a block type.

**Ranges.** "Exact" numbers must fit the field. In particular, a load's offset
cannot be negative, because an engine does not wrap the sum of the pointer and
the offset. "Pointer" numbers wrap where the program's own arithmetic does, so
`i32.const array-1200` may be negative (`fits_pointer`). A 32-bit field for a
64-bit address has to hold all of it. A signed one may also hold an
address up to 4 GiB, which reads as negative (`fits_narrow`).

## Special cases

- **Thread-local variables.** Each thread has a copy in shared memory, so the
  ordinary address types also give S + A - TLS there. Debug information does
  so in every link. Without shared memory the address is an ordinary one.
- **Missing weak symbols.** The program must find a null address, so the
  addend is ignored. The types relative to MB and TB store minus the base. In a
  shared module or PIE the linker does not know the base, and has to refuse. A missing
  function that is called needs a stub, whose index is an ordinary one.
- **Relative pointers** (LOCREL) keep the distance that they have in the file. So they can't refer to what a loader may replace, such as an exported
  variable of a library without `-Bsymbolic`. All three linkers refuse that, and LLD refuses these types in any movable module.
- **Custom sections** may name code or data that is not in the output. The field
  then holds -1 in debug sections, -2 in `.debug_ranges` and `.debug_loc`, where
  -1 has a meaning, and the addend elsewhere.
- **Shared modules and PIEs.** Absolute addresses in data are only known at run time, and
  `__wasm_apply_data_relocs` stores them. The formula then describes the field
  after that function has run. The test does not cover these fields.

## Where other linkers differ

Results are for the LLD in the pinned Rust toolchain.

- LLD drops the high bits of a number that is out of range. Bald and this
  table refuse the link.
- LLD stores 0 for the relative slot of a missing function in an executable. Code adds
  `__table_base`, normally 1, and gets the first function in the table
  instead of null. Bald did the same until this comparison. Clang reads
  such addresses from a global, so only assembly code is affected.
- Without `--shared-memory`, LLD gives the offset of a thread-local variable even to code
  that asks for its address. Bald gives the address.
- With `--compress-relocations` LLD writes a type index as an unsigned number.
  Block types with an index from 64 on are then wrong, and engines refuse the
  module. Bald writes signed numbers. The Lean linker made the same mistake
  until `type_indices` in [`wasm_link_basic.py`](../verification/wasm_link_basic.py) tested
  it. `Request.check` still accepts both forms.

## What is proved about Bald

[`bald-wasm-reloc-field`](../crates/bald-wasm-reloc-field/src/lib.rs) holds what
Bald does for each type: its encoding, operand, range and slot number, and how to write,
read and shorten its field. The linker, `-r` and incremental links all call it.
[Aeneas](aeneas.md#crates-against-the-reference-linkers) translates it, and the proofs
compare it with `rule` for all 28 types.

- `address_ok`: Bald accepts exactly the addresses that `Rule.fits` accepts.
  MEMORY_ADDR_LEB64 in a 32-bit memory is the one exception, where Bald also
  refuses addresses from 4 GiB on.
- `store_field`: a stored number has the bytes of `Field.encode`. A type index must be below 2^31.
- `read_leb_ok`: reading a LEB128 field gives the number of `Field.read`, or nothing.
- `rewrite_fill`: `--compress-relocations` on a module with filled fields gives
  the bytes that `fillFields` writes with short numbers. `rewrite_ok` says so of the whole function `rewrite`, which first finds these fields.
- `value_ok`: the function offsets that an incremental link patches in data have the
  range and bytes of FUNCTION_OFFSET_I32 and FUNCTION_OFFSET_I64.
- `value_ok`, `body_ok` and `data_ok` of `bald-wasm-patch`: the number of every other field comes from the right table, and a whole body or segment is
  filled in as [the claim about links](wasm-link-claim.md#balds-functions) asks. `patch_ok` proves the same of custom sections other than debug information.

These parts have no proof yet:

| Function | Reason |
| --- | --- |
| `Patcher::offset` and `debug_fields` (`bald-wasm-patch`) | Function and section offsets in code and data, and debug information. The claim about whole links leaves them out, or asks nothing of them. The bytes come from the proved `address`, `slot` and `store` |
| `rewrite_code` (`bald-wasm-segments`) | Bodies with `memory.init` and the like, whose indices of segments may change their length |
| `Patcher::patch` (`bald-wasm-partial-patch`, for `-r`) | Hash maps. The bytes come from the proved `write` |
| `parse_relocations`, `decode_relocations` (`bald-wasm-input-relocs`) | Aeneas cannot join the contexts of the loop that resets chunk ranges through chained iterators ("Could not match the contexts"). They read input and write nothing |
| `rewrite` before its writing loop (`bald-wasm-compress`) | The Aeneas fork gives `sort_by_key` no behavior. The proof takes the edits in order, as `read_leb` finds them |

`bald-wasm-code-relocs` writes no output. Its search for relocations is covered by
`scripts/check-wasm-lookups-aeneas.sh`, and the coordinates after compression by
`scripts/check-wasm-compress-aeneas.sh`. Section offsets (kinds 8, 9 and 22) are not
range-checked, because the sizes of sections already have 32 bits.

## Test

```sh
python3 scripts/check-lean-formats.py --format wasm
```

[`wasm_link_reloc.py`](../verification/wasm_link_reloc.py) writes objects with
every type and several addends, then links them with LLD and Bald: plain, compressed,
with shared memory and as shared modules. It reads the symbols' values from the finished
modules and compares each field with `fill`. It also damages each field, and tries
fields that must be refused.

# PE/COFF relocations in Lean

[`PeLinkReloc.lean`](../verification/PeLinkReloc.lean) says what each
IMAGE_REL type means on x64, i386 and ARM64. It is part of the
[Lean PE linker](lean-linker-roadmap.md#pecoff-streams-14-to-19). A writer and a checker can share it.

`entry dialect machine type` gives one of three answers.

- `none`: the relocation changes nothing (ABSOLUTE).
- `rule`: a formula, such as S + A - (P + 4), and the kind of field that holds the result.
- `refused`: the reason why no linker here supports the type.

`Rule.apply` takes the place, the target, the addend of the relocation
record and the field's old contents. It returns the new contents or an
error. `Rule.rebase` gives the base relocation that the field needs.
The caller finds the target: import thunks, discarded sections and ARM64
branches out of reach need decisions that a single field cannot make.

## What is proved

[`PeLinkRelocProofs.lean`](../verification/PeLinkRelocProofs.lean) reads the
new field as the processor or the loader does.

| Theorem | Meaning |
| --- | --- |
| `Field.write_exact` | The field reads back as the value, and the opcode, registers and access size are unchanged |
| `relative_reaches`, `branch_reaches` | The instruction reaches B + S + A |
| `page_pair` | ADRP with ADD, or with a load or store, forms B + S + A |
| `section_pair` | HIGH12A with LOW12A or LOW12L forms S + A - O |
| `rva_reaches` | The image base plus the field is B + S + A |
| `adr_sets` | ADR and ADRP set the same register to the right address, also if replaced by MOVZ |
| `address_moves` | After the loader moves the image, the field holds the new address |

## Types

[The test](../verification/pe_link_reloc.py) puts every type up to 0x20 in an
object, with many symbols and addends. It links with LLD and Bald, reads the
addresses from the image and computes every field and base relocation again. MinGW's GNU ld checks
the types that it treats in its own way. Bald agrees on every type it accepts.

| Machine | Supported | Refused |
| --- | --- | --- |
| x64 | ABSOLUTE, ADDR64, ADDR32, ADDR32NB, REL32 to REL32_5, SECTION, SECREL, and 0x0e as GNU's 64-bit relative type | SECREL7, TOKEN, PAIR, SSPAN32 |
| i386 | ABSOLUTE, DIR32, DIR32NB, REL32, SECTION, SECREL | DIR16, REL16, SEG12, TOKEN, SECREL7 |
| ARM64 | All others | TOKEN |

GNU as also writes byte, word and long addresses and distances as types 0x0f
to 0x14 on x86. They mean this only in the `gnu` dialect. SREL32 is
Microsoft's name for 0x0e, but no compiler emits it.

To run the test alone, use `scripts/check-lean-formats.py --format pe`.

## Where linkers differ

The test names these cases and does not compare them for the linker that differs.

- **Overflow.** LLD checks only branches and cuts other values to the field.
  The Lean rules, GNU ld and Bald refuse them. On i386 32-bit sums wrap, except
  that GNU ld refuses a REL32 whose addend overflows. Bald does so in its GNU mode.
- **Missing symbols on ARM64.** ADRP cannot reach address zero from an ordinary image
  base. LLD cuts the distance, and the code then reads a wrong nonzero address. The Lean
  rules and Bald put MOVZ in its place.
- **Base relocations.** LLD writes none for ADDR32 on ARM64, so the
  field is wrong if the image moves. GNU ld writes them for absolute symbols and for
  section offsets, which must not move.
- **Branch addends.** LLD combines an addend in an ARM64 branch by OR.
  LLVM's assembler refuses to write one.
- **ABSOLUTE.** LLD refuses it on x64 and ARM64, and GNU ld in a DLL.
- **Absolute symbols.** SECTION gives the number after the last section
  in LLD and zero in GNU ld. SECREL is an error in LLD and gives the symbol's value in
  GNU ld. The caller chooses through `Target.number` and `Target.origin`.

## Bald's own code

[Aeneas](aeneas.md#crates-against-the-reference-linkers) translates
[`bald-pe-reloc-field`](../crates/bald-pe-reloc-field/src/lib.rs) and
[`bald-pe-output-field`](../crates/bald-pe-output-field/src/lib.rs), which compute and
write the fields. Lean proves them against the rules above, with and without
overflow checks. `bald-pe-write-reloc` turns a refusal into its message.

| Theorem | Rust | Meaning |
| --- | --- | --- |
| [`apply_follows`](../verification/aeneas/PeRelocApply.lean) | `apply` | For every machine, type, addend and target, moving or absolute, the field and the base relocation are the rule's. A refusal changes nothing, and Bald refuses exactly what the rule refuses |
| [`gnu_follows`](../verification/aeneas/PeRelocGnu.lean) | `gnu::apply` | Types 0x0f to 0x14 follow the `gnu` dialect |
| [`apply_debug`, `rva_same`](../verification/aeneas/PeRelocDebug.lean) | `debug::apply` | CodeView follows the rules, except that a section offset of a target without a section leaves the addend |
| [`clear_follows`, `width_entry`](../verification/aeneas/PeRelocDiscarded.lean) | `discarded::clear` | For GNU ld the field of a discarded target becomes zero, or one in a DWARF range list. For LLD it stays. Its width is the rule's |
| [`apply_unresolved`, `write_null_call`](../verification/aeneas/PeRelocForced.lean) | `forced` | The fields that Bald cuts on purpose hold the low 32 bits of the rule's value |
| [`range_follows`, `absolute_follows`, `jump_follows`](../verification/aeneas/PeRelocThunk.lean) | `thunk` | Each instruction of a range thunk or jump is the rule applied to an instruction with an empty field |

The theorems assume what the callers ensure:

- The image base is a multiple of 4 KiB, addresses are below 2^62 and
  section offsets below 4 GiB. Addresses in `jump` are below 2^63.
- The list of base relocations is not full.
- The caller gives an absolute symbol in CodeView no section offset.

One difference remains. For an i386 debug RVA beyond 32 bits the rule wraps, while Bald
refuses it. No PE32 image is that large.

Other proofs in [Bald's catalog](aeneas.md#crates-against-the-reference-linkers) cover
the rest: the short path of `bald-pe-image-relocations`, which applies most fields of
x64 code, GNU ld's overflow check and its own short path for REL32, the import thunks,
the addresses that MinGW's runtime completes, and the `.reloc` table.

These parts have no theorem:

- `route` and `route_absolute` in `bald-pe-range-thunks` choose a thunk and write no bytes.
  The choice needs a theorem about layout, which one field cannot state.
- Choosing the target of a relocation reads the symbol table through hash maps and
  threads, which Aeneas cannot translate.

## Deliberate departures

Bald departs from the rules in a few places that depend on more than the type.
A checker of Bald's files must allow for them.

- A DWARF address of another DWARF section becomes an offset in
  that section. LLD and GNU ld write an address, which no debugger can use.
- A direct call to a missing weak function on x64 is cut to the field. The program tests
  the function's address first and never makes the call.
- `/force:unresolved` cuts RVAs and distances to missing symbols, as LLD does.
- MinGW's runtime fixes some ADDR32 fields itself at startup, so Bald lets those overflow.

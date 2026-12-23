# Mach-O relocations in Lean

This is stream 29 of the [Lean linker roadmap](lean-linker-roadmap.md). It
says what every arm64 and x86-64 relocation means, for the future Mach-O
linker and for anyone checking a finished image.

| Module | Contents |
| --- | --- |
| [`MachoLinkRelocRecord`](../verification/MachoLinkRelocRecord.lean) | Decode the eight-byte records, check their shape, and join ADDEND and SUBTRACTOR with the record after them |
| [`MachoLinkRelocField`](../verification/MachoLinkRelocField.lean) | Write and read each kind of field: numbers, PC-relative numbers, `bl`, `adrp`, and the low 12 bits in `add`, loads and stores |
| [`MachoLinkReloc`](../verification/MachoLinkReloc.lean) | The formula of each type, and `apply`, which gives the bytes to store or the pointer that dyld must fill in |
| [`MachoLinkRelocProofs`](../verification/MachoLinkRelocProofs.lean) | The guarantees below |

## Using it

1. Take the fixups of the [object reader](macho-link.md#reading-files). It
   keeps records as it finds them, so `apply` checks their shape. `fixups` here
   decodes a table with those checks and the proof below, and the test
   compares the two on every table.
2. After layout, the linker describes its choices in a `Context`: each
   symbol's address, stub and cells, and where parts of input sections went.
3. `apply` handles one fixup. It returns `Patch`es, which may include the
   opcode before the field, or a `Pointer` for the chained fixups or opcodes.

Whether a symbol gets a GOT cell is the linker's choice. With `slot := none`,
`apply` turns the load into a computation of the address (`ldr` to `add`,
`movq` to `leaq`). It refuses that if the symbol is absolute, is in another
image, or can be replaced by dyld. Thread-local loads work the same way.

## What is proved

- `fold_records`: splitting a fixup into its records and joining them again
  gives the same fixup, and leaves the records after it alone.
- `rule_total`: every type with a legal shape has a formula, except
  SUBTRACTOR, which becomes part of the UNSIGNED after it.
- `Form.read_write`: a written field reads back as its target. `insert_other`
  says that the instruction's other bits are unchanged.
- `apply_means`: an accepted fixup has a legal shape, and its bytes, or its pointer, state the value of
  its formula. Nothing outside the field changes except an x86-64 opcode.
- `arm64_load` and `x64_load`: after a GOT or thread-local load the register
  holds the symbol's address, with the cell or without it, wherever the image
  is loaded.

These take the `Context` as given. That it matches the layout is for the
linker's own proof.

## Not covered

- **32-bit ARM.** Bald links armv7, but the Lean linker's types are for
  64-bit files.
- **POINTER_TO_GOT with eight bytes, not PC-relative.** LLD and Bald refuse it.
- **DTrace probes.** Calls of `___dtrace_probe$...` become `nop`s. That is
  a rule about names, not about a relocation type.
- **Optimization hints** (`LC_LINKER_OPTIMIZATION_HINT`) shorten finished
  code. Skipping them is correct.
- **Frames without relocations.** x86-64 objects leave out some of the
  relocations in `__eh_frame`. `MachoLinkFrames` reads those frames in the
  object's own address space.
- **Writability.** `apply` returns a pointer in read-only data. The writer of
  dyld's tables must refuse it.

## Tests

[`macho_link_reloc.py`](../verification/macho_link_reloc.py) links assembly, C and
C++ objects with `ld64.lld` and Bald. It reads from each image where symbols,
stubs and cells went, applies the Lean rules to the input, and compares every
byte and every dyld pointer. The objects contain every type. Run it with

    scripts/check-lean-formats.py --format macho

It also damages objects and checks that Lean refuses them, with this decoder
and with the reader's. The test lists which
linkers accept each one anyway. Three faults of LLD 23 are kept out of the
comparison, and only Bald links those objects:

- It has dyld move pointers to absolute symbols, and relaxes GOT loads of them
  on x86-64. The value then changes with the load address.
- On arm64 it takes the start of the nearest symbol for a function's exception
  table, even if the frame points further in.
- It checks two bits too many of an ADRP distance, so a distance over 4 GiB is
  cut off without an error.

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

## Bald's own code

[Aeneas](aeneas.md#crates-against-the-reference-linkers) translates
[`bald-macho-reloc-field`](../crates/bald-macho-reloc-field/src/lib.rs), which computes and
writes the fields, [`bald-macho-reloc-target`](../crates/bald-macho-reloc-target/src/lib.rs),
which finds the address of a target, and the iterator of `bald-macho-read` that joins
records. Lean proves them against the definitions above, with and without overflow checks. All of it is one entry, `macho-reloc`, for
`apply_relocs_arm64` and `apply_relocs_x86_64`.
The loop over a section's relocations is there too. `bald-macho-reloc` answers what the relocations name
and turns a refusal into its message.

| Theorem | Rust | Meaning |
| --- | --- | --- |
| [`pairs_exact`](../verification/aeneas/MachoRelocPairs.lean) | `paired_relocations` | For any table that `fold` accepts, the iterator gives the same fixups in the same order |
| [`instruction_symbol`](../verification/aeneas/MachoRelocArm64.lean) | `arm64::apply` | Every instruction type and POINTER_TO_GOT is `apply`, with a cell or relaxed. A call may go to a thunk instead |
| [`pointer_symbol`, `pointer_section`](../verification/aeneas/MachoRelocSigned.lean) | `arm64::apply` | UNSIGNED and AUTHENTICATED_POINTER. The field holds the address, and dyld's tables have the rest |
| [`relative_symbol`, `relative_section`](../verification/aeneas/MachoRelocX64Aim.lean) | `x86_64::apply` | Every PC-relative type, also with an immediate after the field, and `movq` relaxed to `leaq` |
| [`absolute_symbol`, `absolute_section`](../verification/aeneas/MachoRelocX64Aim.lean) | `x86_64::apply` | UNSIGNED |
| [`arm64_selector`, `x64_selector`](../verification/aeneas/MachoRelocSelector.lean) | both | A call of `_objc_msgSend$...` is a call of a symbol at its stub, which is how the reference defines it |
| [`difference_symbol`, `difference_section`](../verification/aeneas/MachoRelocDifference.lean) | `difference::store` | A SUBTRACTOR and its UNSIGNED, on both architectures |
| [`table_is`](../verification/aeneas/MachoRelocTable.lean) | `section::apply` | All relocations of a section, one after another in place, leave the bytes that the claim computes from the object file, or an error is reported |
| [`apply_is`](../verification/aeneas/MachoRelocApply.lean) | `apply_relocs` | The same for the function that a link calls, given what its tables have for each relocation (`Ready`). `symbol_law` and the laws below give that |
| [`arm_near`, `x64_near`, `difference_near`](../verification/aeneas/MachoRelocNear.lean) | each of the above | A relocation touches only its own bytes, also if it is refused |
| [`new_is`](../verification/aeneas/MachoRelocSites.lean) | `Site::new` | Remembering the last symbol changes no answer |
| [`known_symbol`, `known_section`, `known_own`](../verification/aeneas/MachoKnown.lean) | `KnownAddresses` | An address from the table is the one that `reloc_target` finds, if the table has the places of sections and names |
| [`tells`](../verification/aeneas/MachoKnownTables.lean) | `find_moves`, `find_address` | The rows and cells that `KnownAddresses::new` fills in are right, if each thread writes the result of these two functions to its own place |
| [`symbol_law`, `section_law`](../verification/aeneas/MachoRelocLookups.lean) | `Site` | What a relocation names has the address, stub and cells that Bald's tables have for it |
| [`home_is`, `answers_is`](../verification/aeneas/MachoRelocWorld.lean) | `definition`, `Site` | What Bald takes for a symbol's definition, stub and cells is what the claim resolves it to, if [Bald's tables](../verification/aeneas/MachoRelocWorld.lean) have the link's names and places (`Tables`, `Cells`) |
| [`other_is`](../verification/aeneas/MachoRelocStrings.lean), [`plus_is`](../verification/aeneas/MachoRelocApart.lean) | `other_string`, `symbol_plus` | An offset from a symbol leads to another string exactly if it leaves the symbol's own string and a string of that section has the place, which then goes where that string went |
| [`difference_is`](../verification/aeneas/MachoRelocStrings.lean), [`distance_is`, `minus_is`](../verification/aeneas/MachoRelocApart.lean), [`atom_is`](../verification/aeneas/MachoAtomStarts.lean) | `difference_string`, `behind`, `symbol_minus`, `same_atom` | The same for a difference, and when it counts from the field |
| [`symbol_answers`](../verification/aeneas/MachoRelocRuns.lean), [`minuend_is`, `far_is`](../verification/aeneas/MachoRelocMinus.lean), [`view_same`, `view_covers`](../verification/aeneas/MachoRelocSpots.lean) | all of these | What a relocation of each kind names has the address, cells and stub that the claim gives it, if pieces and tables are right (`Tables`, `Cells`, `Strings`, `Spots`, `Source`) |
| [`ends_law`](../verification/aeneas/MachoRelocEnds.lean) | `SectionLink::ends` | Both ends of a difference |
| [`arm_symbol_ready`, `x64_symbol_ready`, `arm_section_ready`, `x64_section_ready`](../verification/aeneas/MachoRelocReady.lean), [`arm_selector_ready`, `x64_selector_ready`](../verification/aeneas/MachoRelocStub.lean), [`symbol_pair_ready`, `section_pair_ready`](../verification/aeneas/MachoRelocPairReady.lean) | all of these | The tables have what `apply_is` needs for each kind of relocation (`Ready`) |
| [`valid_is`](../verification/aeneas/MachoRelocThreads.lean) | `validate_tlv` | A thread-local load without a cell needs a thread-local definition |
| [`symbol_is`](../verification/aeneas/MachoTargets.lean) | `reloc_target` | A symbol's address is that of the definition that the reference's `home` finds, and Bald refuses a symbol without one |
| [`section_is`, `start_is`, `literal_is`, `own_is`, `ends_symbols`](../verification/aeneas/MachoTargets.lean) | `bald-macho-reloc-target` | Where a section went and was, when a place in a divided section is refused, and that an unwind record names its own file's copy |

Both sides refuse the same relocations, unless a point below says otherwise. Bald notes a value that doesn't fit its field and goes on, to report all of them in the end. A theorem is
about a link of which it is known beforehand whether that happens (`Noted`). If it doesn't, the place that notes it is never reached (`Unreached`). The theorems
assume what other code ensures:

- Addresses are below 2^62. The reader has checked that a field is in its section and that
  a record has a legal shape.
- No two relocations of a section share a byte. In the 1,045 objects of the link tests, with 191,942 fields, none do.
- An instruction is one that its relocation type is for. Neither Bald nor LLD checks all of its opcode.
- Bald's answers about a symbol are the reference's `Context` (`Symbol` and `Section` in
  [MachoRelocNames](../verification/aeneas/MachoRelocNames.lean)). `MachoTargets` proves that
  for the address of S. Cells and stubs are lookups in hash maps.
- `collect_pointers` in `bald-macho-link-util` refuses a pointer of four bytes in an image that slides, and a
  signed pointer to a constant. `tls::check` refuses an ordinary reference to a thread-local
  variable, and the offsets in descriptors are written afterwards.

Bald differs from the reference here, on purpose:

- A GOT or thread-local load with an addend and no cell computes S + A, like LLD.
  The reference refuses it.

### Offsets into strings

Strings are placed one by one, so an offset from a symbol in a section of strings can lead to a string that is no longer next to the symbol's own.
`Pieces.apart` in [MachoLinkLive](../verification/MachoLinkLive.lean) says what it means:

- Up to and including the end of the symbol's own string, it counts from the symbol.
- Beyond, it means the string that has the place, or the last string for the end of the section.
  LLD and Apple's linker count from the symbol there, so they can reach something else (`c-labels-inside` in [the test programs](macho-programs.md)).
- If no string of the section has the place, it counts from the symbol, too. So it does for symbols that another definition can replace, and on x86-64
  for all external ones, as in Apple's linker.

In a difference, an assembler states `name - .` as the distance from the last symbol before the field, so the field of a Swift descriptor with a name 8 bytes
into it holds -8. The object doesn't say whether that or the string 8 bytes earlier is meant. If either reading stays in the symbol's own string, that is it, since
nobody asked for another one. Else the offset counts from the field, or from the symbol if the field's reading leads to no string. "The last symbol" is one in the same atom. An
explicit `name+8 - _other` with another symbol in between counts from `name` alone.

ld64.lld doesn't do that for differences: its result can be a place in the wrong string, if the right one has no symbol and went into another file's copy.

A relocation by section number has only the address, so where one string ends and the next starts it means the next. Clang names the symbol whenever there is an offset.
Offsets from symbols elsewhere (numbers, other constants, variables, functions) always count from the symbol. Bald can keep several strings in one piece if none
of them has a copy. `Stays` covers that. The pieces that the claim cuts at the same place are proved to be the same strings (`stays_joined` in
[MachoLinkBaldStrings](../verification/MachoLinkBaldStrings.lean)).

The proofs assume that the pieces of a section are next to each other in the order of their addresses (`Sorted`), and that strings are in the file (`Cut`).
`apply_covers` in [MachoLinkRelocCovers](../verification/MachoLinkRelocCovers.lean) leads from what Bald's tables say to the claim's `Context`: a relocation means the
same in both if they agree about each address that it asks for (`Asks`).

### From a section to the claim

`Serves` in [MachoRelocStage](../verification/aeneas/MachoRelocStage.lean) says that Bald's tables have what a fixup of the claim's asks for. [MachoRelocServes](../verification/aeneas/MachoRelocServes.lean)
proves it for symbols, calls through thunks, selector stubs, sections and differences. Then:

| Theorem | What it says |
| --- | --- |
| [`job_is`](../verification/aeneas/MachoRelocJobs.lean) | A section is filled in if it has relocations, bytes in the file and a place that isn't another's |
| [`section_done`](../verification/aeneas/MachoRelocStage.lean) | `apply_relocs` fills in each field of one of Bald's sections as the claim computes it |
| [`atom_fixups`](../verification/MachoLinkBaldFields.lean), [`through_piece`](../verification/MachoLinkInPiece.lean) | A piece of the claim's has the section's fixups in its range, and each gives the same as in the section |
| [`piece_stage`](../verification/aeneas/MachoRelocStage.lean) | `Fields` and `Bytes` for each such piece, if the file has what `apply_relocs` left, save for pointers and hints |
| [`cells_stage`](../verification/MachoLinkBaldCells.lean) | `Cells`, if liveness keeps what fields refer to and each stub, thunk and cell leads to its symbol |

What these ask about an object follows from [what reading and cutting prove](macho-link-claim.md#cutting-sections-into-pieces) (`Held.Means`, `CutFrom`), by
[MachoRelocRead](../verification/aeneas/MachoRelocRead.lean): a row of the symbol table stands for one symbol of the claim's (`named_read`, `row_once`), the pieces are in order and have whole
strings (`order_is`, `run_is`, `cut_is`), and the records of a piece join to its fixups (`fold_read`). `Owes` lists what the choice of definitions has to add about a name.
The image has each byte of a piece where Bald's piece went (`spots_is`), given `Parted`: that Bald's placements say where a part of an object went.
With `Shown`, that the image has the strings that Bald gave a place and no others, both mean the same by a place in a string ([`strings_is`](../verification/aeneas/MachoRelocPlaced.lean)).
What a difference assumes about its section follows too ([`source_is`](../verification/aeneas/MachoRelocSource.lean)), if the sections of an object file don't overlap.
[MachoRelocExample](../verification/aeneas/MachoRelocExample.lean) shows all of this on an object with a call, two strings and a pointer,
and [MachoRelocFieldExample](../verification/aeneas/MachoRelocFieldExample.lean) runs `apply_relocs` on its data section: the file then has what the claim asks.

A thunk is the stub of its field in the claim (`call_filled`). Bald plans the thunks of an output section in `place_islands`, and `route` writes and uses them:

| Theorem | What it says |
| --- | --- |
| [`islands_are`](../verification/aeneas/MachoThunkPlaces.lean) | Each branch gets a thunk that one branch to the same target writes. The thunks lie between the end of an atom and what followed it, and none overlaps another |
| [`site_is`](../verification/aeneas/MachoThunkRoutes.lean) | Branches share a thunk only for the same name without an addend, or for the same symbol of one object with the same addend |
| [`thunk_beside`](../verification/aeneas/MachoThunkRoutes.lean) | Once Bald has moved the atoms, no thunk lies on one |
| [`thunks_arrive`](../verification/aeneas/MachoThunkRoutes.lean) | `route` sends a branch to its target, or to a thunk where the file has code that jumps there, if the file keeps what each writer wrote |
| [`code_leads`](../verification/MachoLinkThunkCode.lean) | Such code leads to the symbol, as the claim's `Leads` asks |

They take from the rest of the link that branches with the same name or symbol get the same address (`agree`), and that atoms don't overlap.

Stubs and cells are lists: entry `i` is for name `i`.

| Theorem | What it says |
| --- | --- |
| [`stubs_placed`, `names_placed`, `owned_placed`](../verification/aeneas/MachoCellPlaces.lean) | Bald's tables give each stub and cell the address of its entry, by name, or by symbol for one that only its object sees |
| [`stubs_written`](../verification/aeneas/MachoStubLoop.lean) | `write_stubs` writes the claim's stubs one after another, each for the cell of its name |
| [`stubs_lead`](../verification/MachoLinkThunkCode.lean) | So each stub leads to its symbol (`Assigned.Written.stubs`), if the cells do. [Stream 152](lean-linker-roadmap.md#stream-152-mach-o-pointers-exports-and-startup) proves that of the cells |

The claim asks for offsets in thread-local descriptors at once. Bald relocates them to addresses first, and
[`offsets`](../crates/bald-macho-reloc-field/src/descriptor.rs) then changes the third word of each. [`descriptors_filled`](../verification/aeneas/MachoDescriptors.lean)
proves that it leaves the claim's numbers, and [`apply_lowered`](../verification/MachoLinkInThreads.lean) that these are what the claim asks for.

These parts have no theorem:

- That the pieces and tables of a link are right, which the other streams prove (`Tables`, `Cells`, `Strings`, `Spots`, `Source`, `Passes`), and that the relocations are what
  the Lean linker accepts (`Sound`, `Inside`, `Reaches`).
- That the file has the relocated sections, with nothing changed later but pointers that dyld fills in, words of hints and thread-local descriptors.
- The loops around `find_moves`, `find_address` and `place_islands`, which run in threads or go through all sections, and the later rounds of `Planner::extend`.
- `dtrace` follows a rule about names, and `arm::apply` is for 32-bit ARM. The reference has neither.
  [MachoBranch](../verification/aeneas/MachoBranch.lean) covers the ARM branches.

The proofs found six faults, which are fixed:

- A difference from a section to a string looked for the string without taking off
  the section's address in the object file, and could reach another string.
- An ADDEND before a pointer was ignored when choosing its string, and was missing from a dyld bind.
- A signed pointer to an absolute symbol stayed unsigned without an error.
- A pointer one past the end of a string (`"abc" + sizeof "abc"` in C) came out as the start of the string that followed in the object, wherever that
  went. The claim and the Lean linker had the same fault. The end of the section, seen from an earlier string, was the first string's place plus the
  offset, not the end of the last one.
- A thread-local variable that is marked weak but isn't global was refused if another file has a global variable of the same name that isn't
  thread-local. Only a global definition can be another file's. A thread-local reference to the Mach header (`___dso_handle`) wasn't refused.
- `name+8 - .` could lead to the wrong string. That happened if the string there has no symbol and went into another file's copy, while the one before it stayed with
  `name`. `-dead_strip` could drop the string. The claim allowed a wrong place too, if the offset less the way to the field was before the section.

## Not covered by the reference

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

# What each stage owes to the claim about a whole link

[The claim](link-claim.md) for links with the system stages is about a finished file. [Stream 120](lean-linker-roadmap.md#stream-120-stages-for-all-kinds)
splits it into one statement for each stage of Bald, so that streams can prove them separately. Each statement stands in a file of its own, speaks
about plain records and not about translated Rust, and is computed. A test runs it on what Bald's own code returns, before anybody proves it.

| Stage | Statement | Test | State |
| --- | --- | --- | --- |
| Shared libraries as inputs (121) | `LibraryClaim` in [LibraryStage](../verification/LibraryStage.lean) | [library_stage.py](../verification/library_stage.py) | Ready to prove |
| Slots (123) | `Slots.Claim` in [SlotStage](../verification/SlotStage.lean) | [slot_stage.py](../verification/slot_stage.py) | Ready to prove |
| Dynamic tables (124) | Written by stream 124 | | |
| Layout (125) | `LayoutClaim` in [ImageStage](../verification/ImageStage.lean) | [image_stage.py](../verification/image_stage.py) | Ready to prove |
| Contents (126) | `ContentsClaim` in [ContentsStage](../verification/ContentsStage.lean) | [contents_stage.py](../verification/contents_stage.py) | Ready to prove |
| Selection (122), unwinding (127), arguments (128) | | | Next, in this order |

## The join

[ClaimStages](../verification/ClaimStages.lean) proves `SystemEquivalentIf` for every `Pipeline` whose stages meet their claims (`join`). A pipeline has
five functions: `select`, `scan`, `place`, `write` and `finish`. The claims compare what they return with the reference's `Selection`, `Slots` and `Places` through
`Meanings`, which the streams fill in. Still to be shown for Bald is that its [driver](aeneas.md#the-elf-driver) is such a pipeline.

- A claim starts from `Ready`: what the earlier stages have established. No stage needs to know how another one is proved.
- `Owes` says that a stage delivers its conditions about each file that `write` returns. 124, 126 and 127 each write a zone of their own, so their
  statements should be about every file with their bytes in it. `write` then only has to put the zones together.
- `Refuses` is about the whole link. Bald refuses a use of `__tls_get_addr` that nothing defines only when it writes the section.
- `Meanings.on` limits the links, for example to those without two names of the same hash.

### Who owes which condition

`owners` lists each condition of `Case.conditions` with one stage, and `every_condition` stops compiling if the lists differ. The owner is the last stage that the condition depends on,
so it needs facts from the others:

| Condition | Owner | Needs from others |
| --- | --- | --- |
| `sections` | 126 | 125: address, alignment, access, thread-local template, notes, zeros. 123: a slot for each unchanged instruction. 127: nothing, since unwind records have their own condition |
| `addresses` | 125 | 122: the kept sections are sections of the program |
| `overlaps` | 125 | |
| `kept sections` | 125 | 122: the roots are kept. 125 gives each kept section a place |
| `entry point` | 125 | 122: the definition of the entry name |
| `constructors` | 124 | 125: the parts in order without gaps, and the names at their ends. 124 writes the tags |
| `startup routines` | 126 | 125: the parts in order. 124: DT_INIT and DT_FINI. 126 fills the gaps with NOPs |
| `section ranges`, `startup tables` | 125 | |
| `names of the linker` | 126 | 125: every value but those of `__rela_iplt_start` and `__rela_iplt_end`, which depend on the relocations that 126 writes |
| `startup relocations` | 126 | 123: which functions need a resolver. 125: the place of the table |
| `written words` | 126 | 125: slots and data that the loader fills are writable |
| `GOT words` | 126 | 125: the GOT shares no word with a variable |
| `unwinding` | 127 | 125: addresses of functions and of the records. 123: slots for personality routines |
| `dynamic section`, `loader flags` | 124 | 128: the options. 121, 122: the libraries that are kept |
| `dynamic names`, `hash tables` | 124 | 125: the places of the tables |
| `processor features` | 126 | 79, 122: the properties of the inputs. 125: the two headers for the note |
| `exports` | 124 | 125: symbol values. 122: which names are exported |
| `dynamic symbols` | 124 | 123: which names a relocation asks for |
| `copied variables` | 124 | 123: the copies. 125: their places |
| `resolvers` | 126 | 123, and 125 for the addresses |
| `protection` | 126 | 125: the segment and what lies in it. 126 decides which words are bound late |
| `program headers`, `pages` | 125 | |

Two more facts have no condition of their own. `File.open` has to succeed (`Completes.opens`): 124 owes tags and version tables in the right form, 125 segments that do not overlap,
and 126 readable relocation tables. And the `Extends` of the last step belongs to [89](aeneas.md#headers-of-an-ordinary-elf-file), whose proof should hold for every kind of output.

## Shared libraries as inputs

`Library` is what Bald knows about a library after reading it: its own name, the needed libraries and where to look for them, a definition for each name
that a reference can have (`x` for the default version, `x@V` for each), and the names that it needs. `Library.Reads` compares this with
`SharedFile.read` of the reference. A definition carries what later stages use: version, binding, visibility, kind, address, size, alignment, whether it
is read-only once loaded, and how it meets a tentative definition of the program.

`LibraryClaim` says, for a function that reads a library:

- `sound`: what Bald reads agrees with the reference, if the library is `intact` and its hash table finds its definitions. Bald looks names up through
  `.gnu.hash`, as the loader does. Two of 686 system libraries have version names that were changed later, so that their tables miss them.
- `complete`: Bald reads what the reference reads, if the tables have the form of the ELF specification (`tidy`).

Two differences are no faults. Bald keeps the definition of a version (`LibrarySymbol.marker`), which is no symbol of the program. And it checks more of the tables.

To prove it, wrap the translation of `SharedObject::parse_with_policy` in a function that returns a `Library`. `definitions` comes from
`Definitions::keys` and `SharedObject::definition`, `grows` and `replaces` from `enlarges_common` and `displaces_common`, and `align` from `copy_alignment`, as in
[show_library](../crates/bald-dynamic/examples/show_library.rs), which the test runs. `Definitions` fills its records lazily through atomics and raw
pointers, so the lookup needs a model, like the index over merged fragments ([assumptions](lean-linker-roadmap.md#stream-10-rust-equivalence)).
Which libraries Bald keeps depends on the definitions of all inputs. `Resolved.loads` states it, and it belongs to the stage that selects files (122).

On 2026-12-24 it held for all 686 libraries of an Ubuntu 24.04 system and for 400 random ones. Of 9,000 copies with one changed bit in a table, those
that both read and that are `intact` agree, and Bald refuses none that is `tidy`.

## Slots

`Slots` is what the scan of the relocations asks for: words of the GOT, functions with a PLT entry, names of libraries that get a fixed address in this file (a copy or
a PLT entry that all modules use), and words of input sections that the loader fills. `Enough` says that every relocation of a kept section then has a way
to its target. It does not mention the reference's plan, because a linker can choose other slots.

A linker can also change an instruction so that it needs no slot. `changes` says for which relocations Bald does that. The others need theirs. The later stage that
writes the instructions uses the same function, so scan and writer cannot disagree. The code before a relocation limits what may change (`changeable`, `simpler`).

`Slots.Claim` says that the slots are enough whenever the scan succeeds, and that it succeeds if the reference accepts all relocations. Stream 86's
`program_section` and `library_section` already say which uses and slots each relocation adds. What is left is to show that these give `serves` for each case,
and that one slot serves all relocations of the same kind and name.

The scan's own result can't be printed without a change to Bald, so the test reads the slots from finished files: the words in the sections of the GOT, the entries in the
sections of the PLT, and the loader's relocations. It does not follow the code to find them. On 2026-12-24 the slots of 750 files of Bald and 738 of GNU ld were
enough: small C and C++ programs in most kinds of output, and random links. Then it leaves out one slot at a time. That breaks a relocation for 2,690 of 4,953 slots of Bald, for
example. The rest have another way or are not used by the kept code. For one file of Bald and 12 of GNU ld, the search for the places of sections fails, so the test says nothing about them.

## Layout

`LayoutClaim` is about a function from a `LayoutInput` to a `LayoutResult`, for every kind of output. It gets the setting (library or program, whether the image moves, RELRO,
eager binding, stack), the input sections, the slots and tables that the linker adds, and the names of the linker that somebody uses. A slot or table is an `Extra`: which one it is, its size and its alignment.
123 supplies the sizes of `words`, `callWords`, `callCode`, `resolverWords`, `resolverCode`, `copy` and so on, and 124 those of the dynamic tables. What follows from the kind
is part of the statement: who writes there and when (`Table.change`), and which program header leads there (`Table.header`).

The result has output sections (`LayoutRoom`), the places of the contents in them, the places of the rooms in memory and in the file, the program headers, the thread pointer, and the values of the names.
`LayoutResult.conditions` names what has to be right:

- **Contents of the rooms**: everything has a place of its own, with its alignment, in a room with the right access. Constructors, `.init` and `.fini`, sections with `__start_x`,
  and the tables of GCC's startup files are in order, and without gaps where somebody walks them.
- **Places of the rooms**: alignment, access, bytes in the file or zeros from the loader, no overlap in memory or in the file, and nothing writable among constants.
- **What the loader reads**: segments in order with pages of their own, the table of the program headers, PT_TLS with the thread pointer, notes, stack, RELRO, and a header for each table that needs one.
- **Names of the linker**: `_etext`, `_edata`, `_end`, `__start_x`, `_DYNAMIC` and the others have the places that programs expect.

`Change` says when contents can change: `never`, `early` (RELRO protects them), `always` (it must not) or `free` (both are fine). The three words before lazily bound slots are `free` in a room that is `always`.
The statement asks for no address, no order of rooms and no choice of the reference. It is stricter than `Means` in these points:

- The alignment that a LOAD states has to be a page or more, and offset and address have to agree modulo it, because glibc refuses other libraries. If the image moves, it has to cover the alignment of each room.
  `Means` says nothing about this field.
- A copied variable that the program can write is not under RELRO. `Case.guarded` leaves copies out.
- Rooms do not share bytes of the file, which the writers need.

Constants can be in a room that changes if a writable section of the same output name is there too, even an empty one (`drawn`). GNU ld, LLD and Bald agree on this.

**What it leaves to others.** Merged constants and unwind records have no `Piece`: 84 and 127 say where an entry is in its room (`LayoutRoom.pool`). The values of ordinary symbols and the entry point follow from the places of the pieces
(85b). 122 says which sections are kept, 89 that the file has these headers, and 126 that gaps in `.init` hold NOPs.

**What follows from it.** `LayoutInput.of` makes the input from a `Selection`, the kept sections, the slots and tables, and `Laid` says how `Places` come from the result.
Then the statement gives every condition that 125 owes, and more:

- [ImageStageProofs](../verification/ImageStageProofs.lean): `pages`, `program headers` (`headers`), and that a loader can map the file (`readable`, for `File.open`), if the file has the layout's headers (`Shown`, from 89).
- [ImageStageJoin](../verification/ImageStageJoin.lean): `addresses`, `overlaps`, `kept sections` (`keeps`), `section_ranges`, `startup_tables` and `entry_point`.

- [ImageStageFewer](../verification/ImageStageFewer.lean): Bald can keep a section that the program does not need, for example `.stapsdt.base` for the notes of debuggers, as GNU ld does.
  Data with a name that a library dropped by `--as-needed` defines too is another example.
  A layout that is right for these sections too is right for the program alone (`fewer`), if nothing looks for them by name.

Their hypotheses name what other streams have to supply:

- 122 (`Chosen.lost` of 120): the roots are kept, and so are all parts of a table that somebody walks.
- 120: the sections of a `Selection` are in order (`orderly`), and none is there twice (`distinct`). `--wrap` and `--exclude-libs` give the sections other numbers in the reference than in the user's file.
  The loaded ones keep their order, which the test uses.
- 84 (`Asked`): merged parts have places in the order of the table, the first one at its start (`merged`). A room with merged constants has a part with constants (`pools`). No section with `SHF_LINK_ORDER` describes
  a merged one (`plain`).
- 85b (`entry_point`): the entry address is the address of the section of the entry symbol plus the symbol's offset there.

**The test.** A build with `--features bald-env/test-hooks` writes the finished layout of a link to the file that `BALD_INTERNAL_TEST_LAYOUT_DUMP` names. Shipped builds don't have this.
The test compares it with the inputs and the options, for the programs of the tests about whole links, two with alignments and data of all kinds, and random links, in GNU and LLD mode and with options such as `-z separate-code`,
`-z noseparate-code`, `-z norelro`, `-z now`, `-z max-page-size`, `-z rodynamic`, `-z pack-relative-relocs` and `--no-rosegment`. The sizes of rooms without inputs are Bald's own, so `sizes` only
means something in a proof, and tentative definitions are not listed. On 2026-12-24, 797 layouts were right, and each of 1,150 copies with one change broke exactly the condition that is about it.
The test also compares the input sections of each layout with those that the reference selects, and checks the hypotheses about 120 and 122 on them:
674 of 768 layouts have a counterpart there, the reference refuses the options of the other 94, and nothing differs.
The test found two faults in GNU mode, which are fixed: a read-only section without contents drew `.note.ABI-tag` and `_edata` behind `.bss`, and in a program without any data `_end` lay before the last slots of a
lazily bound `.got.plt`.

To prove it, stream 85's `OrdinaryStage.placed` is the start: it covers the order and the addresses of an ordinary GNU link for any image base. Missing are the end of RELRO, the headers besides the LOADs, PT_TLS of
libraries, `.plt.got` and `.plt.sec`, `-z noseparate-code`, and LLD mode.

## Contents

`ContentsClaim` is about a function that writes section contents, words of the GOT, PLT code and the loader's relocations. It gets the program, the kept sections,
the places from the layout and the slots with their keys, and changes only its own `zone` of the file.

- `filled`: each slot does what its key asks for (`Spots.Filled`), also a slot that no kept code uses. `holds` has one case for each kind of slot, in the
  words of `Means`: `points`, `initial`, `general`, `self`, and `calls` for a PLT entry.
- `delivers`: the conditions that [126 owes](#who-owes-which-condition), about each later file with the same bytes in the zone.

The way there: `Slots.Enough` gives each relocation its slot, `filled` says what is in it, and the proofs of 87 say which number a field gets for a given address. Then each
relocation meets `Case.field` or `Case.access`. `Before` stands for what the layout has established. It is a parameter until 125 has its statement.

[The test](../verification/contents_stage.py) looks at every word of the GOT and every PLT entry of a file and asks for a name of the program that explains it. On 2026-12-24 it
explained all of them in 583 files of Bald. It also noticed each of 73 changed words. GNU ld leaves unused jump slots, so its files are not part of the test.

## Differences that the tests of this stream found

These are open. A file that shows one is not a gap in the statement.

- **Distances in data, in Bald and GNU ld 2.42.** A program with `.data; .long v-.` or `.quad v-.`, where a library has `v`, gets a dynamic R_X86_64_PC32 or PC64 in GNU
  mode. glibc 2.39 doesn't start it ("causes overflow", "unexpected reloc type 0x18"). LLD and the reference make a copy of `v`, which works.
- **A thread-local word that stays zero, in Bald and GNU ld 2.42.** A program at a fixed address reaches `n3` by general-dynamic code through a weak name. A library after
  `--as-needed` defines `n3` first, a later object defines it too, and nothing else needs the library. With `--export-dynamic`, the code reads the distance from a word of the
  GOT that holds 0, has no relocation, and should hold the distance of `n3`. So it finds the wrong address. LLD and the reference are right. Seeds: 30589 of
  `system_link_meaning_random.py`, where GNU ld is right.
- **`--dynamic-list` with `-Bsymbolic-functions`, in the reference.** GNU ld and Bald bind data that the list does not name to the library itself. The reference leaves it open (seed 30484).
- **`--exclude-libs ALL`, in the reference.** A weak definition of an object wins, and an archive has others of the same name. GNU ld and Bald export the
  winner because a library knows the name. The reference does not (seed 30692).

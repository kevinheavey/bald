# What each stage owes to the claim about a whole link

[The claim](link-claim.md) for links with the system stages is about a finished file. [Stream 120](lean-linker-roadmap.md#stream-120-stages-for-all-kinds)
splits it into one statement for each stage of Bald, so that streams can prove them separately. Each statement stands in a file of its own, speaks
about plain records and not about translated Rust, and is computed. A test runs it on what Bald's own code returns, before anybody proves it.

| Stage | Statement | Test | State |
| --- | --- | --- | --- |
| Shared libraries as inputs (121) | `LibraryClaim` in [LibraryStage](../verification/LibraryStage.lean) | [library_stage.py](../verification/library_stage.py) | Ready to prove |
| Slots (123) | `Slots.Claim` in [SlotStage](../verification/SlotStage.lean) | [slot_stage.py](../verification/slot_stage.py) | Ready to prove |
| Dynamic tables (124) | Written by stream 124 | | |
| Layout (125) | Written by stream 125 | | |
| Contents (126) | `ContentsClaim` in [ContentsStage](../verification/ContentsStage.lean) | [contents_stage.py](../verification/contents_stage.py) | Ready to prove |
| Selection (122) | `Chosen.Claim` in [SelectionStage](../verification/SelectionStage.lean) | [selection_stage.py](../verification/selection_stage.py) | Ready to prove |
| Unwinding (127) | `UnwindClaim` in [UnwindStage](../verification/UnwindStage.lean) | [unwind_stage.py](../verification/unwind_stage.py) | Ready to prove |
| Arguments (128) | | | Next |

## The join

[ClaimStages](../verification/ClaimStages.lean) proves `SystemEquivalentIf` for every `Pipeline` whose stages meet their claims (`join`). A pipeline has
five functions: `select`, `scan`, `place`, `write` and `finish`. The claims compare what they return with the Lean linker's `Selection`, `Slots` and `Places` through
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
| `dynamic section`, `loader flags` | 124 | 128: the options. 121, 122: the libraries that are kept. 125: the type of the file and the header for `.interp` |
| `dynamic names`, `hash tables` | 124 | 125: the places of the tables |
| `processor features` | 126 | 79, 122: the properties of the inputs. 125: the two headers for the note |
| `exports` | 124 | 125: symbol values. 122: which names are exported |
| `dynamic symbols` | 124 | 123: which names a relocation asks for |
| `copied variables` | 124 | 123: the copies. 125: their places |
| `resolvers` | 126 | 123, and 125 for the addresses |
| `protection` | 126 | 125: the segment and what lies in it. 126 decides which words are bound late |
| `program headers`, `pages` | 125 | |

Two more facts have no condition of their own. `File.open` has to succeed (`Completes.opens`): 124 owes tags and version tables in the right form, 125 segments that do not overlap and the lemma that puts the parts together,
and 126 readable relocation tables. And the `Extends` of the last step belongs to [89](aeneas.md#headers-of-an-ordinary-elf-file), whose proof should hold for every kind of output.

## Shared libraries as inputs

`Library` is what Bald knows about a library after reading it: its own name, the needed libraries and where to look for them, a definition for each name
that a reference can have (`x` for the default version, `x@V` for each), and the names that it needs. `Library.Reads` compares this with
`SharedFile.read` of the Lean linker. A definition carries what later stages use: version, binding, visibility, kind, address, size, alignment, whether it
is read-only once loaded, and how it meets a tentative definition of the program.

`LibraryClaim` says, for a function that reads a library:

- `sound`: what Bald reads agrees with the Lean linker, if the library is `intact` and its hash table finds its definitions. Bald looks names up through
  `.gnu.hash`, as the loader does. Two of 686 system libraries have version names that were changed later, so that their tables miss them.
- `complete`: Bald reads what the Lean linker reads, if the tables have the form of the ELF specification (`tidy`).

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
to its target. It does not mention the Lean linker's plan, because a linker can choose other slots.

A linker can also change an instruction so that it needs no slot. `changes` says for which relocations Bald does that. The others need theirs. The later stage that
writes the instructions uses the same function, so scan and writer cannot disagree. The code before a relocation limits what may change (`changeable`, `simpler`).

`Slots.Claim` says that the slots are enough whenever the scan succeeds, and that it succeeds if the Lean linker accepts all relocations. Stream 86's
`program_section` and `library_section` already say which uses and slots each relocation adds. What is left is to show that these give `serves` for each case,
and that one slot serves all relocations of the same kind and name.

The scan's own result can't be printed without a change to Bald, so the test reads the slots from finished files: the words in the sections of the GOT, the entries in the
sections of the PLT, and the loader's relocations. It does not follow the code to find them. On 2026-12-24 the slots of 750 files of Bald and 738 of GNU ld were
enough: small C and C++ programs in most kinds of output, and random links. Then it leaves out one slot at a time. That breaks a relocation for 2,690 of 4,953 slots of Bald, for
example. The rest have another way or are not used by the kept code. For one file of Bald and 12 of GNU ld, the search for the places of sections fails, so the test says nothing about them.

## Selection

`Chosen` is what Bald knows once names are bound and unused sections are gone: the objects and libraries of the link, the definition of each name, the
exported names with version and visibility, and the sections that stay. `Fits` compares it with the `Selection` of the Lean linker, for inputs that are
already open. That Bald opens the same files with the same options belongs to 121 and 128.

- The same objects and the same libraries. The order of the objects can differ: in a group of archives, Bald and GNU ld put a member that is loaded later beside the others of
  its archive. So the statement identifies a file by its name, and by a number if several files have the same.
- The same definition for each name that a kept relocation, an unwind record of kept code, the entry point, `-u` or an export uses. Other names can differ.
- The same exports. Some more are allowed, such as `_end` (`incidental`).
- Which sections stay is Bald's choice. They only have to include what the loader runs, the definitions of the names above, and all that the kept
  sections and their unwind records refer to. `Fits.home` and `Fits.closed` say this in the form that the later stages need.

`Chosen.Claim` leaves out the links that `System.beyond` names, and those whose relocations the Lean linker refuses.

The proofs of 80 to 82 cover the search in archives, the competition of ordinary definitions and the collection of sections. Missing are definitions in libraries, tentative
storage that meets one, versions, visibility and exports.

[The test](../verification/selection_stage.py) takes the choice from Bald's own reports: the files from `--trace`, the removed sections from
`--print-gc-sections`, and the definition of a name from its address in the symbol table and the section that `-Map` has there. `--cref` is no help, because it ranks the definitions again
instead of asking the resolver. On 2026-12-24, 386 links of Bald fitted: C and C++ programs in every kind of output, also with `libc.a`, and random links. They use 37,399 names. For 1,571 of
them the file does not show the definition, mostly because nothing defines them. For these the test takes the Lean linker's choice, so it says nothing about them. It noticed each of 5,408 changes of one definition, export, file or section.
The reports name a section only by its name, so if a file has several of the same name and not all are gone, the test counts them as kept.

## Contents

`ContentsClaim` is about a function that writes section contents, words of the GOT, PLT code and the loader's relocations. It gets the program, the kept sections,
the places from the layout and the slots with their keys, and changes only its own `zone` of the file.

- `named`: a relocation of the loader names no other dynamic symbols than those in `Spots.rows`, which 124 makes.
- `filled`: each slot does what its key asks for (`Spots.Filled`), also a slot that no kept code uses. `holds` has one case for each kind of slot, in the
  words of `Means`: `points`, `initial`, `general`, `self`, and `calls` for a PLT entry.
- `delivers`: the conditions that [126 owes](#who-owes-which-condition), about each later file with the same bytes in the zone.

The way there: `Slots.Enough` gives each relocation its slot, `filled` says what is in it, and the proofs of 87 say which number a field gets for a given address. Then each
relocation meets `Case.field` or `Case.access`. `Before` stands for what the layout has established. It is a parameter until 125 has its statement.

[The test](../verification/contents_stage.py) looks at every word of the GOT and every PLT entry of a file and asks for a name of the program that explains it, and it does the same for the symbols that relocations name. On 2026-12-24 it
explained all of them in 583 files of Bald. It also noticed each of 73 changed words. GNU ld leaves unused jump slots, so its files are not part of the test.

## Unwinding

`described` lists the unwind records of the inputs that describe kept code. `UnwindClaim` is about two functions: `measure` gives the sizes of
`.eh_frame` and `.eh_frame_hdr`, and `write` fills them. Then `Lists` has to hold:

- Each record and its header say the same as in the input. Padding can differ.
- With `--eh-frame-hdr`, a search of the table finds the record of each function, and no other record starts in it. Rows for the PLT can come in between.
- In a static program, the same holds for the records that GCC's startup file registers.

Bald adds records for its own PLT. They depend on the slots, and they grow if a distance needs 64 bits or the PLT is not aligned to 16 bytes, which only the
settled layout shows. So `measure` and `write` get what Bald adds as an argument (`γ`), which the layout supplies. `room` says what the inputs need.

**Proved** for every kind of output:

- [UnwindFound](../verification/UnwindFound.lean): a table whose rows are in order, for functions that share no address, finds each record
  (`found_of_apart`, `indexed_of_tabled`).
- [UnwindRead](../verification/UnwindRead.lean): the unwinder reads the rows from the bytes of the table (`unwind_tabled`).
- [UnwindWalk](../verification/UnwindWalk.lean) and [UnwindRegistered](../verification/UnwindRegistered.lean): the records that the startup file of a static
  program registers are found, whatever their order (`registered_of_follows`).
- [UnwindDelivers](../verification/UnwindDelivers.lean): the condition `unwinding` of `Means` follows from `Lists` (`delivers_of_lists`), if only kept
  sections have an address. So the claim does not ask for it.

GNU ld and Bald rewrite absolute addresses in the records of an output that moves. The Lean linker refuses such inputs, as LLD does, so the claim does not cover them and 127 has nothing to prove about that.
Nothing here says that the PLT has records of its own. Neither does `Means`.

[The test](../verification/unwind_stage.py) finds the records of finished files and checks `Lists`. On 2026-12-24 it held for 48 files of Bald: C and C++ programs in every kind of
output, also with `libc.a`. Each of 1,146 changed bytes in Bald's files was noticed, in the address or header of a record, its instructions, or a row of the table.
Both sizes were exactly what the inputs and the PLT need. What `indexed_of_tabled` and `registered_of_follows` assume of a file held at all 52 places. What the test does not show:

- The search for places finds only sections that the program can reach, so `Lists` is not tested for the records of other functions. The sizes count them all.
- The random links have no unwind records.
- GNU ld writes no end marker if no input has one. Without a search table the test can't find the records of such a file (`gcc-free-static`). `Means` holds for it.

## Differences that the tests of this stream found

These are open. A file that shows one is not a gap in the statement.

- **Distances in data, in Bald and GNU ld 2.42.** A program with `.data; .long v-.` or `.quad v-.`, where a library has `v`, gets a dynamic R_X86_64_PC32 or PC64 in GNU
  mode. glibc 2.39 doesn't start it ("causes overflow", "unexpected reloc type 0x18"). LLD and the Lean linker make a copy of `v`, which works.
  Stream 86 changes this in Bald. Seeds from 1000000 on of `system_link_meaning_random.py` have such distances.
- **A call of a missing weak function, in the comparison.** GNU ld and Bald write `call 0` for `if (m) m();` in code that is not position-independent. The search for the places of a file
  takes 0 for a PLT entry and gives up. `Means` allows the call, and 129 has the search.
- **`--exclude-libs ALL`, in the Lean linker.** A weak definition of an object wins, and an archive has others of the same name. GNU ld and Bald export the
  winner because a library knows the name. The Lean linker does not (seed 30692).

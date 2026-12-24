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
| Contents (126), selection (122), unwinding (127), arguments (128) | | | Next, in this order |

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
sections of the PLT, and the loader's relocations. The sections that a file keeps and their addresses come from the linker's map, so sections that the program cannot reach
count too. On 2026-12-24 the slots of 210 files of Bald and 209 of GNU ld were enough: small C and C++ programs in most kinds of output, and random links. That includes
about 50,800 sections that nothing reaches. Then the test leaves out one slot at a time. That breaks a relocation for 4,107 of 7,980 slots of Bald. The rest have another way
or are not used by the kept code. For one file of GNU ld the search for the places of sections fails, so the test says nothing about it.

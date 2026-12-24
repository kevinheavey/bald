# What each stage owes to the claim about a whole link

[The claim](link-claim.md) for links with the system stages is about a finished file. [Stream 120](lean-linker-roadmap.md#stream-120-stages-for-all-kinds)
splits it into one statement for each stage of Bald, so that streams can prove them separately. Each statement stands in a file of its own, speaks
about plain records and not about translated Rust, and is computed. A test runs it on what Bald's own code returns, before anybody proves it.

| Stage | Statement | Test | State |
| --- | --- | --- | --- |
| Shared libraries as inputs (121) | `LibraryClaim` in [LibraryStage](../verification/LibraryStage.lean) | [library_stage.py](../verification/library_stage.py) | Ready to prove |
| Slots (123) | `Slots.Claim` in [SlotStage](../verification/SlotStage.lean) | [slot_stage.py](../verification/slot_stage.py) | Ready to prove |
| Dynamic tables (124) | | | Next |
| Layout (125) | | | |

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

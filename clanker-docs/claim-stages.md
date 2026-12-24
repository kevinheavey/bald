# What each stage owes to the claim about a whole link

[The claim](link-claim.md) for links with the system stages is about a finished file. [Stream 120](lean-linker-roadmap.md#stream-120-stages-for-all-kinds)
splits it into one statement for each stage of Bald, so that streams can prove them separately. Each statement stands in a file of its own, speaks
about plain records and not about translated Rust, and is computed. A test runs it on what Bald's own code returns, before anybody proves it.

| Stage | Statement | Test | State |
| --- | --- | --- | --- |
| Shared libraries as inputs (121) | `LibraryClaim` in [LibraryStage](../verification/LibraryStage.lean) | [library_stage.py](../verification/library_stage.py) | Ready to prove |
| Slots (123) | | | Next |
| Dynamic tables (124) | | | |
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

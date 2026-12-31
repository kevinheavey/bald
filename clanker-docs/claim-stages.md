# What each stage owes to the claim about a whole link

[The claim](link-claim.md) for links with the system stages is about a finished file. [Stream 120](lean-linker-roadmap.md#stream-120-stages-for-all-kinds)
splits it into one statement for each stage of Bald, so that streams can prove them separately. Each statement stands in a file of its own, speaks
about plain records and not about translated Rust, and is computed. A test runs it on what Bald's own code returns, before anybody proves it.

| Stage | Statement | Test | State |
| --- | --- | --- | --- |
| Shared libraries as inputs (121) | `LibraryClaim` in [LibraryStage](../verification/LibraryStage.lean) | [library_stage.py](../verification/library_stage.py) | Repaired and proved. [Still assumed](#shared-libraries-as-inputs) and tested: that `join_runs` puts the runs behind each other and returns if each name has a symbol, that `Records` keeps one value for each symbol, and that `MapCell` keeps its first map |
| Slots (123) | `Slots.Claim` in [SlotStage](../verification/SlotStage.lean) | [slot_stage.py](../verification/slot_stage.py) | `Enough` [proved](#slots) if the tables of the link hold what the scans note |
| Dynamic tables (124) | `TablesClaim` in [TablesStage](../verification/TablesStage.lean) | [tables_stage.py](../verification/tables_stage.py) | Ready to prove |
| Layout (125) | `LayoutClaim` in [ImageStage](../verification/ImageStage.lean) | [image_stage.py](../verification/image_stage.py) | Ready to prove |
| Contents (126) | `ContentsClaim` in [ContentsStage](../verification/ContentsStage.lean) | [contents_stage.py](../verification/contents_stage.py) | Ready to prove |
| Selection (122) | `Chosen.Claim` in [SelectionStage](../verification/SelectionStage.lean) | [selection_stage.py](../verification/selection_stage.py) | Ready to prove |
| Unwinding (127) | `UnwindClaim` in [UnwindStage](../verification/UnwindStage.lean) | [unwind_stage.py](../verification/unwind_stage.py) | Proved for x86-64 links with at least one record, from [assumptions about other stages](#unwinding) |
| Stack traces (129) | `traceable` in [Means](../verification/SystemLinkMeaning.lean), through [TracesStage](../verification/TracesStage.lean) | [system_link_meaning_random.py](../verification/system_link_meaning_random.py) with random links | [Proved from the assumptions below](#stack-traces) |
| Arguments (128) | `Settings.Claim` in [ArgumentStage](../verification/ArgumentStage.lean) | [argument_stage.py](../verification/argument_stage.py) | Ready to prove |

## The join

[ClaimStages](../verification/ClaimStages.lean) proves `SystemEquivalentIf` for every `Pipeline` whose stages meet their claims (`join`). A pipeline has
five functions: `select`, `scan`, `place`, `write` and `finish`. The claims compare what they return with the Lean linker's `Selection`, `Slots` and `Places` through
`Meanings`, which the streams fill in. [DriverStages](../verification/DriverStages.lean) builds the pipeline from the functions that Bald's [driver](aeneas.md#the-elf-driver) calls.

- A claim starts from `Ready`: what the earlier stages have established. No stage needs to know how another one is proved.
- `Owes` says that a stage delivers its conditions about each file that `write` returns. 124, 126 and 127 each write a zone of their own, so their
  statements should be about every file with their bytes in it. `write` then only has to put the zones together.
- Some statements have parameters such as `Before`, for what earlier stages establish. A proof from a condition that no link meets says nothing, so whoever fills one in should show that it
  holds for one real link. The same goes for "this function returns for all arguments", which is false for Rust code that indexes or counts.
- `Refuses` is about the whole link. Bald refuses a use of `__tls_get_addr` that nothing defines only when it writes the section.
- `Meanings.on` limits the links, for example to those without two names of the same hash.

### The driver

`driver_system` proves `SystemEquivalentIf` for the driver itself: if the functions that it calls meet the claims, so does the driver, whichever route it takes and however its threads interleave. It rests on
the same proof as freestanding static links (`LinkRoutes.driver`), in which nothing depends on the kind of the output. In `driven`:

- `scan` and `place` are those of the last round of layout. The slots do not go into `place`, because each round of the driver computes them again. Both come from the same functions, so they agree.
- `write` makes the whole file except for the build ID, also with section headers, symbols and debug information. `finish` fills in the build ID.

Left are its assumptions:

- `Faithful`: marks that the driver makes early don't change once all names are bound.
- `Drives`: the compiled driver makes the calls of the tables. `DriverPaths` checks that, except for the paths that `LinkRoutes.exits` lists. From reading that list, no system link of the claim takes one of them.
- With `-z pack-relative-relocs`, the driver makes a first round, finds the size of `.relr.dyn` that it leads to, and uses the parts of that round again with this size. The table says that this is
  the next round. This needs no proof about the planner. `Hints` and the functions of `Calls` are parameters, so this round can have a hint of its own, for which `frames` gives the first round's
  result with the new size (`set_relr_size`), and the others give the first round's results. Then the claims have to hold for a table of any size.
  A wrong size is noticed: after each layout, `settle` encodes the table again and makes another round if the words don't fit
  (`settleReservation` in [RelrSettlement](../verification/aeneas/RelrSettlement.lean)). `write_relr` also refuses the link if there are more words than room,
  and fills spare room with words that relocate nothing.
- The Lean linker numbers the sections of an object after it has edited it, for example for `--wrap`, and Bald numbers those of the file. `Meanings` has to translate.
  The n-th allocated section stays the n-th: [LinkMoved](../verification/LinkMoved.lean) states that (`Moved.order`, `Moved.onto`) for each edit that passes its check, and 43 random links with `--wrap` or `--exclude-libs`
  agree with Bald. The Lean linker runs the check on each edit
  (`Options.edited`) and refuses the link if it fails. The claims are about links that it accepts, so none of them assumes that an edit passes. That no right edit is refused is only tested (129).
- Whoever numbers the slots shows that each lies in its table: the sizes in `LayoutInput.extras` and the addresses in `Spots` come from the same numbering.

### Do the assumptions hold together?

A theorem from assumptions that can't all hold says nothing, and planted faults don't show that. On 2026-12-25 this had happened to several proved theorems, one of which had been read for it. So this list only knows
two answers. **Shown** needs both of these, and everything else is **not shown**, also what somebody has only read:

- a witness: a Lean theorem about an example for which all assumptions hold, or a check that runs over real links, with the number that pass;
- each assumption about a function of Bald is what the theorem about that very function says, with the same limits. An example made up for the purpose does not show this. An assumption that promised a result for any number of rows had one, while the
  theorem about Bald's function needs fewer than 2^32.

The rows are in the order of how much rests on them. The selection of 122 starts from the options (128) and the libraries (121), all other stages start from the selection, and 124, 126 and 127 also from the slots and the layout.
The claims of 122 to 127 are not proved yet. For them, the question is whether Bald can meet them at all.

| Theorem | State | Witness and limits |
| --- | --- | --- |
| Freestanding static links: `driver_equivalent` in [BaldDriver](../verification/aeneas/BaldDriver.lean) | not shown | For one link and a file written by hand, everything that the claim assumes about the results of Bald's stages holds together, and the claim accepts the file (`complete` and `witness_meets` in [OutputWitness](../verification/aeneas/OutputWitness.lean)). It has no relocations, unwind records or archives. That Bald's own functions meet `Correct`, `Faithful`, `Threads` and `Drives` together is not shown. The claim is about the command `ld -static -o out c.o lib.a`, whose last input is an archive that the link needs: [LinkArchiveAsks](../verification/LinkArchiveAsks.lean) proves `Asks` for it, and [LinkArchivePlan](../verification/LinkArchivePlan.lean) that the reference links it, both from the bytes of the files. [LinkSharedAsks](../verification/LinkSharedAsks.lean) proves the same for `ld -static -o out a.o b.o`, the link of `complete`, for which [ArrangeWitness](../verification/aeneas/ArrangeWitness.lean) has the sections. Until 2026-12-25 the last condition of `Asks` ranged over all lists of members, and left out every such link |
| `join`, `driver_system` | not shown: a witness, but the second point is open | `together` in [DriverWitness](../verification/DriverWitness.lean): all assumptions hold at once for functions that pass on what the Lean linker does. `accepted` in [SystemExampleWitness](../verification/SystemExampleWitness.lean) applies `driver_system` to [one link](#one-link-from-the-command-to-the-file) from the bytes of its files. `correct` in [JoinWitness](../verification/JoinWitness.lean) is the same for `join`. The functions are made up, so this says nothing about Bald's own. `Faithful.apart` used to ask that no two writers touch one byte for every layout, also for one in which sections overlap. Bald's writers can't meet that. Now only the layout of the link counts |
| `Chosen.Claim` (122) | not shown | |
| Live sections (82), `GcDrives.sound` | not shown | [GcDriven](../verification/aeneas/GcDriven.lean) is the open assumption: what the driver does between the proved functions of section GC. [driven](../verification/aeneas/GcDrivenWitness.lean) proves all of it for one small object, and `marked` applies `GcDriven.marking` to it. That object has no marker such as `__start_x`, no section group, no unwind record and no kept metadata. No example yet: `GcDrives.marks`, `GcDrives.sound` and `live_sound`, which need a whole link with its command. [LiveWitness](../verification/aeneas/LiveWitness.lean) shows that every link has tables as `live_sound` assumes (`Marking`), [MarkWitness](../verification/aeneas/MarkWitness.lean) has a small link for `marking_exact`, and [ScanWitness](../verification/aeneas/ScanWitness.lean) an object without `.eh_frame` for `parallel_exact`. `sections_stay` has no example. `Bound` is false for Bald if a link has a weak `__dso_handle` that nothing defines (81 is repairing that) |
| `Settings.Claim` (128) | not shown: a witness, but the second point is open | [CommandWitness](../verification/aeneas/CommandWitness.lean): all hypotheses of `CommandAsked.options_claim` hold for the command that Clang 18 runs for `clang -shared -nostdlib -Wl,-z,noexecstack`, with an object that has no loaded sections. Two things in the Lean linker keep the kernel from evaluating richer links: hash maps, and `asksForStack`, which is `partial`. By `driver_possible` in [CommandDriver](../verification/aeneas/CommandDriver.lean), the assumptions about the driver (`CommandClaim.Driver`) hold together for all files at once. [CommandExample](../verification/aeneas/CommandExample.lean) runs Bald's translated parser and `bald_args_finish::finish` on the same command with `--defsym x=5`: the `LinkArgs` that come out have the options of the Lean linker (`ends`). What `finish` gets from files is made up there. **Until 2026-12-25 they did not:** `search` promised a search for files of any size, also for one larger than the address space, which `Lookup.small` excludes. So `claim` and `options_claim` said nothing. Of the reader of scripts, only two steps are still assumed, the opening of files and the list of directories; [ScriptReader](../verification/aeneas/ScriptReader.lean) proves the rest. No theorem says yet that Bald's own search keeps its assumptions. The test compares about 6,000 commands of Bald's own parser and finds no difference, and the full commands of Clang, GCC and rustc are proved to be ones that the proof handles |
| `ParseClaim` (79) | not shown: a witness, but the second point fails | [ObjectWitness](../verification/aeneas/ObjectWitness.lean): all assumptions of `object_accepts` hold in a made-up world ([ObjectModel](../verification/aeneas/ObjectModel.lean)), and there Bald accepts an object of 744 bytes from GNU as. The assumptions about functions outside of the translation (`Quiet`, `QuietTables`, `QuietClasses`, `QuietContents`, `Blames`) were checked by reading the Rust, not by theorems about those functions. The example is only about `complete`, not about `sound` or `indexed`. It takes 64-bit addresses, different record types and one pointer with an address for granted |
| `LibraryClaim` (121) | not shown: a witness, but the second point fails | [DsoWitness](../verification/aeneas/DsoWitness.lean) has two libraries, one with `.gnu.hash`, that meet all conditions. Three assumptions were stronger than what Bald's functions keep, and are repaired: `Records::get` past its last slot, `join_runs` without a symbol for each key, and `any_variant_cc` for any definitions, which now has a proof (`variant_gives`). 130 compared the assumptions with the Rust code, by reading. `join_runs`, `Records` and `MapCell` are assumed and tested. It is not proved that the parser takes the hash table and not its map of names |
| Definitions in libraries (122) | not shown: a witness, but the second point isn't checked | [LinkWitness](../verification/aeneas/LinkWitness.lean) for `same_library`, from the bytes of a small library through Bald's parser, search and binder, [ImportedWitness](../verification/aeneas/ImportedWitness.lean) for `imported_library`, [IndexWitness](../verification/aeneas/IndexWitness.lean) for the index, [FirstWitness](../verification/aeneas/FirstWitness.lean) for `first_library`, [RetainedWitness](../verification/aeneas/RetainedWitness.lean) for `settled` |
| `Slots.Claim` (123) | not shown | The test of the slots: 233 files of Bald have enough. Of the theorems for the claim, those about tables have [an example](lean-linker-roadmap.md#stream-123-slots) for which all assumptions hold and Bald's code returns. 123 compared the contracts of all 184 theorems with Bald's functions, by reading. One was too strong and is repaired |
| `LayoutClaim` (125) | not shown | 853 layouts of Bald meet every condition, and 1,432 copies with one change each break exactly theirs. For the proof about ordinary GNU links, a program of five sections meets the assumptions about sections, options and the functions behind them. Those with numbers are computed by running the translated functions. What the drivers hand on, and the rooms of slots and dynamic tables, have no example. For the values of symbols (85b), [GlobalWitness](../verification/aeneas/GlobalWitness.lean) has a real object that meets the assumptions about which definitions and names of the linker a link uses. No example meets all assumptions of `ValuedStage.symbols`, which joins the theorems about these values |
| `Merged` (84), `merged_of_calls`, `merged_of_grouped_calls` | not shown: a witness, but the second point is open | `merged` in [MergeCallsExample](../verification/aeneas/MergeCallsExample.lean) starts from the bytes of an object with two equal constants, which the reference reads. `merge_names`, `dedup_named` and `finish_merge_dedup` run on its merge input one after another (the checker runs them: `CallsRun`), and all assumptions of `merged_of_calls` hold. `grouped_merged` in [MergeGroupedExample](../verification/aeneas/MergeGroupedExample.lean) does the same on the route of a giant link (`GroupedRun`), where `scan` reads the section, but `merge_names` is told of 65536 constants, since Bald uses that route only from there on. In the first example, the scan of the section is written down by hand. In both, `merge_names` gets the header from `read_header`, whose body is in another translation (`header_read` runs it). No example has strings or two inputs that share a table. That an input is the reference's part is derived from the bytes of the object (`parts_of_files`, `read_whole`). That the layout keeps the finished sections is assumed of the driver. For the last function alone, [FinishWitness](../verification/aeneas/FinishWitness.lean) has a link with three merged inputs and two shards. One of its tables is left for later, as Bald does with those of sections that are not loaded. `finish_ends` is only about links where no output section has 2^62 bytes or more of ordinary contents, no placement has an offset of 2^63 or more, no section is GNU MBIND, and no RISC-V object comes first. That the placements of the inputs name their places in the list is assumed (`Ready`), and so is that the functions without a translation return |
| `ContentsClaim` (126) | not shown | By `example_file` in [ContentsExample](../verification/aeneas/ContentsExample.lean), one small ELF file meets all that `ContentsClaim` says about a file: `Filled`, `Named` and each condition of the stage. It has a section with relocated code, a PLT entry, a word of the GOT and two relocations, but no thread-local variables, IBT, packed relocations or indirect functions. Not shown: that Bald writes it, `complete`, and the conditions of other stages |
| `TablesClaim` (124) | not shown | [RowsWitness](../verification/aeneas/RowsWitness.lean) has a library for the theorems about rows of the symbol table, [NamesWitness](../verification/aeneas/NamesWitness.lean), [NeedsWitness](../verification/aeneas/NeedsWitness.lean) and [SymbolVersionsWitness](../verification/aeneas/SymbolVersionsWitness.lean) have examples for names, needed versions and the versions of symbols, and [ExportTable](../verification/aeneas/ExportTable.lean) for the order of the exports. [DynamicTags](../verification/aeneas/DynamicTags.lean) has one for the tags. [TablesWitness](../verification/aeneas/TablesWitness.lean) has some for how a loader reads the version tables and the numbers of symbols, and [RecordedVersionsWitness](../verification/aeneas/RecordedVersionsWitness.lean) has a file for "records of versions". [SelectedExamples](../verification/aeneas/SelectedExamples.lean) and [SelectedWitness](../verification/aeneas/SelectedWitness.lean) have one symbol for each rule about selected symbols, and [PayloadExample](../verification/aeneas/PayloadExample.lean) has a small file for the payload. [RowConditionsExample](../verification/aeneas/RowConditionsExample.lean) has one symbol for each kind of row, and [ClaimedHashesExample](../verification/aeneas/ClaimedHashesExample.lean) a file with both hash tables. None: the order of a whole table (`ExportTable.ordered`, `SeatedSymbols`), `SeatedRows.met` and `SeatedRows.tables_claim` |
| `UnwindClaim` (127) | shown for the proved cases | `claim_example` in [UnwindBaldExample](../verification/aeneas/UnwindBaldExample.lean): a static program with a function, `.plt` and `.plt.sec`. All that `UnwindBald.claim` assumes holds, the writer returns, and the finished file can be read. `plain_example` in [UnwindPlainExample](../verification/aeneas/UnwindPlainExample.lean) is the same for a link without `--eh-frame-hdr`. The layout has to give the assumptions, the walk of the sections included, and section GC that Bald keeps what the claim keeps |
| `traceable` (129) | not shown: a witness, but the second point isn't checked for all functions | [TraceWitness](../verification/aeneas/TraceWitness.lean): an object with one function, to which Bald adds a row for its own code, and the file of 288 bytes. [TraceRuns](../verification/aeneas/TraceRuns.lean) proves that `tables`, `join`, `starts` and `write_sorted` return what it says, in both overflow modes, and the kernel checks each step. Of these four, the theorem only assumes that they return. What it assumes of `parse`, the sort, `Plan::size` and `add_x86_64_plt` has no proof about these functions yet. Needs a 64-bit target |

These have the forms that went wrong before, so they come first:

- **"For every table, list or state that fits."** A stage can only meet such a claim if the condition for fitting has all that its functions need.
  - `TablesClaim.complete` asks that `write` succeeds for all rooms that meet `Fits`. `Fits` had no bound for addresses, nor for the place of an empty table. Now each room lies within the file.
  - `ContentsClaim.complete` and `UnwindClaim.complete` asked the writers to succeed for every file, also an empty one. Now the file has room and is smaller than 2^64 bytes.
  - `UnwindClaim.lists` spoke of files with any old contents, but Bald leaves the end mark of `.eh_frame` to the zeros of a new file. Now the zone is `Blank` before the stage writes. `Rest` couldn't know where the
    layout put the two sections, so it gets `γ`.
  - `Chose` holds for each `extra` and `kept` for which `Meanings.knows` holds. So `knows` has to settle both, and whoever fills in `Meanings` has to see to it. If it leaves something open, the later stages owe their claims for sections that Bald did not keep.
- **"Returns for all arguments."** `Slots.Claim.complete` and `Chosen.Claim.complete` have no bound for the size of the program, but Bald counts symbols and sections in 32 bits. `LayoutClaim.complete` has one for the bytes (2^40) and one for the number of parts and names (2^31), since empty ones need no bytes.
  In the join, `Excused` and `Meanings.on` can leave such programs out, but the claims of the stages have to say it, too.
- **"Holds of each state that a relation reaches."** Of the assumptions of `driver_system`, `Threads` is of this kind: any order in which threads write. It only speaks of bytes that are written, and `Faithful.apart` keeps the threads apart. It holds for threads that write one after the other.
- **"The condition holds for all choices"**, where the command makes only one of them. As the premise of a claim, this leaves out links that the claim should be about. 88 found it in the last condition of `Asks`, and 130 in
  `Broken.Contradicts`, the premise of `refuses` in the same claim: the linker's own names could be any, also ones that the inputs define. With `--gc-sections`, `_start := 0` keeps nothing, so `refuses` said nothing about a name that nothing defines.
  Both are repaired. A linker's own name now has no definition in a section of the program (`Broken.Free`), and stage 81 owes that for Bald's names (`Bound.own`). `AsksSystem`, `Clashes` and the premises of the stage claims are free of it, and so are those of `LiveJoin`, `GcStage`, `CommandClaim` and `FrameClaims`, by reading (120, 130). `Sized.disk` is about every file on the disk, which does no harm.
- **"For every `old` of any size."** Bald's slices hold less than 2^64 bytes, while a `ByteArray` has no limit. A claim that promises success for every file asks for too much, and an assumption that a result exists for each is false.
  This was so in `CommandClaim.Driver` too (found and repaired by 90b on 2026-12-25): it promised a search for files of any size, while the search bounds files by the address space. So nothing
  met it, and the theorems with a `Driver` as an assumption, `CommandClaim.claim` among them, said nothing. Now `driver_possible` proves that a `Driver` exists.
- **An example without the thing that it should show.** In a `Placement`, output section 0 stands for a dropped section, 1 for `.eh_frame` and 2 for merged ones. [FrameWitness](../verification/aeneas/FrameWitness.lean) has 0 for its code,
  so its link has no live function. Its theorem is true all the same. 88 is changing it.

`Threads` stands for how the threads of Bald write one file. 84 has a model for threads that write one table (`SharedMut`), which counts as an assumption of the whole claim, too. `Drives` assumes that memory and disk space suffice. The claim is about links without Bald's trace option for definitions (`quiet`), and assumes that `tables_trusted` doesn't change while Bald reads a library.

The examples for the claims about objects and libraries also need one fact about Lean's types: types of equal size aren't confused, so that `Ehdr` and `Shdr`, for example, are two types
(`Different`). Rust keeps them apart, but Lean can neither prove nor refute it for two structures with equally many values. The claims themselves don't mention it. Without it, their assumptions
about how bytes are read could ask for two readings of the same bytes, and the claims would say nothing.

For threads that write separate slots of one table, [SharedWrites](../verification/aeneas/SharedWrites.lean) proves what that model says (`settles`): every interleaving of their writes
leaves the same table. This stays assumed, and Rust's memory model promises it: threads that never access one place at the same time, where one of them writes, behave like some
interleaving, and after the join all their writes are visible. That the slots of the threads are separate is proved for each loop (`MergeGroups.places_apart`, `SortScatter.scatter_ok`).

A quick look finds many of these: for each "for every layout, rooms or file", try the empty file, two things at one address, and a place behind the end.

### One link, from the command to the file

`ld -static -pie --no-dynamic-linker -s -z noexecstack -o out a.o b.o`, for the two objects of [LinkShared](../verification/LinkShared.lean). Lean's kernel evaluates this link:

- `asks` in [SystemExampleAsks](../verification/SystemExampleAsks.lean): the claim about links with the system stages is about this command (`AsksSystem`).
- `slotted` in [SystemExampleSlots](../verification/SystemExampleSlots.lean): some slots serve all relocations of the link.
- `writes` in [SystemExampleWrites](../verification/SystemExampleWrites.lean): the Lean linker writes exactly this file of 13,096 bytes.
- `means` in [SystemExampleMeans](../verification/SystemExampleMeans.lean): the file meets every condition of `Means`.
- `emits_` in [SystemExampleLinked](../verification/SystemExampleLinked.lean): the file passes the audit of the Lean linker.
- `refers` in [SystemExampleWitness](../verification/SystemExampleWitness.lean): the Lean linker links the command, from the arguments and the files on the disk to this output. With `-s`, its last stage adds no symbols, so the output is the
  file above. Without it, that stage would write a new file, which is not proved.
- `linked`: so the claims of the stages speak about this link (`Linked`).
- `joined`: what `join` says for this link and the pipeline of the Lean linker, both that it accepts the command and that the file is right.
- `accepted`: the assumptions of `driver_system` hold for this link together, with the functions of [the witness](#a-driver-that-meets-all-assumptions), and what it says is that this file is right.

It shows less than it seems to. The objects have no relocations, so there are no words, slots, dynamic relocations, PLT entries or resolvers, and the conditions about them (`written words`, `GOT words`, `startup relocations`, `resolvers`,
`copied variables`, half of `sections`) hold because there is nothing to check. The link has no library, export, version, constructor, unwind record, property note or thread-local data either, so `exports`, `dynamic symbols`,
`constructors`, `startup routines`, `startup tables`, `unwinding`, `stack traces` and `processor features` say next to nothing. What it does test is the layout, the entry point, the program headers, RELRO, the hash tables of a file
without names and the tags. [The second](#a-link-with-a-library) and [the third link](#a-shared-object) have those.

[SparseFile](../verification/SparseFile.lean) is for such proofs: a file that is mostly padding, as a list of its pieces. Reading is fast from a file that is one number
(`numbered_file` in [SparseNumber](../verification/SparseNumber.lean)). The file as a number needs up to 4 GB and about 4 minutes, and the modules about
the file import it. The modules before it, for example
those with `asks`, take about a minute for the second and the third link, and four minutes for the first, whose objects are read in the slower way.

### A link with a library

`ld -pie --dynamic-linker /ld.so -z now -z noexecstack -o out m.o l.so`. The object calls `f` and reads the address of `v` from the GOT, both from the library, and `.data` has the address of `_start`
([SystemImportFiles](../verification/SystemImportFiles.lean)). Lean's kernel proves for it:

- `asks` in [SystemImportAsks](../verification/SystemImportAsks.lean): the claim is about this command (`AsksSystem`).
- `slotted` in [SystemImportSlots](../verification/SystemImportSlots.lean): a PLT entry for `f`, a GOT word for `v` and one word that the loader fills serve all relocations. `all_needed`: with the instructions as they are, none of the three can be left out.
- `writes` in [SystemImportWrites](../verification/SystemImportWrites.lean): the Lean linker writes exactly this file of 13,440 bytes.
- `means` in [SystemImportMeans](../verification/SystemImportMeans.lean): the file meets every condition of `Means`.

So the conditions about the loader can be met: relocations of all three kinds (`R_X86_64_RELATIVE`, `GLOB_DAT`, `JUMP_SLOT`), a PLT entry, two requests for symbols of a library, an interpreter, RELRO and binding at the start.
The audit of the Lean linker and its last stage are not proved for this link.

### A shared object

`ld -shared --gc-sections --version-script=v.map -z noexecstack -o out e.o`, with `V { global: f; local: *; };` as the script
([SystemExportFiles](../verification/SystemExportFiles.lean)). The object exports `f`, which reads the offset of the thread-local variable `t` from the GOT. The function `i` is only there for an entry of `.init_array`, and nothing uses `d`.
This is the example for other streams, too. Each step from the command to the file is a theorem of its own:

| Step | Theorem | Module |
| --- | --- | --- |
| The options and files of the command | `sources`, `setting` | [SystemExportCommand](../verification/SystemExportCommand.lean) |
| What the object has | `reads_object_` | [SystemExportRead](../verification/SystemExportRead.lean) |
| All inputs, with the settings | `opens` | [SystemExportOpened](../verification/SystemExportOpened.lean) |
| The winner of each name | `settles` | [SystemExportSettled](../verification/SystemExportSettled.lean) |
| The sections that stay, without `d` | `trims` | the same |
| The claim is about this command (`AsksSystem`) | `asks` | [SystemExportAsks](../verification/SystemExportAsks.lean) |
| A word of the GOT and an entry of `.init_array` are enough slots, also if a linker keeps `d`. Neither can be left out | `slotted`, `all_needed` | [SystemExportSlots](../verification/SystemExportSlots.lean) |
| The Lean linker writes exactly this file of 13,408 bytes | `writes` | [SystemExportWrites](../verification/SystemExportWrites.lean) |
| The file meets every condition of `Means` | `means` | [SystemExportMeans](../verification/SystemExportMeans.lean) |

So the conditions can be met about an export with a version and its hash tables, thread-local data at a fixed offset, a constructor, and sections that `--gc-sections` drops.
`spare_d` shows which sections besides the program a file may have: only `d`.

No link has an example of these yet: copied variables, indirect functions, unwind records, property notes, merged strings, late binding, archives, programs at a fixed address, a call of `__tls_get_addr`, and names that a shared object needs from others.

### A driver that meets all assumptions

`together` in [DriverWitness](../verification/DriverWitness.lean): there are functions `calls` for the driver for which `Correct`, `Faithful`, `Threads` and `Drives` hold at once, for every link whose relocations some slots can serve. So `driver_system`
is not empty. The functions are made up: `openInputs` runs the whole Lean linker, `contents` writes its file byte by byte, and `identify` returns the finished one. The linker that they describe is the Lean linker itself. The run goes through
Bald's own call tables (25 calls that all succeed, or a failure to open the files).
It says nothing about whether Bald's functions meet these assumptions.

### Two links that Bald has to refuse

`Clashes` has the inputs that contradict each other. Both of its cases have an example with the object of the second link. The proofs take about 20 seconds and 2 GB each.

- `missing` ([SystemClashMissing](../verification/SystemClashMissing.lean)): `ld -shared -z defs -z noexecstack -o out m.o`. The object calls `f`, which nothing defines. Without `-z defs`, a shared object can leave
  the name to other modules, so that link is no contradiction.
- `twice` ([SystemClashTwice](../verification/SystemClashTwice.lean)): `ld -shared -z noexecstack -o out m.o m.o`. Both files define `_start`, and neither definition is weak.

`refused` in both says that the Lean linker gives no file. `joined` in the second applies `join` to it: the pipeline of the Lean linker refuses the command. GNU ld 2.42, LLD 23.1.5 and Bald refuse both commands too, which is only tested.

### Objects as inputs

`ParseClaim` in [BaldStages](../verification/aeneas/BaldStages.lean) compares what Bald's parser returns with what `readInfoAs` of the Lean linker reads, for ELF64 objects for x86-64 in GNU mode (79). The parts are proved for `object_file`:

- `sound`: the same sections, symbols and names (`object_file_reads`) and the same relocations of loaded sections (`object_file_relocations`, which needs `Unmarked`).
- `indexed`: the length and hash of each global's name, and the section groups (`object_file_names`, `object_file_groups`), for files under 4 GiB.
- `complete`: `object_file` accepts what the Lean linker reads and what isn't `Malformed` (`object_accepts`). [LLD mode](#objects-in-lld-mode) has a longer list (`object_accepts_any`).

**In the words of the claim.** `Means` reads `SystemLink.ObjectFile`, not the older `FileInfo`. `SameObject` in [ObjectMeans](../verification/aeneas/ObjectMeans.lean) says what Bald's record has to do with it, and `object_means` proves it
from `Reads` and `Indexed` for every object that both readers accept and that isn't `Malformed`. A proof about a later stage can use it for any kind of output:

- Each section has the same number, name, type, size, alignment, entry size and link. A section of the program has the same flags and bytes, and `u.rows` holds its relocations in the order of the tables, without those of type NONE.
- Each symbol but number 0 has the same name, binding, type, visibility, value and size, and the same place: undefined, absolute, COMMON or a section. The first global of Bald separates the local ones.
- The COMDAT groups are the same, in the same order: the signature by its hash, length and shard, and the members with the sections that follow them (`SHF_LINK_ORDER`).

`selected_means` applies it to a file that the command selects (`selected_read`). [The examples](../verification/aeneas/ObjectMeansExample.lean) are a function in a COMDAT group with a call, and the first object of a link of two.

[ReaderWhole](../verification/aeneas/ReaderWhole.lean) has the parser itself. In GNU mode without a relink cache, `parsed_means` says that Bald parses each nonempty file that the command selects, and that the record is `SameObject`. The rows are
those that the relocation loop gets. `flags_mean` adds the ELF flags and whether the object asks for an executable stack, unless it contradicts itself about that. Two kinds of objects are left out: those with GCC's intermediate code
(`noIR`), which Bald compiles, and names of files with 4 GiB or more.

Relocations of sections that no program loads, such as debug information, aren't in `SameObject`, except by their tables.

The proof showed a case where the Lean linker was wrong. It named a group after its section if the symbol that signs it has no name, whatever that symbol is. GNU ld, LLD and Bald do that at most for the symbol of a section, and to them all groups
signed by other nameless symbols are one. The Lean linker now refuses such a group, and an object whose table of section names is no string table ([test](../verification/link_mode_differences.py)).

[Malformed](../verification/LinkReferenceMalformed.lean) lists 21 kinds of objects that Bald may refuse although the Lean linker links them. For a nonempty chosen object, `Excused.damaged` also covers failure of the older reader. In that case `Unfit` holds vacuously.
Refusal of the listed faults by Bald is only tested, for all but the size
([link_reference_malformed.py](../verification/link_reference_malformed.py)). If it accepts one, the theorems about what it reads still hold, with two exceptions, which `Meanings.on` has to leave out: files of 4 GiB or more, and those with
the padding bytes by which Bald knows the files that it converted.

Still assumed:

- rustc lays out the ELF records like the C structures (`Layouts`, `Ids`).
- `CacheHolds`: a relink cache returns the rows of the same file. It finds a file by its size and hashes, so this can fail for two files whose hashes agree by chance. A link without a cache doesn't need it.
- `Brought`: an archive scan passes on the rows of the same file, and only flags change afterwards. That these rows have the right names is proved (`scan_supplies`).
- The zlib and zstd decoders fail for no stream that the Lean linker expands to at most 4 GiB, and the functions of `Quiet*` return.

### Which links Bald may refuse

The claim says that Bald links what the Lean linker links. `Excused` in [LinkReferenceSystemEquivalence](../verification/LinkReferenceSystemEquivalence.lean) has the exceptions. It never
allows another output: if Bald writes a file, that has to be right in these cases, too. Each case has the closest links that are *not* excused beside it, which Bald has to link.

| Case | What is excused, and why | Close to it, but not excused |
|---|---|---|
| `damaged` | A chosen nonempty object fails the older read or has one of the 21 faults of [Malformed](../verification/LinkReferenceMalformed.lean). The older reader can also fail before checking those faults. | The same object as an archive member that the link doesn't take. |
| `narrow` | A loaded field of 8 or 16 bits refers to another section (`.word y-.`) or holds the distance to a fixed address. Linkers order sections differently, so one reaches the target and another not. | The same with 32 bits; a target in the field's own section; the value of an absolute symbol (`.word x` with `--defsym=x=5`) or of a weak one that nothing defines. |
| `large` | The loaded sections have 1 GiB or more, counted with their alignment, and mergeable ones with that of each entry. 32-bit distances reach 2 GiB, and the rest is for what a linker adds. | A program with 1 MiB less. |
| `mergeable` | With LLD's rules only: a mergeable section is writable, or its last string has no end. LLD refuses both, and so does Bald as LLD. | The same with GNU ld's rules; an empty section for strings. |
| `outside` | A loaded field uses the symbol of a mergeable section for a place outside of it: `.quad .rodata.c+17` with 16 bytes. No entry is there. GNU ld says "access beyond end of merged section", goes on and uses the end. This includes `mov .rodata.c(%rip),%eax`, because its addend is -4. `mov .rodata.c+17(%rip),%eax` with the addend 13 needs no exception: the Lean linker refuses it, and the claim is only about what the Lean linker links. | The end itself (`+16`); any distance from another symbol (`g+100`), which means the entry at `g`; any distance in a section that isn't mergeable. |
| `stray` | The same between sections that aren't loaded: `.long .debug_str+5` with one string of three letters. | The end; a distance from another symbol; a compressed `.debug_str`, whose size counts without compression. |
| `many` | 2^31 or more sections, relocations and names together. Bald counts them, and what it makes for them, in 32 bits. | Any link of a usual size: 2^31 relocations alone take 48 GiB of objects, if they aren't in the compact form. |
| `copies` | The variables of all libraries together have 2^63 bytes or more, by what their symbol tables say. A copy of each would not fit into memory. | All libraries that aren't made for this. |
| `twice` | With `--eh-frame-hdr`, two unwind records are for the same code, also in part. The search table can only lead to one. GNU ld refuses them, too. | Records that touch; one for no code at the start of another; two for the same code without `--eh-frame-hdr`. |

`narrowUse_iff`, `openEnd_iff`, `outsideUse_iff` and `strayFile_iff` in [ExcusedLinks](../verification/ExcusedLinks.lean) prove that the cases can be decided as they stand.
[excused_links.py](../verification/excused_links.py) runs 13 excused links and 20 close ones: the decision is as in the table, Bald links the close ones and refuses the others, except that it links those of `narrow`
and `large`. `damaged` has a test of its own, and `many` and `copies` have none, because such inputs are too big to make or to read.

What this showed on 2026-12-25:

- The case `outside` was wrong. It started four bytes before the section, so `mov .rodata.c(%rip),%eax` was not excused, and the claim was false for it. On the other side it excused `g+100`, which Bald links.
- `stray` was missing, so the claim was false for such debug information.
- `mergeable` excused links in GNU mode that Bald has linked for a long time, and `narrow` excused the values of absolute symbols.
- `large` is wider than Bald needs: it links programs with 2 GiB of `.bss`. A closer bound would have to say in which order a linker puts large data.
- `twice` has no effect yet, because the Lean linker refuses these links as well. LLD links them, so LLD mode needs it.
- **A name that only debug information uses and that nothing defines.** `.section .debug_foo; .quad nothing` is an error for GNU ld and Bald, in a program and in a library with `-z defs`. The Lean linker linked it
  as LLD does, also in GNU mode, so the claim was false for it. Since 2026-12-26 the Lean linker refuses it in GNU mode.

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
| `names of the linker` | 126 | 125: every value (`edges` in [ImageStageEdges](../verification/ImageStageEdges.lean)). 124: DT_PLTGOT. 89: the first segment has all headers. 126: the relocations between `__rela_iplt_start` and `__rela_iplt_end` are those of the program |
| `startup relocations` | 126 | 123: which functions need a resolver. 125: the place of the table |
| `written words` | 126 | 125: slots and data that the loader fills are writable |
| `GOT words` | 126 | 125: the GOT shares no word with a variable |
| `unwinding` | 127 | 125: addresses of functions and of the records. 123: slots for personality routines |
| `stack traces` | `traces`: 129 | 125: addresses of functions. A link without `.sframe` sections owes nothing |
| `dynamic section`, `loader flags` | 124 | 128: the options. 121, 122: the libraries that are kept. 125: the type of the file and the header for `.interp` |
| `dynamic names`, `hash tables` | 124 | 125: the places of the tables |
| `processor features` | 126 | 79, 122: the properties of the inputs. 125: the two headers for the note |
| `exports` | 124 | 125: symbol values. 122: which names are exported |
| `dynamic symbols` | 124 | 123: which names a relocation asks for |
| `copied variables` | 124 | 123: the copies. 125: their places |
| `resolvers` | 126 | 123, and 125 for the addresses |
| `protection` | 126 | 125: the segment and what lies in it (`protection` in [ImageStageProtected](../verification/ImageStageProtected.lean)). 126 decides which words are bound late |
| `program headers`, `pages` | 125 | |

One duty of 124 stands beside the conditions, since `Means` does not have it: an exported limit of the image that the command does not ask for has the right address (`Limits`, [why](link-claim.md#what-a-file-has-to-mean)).

Two more facts have no condition of their own. `File.open` has to succeed (`Completes.opens`). [SystemLinkOpened](../verification/SystemLinkOpened.lean)`.accepted` puts the parts together for a file with a dynamic section,
and `Parts.opened` for any file. They ask for the ELF header and the program headers (89, [UsualFile](../verification/aeneas/UsualFile.lean)`.read_back`), segments that do not overlap (125, `readable`), the tags (124, `ReadTags.read_tags`), readable version tables (124, [WantedVersions](../verification/aeneas/WantedVersions.lean)),
and that each table of relocations is in the file as a whole (125, from the layout's claim by `room_fits` in [ImageStageMapped](../verification/ImageStageMapped.lean)) and no two relocations change the same byte (126). Bald's tags name each table with all of its tags or none ([OpenedTags](../verification/aeneas/OpenedTags.lean)`.whole`). And the `Extends` of the last step belongs to [89](aeneas.md#headers-of-an-ordinary-elf-file), whose proof should hold for every kind of output.

## LLD mode

The statements of all stages take the mode from the `Selection`, and `Meanings.invocation` names the driver, so `join` holds in both. The tests run Bald in both modes, except that of the options.
The theorems about Bald's Rust mostly assume GNU mode (`lld = false`). On 2026-12-29, from the hypotheses of the main theorems:

| Stage | In LLD mode | Assumes GNU mode |
| --- | --- | --- |
| Options (128) | | all of `CommandClaim`, through `Plain` (`More.flavor`) |
| Objects (79) | [sections, symbols and names](../verification/aeneas/ParseReads.lean) (`object_file_reads_any`, `object_file_names_any`), [relocations](../verification/aeneas/ReaderFile.lean) (`object_file_relocations_any`) and [groups](../verification/aeneas/GroupTables.lean) (`object_file_groups_any`), [under two conditions](#objects-in-lld-mode). [What the parser accepts](../verification/aeneas/ObjectParses.lean) (`object_accepts_any`) | |
| Libraries (121) | all of `LibraryClaimIn` ([claim](../verification/aeneas/DsoComplete.lean), `claim_any`), [under two more conditions](#shared-libraries-in-lld-mode) | |
| Selection (122) | [winners and COMDAT groups](#winners-common-and-comdat-groups), version rules for a finite family of scripts (`VersionRuleJoin`), and [the library of a name](#the-library-of-a-name-in-lld-mode) (`same_library_any`) | archives (`scan_loads`), the library after `--as-needed` (`imported_library`), names of the linker (`MarkedNames`) |
| Slots (123) | names of one resolver (`one_slot_lld`) | which undefined names are reported (`CollectedUses`) |
| Tables (124) | hash and version tables | the list of tags (`DynamicTags`) |
| Layout (125) | program headers (`HeaderKinds`) | the order and addresses (`LayoutOrdinary`). LLD mode takes `bald_layout_builtin_segments::layout`, which Aeneas doesn't finish |
| Contents (126) | how a relocation changes code (`GotForms`, `ApplyTlsModule`) | the whole image (`ApplyImage`, `ApplyStatic`) |
| Unwinding (127) | | which records stay (`FrameFile`, `FrameTrack`) and their sizes (`FrameSizes`) |

### Objects in LLD mode

The theorems about LLD mode leave out two kinds of objects. Of 11,749 objects of glibc, libstdc++, libgcc and Rust's toolchains, one is among them.

- A name has a version (`versioned_globals`). LLD's rules shorten references such as `f@@V`. The one object is glibc's `libmcheck.a`, which refers to `__malloc_initialize_hook@GLIBC_2.2.5`.
- A REL table relocates a loaded section (`Explicit`). LLD and Bald in its mode read it, GNU ld refuses it, and compilers write RELA for x86-64. The function that decodes it (`decoded::implicit`) isn't translated.

LLD's rules also accept a RELA table with another entry size, or linked to another symbol table. The theorems cover these. Its list of groups includes those without a word,
but the parser then refuses the object, so both modes keep the same groups (`listing_same`).

**What Bald may refuse.** [Refusal](../verification/LinkReferenceRefusal.lean) lists it for both modes, and `object_accepts_any` proves that Bald's parser accepts every other object
that the Lean linker reads. In LLD mode the list has everything in `Malformed` and five more reasons, which follow LLD's own checks:

- an alignment that is no power of two (GNU mode rounds it down)
- a symbol with a binding from 3 to 9
- a tentative definition whose alignment is no power of two below 4 GiB
- a table of versions in a file without a symbol table
- a section group with another entry size than 4, a partial word, no word, or other flags than 0 and 1

A global symbol among the local ones is `mixed` in both modes, although GNU mode accepts it if it comes before the first global one. REL tables are on the list (`implicit`), although Bald reads them in LLD mode:
the proof doesn't cover that reader.

None of 27,555 objects of glibc, GCC, LLVM and Rust's toolchains meets one of the five. [The test](../verification/link_reference_malformed.py) damages objects one field at a time,
and Bald refuses only what is on the list of its mode. LLD refuses what is only on the list of LLD mode too, with two exceptions that no compiler writes: it doesn't look at the alignment
of sections that get no place in the output, such as `.symtab`, and it accepts versions without symbols.

`object_accepts_any` needs one more condition in LLD mode (`NoVersions`): Bald's search finds no `@` in a string table. It also assumes of the decoders in LLD mode what was assumed in GNU mode: they expand every stream that the Lean linker
expands to at most 4 GiB. LLD mode has a decoder of its own, so this is one more assumption.

### The library of a name in LLD mode

In both modes, Bald binds an ordinary name that no object defines to the first library that supplies it, which is the one that the Lean linker takes
([same_library_any](../verification/aeneas/SameLibrary.lean)). LLD mode only changes whether the import is weak (`Weakly`):

- If an object had a weak definition of the name and lost it with its section group, the object's reference no longer counts as strong (`Asked`).
- If only the command asks for the name, and the definition of the library is weak, the import may stay weak. In GNU mode it doesn't.

The example that meets all conditions ([LinkWitness](../verification/aeneas/LinkWitness.lean)) is in GNU mode.
What happens to Bald's binding after `--as-needed` is still open (`selected_metadata`). LLD binds a name only once: a weak reference finds nothing if the first library that supplies the name is left out,
even if a later one has it. Bald does the same, and since 2026-12-30 the Lean linker, too (`Resolved.forgo`, `Settled.owner`).

A library's initialized variable takes the place of a COMMON one in LLD mode, too, unlike in LLD ([compatibility](compatibility.md), LLD #73693).
So Bald and the Lean linker keep the library with `--as-needed`, even if no section refers to the variable. Bald dropped it then until 2026-12-30.

## Stack traces

`TraceWhole.delivers` in [TraceWhole](../verification/aeneas/TraceWhole.lean) proves the only condition of the stage `traces` for `bald-sframe`: the joined table is sorted and says about each function
that stays exactly what its object says, a search finds each of these rows, and further rows are only about code that no object has. It covers versions 2 and 3, and both overflow modes.

It starts from two records of assumptions. `Known` has what other code does:

- `took`, `all_`: `parse` calls `tables` for exactly the `.sframe` sections of the program, with the bytes, relocations and symbols that the claim sees, and knows which sections stay (`Same.stays`, from 122). `parse` runs in parallel and is not translated.
- `valued`: the values of symbols are the addresses of the claim (125).
- `perm`, `sorted`: the parallel sort of `write` sorts, and `empty_first` puts the shorter of two rows for one address first.
- `size`, `image`, `leads`: the section has the size that `Plan::size` returned, its bytes reach the file, and a program header leads to it (125).
- `made`: after `join`, only `add_x86_64_plt` and `add_x86_64_ibt_lazy` changed the table. [TracePlan](../verification/aeneas/TracePlan.lean) proves that they only append well-formed rows and count
  their bytes, and that `Plan::size` is the size of the table. That nothing else changes it can be read in `bald-plt-unwind`, which calls them.
- Limits: a section has at most 2^39 bytes, the table less than 2^32, which `write` checks, the objects have at most 2^33 rows that stay, and addresses are below 2^63.

`Functions` has what assemblers and the layout guarantee: a function starts in its section, sections with functions have places of their own unless Bald folds equal
functions, and Bald's own rows have a size and are not about code of an object.

**Rows that contradict each other.** An object can have a row that reaches into another function of its section or behind the end of the section (`astray`).
No compiler writes one. GNU ld 2.42 and Bald keep such rows and sort them like others, LLD 23 copies them, and none of the three says anything. No linker can
write a table without overlaps for such an object. Until 2026-12-30 the claim asked for one, so the Lean linker refused the link and the proof left
it out. Now the claim asks that a search finds every row that its object doesn't contradict, and Bald meets that for these objects, too.

**Empty functions.** GNU as writes a row for a function without code. At the end of a section it has the address of the next section's first function.
A search takes the last row for an address, so the row of the empty function has to come first. GNU ld 2.42 can put it last, and so did Bald. Then a stack trace ends in the
function behind it. Now Bald and the Lean linker sort rows for one address by their size. In Bald `empty_first` does it, which is tested and not proved, like the sort (`sorted`).

## Freestanding links

[The claim](link-claim.md) covers static programs without a C library like all others. The Lean linker makes every x86-64 output without a script with the same stages (`System.takes`), and these check the file against `Means`.
Until 2026-12-25 it had other stages for freestanding programs, and the claim had a half of its own for them. In the survey of real links, the 760 small ones are all covered by the one claim, among them 137 freestanding static ones.

The older claim (`Equivalent`) stays, because streams 79 to 90 prove it for Bald. It is about `linkFreestanding`, the Lean linker with the older stages, which `LinkReferenceMain` also uses for its tests. It is an intermediate form of these
proofs and says nothing that the claim doesn't. The older stages have more than the claim needs: ROM overlays, scripts and other processors.

A theorem of 79 to 90 about one of Bald's functions mostly holds for the claim as it is. One in the words of `Demand`, `Target` or `Plan` needs a second version ([table](lean-linker-roadmap.md#what-carries-over)). Streams 121 to 128 state
theirs for all kinds of output, static programs with a C library among them, so freestanding ones add no stage to them.

**What parsing needs** (79). `ParseClaim` uses `readInfoAs 8 1`. The x86-64 case of `ObjectFile.read` uses `Format.readInfo {} 1 62`. Neither reader's success implies the other's.
In [the examples](../verification/SystemLinkReaderExamples.lean) both accept a two-section object. Changing only the null section's offset to one leaves only the system reader accepting it, even through `ObjectFile.decode`.
Changing only its alignment to one leaves only the older reader accepting it. These are differences between Lean readers, not evidence of a mislink.

- [`SystemLink.Reader.sharedInfo`](../verification/SystemLinkReader.lean) proves equality of the entire file information when both reads succeed on the same bytes, including resolved extended symbol indices.
  For a successful x86-64 `ObjectFile.read`, `retained` gives `SystemLink.Reads` and `Short.Decoded` for that very object and the older table. This includes section contents where loaded and file-backed,
  the names, bindings, kinds, locations, values and sizes of nonzero symbol rows, the separate rule for row zero and the decoded groups.
- For a nonempty file in `p.link.source.files`, [`chosen_read`](../verification/LinkReferenceSystemReader.lean) uses `¬ Excused p` to rule out `Unfit` by `Excused.damaged`.
  It gets the older read, rules out `Malformed` and proves the size and padding conditions for `ParseClaim`.
  In the same module, `selected_read` now derives the x86-64 read from `AsksSystem`, membership, nonempty bytes and `¬ Excused p`. The older read needs space for at least one section header after the ELF header. That rules out a copy shortened by `Finish.slim`.
- `selected_input` follows `System.program` through trimming and name resolution to an object or archive member. The package note, COMMON storage and the file for `--defsym` have empty bytes.
  Tidying on x86-64 leaves the object alone. Selection keeps the whole section array, flags, stack bit and GNU properties. It keeps each existing symbol row after `Resolved.plain` and `Finish.bound` adjust bindings, and can add rows.
  The bytes at the read can already reflect wrapping and export removal. The theorem also identifies the disk bytes and gives a sufficient condition for equality.
  [The static PIE example](../verification/LinkReferenceSystemReaderExamples.lean) applies the theorem to the first chosen file with an independent older read.
- `SHT_SYMTAB_SHNDX` (18) supplies one four-byte index per symbol of the linked table. On shared success its flags are zero. `Retained.direct` and `Retained.companion_unloaded` separate a symbol's location
  from allocation. A direct reference can name the companion without loading it. A direct index requires a zero companion word. The examples also check allocated ordinary data and an allocated companion
  that only the system reader accepts and loads. On shared success this companion has no relocations and keeps bytes only when named `.rustc` (the `studied` exception).
  Bald [classifies the companion as metadata](../crates/bald-section-class/src/lib.rs).
  A symbol's section number is distinct from a relocation table's target section.
- Given `ParseClaim`, its `complete` and the exclusion of `Unfit` give a successful parse. Apply `sound` and `indexed` to it with the padding and size conditions. The bridge does not discharge the assumptions above or prove the correspondence of Rust fields.
  `object_means` (see [Objects as inputs](#objects-as-inputs)) then speaks of the fields and names of the claim. Equality by hash for group signatures still needs `Distinct`.
- [`Reader.agreement`](../verification/SystemLinkReaderRows.lean) compares all rows in traversal order, including duplicates and signed addends. Ordinary RELA is read at its original offsets. For CREL the two successful reads use the same explicit-addend records, and `expand_checked` identifies every row at its rewritten offset. Only then does the comparison discard type zero.
  [`Selected.relocations`](../verification/LinkReferenceSystemReaderRows.lean) uses the actual section directory for allocated sections and notes. Success of `StaticRelocations.expand` on these bytes and this table remains a hypothesis. No assertion here identifies untouched RELA bytes in the expanded file or accepts implicit addends in the system reader.
- In the same module `means_reads` uses the places witnessing `Means`. For a present whole allocated code section whose size and name pass the `Case.data` guard, it identifies the original section checked by `holds`. It also extracts the processor feature promise. This does not prove Bald writes those bytes, or cover the fallback to an adapted atom.
  GNU properties still need agreement with Bald.

**`Lasting` in `Asks`** says that some file has, in a section of the program, a definition of each name that a loaded archive member defines. Without it claim 81 is false for
`ld -static c.o lib.a`, where both files have a COMDAT group `g`, `c.o` uses `etext`, and the member of `lib.a` defines it only in its copy of the group:

```asm
# c.s                                          # m.s, the member of lib.a
.section .text.g,"axG",@progbits,g,comdat      .section .text.g,"axG",@progbits,g,comdat
.weak g                                        .weak g
g: ret                                         .globl etext
.text                                          g: nop
.globl _start                                  etext: ret
_start: call g                                 .data
lea etext(%rip),%rdi                           .globl member
                                               member: .quad 1
```

GNU ld, LLD and Bald agree: they load the member for `etext`, drop its copy of the group, define `etext` as the end of the code and keep `member`. The claim gives the reference Bald's own
names, so it has `etext` from the start and never loads the member. The older stages of the Lean linker refuse the link ("linker-defined symbols changed archive selection"), so the claim about a whole link loses
nothing here. The survey of real links covers as many as without the condition.

## Shared libraries as inputs

`Library` is what Bald knows about a library after reading it: its own name, the needed libraries and where to look for them, a definition for each name
that a reference can have (`x` for the default version, `x@V` for each), and the names that it needs. `Library.Reads` compares this with
`SharedFile.read` of the Lean linker. A definition carries what later stages use: version, binding, visibility, kind, address, size, alignment, whether it
is read-only once loaded, and how it meets a tentative definition of the program.

`LibraryClaim` says, for a function that reads a library:

- `sound`: what Bald reads agrees with the Lean linker, if the library is `intact` and its hash table finds its definitions. Bald looks names up through
  `.gnu.hash`, as the loader does. Two of 686 system libraries have version names that were changed later, so that their tables miss them.
- `complete`: Bald reads what the Lean linker reads, if the tables have the form of the ELF specification (`tidy`). The path and the recorded name have to be
  `Spelt`: each letter stands for a byte, and there are fewer than 2^32 of them. A Lean `String` could hold others, but no command or file can.

Both are proved ([claim](../verification/aeneas/DsoComplete.lean)) for the parser as Bald ships it, in GNU mode and [in LLD mode](#shared-libraries-in-lld-mode). The end-to-end claim has to carry the
assumption that every shared library of the command is `intact` and `tidy`: no linker writes others, unless they have 4 GiB or more.

`complete` also has to know that the code outside of the translation returns, which is one structure, `Returning`:

- `nul_len`, `concat`, `join_runs` and the copies and tables in the arena of the link return. They are only asked for what a library below 4 GiB
  can need: up to 2^28 records, 2^29 names, one value or 16 GiB of text, with a symbol for each name of a run. The computer has to have the memory. An empty map or set can be made, a map can be walked to its end, and `with_arena` returns if its function does.
- Settings and numbers of the process can be read: `tables_trusted` and `several_workers`. So can the properties for other processors.
- `bytemuck` casts bytes of the file to records if they are whole and start at a multiple of the record's alignment in the file. This includes that the file itself starts
  at a multiple of 8 in memory.
- `count` of a `Take` returns at most what it takes, for the two iterators over a chain of the hash table, `len` of a range is its length, and memchr's search for text returns.

The assumptions hold together in one world ([DsoModel](../verification/aeneas/DsoModel.lean)), if types of equal size aren't confused (`Different`). There, two libraries of 392 and 488 bytes meet every condition of `sound` and `complete`, and Bald reads them as
the claim says ([DsoWitness](../verification/aeneas/DsoWitness.lean)). The second one has a `.gnu.hash` table. So the claim is not empty.

Aeneas can't translate the functions of Bald in this list, so they are assumed and tested:

| Function | Why not | Test |
| --- | --- | --- |
| `Records::new` and `get`, called through `Source::record` | Atomics, and memory without a value | [records.rs](../crates/bald-dso-definitions/src/records.rs): one value for each slot, also with two threads, and a panic past the last slot |
| `MapCell` | A pointer cast that changes a lifetime | [cell.rs](../crates/bald-dso-definitions/src/cell.rs): the first map stays |
| `join_runs` | Its closure returns the regions that it gets. Aeneas (e52ed488) reports no error, but Lean rejects the closure, whose result also has a function that gives the regions back. `bald-fill-regions` itself writes to memory without a value | [lib.rs](../crates/bald-dso-definitions/src/lib.rs): the runs follow each other, and a run without a symbol for each name panics |

Two differences are no faults. Bald keeps the definition of a version (`LibrarySymbol.marker`), which is no symbol of the program. And it checks more of the tables.
Both pass over hidden definitions, as loaders do. GNU ld can list `__start_x` as one.

The theorem speaks of `known`, which makes a `Library` from what the parser returns. The names of the definitions are those that the parser lists, and each has the answers of
`SharedObject::definition`, `enlarges_common`, `displaces_common` and `copy_alignment`. [show_library](../crates/bald-dynamic/examples/show_library.rs), which the
test runs, takes the names from `Definitions::keys`. If no name has two definitions, [these are the parser's names in their order](../verification/aeneas/DsoListedKeys.lean).
Otherwise `keys` walks the map, and gives the same names once each, in an order about which nothing is proved (`map_keys`). `Definitions` fills its records lazily through atomics and raw
pointers, for which the proof has a model ([assumptions](lean-linker-roadmap.md#stream-121-shared-libraries-as-inputs)).
Which libraries Bald keeps depends on the definitions of all inputs. `Resolved.loads` states it, and it belongs to the stage that selects files (122).

### Shared libraries in LLD mode

`LibraryClaimIn lld` is the same claim for either mode, and `claim_any` proves it. As LLD, Bald reads a library a little differently, so the claim asks more of the file:

- `sound` also needs `wellNamed`. Bald as LLD keeps an own name that is empty, where the Lean linker takes the name of the file. And if a symbol asks for a version whose number is
  left out in the table of needed versions, but isn't behind its end, Bald as LLD asks for an empty version. In GNU mode it refuses the library.
- `complete` also needs `strict`, which has LLD's own checks: there is a local symbol, and none after the first global one. No definition is local by its version.
  The version indexes belong to a table of dynamic symbols. And the records of needed versions are as many as the table says, one behind the other.
  LLD's check of these records (`bald_input_policy::versions::check`) is translated and proved, too, so LLD mode assumes nothing more about Bald.

All 686 libraries of an Ubuntu 24.04 system meet both conditions, and so do those that [the test](../verification/library_stage.py) links. The test compares both modes with the Lean linker.

### Definitions in libraries

**Both linkers take a name from the same library** (`same_library` in [SameLibrary](../verification/aeneas/SameLibrary.lean)): in GNU mode, a visible global with an ordinary name that no
object defines gets the definition that the Lean linker takes, the first symbol with the name in the first library that has it. If no library has it, the name stays open in both (`owner_open`,
`owner_first`). The theorem joins three translations: how Bald binds names (`real_linked` in [LinkLibraries](../verification/aeneas/LinkLibraries.lean)), how it searches the libraries
([FirstLibrary](../verification/aeneas/FirstLibrary.lean)) and how it looks a name up in one of them ([DsoProvider](../verification/aeneas/DsoProvider.lean), from the claim about shared libraries). It assumes:
- `SameSearch`: the binder calls the search that has a translation of its own.
- Both linkers have the same libraries in the same order, each as [the claim about shared libraries](#shared-libraries-as-inputs) says (`Looks`), and Bald's lookup of each name returns.
- No name has a zero byte, the name has no `@@`, the layout doesn't supply it, and the list of open names has no global twice.

From 2^21 questions on, one for each name and library, Bald builds an index of all names. It gives the same answers as the search without one (`index_same` in
[IndexedSearch](../verification/aeneas/IndexedSearch.lean)), however the work is split among threads: each name leads to the first library that has it (`new_ok` in
[IndexedNames](../verification/aeneas/IndexedNames.lean)). For this, a walk over the keys of a library has to meet the names in its list. That is proved for each library as the parser returns it (`listed_walks`). If a name has two
definitions, Bald walks a `HashMap` there, and the proof assumes of Rust's standard library that such a walk meets each entry once, in some order (`EachEntry` in
[DsoListedKeys](../verification/aeneas/DsoListedKeys.lean)). `Lookup::distinct` tells whether there is such a name. It returns for each library that the parser
accepts ([DsoDistinct](../verification/aeneas/DsoDistinct.lean)), and the names are the same whichever answer it gives.
The Rust test [index.rs](../crates/bald-dso-first-definition/tests/index.rs) compares the search with and without the index for such libraries.

After `--as-needed`, the import goes to the first library that is left and has the name, in the order in which those libraries are loaded, also if a group loads them in another order than the one in which
names were bound (`settles` in [SkippedLibraries](../verification/aeneas/SkippedLibraries.lean)). `effective_dynamic` skips the first libraries of the list if Bald has the index or the table of typed
references, which it builds from 2^24 names times references on, for example 2,000 imports and 8,400 references. None of the skipped libraries has the name, and if no library has it, none of them says what
type it expects (`skipped` in [MentionedLibraries](../verification/aeneas/MentionedLibraries.lean)). So skipping changes neither the library nor the type nor the size (`skipping`). As the reference reads those libraries, this is the first one that supplies the name, and the import's
type and size are about the symbol that the reference takes (`kept_library` in [KeptLibraries](../verification/aeneas/KeptLibraries.lean)). `effective_dynamic` itself, which calls `settled_metadata` for each
import in parallel, is not translated. That both linkers keep the same libraries is a condition of its own.

**From an open name to its library in the finished link** (`imported_library` in [ImportedLibraries](../verification/aeneas/ImportedLibraries.lean)): Bald binds the name to the first library that defines it, or
leaves it open (`bound_library`), and after `--as-needed` the import has the first library that is left and supplies the name in the reference, or none if none does. In a shared library, an open name may be an import from
no library in between. The global that `bind_all` leaves and the one that `settled_metadata` reads have one type in Rust, but two in the translations. `SameGlobal` assumes that they agree in what matters here.

Not covered are LLD mode, names with `@@`, and `classify`, which passes the names on. The join with `Chosen.Claim` is still to do.

Two of the 686 system libraries, `libpycrypto.so` and `libpyssl.so`, are outside of `sound`. They are `intact` and `tidy`, but fail `tables`: someone changed
the names of their versions from `OPENSSL_3.0.0` to `OPENTCL_3.0.0` and so on after the link, and `.gnu.hash` still has the hashes of the old names. Of their symbols only
the definitions of versions are named so, and only these are lost: `SSL_new@OPENTCL_3.0.0` has the hash of `SSL_new`. So a program that calls their functions is not affected.
For a small library with the same change, GNU ld and Bald in GNU mode both link a call to `f@OPENTCL_3`, and the program runs. They differ if a program asks for the name `OPENTCL_3`
itself: GNU ld gives the program an absolute symbol of its own, and Bald an import, which the loader does not find. No compiler asks for such a name. Both refuse to link a program with
these two libraries unless `--allow-shlib-undefined` is given, because `libpyssl.so` needs `set_error_3_0`, which `libpycrypto.so` does not define.

`intact` and `tidy` list what a library must look like. On 2026-12-25, all 686 libraries of an Ubuntu 24.04 system met both.
So did 251 random ones. A library that breaks `intact` can be read differently: Bald reads a second dynamic section and joins two DT_RUNPATH, the reference
takes the first of each. Bald stops at a needed version that is not at a multiple of 4, and the reference reads on. `ODD` in the test has a library with one odd field for each such case. Of 6,000 copies with one changed bit in a
table, those that both read and that are `intact` agree, and Bald refuses none that is `tidy`.

## Slots

`Slots` is what the scan of the relocations asks for: words of the GOT, functions with a PLT entry, names of libraries that get a fixed address in this file (a copy or
a PLT entry that all modules use), and words of input sections that the loader fills. `Enough` says that every relocation of a kept section then has a way
to its target. It does not mention the Lean linker's plan, because a linker can choose other slots.

A linker can also change an instruction so that it needs no slot. `changes` says for which relocations Bald does that. The others need theirs. The later stage that
writes the instructions uses the same function, so scan and writer cannot disagree. The code before a relocation limits what may change (`changeable`, `simpler`).

`Slots.Claim` says that the slots are enough whenever the scan succeeds, and that it succeeds if the Lean linker accepts all relocations.

`link_enough` in [ScanEnough](../verification/aeneas/ScanEnough.lean) proves `Enough` for programs at fixed addresses, position-independent programs and shared libraries. Each scan ends without an
error, and its notes are enough if these assumptions hold:
- `Filed` in [ScanSlots](../verification/aeneas/ScanSlots.lean): the tables of the link ([SlotTables](../verification/SlotTables.lean)) hold every word, PLT entry, copy and IFUNC that a file notes, unless a call can go to the function itself,
  and each word that waits for the loader is filled, or its value is known when linking (`Settled`). Not proved yet: Bald's tables, which have [theorems of their own](lean-linker-roadmap.md#stream-123-slots), have to be connected to it.
- `Matched`: Bald and the reference see the same relocations, bytes and symbols, and the linker changes each instruction whose slot is not noted. The first part follows from the stages of
  objects and names, the second from the stage that writes contents.
- `Run.Ready`: a section of the file goes into the output as its place says. `program_section` and `library_section` prove the loop over its rows.
- In a library, `Distant`: no distance goes to a symbol that the loader binds, which the reference refuses (`no_distance`).

Two links without anything assumed meet all of this ([EnoughExample](../verification/aeneas/EnoughExample.lean)): a library that calls a function, loads an address from the GOT and has a word for the loader, and a program that
calls an IFUNC, computes its address and has a word with the address of its own variable. Not covered: a field in read-only data that gets the size of a copy in LLD mode, and `.eh_frame`, whose notes
(`frame_notes`) are stated in another form.

The scan's own result can't be printed without a change to Bald, so the test reads the slots from finished files: the words in the sections of the GOT, the entries in the
sections of the PLT, and the loader's relocations. The sections that a file keeps and their addresses come from the linker's map, so sections that the program cannot reach
count too. On 2026-12-25 the slots of 137 files of Bald and 134 of GNU ld were enough: small C and C++ programs in most kinds of output, and random links. That includes
about 50,600 sections that nothing reaches. Then the test leaves out one slot at a time. That breaks a relocation for 4,148 of 7,985 slots of Bald. The rest have another way
or are not used by the kept code. For three files of GNU ld the search for the places of sections fails, so the test says nothing about them.

`stub` is for the address of an IFUNC. A program can compare two names of one function, so all of them have to get the address of one PLT entry. `stub` says which name that entry
belongs to, by the place of the resolver. In a library, the loader finds the exported names and the hidden ones have stubs, so nothing promises that all are equal.
The test can't see whether each word and instruction really has that address: a program of GNU ld with `&f != &alias` passes. `Case.stands` in the claim about the finished file asks for it,
and the stage that writes the contents (126) takes the entry from `stub`. `complete` allows a refusal for the programs of `Excused`.

With `stub`, the test ran on 118 files of Bald and 115 of GNU ld on 2026-12-25, among them all small programs with an IFUNC. All have enough. Its largest programs weren't run again. For two more files of Bald (`missing-pie`) and five of GNU ld, the comparison that finds
the places of the sections stops before the test looks at any slot.

## Selection

`Chosen` is what Bald knows once names are bound and unused sections are gone: the objects and libraries of the link, the definition of each name, the
exported names with version and visibility, and the sections that stay. `Fits` compares it with the `Selection` of the Lean linker, for inputs that are
already open. That Bald opens the same files with the same options belongs to 121 and 128.

- The same objects and the same libraries. The order of the objects can differ: in a group of archives, Bald puts a member that is loaded later beside the others of
  its archive, and GNU ld and the Lean linker put it last. So the statement identifies a file by its name, and by a number if several files have the same.
- The same definition for each name that a kept relocation, an unwind record of kept code, the entry point, `-u` or an export uses. Other names can differ.
- The same exports. Some more are allowed, such as `_end` (`incidental`), and a name that [every library has as the other kind](link-claim.md) (`exportable`).
- Which sections stay is Bald's choice. They only have to include what the loader runs, the definitions of the names above, and all that the kept
  sections and their unwind records refer to. A section `x` belongs to that if a kept section uses `__start_x`, and of `.tm_clone_table` all parts stay or none. `Fits.home` and `Fits.closed` say this in the form that the later stages need.
- With `--gc-sections`, Bald can keep more sections than the Lean linker. `Chosen.Claim` then says that Bald keeps the program with some of the sections that `Selection.allows` permits, and that its choice
  fits this larger program. All later stages are about that one (`Chose` in [ClaimStages](../verification/ClaimStages.lean)). In static programs with glibc, GNU ld 2.42 takes notes outside memory
  (`.note.stapsdt`) as starting points and keeps all that they refer to. That explains 122 of 125 extra sections in a Rust program, and Bald keeps as many as GNU ld there.

[SelectionOrder](../verification/SelectionOrder.lean) proves for the Lean linker's selection that each section comes once, in the order of the files and of their sections (`choose_distinct`,
`choose_orderly`), if each input section has its place as its number (`Numbered`).
[SectionNumbers](../verification/SectionNumbers.lean) proves this for every command and disk (`program_numbered`): the reader numbers sections so, and all steps up to the selection keep it. So the order needs no assumption for a command (`program_distinct`, `program_orderly`).

`Chosen.Claim` leaves out the links that `System.beyond` names, and those whose relocations the Lean linker refuses. One of these kinds is a program at a fixed address
that stores the address of an optional name in its data and also reads it from the GOT or calls it, while nothing in the link defines the name (`divided`). GNU ld, LLD and Bald put zero into the
data and leave the GOT to the loader. `Means` wants one answer for the whole program, so the claim would be wrong there.

A section with `SHF_LINK_ORDER` whose owner lost its COMDAT group goes with it, for Bald and the Lean linker, and its definitions, too (`system_masks`). But they still count when a linker looks
for a second strong definition of a name, and any use of a name fails if its only definition left so or with a lost group. Until 2026-12-30 the Lean linker accepted both, so the claim was false for such links.
Now it refuses them like GNU ld, LLD and Bald (`Resolved.unrivalled` and `Fate.deprived`). `ClashesFor` doesn't name them yet, so the claim doesn't ask Bald to refuse them. GCC 10 and older make such sections
for `-fpatchable-function-entry`, but without a definition. A weak definition that left with a lost group itself counts for nothing: the name is then a weak one
without a definition. In LLD mode the claim is false if another file needs that name: LLD forgets the need, and so does Bald, but the Lean linker reports an undefined name (`FORGOTTEN` in
[link_mode_differences.py](../verification/link_mode_differences.py)). The Lean linker also refuses a shared library that uses a strong definition from a lost group, which GNU ld, LLD and Bald leave to other files
(since 550ffd1a2b, the same test). This leaves such links out of the claim. Definitions in sections with `SHF_EXCLUDE` are no problem: here both linkers skip them.

**Storage that a library's weak variable replaces.** Until 2026-12-30 the claim was also false for a library that the command names before an object, with a weak variable that the object has as tentative storage and accesses
directly (`int v;` compiled with `-fcommon -fno-pic`, linked with `ld ./lib.so main.o`). GNU ld and Bald in GNU mode copy the library's variable, with its initial value. The Lean linker gave the program storage of its own with
zeros, and the claim called the other files wrong. GNU ld's rule, from links with each combination as a program and as a PIE (GNU ld 2.42). Bald in GNU mode gives the same values, and the program and the library always see one variable:

| The library's variable | GNU ld, Bald in GNU mode and the Lean linker | LLD |
| --- | --- | --- |
| Global, with a value | the library's | the program's zeros. Bald in LLD mode takes the library's if it is large enough |
| Weak, no version, read before any storage of the name, and code that stays uses the name without the GOT | the library's, by a copy, in storage of the size and alignment that the program asked for | the program's zeros |
| Weak, in any other case: with a version, after the storage, only used through the GOT or by a word or distance in writable data, or used directly only by code that `--gc-sections` removes | the program's zeros | the program's zeros |
| Only zeros | zeros | zeros |

If several libraries have the name, the first one counts. Nothing changes for a shared object, for a name with another visibility than the default, and for functions and thread-local variables. `-z nocopyreloc` and a protected variable make all three
refuse the link.

This depends on the sections that stay, so it can't be part of the choice of names. In the Lean linker it is a step of its own after the collection of sections, `Fate.lend` in [SystemLink](../verification/SystemLink.lean): `Fate.lent` says for which names, and
`Resolved.lend` gives them to the library. The theorems about the choice of names stay as they are, and `Trimmed.globals` says what changes after it. The storage has no relocations, so the same other sections stay. Nothing in between uses the old winner:
the exports and all sizes come from the names after this step, and in GNU mode `--as-needed` is settled before. (The collection starts from the exported names, too, but storage leads nowhere.)
Of the size, the claim says that the copy has room for the program's storage (`Case.copied`). GNU ld and Bald give it the size of that storage even if the library's variable is larger, and then the loader copies only that much, as for a variable that the program defines
itself. The Lean linker reserves the larger of the two.
Bald does this in `references::after_gc`, about which nothing is proved yet. `Machine.copies` says which relocations count, from GNU ld's links for x86-64, AArch64 and RISC-V. Bald differed for some (a distance in
writable data on x86-64, literal loads and `movz` on AArch64) and now does the same, but for a distance in writable data of an AArch64 program at a fixed address. Tests: `storage_and_weak_variables` in
[link_mode_differences.py](../verification/link_mode_differences.py).

**Names of the other kind.** Until 2026-12-30 the claim was false in GNU mode for a program and a library that define one name, one of them as a function and the other as data. Now [the file may export the name or not](link-claim.md),
unless something asks for the export.

Of the two theorems that connect Bald's archive drains to the Lean linker, `members_exact` (the drain in queue order) said nothing before commit
5b482e8132: no link could meet its assumptions. Since then an example meets all of them, and one meets those of `scan_loads` (the scan in GNU ld's order).
But until 25 December 2026 both asked for something of every table that fits the archives, and some of those tables lack it as soon as two archives
have a name. That is so in every static C program, so neither theorem said anything about one (`Leads`, `writes` and `rows` before `leads_exact`).
Now a [second example](../verification/aeneas/PairLoads.lean), with such a name and a library behind the archives, meets all assumptions of `scan_loads`. For the scan,
[tracked_loads](lean-linker-roadmap.md) no longer assumes when `GroupPasses::allows` skips a pass, and
`eager::collect` is proved to list the symbols of the named files for it. `members_exact` no longer assumes what functions of `speculate` do.

The proofs of 80 to 82 cover the search in archives, the competition of ordinary definitions and the collection of sections, for freestanding links. Missing are
versions and exports, and tentative storage that meets a library's definition.
The proof about the archive drains also leaves out links in which only the command line asks for a name, by `-u` or as the entry point, and an archive has it (`Command.quiet`).

### Winners, COMMON and COMDAT groups

These are proved for every kind of output, in both modes ([list](aeneas.md#small-crates-from-one-catalog)). `ReadAll.winners` in [SystemObjects](../verification/aeneas/SystemObjects.lean) says which definition each
name has after Bald's walk over the objects (`walk_shard` in bald-resolve-walk), and `system_masks` in [SystemGroups](../verification/aeneas/SystemGroups.lean) which sections COMDAT groups drop. They speak of `Choosing.owner`,
which the Lean linker's `Selection` starts from. What they assume:

- The Lean linker loaded the objects that Bald has (80), and Bald's load ranks order the files where two weak definitions, or two strong ones with `--allow-multiple-definition`, compete (`Ranked`).
  The walk over the groups takes the files with groups in the order of loading (`turns` in `AllGroups`).
- Both read the same object: `ReadsTables` for symbols and `Indexed` for groups, which 79 proves of the parser. `ReadBoth` and `ReadGroups` list what else they need of the file: no symbol version in a global name, no
  `--wrap`, and no global name in an excluded section of split debug information (`excluded` of `System.beyond`).
- The shards list the names of the objects (`Occurs`, proved for the numbering in [NamesOccur](../verification/aeneas/NamesOccur.lean)), and no two signatures of groups have the same hash and length.
- In LLD mode, no GNU unique definition meets a weak one or is there with `--allow-multiple-definition` (`Plain`). `Lazy.strange` refuses the first.
- No library's definition changes tentative storage of the name (`quiet`), unless an object defines it strongly. This is the subject of bald-resolve-dso-commons, after the walk. For LLD mode it is proved
  what Bald does there (`grow_exact` in [GrownAll](../verification/aeneas/GrownAll.lean)), but not yet that the Lean linker does the same. For GNU mode nothing is proved.

The visibility that a name has after the walk is proved, too (`noted_exact` in [WalkNoted](../verification/aeneas/WalkNoted.lean)), and that it stays to the end if the name has a definition (`visible_exact` in [BindVisible](../verification/aeneas/BindVisible.lean)). What else follows the walk is open: definitions of libraries for the names that it leaves open, and the steps up to `Chosen.home`.

[The test](../verification/selection_stage.py) takes the choice from Bald's own reports: the files from `--trace`, the removed sections from
`--print-gc-sections`, and the definition of a name from its address in the symbol table and the section that `-Map` has there. `--cref` is no help, because it ranks the definitions again
instead of asking the resolver. On 2026-12-24, 386 links of Bald fitted: C and C++ programs in every kind of output, also with `libc.a`, and random links. They use 37,399 names. For 1,571 of
them the file does not show the definition, mostly because nothing defines them. For these the test takes the Lean linker's choice, so it says nothing about them. It noticed each of 5,408 changes of one definition, export, file or section.
Since 2026-12-25 the test also finds the library of a name without a version: the first needed one that has it. Before that it could not notice a wrong one.
The reports name a section only by its name, so if a file has several of the same name and not all are gone, the test counts them as kept.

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

If an input stores bytes in `.bss`, `_edata` and `__bss_start` still stand before that room, as in GNU ld. `Means` also asks that all stored data comes before these names, which no layout can give then.
In GNU mode `_edata` ends only the ordinary data, and large data follows `.bss`.

Constants can be in a room that changes if a writable section of the same output name is there too, even an empty one (`drawn`). GNU ld, LLD and Bald agree on this.

**What it leaves to others.** Merged constants and unwind records have no `Piece`: 84 and 127 say where an entry is in its room (`LayoutRoom.pool`). The values of ordinary symbols and the entry point follow from the places of the pieces
(85b). 122 says which sections are kept, 89 that the file has these headers, and 126 that gaps in `.init` hold NOPs.

**What follows from it.** `LayoutInput.of` makes the input from a `Selection`, the kept sections, the slots and tables, and `Laid` says how `Places` come from the result.
Then the statement gives every condition that 125 owes, and more:

- [ImageStageProofs](../verification/ImageStageProofs.lean): `pages`, `program headers` (`headers`), and that a loader can map the file (`readable`, for `File.open`), if the file has the layout's headers (`Shown`, from 89).
- [ImageStageJoin](../verification/ImageStageJoin.lean): `addresses`, `overlaps`, `kept sections` (`keeps`), `section_ranges`, `startup_tables` and `entry_point`.
- [ImageStageEdges](../verification/ImageStageEdges.lean): `names of the linker` (`edges`), for every kind of output. [Its example](../verification/ImageStageEdgesExample.lean) has two files that meet all assumptions: a static
  program with a table of resolvers, and a library with a dynamic section.
- [ImageStageProtected](../verification/ImageStageProtected.lean): `protection`, also for every kind of output. [Its example](../verification/ImageStageProtectedExample.lean) is a program with RELRO, a function that the
  loader binds late, a word for the address of a symbol and a copied variable.
- [ImageStageFewer](../verification/ImageStageFewer.lean): Bald can keep a section that the program does not need, for example `.stapsdt.base` for the notes of debuggers, as GNU ld does.
  Data with a name that a library dropped by `--as-needed` defines too is another example.
  A layout that is right for these sections too is right for the program alone (`fewer`), if nothing looks for them by name.

Their hypotheses name what other streams have to supply:

- 122 (`Chosen.lost` of 120): the roots are kept, and so are all parts of a table that somebody walks.
- [SelectionOrder](../verification/SelectionOrder.lean) proves that the sections of a `Selection` are in order (`orderly`), and that none is there twice (`distinct`). `--wrap` and `--exclude-libs` give the sections other numbers in the reference than in the user's file.
  The loaded ones keep their order, which the test uses.
- 84 (`Asked`): merged parts have places in the order of the table, the first one at its start (`merged`). A room with merged constants has a part with constants (`pools`). No section with `SHF_LINK_ORDER` describes
  a merged one (`plain`).
- `Edged` for the names of the linker. 83: a room is `.bss` or `.ldata` exactly if its inputs belong there by name (`called`). 124: DT_PLTGOT leads to the table of the slots (`slots`), and a file has tags exactly
  if it has a dynamic section (`tags`). 89: the first segment has all headers (`heads`). 126: a static program applies the relocations of its table of resolvers, and has no others (`startup`, `quiet`). Of the inputs it asks
  that none stores bytes in `.bss` and that `.ldata` has large data only (`usual`), and that a program which uses one end of the table of resolvers uses the other, too (`both`).
- `Shielded` for `protection`. 128: the layout gets the options of the file (`relro`, `now`). 126: the loader's words are in the tables of the layout (`calls`, `words`). 123: a copied variable has a place of its own, unless
  the library has it as a constant (`copies`). The Lean linker refuses `-z rodynamic`, so that is left out (`still`).
- 85b (`entry_point`): the entry address is the address of the section of the entry symbol plus the symbol's offset there.

**The test.** A build with `--features bald-elf-header-symbols/layout-dump` writes the finished layout of a link to the file that `BALD_INTERNAL_TEST_LAYOUT_DUMP` names. Shipped builds don't have this.
The test compares it with the inputs and the options, for the programs of the tests about whole links, two with alignments and data of all kinds, and random links, in GNU and LLD mode and with options such as `-z separate-code`,
`-z noseparate-code`, `-z norelro`, `-z now`, `-z max-page-size`, `-z rodynamic`, `-z pack-relative-relocs` and `--no-rosegment`. The sizes of rooms without inputs are Bald's own, so `sizes` only
means something in a proof, and tentative definitions are not listed. On 2026-12-25, 853 layouts were right, and each of 1,432 copies with one change broke exactly the condition that is about it.
The test also compares the input sections of each layout with those that the reference selects, and checks the hypotheses about 120 and 122 on them:
It checks three assumptions of `Edged` on each layout, too: `called`, `full` and `heads`.
750 of 853 layouts have a counterpart there, the reference refuses the options of 102, and one random link in LLD mode differs in
a known way (`KNOWN` in the test).
The test found two faults in GNU mode, which are fixed: a read-only section without contents drew `.note.ABI-tag` and `_edata` behind `.bss`, and in a program without any data `_end` lay before the last slots of a
lazily bound `.got.plt`.

To prove it, stream 85's `OrdinaryStage.placed` is the start: it covers the order and the addresses of an ordinary GNU link for any image base. What is proved beyond that, and what is
missing, is in the section of [stream 125](lean-linker-roadmap.md#stream-125-layout-for-all-kinds).

## Contents

`ContentsClaim` is about a function that writes section contents, words of the GOT, PLT code and the loader's relocations. It gets the program, the kept sections,
the places from the layout and the slots with their keys, and changes only its own `zone` of the file.

- `named`: a relocation of the loader names no other dynamic symbols than those in `Spots.rows`, which 124 makes.
- `filled`: each slot does what its key asks for (`Spots.Filled`), also a slot that no kept code uses. `holds` has one case for each kind of slot, in the
  words of `Means`: `points`, `initial`, `general`, `self`, and `calls` for a PLT entry.
- `delivers`: the conditions that [126 owes](#who-owes-which-condition), about each later file with the same bytes in the zone.

The way there: `Slots.Enough` gives each relocation its slot, `filled` says what is in it, and the proofs of 87 say which number a field gets for a given address. Then each
relocation meets `Case.field` or `Case.access`. `Before` stands for what the layout has established. It is a parameter until 125 has its statement.

[SectionMeans](../verification/SectionMeans.lean) has this way for one section, about any linker. By `holds`, a section with bytes in the file is right (`Case.holds`) if each of its
relocations is right by itself, its other bytes are those of the input, and the loader writes only fields of relocations in it. These files say when a relocation is right:

- [FieldMeans](../verification/FieldMeans.lean): a field has the value of its rule, for an address that the claim allows for the symbol (`plain`). By `field_written` in
  [FieldsWritten](../verification/aeneas/FieldsWritten.lean), Bald writes such a field for each relocation whose instruction stays. Assumed: the addresses that Bald
  looked up are ones that the claim allows (`Meant`), the value fits, and nothing changes the field later. An example of two
  halves shows that all of this can hold together, for one `call`: `call_written` in [FieldsExample](../verification/aeneas/FieldsExample.lean) has the part about Bald,
  in a static program, and `call_meant` in ContentsExample the part about the file, with the same addresses and bytes.
- [RelaxMeans](../verification/RelaxMeans.lean): a use of a word in the GOT becomes `lea`, a direct call or jump, or an operation with a number. [GotChanged](../verification/GotChanged.lean)
  has the same for code that the file has byte by byte. By `relaxed_field` in [GotRight](../verification/aeneas/GotRight.lean), Bald writes such code whenever it changes the instruction
  around a GOTPCREL, GOTPCRELX, REX_GOTPCRELX or CODE_4_GOTPCRELX field, and changes nothing else in the section. Assumed: the bytes of the instruction before its field are still those of the input
  (`Fresh`), the file has what Bald wrote (`Filed`), and what the symbol and the output are (`Fine`). [GotExample](../verification/aeneas/GotExample.lean) has a static program that meets all of this.
- [ThreadMeans](../verification/ThreadMeans.lean): an access to a thread-local variable keeps its form, and the word in the GOT holds what it is for.
- [ThreadRelax](../verification/ThreadRelax.lean): a program changes such an access into a cheaper one. [ThreadWholeBlock](../verification/ThreadWholeBlock.lean) has both for
  the descriptor of the whole block, `_TLS_MODULE_BASE_`. By [ThreadWritten](../verification/aeneas/ThreadWritten.lean), Bald writes such code in GNU mode
  whenever it changes an access, with a number for a variable of the program and through a word of the GOT for one of a library. Assumed is `Filed` as above, that the word of the GOT
  has the distance, that the number leads to the variable (`owns`), and that the next relocation calls `__tls_get_addr` (`Calls`).
  [ThreadLoadExample](../verification/aeneas/ThreadLoadExample.lean) has a static program with one variable. Not done are code for x32, and local dynamic in LLD mode, which subtracts from the thread pointer.

**For a whole section**, `All.right` in [SectionRight](../verification/aeneas/SectionRight.lean) puts these together: Bald's loop over its relocations leaves a section that `Case.holds` accepts, if each turn
is right by itself (`Right`) and no two turns share a byte. A turn has the bytes of its instruction and field as its part, so what an earlier turn wrote right before the instruction does no harm. Each kind of
turn has two theorems. The first (`..._step`) is about Bald: it writes nothing but its part. The second (`..._right`) is about the file:

| Relocations | Bald | File |
|---|---|---|
| fields, also for a merged section, or a call of a library's function through the PLT | `word_step`, `goes_step` | `word_right` |
| words of 8 bytes, whatever Bald leaves for the loader | `pointer_step` | `pointer_right`, from the loader's relocation |
| uses of a word of the GOT that stay | `word_step`, `goes_step` | `address_right`, from what the word holds (`Spots.holds`) |
| uses of the GOT that Bald makes direct | `got_step` | `got_right` |
| accesses to a thread-local variable through the GOT that stay | `goes_step` | `slot_right`, from what the word holds |
| distances of thread-local variables | `goes_step` | `distance_right` |
| accesses to thread-local variables that Bald makes cheaper, and the calls of descriptors | `thread_step` | `thread_changed` and `call_right` |

The theorems are in [SectionWords](../verification/aeneas/SectionWords.lean), [SectionKinds](../verification/aeneas/SectionKinds.lean), [SectionThreads](../verification/aeneas/SectionThreads.lean) and
[SectionSlots](../verification/aeneas/SectionSlots.lean). [SectionExample](../verification/aeneas/SectionExample.lean) runs the loop over a call, a load from the GOT and a load of a thread-local distance right behind
each other, and [AccessExample](../verification/aeneas/AccessExample.lean) over general dynamic, local dynamic,
a descriptor, and the descriptor of the block (`_TLS_MODULE_BASE_`). [GoesExample](../verification/aeneas/GoesExample.lean) has a call through the PLT,
[LibraryExample](../verification/aeneas/LibraryExample.lean) the accesses of a shared library, and [SlotsExample](../verification/aeneas/SlotsExample.lean) a file with words of the GOT.

**From Bald's tables.** [SectionTable](../verification/aeneas/SectionTable.lean) builds the turns from the relocations as Bald reads them, with records of type 0 and pairs, so `table_right` needs one statement
for each record. [FieldPlaces](../verification/FieldPlaces.lean) proves for any linker that the address of a symbol in the layout (`Here`) is one that the claim allows, for every kind of plain field.
By `program_section` in [WholeSection](../verification/aeneas/WholeSection.lean), this settles sections of programs, at a fixed place or not, and of shared libraries: Bald relocates them, and `Case.holds` accepts them, if
the symbols in Bald's table have the addresses of the layout, the loader only fills words that have an address (`Filled`), and each record is of a known kind.
[WholeKinds](../verification/aeneas/WholeKinds.lean) has plain fields whose values fit, including `R_X86_64_TPOFF32` (`Plainfield`), calls through the PLT (`Called`), uses of the GOT that Bald makes
direct (`Direct`), uses that keep their word (`Kept`), and words for the loader (`Pointer`), if the entries and words do what they are for. A symbol can be a weak one that is missing, or a library can have it.
[WholeThreads](../verification/aeneas/WholeThreads.lean) has the accesses to thread-local variables: loads of an offset (`Offset`), general and local dynamic with the calls behind them (`General`,
`Block`), offsets in the block (`Within`), descriptors with their calls (`Descriptor`, `Through`), and the same by a word of the GOT for variables of libraries (`Loaded`, `GeneralLoaded`, `DescriptorLoaded`).
[LibraryKinds](../verification/aeneas/LibraryKinds.lean) has what a shared library adds: calls of a function that another file could replace (`Sent`), distances to its own symbols (`Far`), and accesses to
thread-local variables that stay and ask the loader (`Asks`, `Asked`). A symbol that nobody replaces is `Own`, for example each local one (`own_local`), and also gives merged constants their distances (`Own.finds`).
The examples together have each kind: [StaticExample](../verification/aeneas/StaticExample.lean), [KindsExample](../verification/aeneas/KindsExample.lean),
[ThreadsExample](../verification/aeneas/ThreadsExample.lean), [StaysExample](../verification/aeneas/StaysExample.lean), [MovedExample](../verification/aeneas/MovedExample.lean) for a file that the loader can
move, [BorrowedExample](../verification/aeneas/BorrowedExample.lean) for a program that uses a library, and [SharedExample](../verification/aeneas/SharedExample.lean) for a library. Bald's table has zero both for a missing symbol and for one of a library without a call, so the layout only has to have
symbols whose address a field needs.
[WholeMerged](../verification/aeneas/WholeMerged.lean) has fields for merged constants and strings (`Fragment`), where the symbol and the addend together name a piece and Bald writes its address
([MergedExample](../verification/aeneas/MergedExample.lean)).

**The state of a section.** `new_whole` in [ApplyImage](../verification/aeneas/ApplyImage.lean) proves what `Section::new` makes of the tables, for each kind of output in GNU mode, unless the section loses
bytes or branches lead past other jumps (`--branch-to-branch`). In SharedExample the state is exactly the one that Bald makes (`made`).

**Values that don't fit.** By `program_decided` in [WholeStops](../verification/aeneas/WholeStops.lean), a link either stops with an error or has everything that `program_section` gives. So it is no
assumption that values fit: [SectionRefuse](../verification/aeneas/SectionRefuse.lean) and [ApplyTlsRefuse](../verification/aeneas/ApplyTlsRefuse.lean) prove that Bald refuses the others. In
[StopsExample](../verification/aeneas/StopsExample.lean) a call can't reach its function. Fields of 8 and 16 bits still need values that fit, because Bald, like GNU ld, takes more of them than the claim does.

**Values of 16 bits that GNU ld takes and the claim doesn't.** GNU ld and Bald store values from -2^16 to 2^16-1 for `R_X86_64_16` and `R_X86_64_PC16`, and `R_X86_64_8` is alike.
- An address below -2^15, as -40000, is stored as 25536. Read with a sign or without one, that is another number, so refusing it is right.
- **Open:** a distance from 2^15 to 2^16-1 (`R_X86_64_PC16`) is right for code that reads it without a sign, for example from a table with `movzwl`. Such a program runs when GNU ld links it, but the Lean linker refuses the link
  and the claim the file. LLD refuses the link, too. So the rule of this relocation has to depend on the mode, while `Machine.rule` only knows the machine. It is used by the scan, the audit, `Context.field`, `Case.field`
  and their proofs, and the short description has the range in `formula`. `R_X86_64_PC8` has no such values, as GNU ld refuses them.

**What LLD mode changes.** `Whole` asks for GNU mode. In LLD mode, Bald writes other bytes in these cases, and the theorems need new branches for them:
- Uses of the GOT: a load whose symbol moves with the file becomes a `lea`, also in a program at a fixed place, and arithmetic on 32 bits keeps its word (`classify_plain`).
- Thread-local variables: relaxed code for local dynamic counts from the start of the block, so it subtracts the size of the block. The addend, plus 4, is added to the offset or to the address of the word.
  General dynamic in a library doesn't become initial exec.
- Words of 8 bytes that the loader fills by a symbol's name hold the addend, not zero (`applied_symbolic_word`).
- `R_X86_64_PC64` of a replaceable indirect function leads to the function, not to its entry of the PLT, and no distance is left to the loader.
- Fields of 8 and 16 bits take fewer negative values.
- Sections that aren't loaded: other values for what is discarded, and offsets of thread-local variables count from the block.

Still assumed: that the values in Bald's tables are the addresses of the symbols and slots, that the loader writes only to fields of these relocations, and that Bald works through the whole table in one part
(`parts::split` can divide long ones). Not covered are sections with erased bytes or flipped branches, and references to discarded sections.

They assume what the linker's own stage has to give: the new bytes, that the loader leaves them alone, and that the address is one for the symbol. `Fine` leaves out one thing that Bald does: a call
with other padding (`-z call-nop`), an option that the Lean linker doesn't take, so the claim is not about such links. Not covered are sizes of symbols,
changed code for `_TLS_MODULE_BASE_`, local-dynamic code that subtracts, unwind records and sections of zeros. [ContentsExample](../verification/aeneas/ContentsExample.lean)
has a file that meets these assumptions, and all conditions of the stage (`all_conditions`).

[GotApart](../verification/GotApart.lean) is about the condition `GOT words`. It holds if no variable of the program contains a word that code uses or that the loader fills for a call
(`slots_apart`), for example because these words are in a range of addresses without variables (`foreign_in`). Left for 125: that `.got` and `.got.plt` are such ranges.

[LoaderRows](../verification/LoaderRows.lean) is about the loader's relocations. If each is in order (`Proper`: a kind that the loader knows, a symbol if the kind needs one, a place that the
loader can write, a resolver of this file) and the dynamic section names the tables (`Tables`), the conditions `written words` and `resolvers` hold, and `Spots.Named`.

[CodeFillRoutines](../verification/aeneas/CodeFillRoutines.lean) is about the condition `startup routines`: `.init` and `.fini` are made of pieces from several files, and control runs through the gaps
between them. Bald fills each gap with whole no-ops that the claim accepts (`falls`), also in LLD mode, which has traps in the gaps of all other code. If the layout meets its own condition of that name, the
pieces are in the order of the inputs and none overlaps the next ([ImageStageRoutines](../verification/ImageStageRoutines.lean), `routine_parts`). So the condition holds (`joined`) if no-ops fill all bytes between two
pieces, and the tags for the loader lead to the symbols of the two functions (`Called`). Left for 125: that Bald's layout meets its condition. Left for 124: the tags.
Also left: that `write_gaps` in `bald-output-code-fill` finds exactly these gaps. [The example](../verification/aeneas/CodeFillExample.lean) is a static program with two pieces of `.init`.

[StartupTable](../verification/StartupTable.lean) is about static programs at a fixed address, which have no loader. If `.rela.iplt` has only `R_X86_64_IRELATIVE` rows from
`__rela_iplt_start` to `__rela_iplt_end`, each for a writable word and with a resolver of the inputs (`Calls`), the conditions `startup relocations`, `written words` and `resolvers` hold, and the
startup code gets exactly these rows (`delivers`). For an empty table, `DriverStartupApplied.empty` has the first one. A static program that can be loaded anywhere has its rows in `.rela.dyn`, so
`LoaderRows` applies. [The example](../verification/StartupTableExample.lean) is a program with one indirect function. By `own` in [ResolverHome](../verification/aeneas/ResolverHome.lean), the address
that Bald's `section_sym_value` computes for an indirect function is such a resolver (`Own`), if Bald put its section where the claim has it.

[The test](../verification/contents_stage.py) looks at every word of the GOT and every PLT entry of a file and asks for a name of the program that explains it, and it does the same for the symbols that relocations name. On 2026-12-24 it
explained all of them in 583 files of Bald. It also noticed each of 73 changed words. GNU ld leaves unused jump slots, so its files are not part of the test.
Its search for places follows the code from the entry point, but without `--gc-sections` the file also has sections that no code reaches. A word that only they use has to hold exactly the address that
the symbol table gives for a name defined in such a section. The test counts these words: three in a static PIE in C++, for example.

## Unwinding

`described` lists the unwind records of the inputs that describe kept code. `UnwindClaim` is about two functions: `measure` gives the sizes of
`.eh_frame` and `.eh_frame_hdr`, and `write` fills them. Then `Lists` has to hold:

- Each record and its header say the same as in the input. Padding can differ. The claim leaves out links with two records for the same code, or with records for code in a mergeable
  section, whose places `base` does not give. Whether the Lean linker accepts such a section is not checked.
- With `--eh-frame-hdr`, a search of the table finds the record of each function, and no other record starts in it. Rows for the PLT can come in between.
- In a static program, the same holds for the records that GCC's startup file registers.
- The rows of the search table and the registered records are in order, no two start at the same address, and each row leads to a record for its address. That
  goes for the linker's own records, too. Each record leads back to a header.

Bald adds records for its own PLT. They depend on the slots, and they grow if a distance needs 64 bits or the PLT is not aligned to 16 bytes, which only the
settled layout shows. So `measure` and `write` get what Bald adds as an argument (`γ`), which the layout supplies. `room` says what the inputs need.

**Proved** for every kind of output:

- [UnwindFound](../verification/UnwindFound.lean): a table whose rows are in order, for functions that share no address, finds each record
  (`found_of_apart`, `indexed_of_tabled`).
- [UnwindRead](../verification/UnwindRead.lean): the unwinder reads the rows from the bytes of the table (`unwind_tabled`).
- [UnwindWalk](../verification/UnwindWalk.lean) and [UnwindRegistered](../verification/UnwindRegistered.lean): the records that the startup file of a static
  program registers are found, whatever their order (`registered_of_follows`).
- [UnwindWritten](../verification/UnwindWritten.lean): the claim finds the record of a function where the linker put it (`written_of_copied`), if the record and its
  header are copies of those of the inputs and their references lead to the right places (`Copied`). By `fine_distance` and `fine_address`, a field with the distance to a symbol or its address does.
- [UnwindLaid](../verification/UnwindLaid.lean): the records of a section, one after another up to an end mark, give all of `Lists` (`lists_of_filled`), if each function has its record,
  the search table has their rows in order, and the startup file has its place between two of them. Copies of the inputs' records are such records (`Copied.header`, `Copied.description`).
  A copied header gives the same encoding, although its pointer to the personality routine changes (`encoding_same`). It is assumed that no relocation of a header changes anything
  else. The conditions on the layout hold in eleven files of Bald, from small C programs to Bald itself with 122,888 records.
  [FrameLists](../verification/aeneas/FrameLists.lean) gets them from the bytes that Bald's writer leaves (`header`, `description`, `back`, `laid`).
- [FrameFilled](../verification/aeneas/FrameFilled.lean): after `write_eh_frame`, `Lists` holds for the file (`filled_lists`), for every kind of output with a search table. It is still
  assumed that the records lie one after another in the plan of the layout (`Lined`), and that the loader maps both sections (`Mapped`). Bald's own records for the PLT come behind
  those of the inputs (`FrameBody.Own`).
- [FrameTaken](../verification/aeneas/FrameTaken.lean): the same for records that Bald takes over from its inputs (`taken_lists`). What the collector has to deliver for each fragment
  is `Known.Right`: a header, or a description that leads back to its header, with the bytes and relocations of the input. Each kept function has to
  have such a fragment (`Found`); then the claim finds its record. Bald writes equal headers of several inputs once (1,047
  descriptions of a small static C program share four headers), so a header can come from another input than its description. References are `R_X86_64_PC32`, or `R_X86_64_32` as in
  C++ code compiled with `-fno-pie`.
- [FrameRights](../verification/aeneas/FrameRights.lean) goes from the collector's result (`FrameAnyLink.any_link`) to the same claim (`rights_lists`). `rights` gets `Known.Right` for all fragments
  if each comes from a record of an input section (`Comes`), of which Bald's writer has the same bytes and relocations (`FrameOwn.Read`). Only the relocations of the kept records have to lead
  somewhere (`Reaches`), not those of dropped functions. The encoding of code addresses is `DW_EH_PE_pcrel | DW_EH_PE_sdata4`, as the usual compilers write it, and no relocation is in the size (`Usual`).
  By `FrameSaid.twins`, headers with one key are equal, if each target of the collector stands for one symbol of the claim. Still assumed: that the layout passes the
  collector's result on (`Placed`).
- [FramePlt](../verification/aeneas/FramePlt.lean): Bald's own records for `.plt` and `.plt.sec`. By `owns`, the finished section has them behind those of the inputs, each is a
  header or a description that leads to its section, and the search table has their rows. By `describes` and `sited`, the plans of `describe` are like that once `Plan::hints` asks for
  no other layout. `rights_lists` and `FrameAll.lists` cover links with these records and links without (`FrameRights.Plt`). A plan without a header of its own uses one of the inputs that has the bytes of
  the usual one and no relocations, as in most C programs. By
  `plt_witness` in [FramePltWitness](../verification/aeneas/FramePltWitness.lean), the hypotheses of `owns` about the layout hold together for a program with both sections.
- [FrameAdded](../verification/aeneas/FrameAdded.lean): `attach_one` changes nothing, or adds one plan at the end of the records and moves the end mark behind it (`attached`). It
  gives the plan the header of an input only if that has the bytes of `standard` and no relocations (`Picked`). By `booked` in
  [FrameBooked](../verification/aeneas/FrameBooked.lean), the plans of several calls lie one behind the other, as `Plt.stack` asks. By `prepared` in
  [FramePrepared](../verification/aeneas/FramePrepared.lean), `prepare` adds one plan for each of `.plt` and `.plt.sec` that has entries, for all of its code, and no others. It needs an
  `.eh_frame` in the link and no retpolines (`-z retpolineplt`, for which neither GNU ld nor Bald has records). By `plt_prepared` in
  [FrameReused](../verification/aeneas/FrameReused.lean), the layout after `prepare` has all of `FrameRights.Plt`: the header is the usual one in the claim's input, too, if Bald reads the same bytes and
  relocations there (`Sees`). Still assumed: that the layout carries the collector's fragments (`Carries`), that no input record is rewritten (`Whole`; Bald does this for headers with absolute
  addresses), and that the final layout has settled (`Settled`), which the loop in `bald-layout-settle` sees to. By `PltRecord.hinted`, a layout with everything in reach has settled.
  In [FramePreparedExample](../verification/aeneas/FramePreparedExample.lean), all of this holds together for a link with `.plt` and `.plt.sec`, for which `prepare` returns
  ([FramePreparedRuns](../verification/aeneas/FramePreparedRuns.lean)).
- [FrameComes](../verification/aeneas/FrameComes.lean): the walk through the input sections (`FrameAny.section_exact`) and the collector (`any_link`) give `Comes` for each record,
  with the header that its pointer names, and leave out the descriptions of no code. `Section` lists what this needs of an input section.
- [FrameAll](../verification/aeneas/FrameAll.lean) puts all sections together (`lists`): the claim holds for all functions that `described` lists, if Bald keeps them (`Keeps`). By
  [UnwindDescribes](../verification/UnwindDescribes.lean) and `FrameKept.kept`, each of them has its record in the collector's result. Still assumed: that no two of the functions share
  an address, and what `Placed` and `Mapped` say about the layout.
  By `witness` in [FrameRightsWitness](../verification/aeneas/FrameRightsWitness.lean), all of this holds together for a link of one object with one function, and so do `Placed` and
  `Mapped` for its finished file. In [FrameWholeWitness](../verification/aeneas/FrameWholeWitness.lean), `write_eh_frame` makes that file from one whose two sections are still empty
  (`writes_`), and `lists` gives the claim for it (`whole_link`), so all its assumptions can hold together. That link is static, with a search table and without a PLT.
  Its startup file could register the records from their start on (`Starts`). To show this, a caller needs the size and place of each record, so `lists` returns them.
  The claim is about the whole input sections, with the records of dropped functions (`Selection.grown`), so both linkers read the same bytes.
- [UnwindKeep127Lists](../verification/aeneas/UnwindKeep127Lists.lean): for links without records for a PLT, `plain_lists` needs neither `Keeps` nor that no two functions share an address.
  `live_keeps` ([UnwindKeep127](../verification/aeneas/UnwindKeep127.lean)) gets the former from the walk through each section, if Bald keeps the sections that the claim keeps (`Retained`).
  `separated` ([UnwindKeep127Ranges](../verification/UnwindKeep127Ranges.lean)) gets the latter from the claim's own check of the inputs (`separate`), if sections don't overlap and Bald keeps no other
  function with a record. `whole` ([UnwindKeep127Whole](../verification/aeneas/UnwindKeep127Whole.lean)) runs the collector and the writer on one link and shows the claim for the file.
- [UnwindPltLists](../verification/aeneas/UnwindPltLists.lean): `plt_lists` is `plain_lists` for links with records for `.plt` and `.plt.sec`. The layout has to keep these sections apart from each other and from
  the functions of the inputs (`Beside`). By `finishes` ([FrameFinishes](../verification/aeneas/FrameFinishes.lean)), `write_eh_frame` then fails only if a distance is too large, and the file has the records of
  the inputs, those for the PLT and one table for both. `plt_whole` ([UnwindPltExample](../verification/aeneas/UnwindPltExample.lean)) runs the collector, `place` and the writer on a link with
  both sections, whose records use the input's header, and shows the claim for the file. The plans have the content that `describe` gives them, but `prepare` doesn't make them there.
- [PltWritten](../verification/PltWritten.lean): code that jumps through a word, perhaps behind `endbr64`, is an entry of the PLT for the claim (`entry_exact`), and a word
  that the loader fills at the first call is ready if it leads to code that names its relocation and goes to the start of the PLT (`lazily_exact`). These are the forms that Bald
  writes to `.plt`, `.plt.sec` and `.iplt` on x86-64 (`PltWriter.called_exact`, `PltWriter.waits` and `IpltJump.entered`).
- [UnwindDelivers](../verification/UnwindDelivers.lean): the condition `unwinding` of `Means` follows from `Lists` (`delivers_of_lists`), if only kept
  sections have an address. So the claim does not ask for it.

GNU ld and Bald rewrite absolute addresses in the records of an output that moves. The Lean linker refuses such inputs, as LLD does, so the claim does not cover them and 127 has nothing to prove about that.
Nothing here says that the PLT has records of its own. Neither does `Means`.

**The claim for Bald.** `claim` in [UnwindBald](../verification/aeneas/UnwindBald.lean) proves `UnwindClaim` for `write_eh_frame` on 64-bit hosts. `Ready` lists what it takes from other parts of Bald: what the walk and the collector
return, where the layout puts the sections and Bald's records, that all distances fit into 32 bits, and that no functions share an address. `Kind` has what depends on the search table: `Indexed` with one, and `Plain` without. `Rest` is what the writer of the headers owes: the loader maps both sections, and `PT_GNU_EH_FRAME`
names the table. `touches` holds for a file with any contents, `lists` and `complete` for a blank zone. `measure` returns what the layout has, so `measured` says nothing. Not covered: links with a table of 64-bit
distances, with records for a PLT but no table, or without any record.

**Do the hypotheses hold together?** Shown by examples in Lean for a small link: for collecting the records (`FrameWitness.witness`), for writing them
(`FrameWrittenWitness.witness`), and for the places of the PLT's words (`PltWriter.witness`). [PltCallsWitness](../verification/aeneas/PltCallsWitness.lean) has a whole file that is
`Loaded` as `PltWriter.waits` asks. The test computes `Lists` and what the theorems assume of a finished file. `claim_example`
([UnwindBaldExample](../verification/aeneas/UnwindBaldExample.lean)) and `plain_example` ([UnwindPlainExample](../verification/aeneas/UnwindPlainExample.lean)) are examples for `UnwindClaim` as a whole.

[The test](../verification/unwind_stage.py) finds the records of finished files and checks `Lists`. The search for places, which the other tests use too, stops at
what the program can reach. So this test adds the places of other functions from the order of their records, follows references from there, and checks that each section
really is at its place. On 2026-12-25 `Lists` held for these files of Bald:

- 93 C and C++ programs in every kind of output, also with `libc.a` and `libstdc++.a`, with 44,053 records.
- 308 files from 590 random links from seed 2000000 on. Bald or the Lean linker refuses the other links. The functions have records, some with a personality routine and an exception table.

It noticed each of 2,704 changed bytes in the address or header of a record, its instructions, or a row of the table. The sizes were exactly what the inputs and the PLT need
(in two random links the test can't tell), and what `indexed_of_tabled` and `registered_of_follows` assume of a file held at every place where they apply. Three more programs stay unknown because the search for places
fails ([a call of a missing weak function](#differences-that-the-tests-of-this-stream-found) in two of them, and a program with large data, where `_edata` leaves out a section). With `--gc-sections`, Bald can keep
other sections than the Lean linker, and the test then does not compare the sizes. GNU ld writes no end marker if no input has one. Without a search
table the test can't list the records of such a file, but `Means` holds for it.

## Arguments

`Settings` is what Bald keeps of the options of a command before it looks at any file. `Agrees` compares each field with the `Options` that the Lean linker makes of the same command
(`System.opened`, `System.informed`), and with its settings for reading the inputs (`--wrap`, `--exclude-libs`). It is only about options that decide what the output means. The others
change what a linker may choose anyway.

What the version script and the dynamic lists say about a name has a claim of its own, `PatternClaim`: it needs the reader of these scripts and the matching of patterns, and nothing else does.

The first claim is proved (`CommandComplete.settings_claim`) for commands without `-n`, `-N`, `-Ttext`, `-Tdata` and `-Tbss` (`Paged`), for which the Lean linker uses a script, and without `--defsym` of another name and zstd (`Simple`): [CommandAsked](../verification/aeneas/CommandAsked.lean) has the function. Both take a driver, whose search for libraries and reader of scripts keep `CommandClaim.Driver`. Nobody has
proved that Bald's do. It is about the state of
the parser when it has read the last word. [CommandHanded](../verification/aeneas/CommandHanded.lean) follows it into `LinkArgs`, which the later stages read: `told` reads them as the
test below does, and `told_agrees` says the same about `told`. [CommandFinish](../verification/aeneas/CommandFinish.lean) proves how the entry point
joins the undefined names and how the options for all formats are put together. [CommandSteps](../verification/aeneas/CommandSteps.lean) proves that all other steps of the
crate `bald-args-finish`, in the order in which Bald takes them, keep the options that `told` reads, for a command without a script. So
`CommandEnd.end_agrees` ([CommandEnd](../verification/aeneas/CommandEnd.lean)) ends at the `LinkArgs` that the link gets. It starts at `Ready`, a state with the options of the words. That Bald's parser
gets there is assumed for two pieces of code, `settle_front` and the start of `parse_with_diagnostics_inner`, which aren't translated. What `--trace`, `--trace-symbol`, `--cref`, `--print-gc-sections`, `--print-memory-usage`, `--error-execstack` and `--error-rwx-segments`
ask for is in `Reported` ([CommandState](../verification/aeneas/CommandState.lean)). It is about the parser's state too, before `settle_reports` puts it into `LinkArgs`.

`PatternClaim` is open. Its first layer is proved: a single pattern of GNU ld. `pattern_exact` ([SymbolPatternRead](../verification/aeneas/SymbolPatternRead.lean)) says that `Pattern::parse` of
`bald-symbol-pattern` reads a pattern as `VersionPattern.parse` does, and that `Pattern::matches` then answers as `VersionPattern.test` does, for every nonempty pattern without a NUL byte and every name.
It also says which patterns are names and which is a bare `*`, because these have a rank of their own. `owned_stands` is about the entry point that keeps the text, and `quoted_stands` about quoted patterns.
Left for GNU mode, in this order:

1. patterns that are not UTF-8 (`RawPattern::new::<false>`);
2. `Wildcards` of `bald-version-wildcards`, which finds the first of many patterns, and `ExactIndex` of `bald-version-script-exact`, which finds names;
3. `classify_full` of `bald-version-script` against `versionOf`, `classify_versioned`, `classify_with` and `indexed`, and `DynamicList::matches` against `SystemLink.listed`. The decisions between the
   candidates are already proved ([VersionRuleProofs](../verification/aeneas/VersionRuleProofs.lean));
4. the readers of version scripts and dynamic lists.

LLD mode has another grammar (`bald_llvm_glob::normalize`), but the same matcher: `glob_exact` ([SymbolGlobLoop](../verification/aeneas/SymbolGlobLoop.lean)) is about `glob_match` alone and covers what that function passes to it.

Bald takes 459 option names in GNU mode (measured on 2026-12-25 with GNU ld 2.42, Bald and the Lean linker, one link for each name and value). 265 are covered.
The claims leave out a command with one of the other 194. Of these, Bald and the Lean linker read `--package-metadata`, `--copy-dt-needed-entries`, `--add-needed`, `-n`, `-N`,
`--nmagic`, `--omagic`, `-Ttext`, `-Tdata` and `-Tbss` alike, which `Carries` states ([CommandState](../verification/aeneas/CommandState.lean)):

| Reason | Names | Of these, GNU ld takes |
| --- | --- | --- |
| The Lean linker refuses them: for Arm or PowerPC, for LLVM's LTO, reports, or only in Bald and LLD | 113 | `EB` `Tldata-segment` `Trodata-segment` `dll` `dll-verbose` `enable-linker-version` `export` `fuse-ld` `help` `no-define-common` `out-implib` `print-output-format` `print-sysroot` `qmagic` `remap-inputs` `remap-inputs-file` `target-help` |
| GNU ld refuses them, or they are for LLVM (24 of them are `refusedByGnu` in [LinkReferenceEquivalence](../verification/LinkReferenceEquivalence.lean), and a test tries those with GNU ld) | 55 | none |
| Sections at chosen addresses, or without pages | 9 | **`Ttext`** **`Tdata`** `Tbss` `section-start` **`n`** `nmagic` **`N`** `omagic` **`T`** |
| Print something | 2 | `V` `version` |
| Only for `-r`, or change which symbols or libraries stay | 12 | `Ur` `d` `dc` `dp` `unique` `force-group-allocation` `add-needed` **`copy-dt-needed-entries`** `default-symver` `retain-symbols-file` `spare-dynamic-tags` `version-exports-section` |
| Write the output in spite of errors | 2 | `noinhibit-exec` `noinhibit_exec` |
| Add a note, for which the Lean linker adds an input that Bald doesn't have | 1 | **`package-metadata`** |

Bold names are gaps that a user can meet: GNU ld and Bald take them, and ordinary builds pass them. Which builds do is a judgement, not a count. Fedora and Ubuntu pass `--package-metadata`
for all packages. Kernels, boot loaders and firmware use `-T`, `-Ttext`, `-Tdata`, `-n` and `-N`. The others are
common in projects' own flags. Of the keywords of `-z`, `noseparate-code` and `common-page-size=N` are such gaps, too.

The inputs are not part of it. Stream 90 compares them for all kinds, in the words of `Job`, and `Claim.sound` starts from the same `Hands`. The claim needs a program for x86-64: without
`-m`, the default page of the Lean linker depends on the machine of the first input.

[The test](../verification/argument_stage.py) asks Bald's own parser, through the example [show_options](../crates/bald-args/examples/show_options.rs). On 2026-12-24, about 7,800
commands agreed: each option alone in every kind of output, random combinations, and the commands of GCC and Clang. The example does not show definitions that Bald keeps as
assignments of a script, which happens if one name has several. The test does not cover LLD's mode.

- Bald lists the entry point of a program among the undefined names.
- With `-Bsymbolic-functions`, `DynamicArgs::dynamic_data` is set, but data is only exported if the list says so.
- After `-shared`, GNU ld and Bald keep its rules about undefined names if `-pie` or `-no-pie` follows. The Lean linker had refused such names.
- With `-w`, GNU ld and Bald hide errors and go on. Undefined names are then zero, and the first of several definitions stays. The Lean linker had refused both. It
  still refuses the other errors that GNU ld hides, such as a relocation that overflows.

## Dynamic tables

`Wanted` is what the earlier stages decided, and `Wanted.Says` compares it with what a loader reads from the finished tables: symbols and strings, hash
tables, versions and the dynamic section. A loader knows every tag, and finds every record of the version tables. glibc doesn't pass over the symbols of copied variables and of functions with an address in the file. The statement asks for no order of symbols, number of buckets or kind of hash table. `Rows` gives
the number of the symbol for each entry of `Wanted`, which relocations need.

What it takes from other stages:

| Field of `Wanted` | Contents | From |
| --- | --- | --- |
| `offers` | The exported names: version, binding, visibility, kind and size (always those of the definition, though `Means` allows a weak one the type of a library's). The value, and whether it moves with the image or stays | 122. The value from 125, or from 123 if a PLT entry stands for an indirect function |
| `copies` | The variables that the loader copies, under all names that the library gives them, and which of these need a version | 123, with addresses from 125 |
| `requests` | The names that relocations ask for, whether the file can do without them, and the PLT entry that is the address of a function for all files | 122 and 123 |
| `versions`, `features`, `others` | The versions to define, versions to need without a symbol, and global names in sections that no loader maps | 122 |
| `needed`, `soname`, `paths`, `texts`, `now`, `origin`, `symbolic`, `flags1`, `lone`, `shared`, `pie` | Libraries, names and flags | 122 for `needed`, and 128 |
| `settings`, `relative` | The tags for relocations, constructors, `.init`, `.fini` and the GOT, and how many relative relocations come first | 123, 125 and 126 |

The proofs about Bald's rows (`RowConditions`) assume that `Wanted` has the values that Bald's layout and resolution gave each symbol. These stages owe that the values are the right ones:

- which definition wins, and its binding, visibility, size and kind: 81, and 121 for symbols of libraries, their versions and whether a version is hidden,
- addresses, thread-local offsets, sections, and where a copy lies: 85a and 125,
- which variables get a copy, which functions a PLT entry as their address, and the resolver of an indirect function: 123.

`limits` says what these have to keep to, such as names without a zero byte. The type of the file, `.interp`, and whether the loader can write where it has to
belong to other stages.

`TablesClaim` is about two functions. `arrange` runs before there are addresses, numbers the symbols and gives the size of each table. `write` fills the rooms that the
layout chose, and touches nothing else. The rooms, also empty ones, lie within the file and have addresses below 2^64, and the file is smaller than 2^63 bytes. `sound` holds for every later file with the same bytes in these rooms.

[TablesStageProofs](../verification/TablesStageProofs.lean) proves `delivers`: `Says` gives all conditions that the join asks of 124 (`Delivers .tables`). `Given` lists what
the other stages owe for it: the type of the file and `.interp`, constructors in order, exported values that are right, the names of each copied variable, versions that the libraries define, and
relocations that only use the symbols in `Rows`. `says_of_open` connects the two readings: if the claim can open the file, `LoadedTables.read` finds the same tables in it.
[SystemLinkVersionBytes](../verification/SystemLinkVersionBytes.lean) proves for the two version tables that this reader finds exactly the versions
in the bytes that [the proof about Bald's writer](../verification/aeneas/VersionTables.lean) gives.
[SystemLinkSymbolRows](../verification/SystemLinkSymbolRows.lean) says the same for one row of the symbols, and [WantedVersions](../verification/aeneas/WantedVersions.lean) proves the two conditions about versions.

It asks for a few things that `Means` does not, because a program would not start or would crash:

- Each needed version belongs to a needed library, something uses it, and it is weak only if all that ask for it are optional.
- The versions of the script are defined, also those without a symbol.
- DT_RELACOUNT is not larger than the number of relative relocations at the start of the table. The loader does not look at their type.
- The value of a requested symbol is 0 or the PLT entry of the function. A tag for a table of another stage has the right value, or is missing if there is no table.

On 2026-12-25 it held for the files of GNU ld and Bald for 22 commands with versions, copies, indirect functions, three styles of hash
tables and most options that change these tables. About 1,000 copies of Bald's files with one thing changed are refused, each for the one reason that the change has.
It also held for Bald's files of 636 random links. Of more than 30,000 random changes of one bit in the tables, it refuses all that these conditions of `Means` refuse.

## Differences that the tests of this stream found

These are open. A file that shows one is not a gap in the statement.

- **Two unwind records for the same code.** With `--eh-frame-hdr`, GNU ld, Bald and the Lean linker refuse them ("overlapping FDEs"; the Lean linker calls it an internal error), and LLD links the file.
- **Distances in data, in GNU ld 2.42.** A program with `.data; .long v-.` or `.quad v-.`, where a library has `v`, gets a dynamic R_X86_64_PC32 or PC64.
  glibc 2.39 doesn't start it ("causes overflow", "unexpected reloc type 0x18"). LLD, the Lean linker and Bald (since stream 86) make a copy of `v`, which works.
  Seeds from 1000000 on of `system_link_meaning_random.py` have such distances: in 1,500 links the files of Bald are right, and eight of GNU ld are not.
- **A loader without a dynamic section, in LLD 23.1.5.** For `clang -nostdlib -no-pie -fuse-ld=lld` LLD names a loader and writes no dynamic section. The program crashes. GNU ld and Bald name no loader.
- **Empty relocations for the PLT, in GNU ld 2.42.** A PIE of Clang's code for thread-local variables can have an R_X86_64_NONE there, and glibc doesn't start it ("unexpected PLT reloc type 0x00").
- **A call of a missing weak function, in the comparison.** GNU ld and Bald write `call 0` for `if (m) m();` in code that is not position-independent. The search for the places of a file
  takes 0 for a PLT entry and gives up. `Means` allows the call, and 129 has the search.
- **`--as-needed` in a group with whole archives, in the Lean linker.** For seed 5000019 of `system_link_meaning_random.py`, a PIE, GNU ld and Bald ask for other libraries than the Lean linker. Nobody has looked into it.
- **`--exclude-libs ALL`, in the Lean linker.** A weak definition of an object wins, and an archive has others of the same name. GNU ld and Bald export the
  winner because a library knows the name. The Lean linker does not (seed 30692).

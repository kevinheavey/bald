# Fast relink cache admission

## When a patch may be tried

[RelinkAllowed](../verification/RelinkAllowed.lean) states what Bald knows whenever it tries to patch
the output of an earlier static x86-64 link:

- **`Allowed`**, the comparison of the cache with the present. The command has the recorded hash, or
  only names of inputs or rustc's codegen units differ. The output is the recorded file, or a copy that
  Bald put back. Each recorded input has its recorded size and times, or its recorded size and hash, or
  is one that the patch was given. The files that the link sought in vain are still missing. An input
  has moved only if its name cannot reach the output. No plugin ran if an input changed.
- **`Trust`**, what no program can check: that times and hashes tell files and commands apart.
- **`stays`**, a theorem: with both, the output has the bytes that the earlier link wrote, and each
  input that the patch was not given has the bytes that it read.

A cache that opens is assumed to say what the earlier link wrote (`Describes`). That is
[stream 92](lean-linker-roadmap.md#parts-of-an-incremental-link).
Before the comparison, `bald-dso-interface-relink` can write the size, times and hash of a changed shared library into
its note, if a link reads the same from it ([why](shared-library-interface.md)). For such an input `stays`
speaks of the new bytes, and `Describes` also assumes that a link with them writes the same output. This is tested and not proved.
The recorded hashes of the command and the identity and digest of the output have no checksum of their own.
Damage there is noticed only because the exact comparisons fail.

A cache can have a file beside it that says where earlier patches put objects. `Follows` is a separate
assumption about it: it names each object as the cache does, and no two alike. Then a lookup by name finds
the right object (`placed_found`), and an object that it does not find was never moved (`placed_missing`).
[Until 2026-12-24 a renamed input broke this](cache-wire.md#objects-that-a-link-names-anew). `Renames::follow`
keeps it now, which is tested and not proved.

**Proved about the shipped Rust** (catalog `relink`), with reads of the filesystem as arbitrary functions:

| Module | About | Says |
| --- | --- | --- |
| [RelinkRecord](../verification/aeneas/RelinkRecord.lean) | `CommandMatch::check`, `prove_output`, `file_verdict`, `contents` | When each accepts a command, an output or an input |
| [RelinkJoin](../verification/aeneas/RelinkJoin.lean) | The same | These are the fields `command`, `output` and `inputs` of `Allowed`, if the operating system tells the truth (`Disk`). If `prove_inputs` succeeds, `Allowed` holds: `relink_allowed` for an unchanged command, `renamed_allowed` where only names of inputs differ, `churn_allowed` where only codegen units do |
| [RelinkInspect](../verification/aeneas/RelinkInspect.lean) | `inspect` and its three routes | Every candidate of the sweep has the recorded size and hash, or a patch was made from its new bytes. None is left out, and nothing is patched if a plugin ran |
| [RelinkManifest](../verification/aeneas/RelinkManifest.lean) | `manifest::decode` for an unchanged command | There is one check for each note of the cache, under the same name |
| [RelinkRename](../verification/aeneas/RelinkRename.lean) | `decode_rename` | Each old input is checked under the name in its place in the new command. No name stands for two. The plan lists every input with a new name, which the checks of names read |
| [RelinkChurn](../verification/aeneas/RelinkChurn.lean) | `fates`, `churned` | Where codegen units came and went, the inputs are paired by their stable names. The ones without a pair are gone, and no other is dropped |
| [RelinkUnits](../verification/aeneas/RelinkUnits.lean) | `churned_paths` around these two | The command has the recorded hash without its units, no plugin saw the inputs, and no two share a stable name. Only codegen units came or went, the plan lists the new names, and the inputs given to the proof are those that `churned` leaves |
| [RelinkOrder](../verification/aeneas/RelinkOrder.lean) | `reordered_rlibs` | Two inputs that swapped their places are both `.rlib`s. No symbol is in the maps of both, and they add to no section in common whose order counts |
| [RelinkCalls](../verification/aeneas/RelinkCalls.lean) | `prove`, `replace_relink`, `foreign_relink_manifest`, `ReplaceRetry::inspect` | They hand on the plan and the changed inputs of `prove_inputs`. A retry reads one input again, and with what the first proof found its verdict is one for all inputs |
| [RelinkPrepare](../verification/aeneas/RelinkPrepare.lean) | `prepare`, `inspected` | An object is only laid out again if the options, the reason and the names allow it, whichever way the changes were found, and with the changes that the proof of the inputs returned |
| [RelinkSweep](../verification/aeneas/RelinkSweep.lean) | `sweep` and `prove_inputs` | A relink goes ahead only if the output was checked, no missing file has appeared, and every input is unchanged or has a patch |
| [RelinkOptions](../verification/aeneas/RelinkOptions.lean) | `declined`, `refusal`, `for_miss`, and the checks of renamed inputs | Which options neither kind of patch takes, that every renamed input is an object or an ordinary archive, and that no object is laid out again if the output or an input could not be proved |
| [RelinkStamp](../verification/aeneas/RelinkStamp.lean) | `fold_stamp` | No file shows the stamp zero, which stands for times that have not settled (`Trust.settled`) |
| [RelinkSections](../verification/aeneas/RelinkSections.lean) | `patched` | Which types of unloaded sections a patch may leave to itself |

**Taken on trust:**

- *Times.* An input with its recorded size, modification time and stamp is not read. The stamp has 32
  bits and mixes the inode with the change time. If a file could still change within a clock tick when it
  was recorded, its stamp is recorded as zero and it is read again.
- *Output.* It is known by its inode, size and times. Its digest is only compared if the times are coarse,
  or if the cache describes nothing but the output.
- *Hashes.* Contents and commands are compared by 64-bit hashes. The command's covers the arguments, the
  linker's build ID or times, the directory and the mode of new files.
- *Names.* A file called `*.rcgu.o` is taken for an object when it moves and another input changed.

- *The loops that run in parallel* (`InOrder`): `every`, `repairs`, `read_rest`, `probe_renamed` and
  `patch_renamed` return one answer for each item, in order. They are a few lines each around Rayon's
  `map` and `collect`, with `map_par`, which has no model yet.
- *What was read* (`Present`): the size and hash of the bytes in memory are those of the file, also where
  `unchanged` compares it piece by piece, and `decode` hands on every missing file and the mark of a plugin.
  Every option that the command has is one that this kind of patch can follow (`options`), which
  RelinkOptions proves function by function.

**Not proved.**

- `cached_replace_relink` is one line that calls `replace_relink` with the paths of the direct inputs. Aeneas does
  not translate a closure that becomes a `&dyn Fn` and returns borrowed values.
- Two `.rlib`s that `RelinkOrder` calls independent can swap their places without a change to the link. This needs
  the [selection of archive members](lean-linker-roadmap.md) and the order of sections. `contents`, which reads the
  symbol map and these sections, is opaque.
- `bald_input_cache_manifest::read`, that a codegen unit that came is read whole.

The parts of `inspect` and `decode` that only refuse, or only choose how to read, are opaque: they cannot
make a changed input pass. Aeneas gets the MIR of another crate after the compiler has placed the drops, and
rejects a value that is moved out of in one branch only. So an input crosses these functions whole.

The functions were split for these proofs. The first splits cost 1% of the instructions of an unchanged relink and
2% with one renamed object: every input went through one more pass and one more lookup. Without those, a relink of
3,001 objects takes fewer instructions than before the proofs (callgrind, one thread):

| Relink | Before | Now |
| --- | ---: | ---: |
| Unchanged | 11.38 M | 11.26 M |
| One object renamed | 14.78 M | 14.46 M |
| All renamed | 35.25 M | 34.71 M |
| One codegen unit gone, only `churned_paths` | 17.95 M | 17.66 M |
| One codegen unit more, only `churned_paths` | 17.74 M | 17.29 M |

**Cases that were admitted by mistake**, found while stating this:

- An edit added, removed or changed a request for a library (`.deplibs`), and an object was laid out
  again. The library was then missing from the output, or stayed in it.
- A shared library without a soname moved in the same build as an edit that lays an object out again. The
  output still named its old path. An edit in place had always checked for this.
- The same library moved alone, after an object had been laid out again. If it was over the 64 MiB that the proof
  of an edit in place reads, that proof stopped before it compared names. The next one found nothing changed, and
  its answer was not checked. Tests that pass `--no-fork` cannot see this: such a link does not hash a large file.

## What a patch in place leaves

An edit that keeps the layout has to leave the bytes that a full link of the new inputs writes at that layout.
[PatchedLink](../verification/PatchedLink.lean) says this for every kind of output and every target. It describes what a full
link writes (`Written`): pieces copied from inputs, the bytes that relocations leave in them, the filling behind them,
everything else, and a build ID that hashes the file. A piece is a section, one unwind record or the size of a symbol.

- **Assumed of a full link** (`Keeps`): after such an edit each piece has its old room, and nothing outside of the pieces changes.
- **`patched`**: if the old file is the one of a full link and the patch mends every piece and writes nothing else, the
  patched file is the one of a full link, with its build ID.

[PatchedFile](../verification/aeneas/PatchedFile.lean) joins this to the shipped Rust. `operations_exact` runs `write_operation`
(`bald-output-patch-windows`) for each operation of a plan and gets that file. [WriteOperation](../verification/aeneas/WriteOperation.lean)
proves what one operation does, for files and operations of any size.

[PlanVerdict](../verification/aeneas/PlanVerdict.lean) proves what the planner concludes about one section (`inspect_sound`).

| Theorem | Outputs | Modes | Targets |
| --- | --- | --- | --- |
| `patched`, `inspect_sound`, `operation_exact`, `operations_exact` | all | GNU and LLD | all |
| `Fills`, which the last two take as a hypothesis | all | GNU only | x86-64 and x32 only |

### What the check of a plan accepts

`validate_patch_plan` runs before the output is opened for writing. [PlanFiles](../verification/aeneas/PlanFiles.lean) proves about the
shipped function, for plans of any size (`plan_sound`): if it accepts a plan,

- the result has the operations of every section of every file, once and in order, between the original code before them, and the metadata, the repairs
  and the landing pads after them;
- each section has the operation that `Planned` describes ([PlanSections](../verification/aeneas/PlanSections.lean)): its place, its slot, the
  bytes of its input, windows in order and inside of it, and one field for each relocation that moved;
- no two of the claimed ranges share a byte ([PlanApart](../verification/aeneas/PlanApart.lean)), and no change to code touches the build ID;
- a slot that is larger than its section lies in an output section that gives its code room.

**Taken as given:**

- The functions that read tables of the output: `slotted_ranges` (which sections give room), `patched_exec_ranges`, and
  `metadata_section`. They may return anything, and the theorem says what was made of their answers.
- `code_writes` and `repair_writes`, as a whole. [RepairRows](../verification/aeneas/RepairRows.lean) proves the checks inside of them. The
  theorem assumes that no range that `repair_writes` claims ends before it starts.
- `check_pending` and `loader::check`: that they accepted the plan.
- What `project_pc` computes for a distance.

The function was split for the translation. It also looks up an input's bytes once per file now and not once per section. A patch of 2,000
changed functions takes 1.0% fewer instructions than before, one of 500 grown functions 0.5%, and others the same (callgrind, one thread).

**Lost on 2026-12-24**, when these proofs replaced ten files that described the compiled blocks of the same function
(`LinkValidation{Ranges,Window,Gap,Driver}` with their values and checks). The user accepted both:

- *Good plans get through.* The old proofs said for whole windows, gaps and plans that a good one is accepted. The new ones say so for most of the
  single checks, such as bounds, windows, gaps and overlap, but not for a whole section or plan. A check that refuses too much costs a full link. It cannot leave a
  wrong file.
- *The model in `LinkCandidate*`.* These older proofs use a copy of the check that is written by hand in Lean (`Validation.validate`). Nothing
  compares it with the compiled code any more. They still hold, but say less about Bald.

**Not proved yet:**

- What is assumed [below](#from-a-plan-to-the-file-of-a-full-link), and sections from which the link deletes code. For these,
  `gap_copies_sound` ([DeletedGaps](../verification/aeneas/DeletedGaps.lean)) says which parts are copied, but `Meant` is too narrow for them.
- Plans that repair code: `originals`, `repairs` and landing pads. `patch_exact` leaves them out (`Nothing`).
- `Fills`: [CodeFill](../verification/aeneas/CodeFill.lean) proves the contents of the filling, but in the terms of its own catalog entry. The two are not joined.
- The loop in `commit` runs the operations in order, or `parallel_windows` copies the windows at once. The build ID is
  hashed from the whole file or from the pieces that changed. Both are read, not proved. Landing pads (`CodeRewrites`) are left out.

**The record after a patch** is tested by [patched_record.py](../verification/patched_record.py): random edits in a row, and after each patch every value of the
patch records is compared with the record of a full link of the same inputs. It tests x86-64, and not the other parts of a cache entry. On 2026-12-25,
500 programs with 50 edits each gave 5,650 records to compare, and a planner that forgot some hashes was caught. These values differ, and mislead no later patch:

- the size of a section without bytes in the output, such as one that `--gc-sections` drops. Its hash is renewed, but `note_section` writes a size only for a section that is resized
  in the output. A later patch sees a change where there is none, or is refused;
- the window hash of a group member that is not in the output. Such a section is always skipped;
- `branch_hash`. A patch that changes it is refused if the link follows branches, and nothing else reads it;
- in `jobs`, the size that the full link gave a section. A later patch only asks for its slot.

**Proved of it so far**, for the hashes and sizes, in two halves that meet in the places and values of [RecordValues](../verification/aeneas/RecordValues.lean):

- *The plan* writes each new value that has a place, to its place (`plan_renews` in [PlanWrites](../verification/aeneas/PlanWrites.lean)), and nothing else (`plan_puts`). The new values
  are the hashes of all sections that are not left alone, the sizes of those that are resized in the output, and the sizes of all symbols if the symbol table changed.
- *The reader*: if the cache had a full link's record of an input, then after such writes it reads the new values, and the rest as before (`record_after` in
  [RecordAfter](../verification/aeneas/RecordAfter.lean)). The places are those that the reader gives a plan (`places_read`). As in stream 92, this leaves out RISC-V.
- *The commit* writes what the plan has, and besides that only the time, size, checksums and names of the input (`fields_written` in [CommitFields](../verification/aeneas/CommitFields.lean)).
- *A section that is left alone* has the recorded size, and its hash or window hash, whichever its check compares, is the recorded one (`skipped_same` in
  [PlanRecord](../verification/aeneas/PlanRecord.lean)). If only its table of relocations changed, its windows have the recorded hash too (`skipped_windows`).
- *Relocation records*: a resized section's new ones go where the old ones are and take as many bytes (`records_current`), and where relocations only name another symbol, the changed
  words are written (`route_checks_sound` in [PlanRoutes](../verification/aeneas/PlanRoutes.lean)).

The halves are translations of different crates, so that their functions and types are the same is read, not proved. The theorems of both halves have no example yet that meets their assumptions.
The relocation records read back as the new ones if each write behind the tables is a piece of them, and each changed byte is written (`whole_record_after` in
[RecordPieces](../verification/aeneas/RecordPieces.lean)). A plan's writes are such pieces (`plan_pieces`), and cover each
changed byte of a section that is resized or whose table of relocations changed (`plan_covers` in [PlanPieces](../verification/aeneas/PlanPieces.lean)). For the others, the hash of the table
says that nothing changed. These two assume of `scalar_changes` that it names each changed word (`Exact`). That is
`words_exact` ([ScalarWords](../verification/aeneas/ScalarWords.lean)), proved in the translation of another crate. Not proved yet:
that no other field of the commit is inside of a record, and that a full link of the new inputs records these values.

**Tested** by [patched_link.py](../verification/patched_link.py), in CI with fixed seeds, with random edits of bytes, sizes, relocations, symbols and unwind records in real objects, linked as static, static-PIE,
PIE, fixed-address, shared and `-r` outputs. On 2026-12-24 about 1,800 patched files in LLD mode and 900 in GNU mode were compared
with a full link byte by byte. `ld` starts Bald in LLD mode, like `ld.lld`; only `ld.bfd` is GNU mode. Found:

- In LLD mode, the symbol of an indirect function whose address is taken names the stub and has size 0. A patch that
  resized the resolver wrote the size of the input. A patch now leaves such a size alone, and declines if the output holds any
  other size than the recorded one.
- "At that layout" matters. If code in an old object runs on past its section, the link gives no function room to grow. An edit that
  removes this is patched where the code is, while a full link would now give room. Both files are correct.
- As ld.lld, a full link refuses a relocation behind the last unwind record and a CIE version other than 1 and 3. A patch that
  lays the object out again accepted both. It now leaves them to a full link.
- In GNU mode a full link refuses unwind records whose ranges overlap. Neither patch noticed an edit that makes a range too long.
  Both now compare each longer or new range with the next row of the search table, and leave an overlap to a full link.

### From a plan to the file of a full link

`patch_leaves_full_link` ([PlanPatch](../verification/aeneas/PlanPatch.lean)) is about a whole patch: if `validate_patch_plan` accepts the plan, the patched file is the one
that a full link of the new inputs writes at the old layout, but for its build ID. It holds for every kind of output. It rests on

- `input_serves` ([PlanInput](../verification/aeneas/PlanInput.lean)): the parts that `build_patch_file` plans for an input serve all pieces of that input. A part covers
  its pieces, and a piece without a part has its new bytes in the old file already. For each kind of part: `section_fits`
  ([PlanFits](../verification/aeneas/PlanFits.lean)), `resized_fits` ([PlanValues](../verification/aeneas/PlanValues.lean)), `sizes_fit`
  ([PlanSymbols](../verification/aeneas/PlanSymbols.lean)) and `record_fits` ([PlanRecords](../verification/aeneas/PlanRecords.lean));
- `patch_exact` ([PlanWhole](../verification/aeneas/PlanWhole.lean)): an accepted plan that fits the new link leaves its file.

**Assumed**, with the name in Lean:

- *The layout is the old one* (`Keeps`), and no byte belongs to two pieces (`Apart`).
- *The record describes the old link, and the old file is that link's* (`Recalls` in [PlanMeant](../verification/aeneas/PlanMeant.lean), `Holds`): the place and size of each section,
  and which sections have bytes in the output (`Section`). Stream 92 proves that a cache reads back as it was written.
  This is about the patch record of an input. It says nothing of `Object.used` in the notes that `replace` patches keep, which can go out of date (see "A note that goes out of date" below).
  **After a patch, the record is the one that the patch left**, and that it describes the new link is not proved yet, only tested (see above). So the theorem holds for the first patch after a full link.
- *Equal hashes mean equal contents* (`same_windows`, `same_bytes`, `aggregate`).
- *Relocations write only in the windows that the fingerprint found* (`covers`), and leave the same if the windows and the layout are the same. In a section that is
  resized, each writes the address of its target or the distance to it, the targets stay, and each byte that is written belongs to a planned move (`resized`).
- *A resized section has the room of its slot* (`resized`).
- *Sizes and unwind records*: the new link writes the sizes that `linked_sizes` computes into the entries that the record has (`Listed`), and only the CIE pointer and relocated
  fields of an unwind record (`PlanRecords.Recalls`).
- *Other pieces did not change* (`unchanged`): sizes and unwind records without a part, and what else the inputs give. The metadata is as planned (`Rewritten`).
- *The plan has the parts of `build_patch_file`* (`Planned`). Its callers put plans together; that they change no part is not proved.
- *The plan repairs no code* (`Nothing`).
- *The filler and the output sections*: `Fills`, and the output sections that give their code room are among those that the writer fills with instructions (`Executable`).
- *The crates are translated apart*, so that the comparison called by the planner is the proved one is an assumption (`Called`). `usize` has 64 bits.

[An example](../verification/aeneas/PlanPatchExample.lean) meets all of these assumptions at once: an object with a function that grows, a call in it whose field moves
with it, and its size in the symbol table. Lean runs the translated planner and the translated check on it. The functions that both call in other
crates are made up for it, but for the comparison.
[Another one](../verification/aeneas/PlanWholeExample.lean) has every kind of part, for `patch_exact` alone.

### What a plan holds

`build_patch_file` compares a changed input with the record of the last link and plans the patch. `build_sound` in
[PlanBuild](../verification/aeneas/PlanBuild.lean) says what the plan holds if there is one. It is about the whole function, for any functions of other
crates, with and without overflow checks, and assumes nothing else.

- **Before any section:** the record is not empty, and the architecture, the number of sections, the hashes of headers and names, and the hash
  over the sections that no patch may change are those of the record. Under `--incremental`, no code runs off the end of its section.
- **Each section** ([PlanStep](../verification/aeneas/PlanStep.lean), [PlanLoop](../verification/aeneas/PlanLoop.lean)) is left alone only for a reason in `Alone`, left for later as a table, or
  gets one part. A part of the same size ([PlanParts](../verification/aeneas/PlanParts.lean)) has the recorded place, the new bytes and the windows of the relocations, or the gaps that
  `compare_output` or `gap_copies` gave. A resized one stays in its slot and moves its relocations as `prepare_with_body` says.
- **Relocation tables** ([PlanTables](../verification/aeneas/PlanTables.lean)) that changed belong to a section that was resized, or to one that keeps its size, windows and place.
- **Symbols** ([PlanSizes](../verification/aeneas/PlanSizes.lean)): each changed size is written to the entries that the symbol has, if they hold the old size and the section got new
  bytes. The entry of an indirect function that names its stub keeps its zero.
- **Unwind records** ([PlanFrames](../verification/aeneas/PlanFrames.lean)) kept their places in the input and their relocations. Each one in the output gets its new bytes, except for the
  pointer to its CIE and what relocations write.
- **For the cache:** the new hashes and sizes, each at its offset.

The function was split by kind of section, so that Aeneas translates it. A patch of 2,000 changed functions takes 0.6 to 1.0% fewer instructions than
before, one of 500 grown functions 0.5%, and others the same (callgrind, one thread).

**Lost on 2026-12-25**, when these proofs replaced eight files that described the compiled blocks of the same function
(`LinkBuilder{File,FileValues,Iteration,SectionCalls,SectionValues,Callbacks,CallbackValues,Checks}`):

- *The compiled code.* The old files checked it for the plain copy of a section. The new proofs trust that Charon and Aeneas translate the source faithfully.
- *`LinkCandidateReplay`* had three of the old checks as a precondition. Its model of the builder is not tied to Bald any more.

The 37 guards of the old files were edits of compiled blocks that a check had to notice. Each point is now covered by a fault in the source that breaks a proof,
or cannot be written in Rust:

| Old guards | Now |
| --- | --- |
| Closures: comparison without a place, order of the tables, symbol table taken for the unwind section | `ComparedPlace`, `TableFrames`, `SymbolTable` |
| Closures: value, condition and address of the hashes; policy of the aggregate hash | `SectionRenewed`, `WindowRenewed`, `WindowChange`, `WindowOffset`, `AggregateOnly` |
| File: empty record, section count, names, aggregate hash, code that runs on (three guards), unwind records unasked | `EmptyRecord`, `SectionCount`, `NameHash`, `AggregateHash`, `OwnCode`, `OwnBytes`, `FramesAsked` |
| Section: size cursor, index of the flags, recorded window hash, skipped section noted, window hash at the section's offset | `SizeCursor`, `FlagIndex`, `RecordedWindows`, `SkipNoted`, `WindowField` |
| Section: another size copied, flag of the patched section (two guards), place, hash note, end of the loop | `KeptSlot`, `PatchNoted`, `KeptPlace`, `HashLost`, `EarlyEnd` |
| A missing value that is used all the same (window, fingerprint, windows of the file, place, deletions), and values of another type (comparison's section and maps, window proofs, drifted sections, sizes and flags from hashes, deletions from windows) | Not possible: the types forbid them |

## What a patch does when names change

An edit can add, remove or change definitions and references. A patch then has to give each name the meaning that a full
link of the new inputs gives it, keep the sections that it keeps, and repair every object with an address that changed.
[ChangedNames](../verification/ChangedNames.lean) says this for every kind of output, both modes and all targets. It compares
Bald with itself.

- **`right`**: a patch that passes its checks (`Checked`) leaves a file in which each reference of a section that the full link keeps
  leads to what the name means there. "Leads to" follows the jump at the old address of a function that moved. The next patch can start
  from this file (`Sound`).
- **Assumed of a full link** (`Full`): which files take part depends on what files say of names. The meaning of a name depends on what those files
  say of *that* name. A section stays exactly if a root reaches it. [Streams 80 to 82](lean-linker-roadmap.md#stages-of-a-fresh-link) prove these.
- **`untouched`** follows from the second: only names that an edited, added or dropped file has can change their meaning.
- **`dropped`**: a patch may clear a section if neither the recorded chain of references nor anything else keeps it.

**Another copy of a group.** Several objects can have a copy of the same inline function or template in a COMDAT group. When an edit changes
which archive member loads first, a patch may keep another copy than a full link would, if both are
[the same](../crates/bald-elf-replace-same-copies/src/lib.rs): sections, bytes, sizes, alignment and what the relocations lead to, texts
outside of the group included. If they differ, Bald links in full. C++ requires equal copies, but objects that are built with
other flags or without `NDEBUG` have different ones. Their unwind records are compared as well,
with the personality routine and the exception tables: a copy built with `-fno-asynchronous-unwind-tables` has the same bytes, but no
exception passes it. The comparison costs none of the patches of the five
[histories](elf-relink-histories.md#a-check-before-a-push).

A file with such an equal copy can also come *before* the one whose copy the program has, the holder. A patch then leaves the program as it
is, and notes that the file is ahead. [FirstCopy](../verification/FirstCopy.lean) says what these notes promise (`Noted`) and lists what Bald
does for a group when files change (`Patch`). `noted_right`: the program has the copy that a full link keeps, or an equal one. `patched`: the
notes are right again after a patch. `Patch` was read off `bald-elf-replace-winners` and `first_copies`. Only the two questions
about the order of files are proved about the Rust. If nothing tells the order, Bald links in full.

**More than a full link keeps** (`Spare`). A patch may leave a section that a full link would drop. That is on purpose: its file is not laid out again.
Nothing may tell from outside, so the patch lays the file out again, or links in full, if the section has thread-local data or
an unwind record, if the loader relocates a place in it, or if it refers to a name
([why](../crates/bald-elf-replace-drops/src/lib.rs)). In `.symtab` such a section still shows, with its symbols.
The last condition is for later edits. What the section refers to can go once nothing else uses it, and the section would be wrong if an edit used it
again. As a second guard, a patch refuses to drop an import that something left in the image refers to.

An edited file can also keep more. A patch lays out each of its functions that another file names, although nothing may use that file any more. The
imports of such a function stay too.

A patch can also keep less in one case: in GNU mode, a function that only a library refers to, if `--as-needed` leaves that library out. GNU ld
keeps the function, although nothing can call it then.

**Proved about the shipped Rust** (catalog `relink`):

| Module | About | Says |
| --- | --- | --- |
| [RecordedChain](../verification/aeneas/RecordedChain.lean) | `Reach::holds`, `Reach::holds_rescued` | The answer is yes exactly if the recorded chain of a section goes to a root through objects that do not change, or if something else keeps a section on it. What is noted for later questions is true |
| [RecordTable](../verification/aeneas/RecordTable.lean) | `Reach::step`, `Reach::file_of` | A step of that chain reads the record right: what marked the section, whose object that is, and whether it changes. The search finds the file of a section |
| [BrokenChain](../verification/aeneas/BrokenChain.lean) | `rescue::walk` | The search for something else that keeps a section is exact, up to a limit of 256 sections |
| [DroppedSection](../verification/aeneas/DroppedSection.lean) | the same | A section that this search gives up goes in a full link too, if what `settle` tells the search covers what the link sees (`Covers`) |
| [SectionTargets](../verification/aeneas/SectionTargets.lean) | `bald_elf_replace_references::of`, `group` | What the relocations of a section refer to, and which section of a group keeps which |
| [ListedCallers](../verification/aeneas/ListedCallers.lean) | what `Facts::of`, `names` and `settle` note | `Covers` holds, if `Facts::of` notes what it is told of unchanged objects (`Listed`), every name that a kept section of a changed object refers to counts as used (`Sure`), and so does a root's name or its recorded chain (`Rooted`) |
| [SettledObjects](../verification/aeneas/SettledObjects.lean) | the rounds of `bald_elf_replace_settle::settle` | Each changed object keeps all that its roots and the kept sections of the others ask for, and nothing is a root that does not have to be. Assumed: the callbacks do as they say, and more roots never keep less. Nothing is said about a run that does not end |
| [SettledUses](../verification/aeneas/SettledUses.lean) | what `names` tells that loop | It keeps every section of a changed object that a full link keeps, so that the names these refer to count as used (`Sure.names`), if `names` hands on what the relocations and groups say (`Asks`). An object that keeps what a walk from its roots reaches keeps no less with more roots, as `SettledObjects` assumes. |
| [RecordedUses](../verification/aeneas/RecordedUses.lean) | `record_uses`, `retained_uses` | What earlier patches recorded of the uses of an object |
| [ReachRows](../verification/aeneas/ReachRows.lean), [ArchiveSelect](../verification/aeneas/ArchiveSelect.lean) | `edge`, `select`, `Definition::with` | The references of a section, the archive members to load, and the winner of two definitions, for static programs with ordinary sections |
| [ArchiveEdits](../verification/aeneas/ArchiveEdits.lean), [SelectedMembers](../verification/aeneas/SelectedMembers.lean) | `Change::between`, `weak_change`, `SelectedOwner` | Which members come and go, and which weak references they change |
| [CopyOwners](../verification/aeneas/CopyOwners.lean) | `select_owner`, `Pinned::publish` | The owner of a name among changed objects, and when a function gives up its old address |
| [FirstOf](../verification/aeneas/FirstOf.lean) | `first`, `any_before` | Which of some files comes first in the link, and whether one of them comes before a certain one. The answer is an error if nothing tells |
| [LinkTarget](../verification/aeneas/LinkTarget.lean), [LinkTargetImports](../verification/aeneas/LinkTargetImports.lean) | `Bindings::target` | Where a reference in a changed object leads, given what the edit and the image define: the edit's definition first, then the image's, then an import |

**The assumptions can hold.** Each of these files ends with an example that meets all assumptions of its main theorems together, or, for the
recorded chains, [RecordGround](../verification/aeneas/RecordGround.lean) has it. That file also gets what the theorems assume about reading a
record from its bytes, for any record. On 2026-12-25 three assumptions turned out to be false for every real link, so the theorems said nothing:

- `edge_exact` and `first_exact` had callbacks that answer for every index. Bald's index a list, and panic behind its end.
- `walk_drops` had one owner for one key, for all keys. Bald has two spellings of the path of a codegen unit, with one owner. The assumption
  is now about the objects that the search can meet, and `settle` uses one spelling for these.

One more turned up later that day: `Covers.used` asked that all references of changed objects count as used. Bald only counts those of sections that
stay, and the premise says that now.

**Not proved:** that `complete`, `missing`, `harmless`, `settle` and `resolve` check what `Checked` lists (of `resolve`, only the choice of the target is proved). For `dropped`, `Covers` is derived from three lists of facts
that were read off the Rust (`Listed`, `Sure` and `Rooted`). One part of `Sure` follows from the loop `settle` and from `Asks`, which was read off `names` in `bald-elf-replace-resolve-kept`. That references by `__start_` names and
`SHF_LINK_ORDER` need no search is not proved either: a patch refuses if an object changes on the chain that keeps such a section
(`bald-elf-replace-kept`). For `holds`, the words of the record are assumed to be in order (`Sorted`) and to say what the link marked, each
section after the one that refers to it (`Answers.older`).

**Tested** by [changed_names.py](../verification/changed_names.py), with random programs in six kinds of output and both modes. Each function
and table prints which definition each of its references reached. The symbols, imports, versions and libraries of both files are compared as well.
On 2026-12-24 it found these faults, now fixed:

- A function that only a shared library calls was cleared when its last use in the link went, if a patch had laid out its object before.
  `roots` is the premise that failed.
- An edit made the link load an archive member sooner, whose weak definition then came first. The patch kept the other one.
- As ld.lld, a new reference loads the first member that defines the name. The patch used a later one, which the link had loaded for another name.
- A second strong definition was accepted if the link collects it, although a full link refuses it.
- A function that came back with an edit refers weakly to a library. The patch left the reference at zero.
- An archive member got a definition for which the link had loaded a later member. The patch kept that one's, if an object after the
  archive defines the name too.
- Nothing defines a name, and a section that the link collects refers to it strongly. A weak reference in a section that stays is an error then,
  and the patch set it to zero.
- A member stopped defining the name for which the link had loaded it, while an earlier member's definition of it was the one in use.
  The patch kept the member.
- As ld.lld, a version script lists a function that the link collected. The edit removed the function, and the patch did not say that the
  version script names nothing.
- Two objects define `f`, and the second one calls it: that reaches the first copy. When the reference on record for that copy went, the search
  for another one overlooked the second object, since it defines `f` itself. The patch dropped an import that `f` still used, and the
  call then went through another slot. Reading `settle` for the next proof showed this. The random edits had no `--hash-style=gnu`, and with
  the older table a patch cannot drop an import. They have it now, and in half of the programs few references keep a definition. This case is
  still rare for them, so the regression test is what covers it.
- GNU ld takes a library given under `--as-needed` only if an object *ahead* of it asks for one of its names. When the last such reference went or
  moved behind the library, the patch kept the library: it only compared which names are asked for. The first fix also refused libraries that the
  link names whether something asks for them or not. A patch now goes on if every request for the library is without `--as-needed` and no
  linker script lists it under `AS_NEEDED`.
- ld.lld without `--gc-sections` lists a name for the loader that only a dropped copy of a group uses. When that copy came into use, the
  patch took the name for an import, although nothing defines it. A full link reports it.
- An edit made the link load an archive member sooner, by a new reference or because the member got a function that something already asked for.
  All that the unchanged member asks for was then asked for sooner too, and a member that the link had not loaded came first. The patch now links in
  full if a member asks for a name that such a member defines. glibc defines no name that its members ask for twice, libstdc++ 13.
- ld.lld takes a name from a library behind the archive if nothing ahead of the library asked for it. The patch kept a member for such a name,
  although a full link no longer loads it.
- A hidden definition that the link had collected went. It had hidden another object's copy, which a full link then exports to a library.
- A member got a function that was asked for before the one that had loaded it. Its constructor ran at the old place.
- Two members define a name that is asked for. Whether the patch thought both needed depended on the order in which it looked at the names.
  A name with two members to choose from now keeps neither.
- A definition moved to a loaded member. Another one that was not loaded defines the name too, and a full link takes that one. The same
  happened when the definition moved to an object behind the archive.
- The link had collected all definitions of a name. An edit used it again, and the patch took the weak definition of the edited object, although
  another object has a strong one. The same happened when the edit brought back an unchanged object's use of the name.
- As the fault about a definition that moved to a loaded member, but only collected code asks for the name, or the object that lost it is ahead
  of the archives. The other member then has to load all the same, with its initializers.

- Two copies of an inline function have the same bytes, and only one of them has unwind records. An edit changed which one the link loads
  first. The patch kept the other one, and the program ended in `terminate` where it caught an exception.
- With `--icf`, a function was folded into one of an object that a patch had laid out again. When a function moved whose address the folded code
  takes, that code kept the old address, so two pointers to one function differed.

- An object lost a definition that only collected code asks for. A full link then loads the archive member that defines the name, and what else the
  member defines wins over a library's definition. The patch left the program on the library's.

- An edit had an object ahead of an `--as-needed` library ask for one of its names. GNU ld then takes the library. The patch did not look, because
  another edited object behind the library asked for the name already.

- Of two such libraries with the name, the second one was taken before and the first one is after the edit. The patch left the calls to the second.

- An edit added a weak reference to a name that `-u` lists and nothing defines. `-u` makes that an error, as a strong reference does. The patch
  reported none.

[changed_kinds.py](../verification/changed_kinds.py) does the same for common, thread-local, weak, aliased, hidden and protected definitions, with
a library, an archive and shared libraries as output. It had found no fault before it used `--icf` more often. With a refusal taken out of the Rust, 3 of its 40 programs fail.

Random edits of files in regular and thin archives, beside libraries and linker scripts, found these on 2026-12-25:

- A linker script names an archive that the command line gives again further on. The link comes to it at the script. The patch took the later
  place, and kept a definition of another archive.
- The same with a shared library that the script names under `AS_NEEDED`: the patch left out a library that a new reference takes.
- Only a linker script names two archives, which define the same name. The patch took one of them for the first.
- A member of a thin archive went with the last use of it. The patch kept it because something asks for a name that it defines, but a library
  defines that name as well, or only a member that it loads itself asks for it.
- An edit has an object ahead of an archive ask for a name that the image imports. GNU ld then loads the member that defines it. The patch left
  the program on the library's.
- An edit has a member load sooner that defines a name for which the link had loaded another member. One of the two definitions is strong, so the
  patch took the choice for settled. But a full link no longer loads the other member at all.
- GNU ld loads no member for a name that `--defsym` defines. The patch kept one for it.
- One edit takes the weak definition of a name from an object and gives one to each of two others. Without `--gc-sections` the patch took that of
  the first edited object by path, and not of the first in the link.
- `--defsym` gives a name to another function, and an object defines it hidden too. A position-independent GNU link holds the name as a local.
  An edited caller got the object's own function.
- A function moves into an archive that `--exclude-libs` names, or out of it. A full link exports it from one of the two only. The patch left the
  export as it was.
- An object and a member of such an archive both define a function, and an edit adds, removes or weakens one of the two. GNU ld hides the name
  if a definition from the archive is left, even one that lost, unless it is in a dropped copy of a COMDAT group. LLD hides it if it takes the
  archive's. The image had the same definition as before, and the patch left the export as it was.
- A shared library asks for a function that the link defines hidden. GNU ld refuses that, unless it collects the function. An edit used it, and
  the patch took it.
- A thin archive's member had been loaded for a name that nothing asks for any more. Another member asks for a second name that it defines, and a
  full link takes that from a member that the link had left out. The patch kept the first one.
- One edit gave a collected function to one object, and the next one gave it to a second. A full link reports both. The patch looked for the
  first definition only among those that earlier patches laid out.
- ld.lld loads a member for a name that only a shared library asks for, unless a weak reference came first. An edit added or dropped such a
  reference ahead of the library, and the patch kept the members.

Comparing `Patch` with the Rust, and [changed_copies.py](../verification/changed_copies.py), which makes random edits of files that share
inline functions, found three more on 2026-12-25. Two of them are about three files with copies of `f`: `a`, `b` and the holder `z`, where the
copy of `a` is equal to that of `z`. An edit gives `b` another `f`:

- The edit also gave `b` another copy of a function `g` of `z`. `z` was laid out again, and `b` got `f` as well as `g`. But `a` is before `b`.
- The same happened when `z` was laid out again because a name moved to it from an edited file.
- A function that moved leaves a jump at its old address. When the file that has it got one more name from an edited file, the patch forgot that
  the function is there. A later patch wrote over the jump, and calls through it crashed.

The proof of `Covers.callers` asks when a definition that won is on the list of its section, and what else keeps a section. That showed the first
three of these on the same day. [changed_imports.py](../verification/changed_imports.py), which changes what functions call, and the
other random edits with `--icf=all` found the rest. All but the third give a wrong program:

- `--icf` had folded `f` into `g`, and an edit took the last use of `g`. The patch saw no place of `f` in the program, so that it dropped the
  imports that only these two call. `f` then called another function. A folded section now counts as any other one.
- A patch had added a weak function that the link had collected. For a later edit, the search asked where the *full link* had put it, and
  took it for a copy that lost. Imports of it were dropped while it still used them. This needs no `--icf`.
- A full link keeps the sections of a COMDAT group together. The search did not know that, and dropped an import of such a section.
- LLD marks a folded copy dead in the debug information of its own object, and only the object of the kept copy describes the code. An edit that took
  the kept copy left the code to the others, and debuggers found no source for it. The patch now asks for a full link then
  (`bald_elf_replace_debug::folded`).
- `f` and `g` were folded since `f` calls `a`, `g` calls `b`, and these were the same. When `a` changed, the patch wrote the call to the new `a` into the
  bytes that both use. It now gives `f` a place of its own, as it did before if the bytes were those of `g`.
- A changed function was no longer folded, a later edit dropped it, and one after that used it again. The patch then found it in the record of what the full
  link had folded, at the old place.
- A name lost its last use and came back while its section stayed folded. The patch noted the shared bytes as the object's own, and gave another
  file's copy the name.

Most of these came from what an earlier patch had left, and the testers seldom made more than a few patches in a row, since many
random edits need a full link. [changed_long.py](../verification/changed_long.py) takes such an edit back, so that programs get 40 patches and more. It has a harder
mix of programs as well ([changed_mixed.py](../verification/changed_mixed.py)). It found three more on the same day:

- Nothing used a function for a while. An edit took away the last other use of an import that it needs, and the patch dropped the import. When a later
  edit used the function again, it called something else. Code with unwind records was safe, since its object is laid out again without it.
  This happened with C code built with `-fno-asynchronous-unwind-tables`, and with assembly.
- The same happened with unwind records, if another object of the patch had a copy of the function that lost: the patch took that copy
  for the one it lays out.
- `a`, `b` and the holder `z` have equal copies of `f`, and `a` stands for that of `z`. A patch laid out `z`, and in a later round `b`. Then `b` got `f`, but the
  note of `a` still said `z`. When `b` changed, its new copy won over that of `a`. `Patch` in FirstCopy.lean rules that out (`handed_over`), but the Rust
  looked at the objects of one round only.

Reading `settle` for the premise about roots, and trying every kind of root, showed two more:

- An object laid out again keeps its functions in sections with an identifier for a name (`section("hot")`), since the place of such a section matters. The
  patch dropped the imports of such a function all the same, and a later edit that used it again crashed or got a wrong result. A patch now refuses if a section that it lays
  out refers to an import that it takes out.
- `--gc-keep-exported` keeps every function that a library could export. A patch dropped them with their last use.

The proof about `settle` pointed at a section that `names` skipped, and eighteen links by hand showed no fault. With such code in
[changed_imports.py](../verification/changed_imports.py), one random program in twenty got a wrong patch. A function's definition loses to one
in another file, but its own file calls the code by a local name (`static ... alias`), with `--gc-sections`. Five places took such code for
unused, or for what the global name means:

- What only that code used counted as unused, so that a later patch dropped a function or an import that the program still called. It crashed.
- With `--icf`, the record of folded sections had the name with the address of the losing code. A later patch called that.
- When the winning function lost its last use, the patch could take the other code for the one in question, and keep what only the winner needs.
- When the losing code went too, the patch took the name for gone. Another file's copy could then stand under it in `.symtab`, next to the winner.
- The link had collected the winner, and a patch laid out the losing code. That then stood in `.symtab` under the name, and a later edit that used the name called it.

Files without `-ffunction-sections` have such code without any local name: all their functions share a section. The test then had constructors, libraries
and such files too, and showed:

- A patch laid out a file again that had not changed, while the link had left the winner out. The losing code got the name, and the next edit that used the name called it.
  In a program that was refused, in a library not. The release 1.1.0 [has this fault in programs too](#the-wrong-call-of-110).
- A section stayed, with its imports, because another definition of a name there was in use.
- With `--icf`, code that the link had left out counted as a user, since folded code has no place either.
- A function counted as used if an older version of an edited file had named it.

<a id="a-note-that-goes-out-of-date"></a>
**A note that goes out of date.** For each file that it lays out, a patch notes what the kept sections use (`used` in the state). If nothing calls a function then, the
note does not say what it needs. When an edit of another file calls it again, the file stays as it is, and so does its note. If the same edit takes away the last other use of
an import that the function needs, the patch dropped the import. An ordinary program without `-ffunction-sections` then printed a wrong number, without an error. The note
is still out of date in this case. `live_users` does not rely on it alone any more: it also asks whether the sections that name something else are kept.
The test is `an_import_stays_for_a_function_that_is_used_again_after_its_file_was_noted`. The releases 1.0.0 and 1.1.0 linked such a program correctly.

A patch also looks for what lost its last use, by comparing with the note. If that is out of date, all names of the file count, which costs a search through all inputs: 70% more
instructions for a patch of ripgrep. So a patch marks the notes of the other files (`outdated`) only if it uses a name that none of its files used before. If a mark is missing,
an import or function that nothing uses stays in the file until the next full link, and nothing else goes wrong.

Medians over six patches that edit two files in turn, twice seven rounds on four cores (whole compiler driver call, `--gc-sections`):

| | Before the lookup | Lookup every time | With marks |
| --- | --- | --- | --- |
| ripgrep, debug build | 35 and 37 ms, 148 M instructions | 46 and 53 ms, 255 M | 37 and 37 ms, 146 M |
| LevelDB's `leveldbutil` | 20 and 20 ms, 28 to 37 M | 23 and 20 ms, 38 to 43 M | 21 and 19 ms, 28 to 37 M |

The instructions are those of the linker with one thread. The first patch that uses a new name still pays for the lookup.

<a id="the-wrong-call-of-110"></a>
**The wrong call of 1.1.0.** The release 1.1.0 can call the wrong function after a relink; 1.0.0 does not in the cases tried. The cases found need all of these:

- C or C++ with `__attribute__((weak))` on a function that another file defines too, without `weak`.
- The file with the weak one was compiled without `-ffunction-sections`, so that its functions share a section, and the program is linked with `--gc-sections`.
- One edit takes away the last use of that file, a later one uses it again, and then one calls the function.

Programs with debug information are relinked this way by default. `--no-incremental` avoids the fault, and so does `-ffunction-sections` in the cases tried. The test is
`a_losing_definition_does_not_get_the_name_of_one_that_the_link_left_out`.

[PresentDefinitions](../verification/PresentDefinitions.lean) proves the local rule for this case, for any output or target.
In a successful `definitions_of`, take an entry of `defined` whose section has a base in `present`. At the base plus its
symbol value (modulo 2⁶⁴), either `image_globals` has that name directly, or `jumps` for that name pairs its global address
with this destination (`definitions_sound`). Without a jump the global must match exactly (`direct`). A missing global or a
wrong address without that jump leaves even `claimed` unchanged (`rejected`). A matching, unclaimed name enters both maps
(`accepted`). Thus keeping the section for another function cannot give a losing weak copy the name of a collected winner.

This is a model of the symbol loop after its filters. It assumes the Rust loop visits those symbols in order, the maps
implement lookup and insertion by byte name, and `Provided::new` copies the section and value. For sections with no base,
any skip, claim alone or successful claim and insertion of the symbol is allowed. The final alias check can only refuse.
The proof takes the three tables as supplied. Interpreting them as the image requires correct section bases, global and
jump records, and no overflow for ordinary address arithmetic. It does not establish which definition a full link chose,
distinguish copies at the same address, or prove later publication by `names`. The Rust correspondence is tested:
`scripts/check-relr-proof.sh` compares the Lean loop with [the actual function](../crates/bald-elf-replace-plan-definitions/tests/present.rs)
on duplicate weak definitions, prior claims, missing and mismatched entries, jumps and wrapping addition.

The same test showed one more fault, without local names. The record of a full link tells a section by its index in its file. After an edit of the file, a patch still looked
sections up there. If the index was a root in the old file, such as a note, a later patch kept an import that nothing used any more.

**A difference that stays.** Where GNU ld reports an undefined reference because the archive with the definition came too early, Bald in GNU mode
loads the member, but only for a reference that is not collected. When an edit leaves such a reference unused, a full link does not load the
member any more. A patch keeps it. GNU ld refuses the program before the edit, so no build that works with it has this case.

**What the checks cost.** The first version of these checks turned most edits of Rust debug builds into full links, which the
[crate corpus](rust-corpus.md) and [five histories](elf-relink-histories.md#a-check-before-a-push) showed. No test of a single edit did.
So count the patches of the histories before a push that adds a refusal. What settles the common cases:

- Only a member that can load at another time matters: one that defines a name for which the requests changed, or that such a member asks for.
- Every crate defines `__rustc_debug_gdb_scripts_section__` weakly. If an object ahead of every archive defines such a name after the edit,
  no order of the members changes which definition the link keeps.
- `core` asks for `__udivti3`, which `compiler_builtins` and `libgcc.a` both define. `libgcc_s.so` is a linker script that names
  `libgcc.a`. An archive that the command line does not name comes no sooner than the first input that can be a script, so it does
  not count as ahead of the rlibs.

## What a patch leaves that moves or adds sections

An edit that does not fit its old place is laid out again: the changed objects get other places in the image, or in segments that the
patch adds. A link from scratch would choose a different layout, so the comparison is with the file that a full link writes at the layout
that Bald chose, with its extra segments and the jumps that moved functions leave.
[ReplacedLink](../verification/ReplacedLink.lean) says this for every kind of output, both modes and all targets. Each piece of the file
comes from a `Source`: a section, an unwind record, a jump, a slot, or a row of a table. It has the bytes of its input and the names that
it reads. What the link stores in it depends only on the addresses of those names and its own.

**`replaced`**: if the old file is the one of a full link and these three hold, no two pieces of the new layout share a byte, each has its
alignment and a segment with the right permissions, and the patched file is the one of a full link there, with its build ID.

**`copied`**: an equal copy is as good. When an edit changes which object of a COMDAT group is loaded first, a patch can keep another copy than
a full link would. If the copy has the same bytes, its relocations store the same there, and it needs the same of its place, the full link
that chooses it writes the same file.

**`similar`**: a copy can also read another copy of a constant. In a debug build, each object has its own copy of the text that an inline
function uses, outside of the group. The two files then differ only in what the relocations of such a section store, and there both lead to
the same read-only bytes. That Bald only keeps copies like these two kinds is stream 95.

[ReplacedExample](../verification/ReplacedExample.lean) has a small patch for which all assumptions of these theorems and of `claimed_free` hold at once.

| Part | Says | Proved about the shipped Rust |
| --- | --- | --- |
| `Free` | Each new piece has free room at a suitable place | No two claims share a byte (`claimed_free` in [ReplacedRooms](../verification/ReplacedRooms.lean)), and the loop over the sections of an object makes only such claims, one after the other. Each section that it lays out has an address, and all of its bytes there are claimed ([ObjectPlaces](../verification/aeneas/ObjectPlaces.lean)). `lay_out` runs this loop for the object's own records, and all objects one after the other have their places among the same claims (`all_known` in [ObjectLaid](../verification/aeneas/ObjectLaid.lean)). A thread-local block that is laid out afresh has its claim before them (`started`), and in it each section has its own bytes, aligned ([ThreadBlock](../verification/aeneas/ThreadBlock.lean)). A section goes to an old place of its object or to the unused end of a segment, aligned ([Settled](../verification/aeneas/Settled.lean)). An old place is one of the right kind, new room is in the area for the section's permissions, and a section that is both written and run is refused ([PlaceKinds](../verification/aeneas/PlaceKinds.lean), `of_exact` in `ObjectPlaces`). It stays at the address of its names only if all of it fits there and the segment allows what it needs ([StaysPut](../verification/aeneas/StaysPut.lean)). The patch's segments are above the image, and their areas follow each other ([AboveImage](../verification/aeneas/AboveImage.lean)). An old place is only used again if no global name is in it or at its end ([PlainPlaces](../verification/aeneas/PlainPlaces.lean)). Jumps at old addresses fit in the names' room, apart from each other and from what the patch placed before ([LeftJumps](../verification/aeneas/LeftJumps.lean)) |
| `Follows` | What stays reads no name that moved, so every row of a table that names a moved place is written again | In `.symtab`, the rows of a definition ([DefinitionRows](../verification/aeneas/DefinitionRows.lean)), the section that a row names ([Holder](../verification/aeneas/Holder.lean)), which old rows go, and why ([RowsThatStay](../verification/aeneas/RowsThatStay.lean)), and that the other rows stay in order on any number of threads ([KeptRows](../verification/aeneas/KeptRows.lean)). When `.dynsym` is made again, each number that relocations use leads to the row that now has that symbol ([Renumbered](../verification/aeneas/Renumbered.lean)), the symbol keeps its version ([RowVersions](../verification/aeneas/RowVersions.lean)), a new import has its version required of the library that it binds to, exactly the versions still used stay, those that only weak imports have are weak ([WeakVersions](../verification/aeneas/WeakVersions.lean)) ([RequiredVersions](../verification/aeneas/RequiredVersions.lean)), and its bytes are those of a full link for the same rows ([DynEncodeRefines](dyn-writer.md#replacement-encoder)), and the new `.gnu.hash` finds every export by its hash ([HashTable](../verification/aeneas/HashTable.lean)). [The rows of `.rela.dyn`](relr-sparse.md) that a small edit changes in place. When all of that table is written again, it has the old rows but for those that go, and the patch's own, each with the new number of its symbol ([RelaWhole](../verification/aeneas/RelaWhole.lean)). The unwind records and their search table ([EhMove, EhRows and FdeTable](aeneas.md)). A function that moves leaves a jump for each of its names, or the name is reported, so that its users are laid out again ([LeftJumps](../verification/aeneas/LeftJumps.lean)). For other sections this is stream 95. The section headers have the new places ([HeaderPlaces](../verification/aeneas/HeaderPlaces.lean)). In `.dynamic`, each tag that the patch names has its new value and nothing else changes ([DynamicTold](../verification/aeneas/DynamicTold.lean)), and those of `.rela.dyn` are the right ones ([RelrRelaTags](../verification/aeneas/RelrRelaTags.lean)) |
| `Did` | The patch wrote the new pieces, cleared what they left, and wrote nothing else | Copies within the file ([CopyPlan](../verification/aeneas/CopyPlan.lean)). After them, the writes give each byte the value of the last write that covers it and leave the others, in whatever order the cores store the pieces ([StoredWrites](../verification/aeneas/StoredWrites.lean)). So `Did` holds if each byte that a write puts there last is right ([RightWrites](../verification/aeneas/RightWrites.lean)). What a patch puts at addresses, in new or old room, is written at the places of these addresses ([PutBytes](../verification/aeneas/PutBytes.lean)) |

**Assumed:**

- *A full link* writes each source at its place, with the addresses of the names that it reads, whatever the layout (`Layout.written`).
  Between the pieces it writes what it wrote before, except where a piece went away (`Moves.rest`).
  An unwind record that a patch retires is such a piece: a full link has none, and `rest` has the record with its range emptied.
- *The records of the cache and of the last patch* (`Land`): an old range without a global name in it is apart from every other old range, and
  the unused ends of the patch's segments are apart from all of them. Ranges with names can overlap: functions that moved together each
  record the rest of their old section as their room. A throwaway build that checked this found no exception in 397 re-placing links.
  A section whose place means something, such as an array of initializers, goes back to that place without a check that it is free.
  It is an old place of the object, aligned and of its size, and no two sections get one ([InitializerPlaces](../verification/aeneas/InitializerPlaces.lean)).
  These places are assumed to be apart from each other and from all of the others (`Land.fixed`).
  Another throwaway build found all claims of 368 re-placed files apart, those of these places included, and each section that stays and each
  jump in a recorded range.
- *The cores* store each piece of `pieces` whole and once, before the writes that overlap (`stored` in `StoredWrites`). This is what
  rayon's `try_for_each` and `copy_nonoverlapping` promise.
- *The calls of the loop* (`Rests` in `ObjectPlaces`) do what the theorems about them say. Those are about the same Rust functions, but in separate
  translations, so a reader compares the statements. A `LazyCell` gives what its function returns.

**Not proved yet:**

- That `plan` calls `template`, if at all, before the objects, and runs its loop as `Loop` in `ObjectLaid` has it. That the patch's three segments have the permissions of their areas is read off `tables`, not proved.
- For `Follows`: that the patch names the right tags and values of `.dynamic` (two short lists of the callers of `tell`, to read). In
  `.symtab`, which thread-local rows go, and that `rewrite` gives `keep` the names and ranges of the objects. For `Did`, that the bytes of the
  single writes are right (`Right`) for sections with relocations, slots, stubs and jumps. The limits of the filling proof are below.
- That a name belongs to the definition that won. The proofs about the planner take the result of `definitions_of` as given, and say only where
  sections go. Which definition a name has is stream 95's part.

**Filling vacated file ranges.** [FreedWrites](../verification/aeneas/FreedWrites.lean) proves `Right` for
each fill byte that survives. A fill covers only bytes of old pieces, and a full link must put the trap byte
in vacated code and zero in vacated data. Every new piece must be written later. Thus a later jump can
cover part of a fill. `filled_did` leaves only the last writes of the suffix to prove right, given coverage
and file bounds. For disjoint copies without relocations or slack, `raw_did` proves those too.

[FreedLoop](../verification/aeneas/FreedLoop.lean) models [the loop over plan.freed](../crates/bald-elf-replace/src/apply.rs).
`applied` proves `Did` for that suffix when the records are the old pieces' file extents, the sizes fit
`usize`, the addresses map to their file offsets, and each nonempty data extent passes
[`clears`](../crates/bald-elf-replace-own/src/lib.rs). The loop model assumes the effect of successful
`put` calls on the file including pending rooms (compare `PutBytes.put_exact`). Extracting this loop,
proving which records the planner gives it and establishing those premises for the image remain open.

[link_freed.py](../verification/link_freed.py) grows a one-byte function and two adjacent data sections
in an x86-64 static program. It requires a replace-link, checks the moved bytes and reads the old places
from file-backed loads. [FreedExample](../verification/aeneas/FreedExample.lean) proves that `Did` on
these two windows, including both neighbours of each, holds exactly for the expected bytes.
Lean checks the observed bytes and rejects stale, shortened, extended and individually damaged windows.

**Tested** by [replaced_link.py](../verification/replaced_link.py), in CI with fixed seeds. It edits C and C++ programs: functions and data grow,
shrink, come, go and move to another file. For each re-placed file it finds where the sections of the current objects are, from the symbol
table and from what relocations store. It checks their room, their bytes, every relocation, the unwind records, the tables and headers,
and that nothing else changed. The headers of new sections have to follow that of the last loaded section, and links between sections count
them. The test also changes each field of each header, and the check has to refuse that. Names and dynamic relocations are compared with a link from scratch, and the programs run. On 2026-12-24
more than 2,000 x86-64 files were checked, as static, static-PIE, PIE, fixed-address and shared outputs in both modes. Found:

- Where the loader writes a symbol's address, a full x86-64 link in GNU mode leaves 0, as GNU ld does. A patch wrote the addend. The same
  held for RISC-V, and for one kind of word in AArch64 links in GNU mode. The loader ignores these words, except in Syslinux's EFI programs.
- With `--gc-sections`, a patch leaves a section that nothing uses any more in an object that did not change, unless the loader could see
  it ([bald-elf-replace-drops](../crates/bald-elf-replace-drops/src/lib.rs)). This is intended, and the test allows it.

Not every edit is re-placed. Of 208 edits of 26 programs, 116 were, 7 needed no change to the file, and 85 linked in full. 48 of those have
`--emit-relocs`, which a patch does not support. Most of the rest changed absolute symbols, the exports of an image with a SysV hash table,
a TLS model or section, or brought the first debug information. `--stats` gives the reason for each.

**Open difference:** a shared library takes the address of a name, so that the loader looks it up at the start. An edit leaves only calls of it. A
full link has the loader look it up at the first call then, but the patch keeps the old slot. This shows only if nothing defines the name when
the library is loaded: the patched library fails to load, and the other one fails only when the call is made. The tester counts these.

## Open: a sweep of a very full cache

At most once an hour, a link that keeps a cache reads every entry of `~/.cache/bald/links` and deletes old ones (`sweep` in
[bald-default-cache](../crates/bald-default-cache/src/lib.rs)). With 265,000 entries, left by tests, one sweep was seen at work for two minutes, in a process that had
already released the build. By the code, a link with `--no-fork` waits for it; nobody has measured that.

Not explained: one link of two small objects with `--no-incremental --no-fork -static --build-id` took more than 180 seconds on a loaded machine with such a cache. By the code, it never
sweeps itself. It may have waited for the disk while another process did, but that is a guess. About 253,000 repeats finished normally.

## The deleted Kani checks

> **Deleted (2026-12-19):** the driver and its proof crates spliced extracted
> production items together with `include!` and were removed with the other
> include-based Kani proofs, along with the `cache-admission` CI job. This page
> records what they established; the files remain in the history before that date.

Run `python3 verification/link_cache.py` on Linux x86-64 with Rust 1.100
and standalone Kani 0.68.0. Use `--harness NAME` for a single Kani check.
The driver takes the Rust items from the
current checkout and compiles them in a temporary proof crate. There are
no added release instructions. The source list in `generate` identifies
the exact production bodies used.

The full run uses four Kani workers after the native graph check. On
four local CPUs the serial runs took 35.6 and 38.2 seconds. With four
workers they took 18.5 and 18.1 seconds. Both modes verified the same
six harnesses with matching property counts. The driver requires the
complete success summary even when Kani exits with status zero.

## What the decisions establish

* Admission calls
  `foreign_relink_within → prove → prove_inputs`. The oracle gives necessary
  and sufficient conditions for each of Full, Null and Changed. All four
  current and recorded command hashes are symbolic 64-bit values. The
  production argument selector applies the rename veto and the production
  `CommandMatch::check` chooses the manifest mode. A nonzero exact
  match takes priority. A nonzero rename match with a nonzero current
  strict hash still needs the positional proof. This includes the
  decoder's RenameOnly case even though normal writers never emit it.
* The same call crosses the production output stat and digest gates.
  Without a validated restoration, reuse needs a regular file with the
  recorded device, inode, size and mtime. The ctime must agree or be
  explained by the spare note. A coarse record needs a matching seal.
  A manifest-only seal must match even on a fine clock. These checks
  apply before the model supplies the input-sweep and inspection results.
  A content change under the null-only flag forces refusal.
* Input check runs the real serial
  sweep on one file or directory plus one negative dependency, then
  `inspect_candidate` on any candidate. It checks the exact classification
  as unchanged, timestamp repair, patch or refusal. Sizes and file
  timestamps range over their native widths. The model can supply bytes
  and a digest up front or read during inspection. Both paths use the
  same stable snapshot. The read length is separate
  from the stat length. A new file at the previously missing path refuses
  reuse. A directory needs a known matching listing hash. The production
  digest fold maps any 128-bit hash to a nonzero record.
* Retry consumes an actual
  `ReplaceRetry`. The admission harness checks issuance only for one
  observed candidate after the other gates pass and a patch proof fails,
  with an incremental cache, no positional rename and no null-only flag.
  A missing cache or a distinct loaded instance with identical generation
  bytes cannot consume it. A changed or unreadable file identity after
  reinspection forces a full verdict.
* Cache state checks
  `open_loaded_cache` against arbitrary device and inode changes between
  loading the cache and opening it for update. It also checks
  `valid_notes` with one file note and two independently valid, invalid,
  matching or unrelated paths. If the environment flag is set, at least
  one probe must be present and every probe must match.

The native positional check runs
`decode_rename` over ordered lists of zero to three direct inputs from
two four-name alphabets. There are 289,000 cases including duplicates,
size and hash aliases, unknown hashes, changes to the rustc session or
unit name, inconsistent counts and failed index repairs. The oracle
compares equality of every pair of positions in the old and new lists
and checks that moves among existing names preserve the recorded content
class. For the 1,016 accepted cases it checks the exact direct-list, note
and index writes, key-check destinations and both new command hashes.
This enumeration uses the standard library hash maps in place of FxHash.
The enumeration has no recorded warnings. Before `decode_rename` runs,
`manifest::decode` refuses a positional rename when the cache recorded a
warning other than a command-only one: a reused link replays warnings
verbatim, and they name inputs by their old paths. That includes what
GCC's LTO compilers printed themselves.

## From persisted bytes

[Cache wire tests](cache-wire.md) exercise the production serializer,
mmap reader, retained-output restoration and fast admission together.
They include damage to a recorded cache and a retained copy with the
right length and mtime but the wrong content. Restoration can change
the destination before fast admission declines the restored bytes.

## Proof boundaries

The checks are separate. Admission sees symbolic manifest and rename
validation, zero, one or two sweep candidates, no warnings, and an
inspection summary with at most one changed file. The retry check starts
with an issued capability. It models reinspection and the final stat
independently. The environment check starts at decoded probe outcomes.
Kani treats the rename-veto atomic load sequentially. The input check
uses the ELF serial path with the stable-read, rename-unit and geometry
decisions supplied by the model. It bypasses the bulk inspection routes.
Timestamp precision, restored-output authentication, spare-note validation,
filesystem snapshots and digest results are service contracts. No equality
of arbitrary bytes follows from equality of finite hashes. These checks
do not establish collision resistance, OS behavior under concurrent writers,
completeness of the recorded dependencies or correctness of the eventual
patch. A Full verdict declines this fast path and can lead to another
independently checked strategy.

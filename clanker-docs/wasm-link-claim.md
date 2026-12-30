# The claim about a whole WebAssembly link

`EquivalentIf` in [WasmLinkClaim](../verification/WasmLinkClaim.lean) says what it means that a linker is correct for
WebAssembly, from the command line and the files on the disk to the finished module. It is proved for the
[Lean linker](link-wasm.md) (`reference_equivalent`), on every command and without exceptions. Nobody has proved it for Bald yet.
[The stages](#stages) divide that work, for [stream 131](lean-linker-roadmap.md#stream-131-the-claim-for-webassembly) and those after it.

## What it says

A linker is a function from the files and the arguments to a module, or nothing if it refuses. For each command that
[the claim is about](#which-links) (`Asks`):

- **It accepts** what the Lean linker links. A proof about Bald can name exceptions (`excused`). None is known.
- **It refuses** files that contradict each other (`Job.Clashes`): two strong definitions of a name, or memory of another width than
  the options say.
- **Each module that it writes is right** (`Right`), whether or not the Lean linker takes the command.

`Right` is what the Lean linker promises of its own files, [`Sound`](link-wasm.md#what-a-successful-link-means), with two differences:

- It says nothing of debug information. wasm-ld and Bald merge equal strings there, so its sections are not those of the inputs one after another.
- The module has to be valid only if the object files are as compilers make them (`Link.Healthy`), since no linker checks the code that it is given:
  - They are valid. Clang 18 gives the address globals of wasm64 objects 32 bits, and linkers don't mind, so these count with the right width.
  - Each index in a function that a linker renumbers has a relocation, and that names what the field already holds (`Related`). Without one,
    a linker can't know that a number is an index. Only calls through table 0 can do without.

So a right module does what the inputs say ([`Preserves`](wasm-link-meaning.md#the-statement)), can start (`Starts`), and has the custom sections of the inputs.

The third part is stronger than in [the ELF claim](link-claim.md), which only compares files that both linkers make. It also covers undefined names:
no module is right if the program needs a name that nothing defines, so a linker that meets the claim refuses such a program
(`undefined_refused` in [WasmLinkClaimProofs](../verification/WasmLinkClaimProofs.lean)).

## Can a wrong module pass?

`Right` asks for some choice of numbers (`Image`) that explains the module. Two theorems say that a choice which leaves things out doesn't help:

- `Preserves.needs`: whatever the required exports lead to (`Link.Needs`) has a number in every right module, and so its own body or bytes.
- `Right.call`: the code of each needed function calls the function that was chosen for the name. At the number in
  the instruction stands that function's body.

Work on this claim found one gap: `Starts` accepted an import that nothing asked for, since a choice of numbers could include
it. Now something in the module has to use it (`Link.Imports`).

It also refused modules with a segment that fills no table when the module starts. Bald writes one if code has `ref.func` of a function that no table has, as engines ask for that.
Now only segments that fill a table have to fit in it. What the others hold only matters to code that names them, and the claim leaves out such links. LLVM writes no
such segment in objects, so the claim takes all functions of an object as declared (`linked`).

[The test](../verification/wasm_link_claim.py) exchanges two exports, renames an import, drops the export of memory, removes the limit of memory, shrinks
memory and changes a byte of data, in a module of each linker. Each is refused for the right reason. [`wasm_link_meaning.py`](../verification/wasm_link_meaning.py) flips single bits.

The test also links with options whose meaning is easy to get wrong, compares the size and limit of memory between Bald and LLD, and asks whether each linker's
module is right: `--no-growable-memory` leaves empty memory without a limit, a bare `--import-memory` or `--export-memory` keeps the names that the same option gave
before, and `--initial-memory=0` counts as not given. A global that an input defines can also hold a floating-point number or a reference. Then its initial
value must be spelled the same and mention nothing that a module numbers (`SameStart`).

## Which links

The claim is about final links with [the options of the Lean linker](link-wasm.md): programs, shared libraries, PIEs and threads, for wasm32 and
wasm64, from object files, archives, shared libraries and stub libraries. `Link.beyond` leaves out some links. In most of them, files disagree on what a name is, so there is no single right module:

- Files that call or define a function with different types, or use a tag with different types. Bald and wasm-ld go by the first type
  and replace the other calls with one that traps. The Lean linker goes by the definition's. A file that only takes the function's address
  doesn't count, as it need not know the type. An undefined function is imported with the type of a file that calls it (`Link.callers`).
  Under `--wrap`, a definition counts for its own name and for the one that references to it go to.
- Files that import one name from different modules or under different names.
- In a module that a loader places, a hidden name that nothing defines. With `--unresolved-symbols=import-dynamic` at a fixed address, a hidden function:
  Bald and LLD import it and use its own table entry as the address, and the claim wants the loader's.
- Data that one file takes for thread-local and another doesn't (`Link.disputed`). Bald refuses these links, and LLD and the Lean linker go by the definition.
- A symbol marked as thread-local that is a function or in an ordinary segment (`Link.mismarked`). `@TLSREL` and `@GOT@TLS` in assembly do that. Bald and LLD then
  export the address without `__tls_base`, and with threads they add that to the address in a global.
- In a module at a fixed address, a pointer that counts from its own place (R_WASM_MEMORY_ADDR_LOCREL_I32) to what has no fixed distance from it
  (`Link.stretched`): data that a loader supplies, for which Bald and LLD store 0, or a thread-local variable in shared memory, of which each thread has a copy.
  The Lean linker refuses both.
- Code that names a data or element segment by its number (`memory.init`, `data.drop`, `table.init`, `elem.drop`), in a file that is linked. No relocation type is for
  these numbers, so compilers don't write such code, and `Related` below holds for none of it. Bald changes the numbers with the segments, and `Contents` allows no
  change outside of relocated fields. On 2026-12-29, two assembly files with a passive segment each gave a valid module from Bald, in which one number had become 1.
  LLD 18.1.3 kept both numbers and dropped the passive segments, so engines reject its module. The Lean linker refuses the link.
  **Open:** say that the new number names the segment that the old one stood for. For that, segments have to be things with numbers of their own.

Archive members are loaded in the order in which names ask for them, but the command doesn't say which `--export` comes first. wasm-ld and Bald go by a hash
of the names. `Job.Selects` allows every order. It matters only if members define one weak name or have constructors.

Measured on 2026-12-29 with LLD 23.1.5, Bald and the Lean linker:

| Links | Result |
| --- | --- |
| [The corpus](link-wasm.md#programs): C, C++, Rust, threads, shared modules and components, 80 modules for each linker | 79 right for all three, one outside (`c-mismatch`, made for it) |
| 1,200 random links of `wasm_link_claim.py`, with archives, weak names, COMDAT groups and constructors | 963 right for all three, 237 refused by all three |
| Links that `wasm_link_meaning.py`, `wasm_link_basic.py`, `wasm_link_exceptions.py` and `wasm_link_shared.py` make | All of Bald's right, with incremental relinks |
| 1,512 links of `wasm_link_fields.py` with one relocated field each, of all types against all kinds of symbol, on 2026-12-30 | 281 of Bald's right, 4 outside, 1,142 refused. For 85 the checker finds no numbers for the Lean linker's module either, or the module doesn't say what `__tls_base` is |
| 300 links of `difftest-wasm-resolution.py`, whose files contradict each other on purpose, with native code only | 292 outside |

In all of these the object files and archive members that were linked are valid. `Related` holds for them too, and for all 21,751 functions of wasi-libc, libc++, Clang's
runtime and Rust's libraries for five WebAssembly targets. [`wasm_link_related.py`](../verification/wasm_link_related.py) checks the installed ones.

## Checking a module

```sh
cd verification
python3 ../scripts/compile-lean.py --deps WasmLinkStages --exe WasmLinkClaimMain
"$LEAN_PATH/WasmLinkClaimMain" out.wasm crt1.o main.o -L lib -lc --export=f
```

It prints `right`, `outside` with the reason, or an error. `audit_right` proves that a module that passes is right. The numbers come from a
search (`WasmLinkMeaningFind`) that isn't trusted, so an error can also mean that the search failed. Two cases where it does are known: more than five names of `--export` that each load
an archive member, and functions with equal code that stay only because they are `used`.

## Stages

[WasmLinkStages](../verification/WasmLinkStages.lean) cuts `Right` into conditions. `right_iff` proves that a module is right **exactly** if they all hold.
So no stage has to show more than the claim needs, and each module that the checker accepts meets all of them. That is their test on Bald's links.

| Stage | Statement | About |
| --- | --- | --- |
| Selection | `Job.Selects`, `Chosen` | The files that are linked, and the definition of each name |
| Liveness | `Keeps` | Everything that kept things need is kept. `Code` and `Data` owe that every field has a claim |
| Numbers | `Numbers` | Indices, table entries and addresses that are aligned and apart |
| Code | `Code` | Function bodies with their fields filled in |
| Data | `Data` | The same for data, as it is in memory when the module starts |
| Index spaces | `Spaces` | Imports, globals, tables, tags and the function table |
| Exports | `Exports` | |
| Startup | `Starting` | Constructors, wrapped commands, the start function and names of the linker's own |
| Limits | `Limited` | Size and limits of memory and the table, `dylink.0` |
| Custom sections | `Customs` | Those of the inputs, without debug information |
| Encoding | `Encoded` | The file is an encoding of the module |
| Validity | `Sane` | [What the other stages leave open](#validity): the tables of the module, constant expressions and functions of a linker's own |

`join` proves the claim for a linker with four steps (`Pipeline`: `select`, `mark`, `place`, `write`) from what each step owes
(`Pipeline.Correct`). `Meanings` says what the linker's records stand for, and whoever proves a stage about Bald fills it in. `own_correct` shows that all
assumptions of `join` can hold at once, for steps made up from the Lean linker. That says nothing about Bald's.

### Validity

Most of it is proved in Lean for every linker. `tidy_valid` says that a module which meets the other stages and is `Tidy` is valid. `Tidy` has the typing rules of
[`Valid`](link-wasm.md#checking-validity), but it asks nothing of functions that the stages explain (`Explained`):

| Function | Why it is valid |
| --- | --- |
| Kept from a file | It was valid there. `Code` says that its body is the same with other numbers, and `body_moved` that an engine reads it so. `Numbers`, `Spaces` and `Code` say that each number stands for something of the same type (`kept_renumbers`), and `Typed.moved` that this is enough |
| A trap, or a call that passes on its arguments | Its code is known (`explained_valid`) |
| `__wasm_call_ctors`, wrapped commands | `Starting` gives their code, and they call functions with the types that the files say |

So a proof about Bald never looks at the types of the code that it links. For a kept function it shows `Agrees` instead: the files agree on the types of the globals and
tables that the function uses, and memory has the width that they expect. Bald refuses files that don't.

The rest does not follow from the other stages, and has to be shown. Smallest example: a right module with one more function that nothing uses, whose
code is `drop`. No stage says anything about it. The others leave open:

| Rule | What the other stages say |
| --- | --- |
| Types | Nothing about types that no kept function has |
| Imports, tables, memories, tags | The items that kept things use, and the size and limit of memory |
| Globals | The number that a kept one starts with, not whether an `i32.const` or `i64.const` gives it |
| Exports | What each stands for, but nothing of the parts of wasm-ld's start-up code that `--export-all` shows, nor that names differ |
| Start function | What it does, not its type |
| Elements, data | Where they go, but not the type of the elements |
| Names | Nothing about UTF-8. Symbol names in an object needn't be valid. Bald refuses those, and wasm-ld copies them |

`WasmLinkClaimMain` also asks whether the stages explain each function that it finds a place for (`Link.explains`, which `explains_sound` proves right). They do in every module of all three linkers
that the tests make.

### Bald's records

[WasmLinkBald](../verification/WasmLinkBald.lean) says how Bald's records are read in the words of the claim. It has two kinds of record in plain types, so that a proof
of one step needs nothing of another but what these say:

- `Selected` is what selection decides: the place of each file in Bald's list of objects, what each symbol there stands for, and the symbol that
  it resolves to. `Selected.Fits` says that this is the claim's `Link`. Selection owes it (stream 131, with the reader of stream 139). Liveness, numbers and fields use it.
- `Assigned` is what layout gives out: the numbers of functions, globals, tables, tags, data, strings, imports, table entries and names of the linker's own, and
  Bald's `value` for a symbol. `Assigned.Fits` says that these are the claim's `Image`. Layout owes it (stream 138). The writers use it.

Functions and globals go by object and a count without imports, since Bald adds imports to an object when a COMDAT group loses. `bald` makes the
`Meanings` of `join` from the two, given how each Rust type is read as them.

`Selected.Fits` also has `Link.beyond = none`, as the claim is only about such links. So a call that means a function of a file finds the type that it
asks for (`Link.callee_file`), and no proof has to follow the trapping functions that Bald makes for mismatched types.

Bald's resolutions, function numbers, addresses, symbol values and table entries were compared with this on 2026-12-29, with a build of Bald that prints them. All 80 modules of the
corpus fit, as do 11 links made for it: a library, a PIE, shared memory, `--export-all`, `--no-gc-sections`, section bounds, merged strings and `--wrap`. What isn't defined
because its section has nothing live, and under `--wrap` the extra symbols that Bald adds, are the reasons for the choices in `rest` and `chosen`.

### Bald's functions

The driver is `link_impl` in [link.rs](../crates/bald-wasm-frontend/src/link.rs). It calls one function for each step.

| Stage | Functions of Bald | Theorems |
| --- | --- | --- |
| Arguments | `bald_wasm_args::parse_link` | [Option histories, limits, output kinds, entry point](aeneas.md#webassembly-runtime-options-and-backend-readers). None says that the result is that of `Settings.parse` |
| Reading | `bald_wasm_load::load::run`, `bald_wasm_parse`, `bald_wasm_archive` | [Symbols and relocations of an object](link-wasm.md#what-is-proved-about-balds-parser), numbers and [custom sections](../verification/aeneas/WasmCustom.lean) |
| Selection | `archive_resolve::run`, which runs [`rounds`](../crates/bald-wasm-archive-rounds/src/lib.rs) and calls [`load_order::order`](../crates/bald-wasm-load-order/src/load_order.rs) and `select::definitions` | **[The order of the files](#the-order-of-the-files)** and **[the winner of each name](#the-definition-of-each-name)**. [Names under `--wrap`](../verification/aeneas/WrapHistory.lean) |
| Liveness | `bald_wasm_gc_roots::prepare`, `bald_wasm_gc_walk::walk` | **[The ordered walk](#what-stays)**. [The bitmaps of marks](../verification/aeneas/MarkEnd.lean) |
| Numbers | `bald_wasm_imports::imports::run`, `bald_wasm_memory_layout::layout`, `bald_wasm_memory_values::assign`, `bald_wasm_image_layout::layout::prepare` | [Functions](#which-numbers-functions-have), [imports](#which-numbers-imports-have), [table entries, globals and tags](#table-entries-and-the-modules-own-globals-and-tags), [tables](#which-numbers-tables-have), [data](#where-bald-places-data), [order of segments](../verification/aeneas/WasmDataGroups.lean), [stack and heap](../verification/aeneas/WasmPlace.lean), [merged types](../verification/aeneas/WasmTypeMerge.lean) |
| Code, Data | `bald_wasm_patch::Patcher` fills in the fields. `bald_wasm_image_code::emit` places bodies. `bald_wasm_image_data::join` and `bald_wasm_segments` place data | **[Both stages, given the numbers](#balds-functions)**. [Each relocation type](link-wasm-reloc.md#what-is-proved-about-bald): formula, range and bytes. [Compressed fields](../verification/aeneas/WasmShortenFill.lean) |
| Index spaces, Exports, Limits | `bald_wasm_image_prefix`, `bald_wasm_image_sections`, `bald_wasm_index_sections` | [Each section from its rows](aeneas.md#crates-against-the-reference-linkers). [Exports are those of the claim](../verification/aeneas/WasmExportClaim.lean), if Bald's tables mean what they should, and [the linker's globals](../verification/aeneas/WasmGlobalMade.lean) hold what the claim asks of their names, given the numbers of layout. [Limits of memory](../verification/aeneas/LimitClaim.lean) are those of the claim. [Imports, tables and tags](../verification/aeneas/WasmImportSpaces.lean) and [table entries](../verification/aeneas/WasmTableEntries.lean) have the numbers of their places in Bald's lists. Not that these lists are what the claim wants |
| Startup | `bald_wasm_linker_code`, `bald_wasm_runtime`, `bald_wasm_image` | [Which constructors run](../verification/aeneas/WasmReachRuns.lean), [and in what order](../verification/aeneas/WasmLinkerOrder.lean), [the code that calls them, and that of wrapped commands](../verification/aeneas/WasmLinkerBodies.lean), [the code that fills shared memory and sets up threads](../verification/aeneas/WasmRuntimeCode.lean), [the relocator](../verification/aeneas/WasmRuntimeLoad.lean), what [these](../verification/WasmLinkPrepareBoot.lean) [do](../verification/WasmLinkPrepareLoad.lean), and [that they are valid](../verification/aeneas/WasmRuntimeValid.lean) |
| Custom sections | `bald_wasm_customs`, `Patcher::custom_fields` in `bald_wasm_patch`, `bald_wasm_finish::finish::finish` | [One section for each name, with each file's part at its place](../verification/aeneas/WasmCustomGather.lean), and [what its fields hold](#balds-functions) |
| Encoding | `bald_wasm_finish::finish::finish`, `bald_wasm_room::reserve` | [Section frames](../verification/aeneas/WasmBytes.lean). [Room for edits](../verification/aeneas/RoomReserve.lean) keeps the module and `Located` |

**Fields of code and data.** [WasmLinkRecords](../verification/WasmLinkRecords.lean) cuts these two stages again, so that the numbers and their use can be proved apart:

- `Records` has the tables that `Patcher` reads, in plain Lean types: who a symbol resolves to, and its index, address, table entry or GOT global.
- `Records.field` is the number that `Patcher::value` makes of them for one relocation, or nothing if Bald refuses the link.
- `Records.Fits` says what each table has to mean for a `Link` and an `Image`. That is for selection and numbers to prove. Each condition is about
  one table and mentions no relocation type. They are only about what fields of kept things use, since Bald's tables have no numbers for the rest.
  With a dump of the patcher's tables (not in the repository), all conditions held on 2026-12-29 for 654 links that `wasm_link_claim.py`,
  `wasm_link_basic.py`, `wasm_link_exceptions.py`, `wasm_link_shared.py` and `wasm_link_meaning.py` make: static, shared and movable, with
  threads and 64-bit memory. The first version of `Fits` failed this test, as it also asked about unused symbols.
- `Records.Reads.fits` in [WasmLinkFieldsBald](../verification/WasmLinkFieldsBald.lean) proves `Records.Fits` from `Selected.Fits` and `Assigned.Fits`: what a reference means
  and which number it has, for data, functions, tables and tags. `Records.Reads` says how the patcher's tables are those shared ones. `Owed` has
  the rest. Numbers (stream 138) owe `call`, `got`, `slot`, `stub` and `dynamic`: imports that calls go through, GOT globals and table entries.
  `outside` is part of that: data that a loader supplies has no number, or is undefined and in `dynamic_got`.
  They also owe types, functions that trap, the linker's own functions and globals, and that a segment of strings starts where its first string does.
  Validity (stream 134) owes that numbers are below 2^32. Startup owes `stores`, [which `stores_hold` proves](#addresses-that-start-up-code-stores).
- `value_ok` in [WasmPatchValue](../verification/aeneas/WasmPatchValue.lean) proves that `Patcher::value` returns `Records.field` for every relocation, or an
  error where that is nothing. `body_ok` and `data_ok` in [WasmPatchContents](../verification/aeneas/WasmPatchContents.lean) prove that `in_place` and
  `patch_data` make the contents that the claim wants, if the tables fit.
- `Records.Fits.contents` proves the rest: if the tables fit, a body or segment with these numbers written over its fields has the contents that `Code` and `Data` want.

**Fields of custom sections.** A custom section can mention what is not in the module. [WasmLinkMentions](../verification/WasmLinkMentions.lean) treats its fields in the same way:

- `Mentions` has the tables that only these sections need. `Records.mention` is the number for one field, and `Records.Tells` says what each table has to mean.
- `patch_ok` in [WasmPatchMention](../verification/aeneas/WasmPatchMention.lean) proves that a section that `CustomSections::patch` filled in is `Joined`, which is what stage
  `Customs` asks of it. It assumes that the number that the claim asks for fits the field, as the Lean linker checks. Debug information is left out, as in the claim.
- With a dump of the tables, all conditions of `Tells` held on 2026-12-29 for the 36 links with such fields that `wasm_link_claim.py` makes. Some have debug
  information under other names. Without garbage collection, the checker finds no variable that only these fields name, so those links are not among them.

**Where bodies go.** `code_placed` in [WasmCodePlaced](../verification/aeneas/WasmCodePlaced.lean) proves stage `Code` for each function, given its number:

- `emit_ok` in [WasmBodySection](../verification/aeneas/WasmBodySection.lean): `bald_wasm_image_code::emit` appends one code section with the shortest size.
  It has the linker's own bodies and those of the inputs, each where layout planned it. Several threads write what one would (`share_ok`).
- `contents_read`: this section reads as all bodies in order. So function `j` of the inputs has the number after the imports, the linker's first
  bodies and the functions before it, and after the traps if it comes behind them (`Known`). On 2026-12-29 that held for 614 links with functions of the same test scripts.
- `Linked` says that the patcher that `emit` calls is the one of the other proof. Each translation has its own copy of the types.

Three kinds of body are left out: those that name data or element segments, whose length may change, those with room for later edits, and `--compress-relocations`.
For the last, `rewrite_ok` in [WasmShortenAll](../verification/aeneas/WasmShortenAll.lean) proves that `bald_wasm_compress::compress::rewrite` returns the body that the Lean
linker writes with short numbers, and `Records.Fits.contents_short` in [WasmLinkShort](../verification/WasmLinkShort.lean) that this body is what the claim asks for.
`finished_stage` in [WasmCodeShort](../verification/aeneas/WasmCodeShort.lean) proves stage `Code` from such bodies. The loop between them is not proved yet.

**An example.** [WasmLinkSmall](../verification/WasmLinkSmall.lean) is a program of one file, with a function, a variable and a string: the `Link`, the module and
the numbers of its things, with a proof of `Records.Fits`. [WasmPatchExample](../verification/aeneas/WasmPatchExample.lean) has the same program as Bald's
`Patcher` and proves `Laid`. `patch_data` and `write` run on it, and so do `join` and `emit` in [WasmDataExample](../verification/aeneas/WasmDataExample.lean) and
[WasmCodeExample](../verification/aeneas/WasmCodeExample.lean). So both stages are proved for this program, from all that they assume (below). Use it for other
theorems about whole links too.

**Both stages for a whole link.** `code_stage` in [WasmCodeStage](../verification/aeneas/WasmCodeStage.lean) proves `Code`, and `data_stage` in
[WasmDataStage](../verification/aeneas/WasmDataStage.lean) proves `Data`. These are their assumptions about the other stages and the files:

| Assumption | What it says | Who owes it |
| --- | --- | --- |
| `Filling` ([WasmLinkFilled](../verification/WasmLinkFilled.lean)) | `Keeps` and `Numbers` hold, the files are `Fillable`, each field that the patcher finds a number for has a claim, and `Bounded` | Liveness, numbers, reading; the claims are open (below) |
| `Files` ([WasmPatchFiles](../verification/aeneas/WasmPatchFiles.lean)), `Copies` | Bald's objects have the bodies and segments of the files, with their relocations. `files_said` gives `Files` for objects that [say what their files say](link-wasm.md#what-is-proved-about-balds-parser) | Reading. That the whole parser returns such objects waits for the Aeneas fork |
| `Laid` | The patcher's tables mean what `Records.Fits` says | Selection and numbers (`Records.Reads.fits`) |
| `Listed`, `Typed` | A function's number is its place in `emit`'s list. The file has the function and its type, and so does the module | `listed_of` in [WasmCodeListed](../verification/aeneas/WasmCodeListed.lean) gives `Listed` from `places_ok` in [WasmFunctionRows](../verification/aeneas/WasmFunctionRows.lean), if `emit` gets the list that layout numbered. Sections owe `Typed` |
| `Found` | `join` looks up the addresses of the claim, and has each kept segment, or the pool with its string | `found_ok` in [WasmDataFound](../verification/aeneas/WasmDataFound.lean), from what `join_ok` says of the lists and from `Holding`: `join` gets layout's table of addresses and list of segments, only strings go to a pool and have no fields, and the pool has them where their numbers say. For pools, `merge_ok` and `address_ok` have that about the crate of strings |
| `Roomy` | Data lies inside memory, and a movable module's memory has the alignment of its segments | `roomy` in [WasmNumbers](../verification/aeneas/WasmNumbers.lean), from the numbers and three facts about the module that nobody has proved yet: it is movable exactly if the options say so, its memory (or the size in `dylink.0`) reaches the end of all data, and `dylink::alignment` returns no less than the alignment of any segment |

- `Fillable`: the number in a field takes up all of its bytes, and a record for a table entry has no addend. On 2026-12-30 that held for all 27,138 fields of code and data
  in 2,039 object files of the Rust standard library and wasi-libc. `object_fillable` in [WasmLinkFillable](../verification/WasmLinkFillable.lean) proves the part about addends, so only the numbers are left. Bald refuses other files, except that it
  doesn't look whether an index is below 2^32. That stays a premise: such a file is malformed, but wasm-ld and Bald link it, and overwrite the whole field.
- `Bounded`: a movable module leaves `__start_foo` to the loader only if it has nothing of section `foo`. `Keeps` can't say this, since it doesn't know the numbers.
- `Keeps.found`: what a field leads to has a number. `Keeps` speaks of the field's claim under some numbers. `claim_twice` shows that it is about the same thing under all,
  but for such bounds.

**Which fields have a claim.** `Contents` asks for one for each field, and `Read.claims` assumes it. `Link.claim_exists` in
[WasmLinkClaimed](../verification/WasmLinkClaimed.lean) proves it from `Link.Allows`: conditions on the symbol that a field names, one for each way to have no claim.
`Link.claimed` in [WasmLinkAllowed](../verification/WasmLinkAllowed.lean) proves it for all fields of a link, from the files and `Answers`, which has the conditions that are left.
Bald refuses links that don't meet them, or the claim leaves them out:

| Conditions of `Allows` | Where they come from | Proof |
| --- | --- | --- |
| `symbol`, `takes`, `typed` | Reading: a relocation names a symbol of a kind that fits its type, and functions have types that name no others by number (`Expressible`) | `Link.claimed` |
| `untrapped`, `global` | Files that agree on types (`Link.beyond`), and on those of the linker's own functions | `Link.claimed` |
| `tagged` | Tags with the same type | Open |
| `means`, `there` | `imports::run` refuses undefined names | Open |
| `stored` | `unknown_addresses` and `words_in_code` in [`bald-wasm-asks`](../crates/bald-wasm-asks/src/lib.rs) | [`stored_ok`](../verification/aeneas/WasmAsksAnswers.lean), but for words in code of a module with a fixed place, which `Patcher::value` refuses |
| `reaches`, `fixed` for data | `Patcher::value` refuses offsets to what a loader supplies, and in a movable module to fixed addresses | `Records.Fits.offset` in [WasmLinkAllowed](../verification/WasmLinkAllowed.lean) |
| The same for table entries (`Answers.entry`) | `unknown_addresses` | [`reaches_ok`](../verification/aeneas/WasmAsksAnswers.lean). **Open:** that a movable module names no missing function so |
| `reaches` for pointers from their own place (`Answers.own`) | `from_loader` in movable modules and `Link.stretched` in others | [`loaded_ok`](../verification/aeneas/WasmAsksFound.lean) |
| `reaches` for thread-locals (`Answers.thread`) | `Patcher::value` refuses other variables. **Open:** names of the linker's own | `value_ok` |
| `place` | `Patcher::value` needs the place of such a field, except for a missing symbol | `Records.Fits.offset`. That compilers write no such field in code is a premise about the files |
| `thread`, and `fixed` for missing data | `Patcher::value` refuses such fields | `Records.Fits.null` |

What the three functions of `bald-wasm-asks` get from their caller, which symbols are imported (`Tells`) and what may be preempted, is not proved. Nor are the steps from
`loaded_ok` to `Answers.own`, and from `value_ok` to `Answers.thread`. All 4,352 types in the object files above are `Expressible`. [`wasm_link_fields.py`](../verification/wasm_link_fields.py) checks the whole on links with one field each.

**Where data goes.** `data_placed` in [WasmDataPlaced](../verification/aeneas/WasmDataPlaced.lean) proves stage `Data` for each segment, given its address:

- `join_ok` in [WasmSegmentGather](../verification/aeneas/WasmSegmentGather.lean): `bald_wasm_image_data::join` patches each kept segment once, and adds common symbols and
  pools of strings. Segments whose strings are in a pool are left out. The output segments then have each byte at its address and zeros between them. They are in order and don't overlap
  (`finish_ok` in [WasmSegmentJoin](../verification/aeneas/WasmSegmentJoin.lean)).
- `emit_ok` and `emit_movable_ok` ([WasmSegmentWrite](../verification/aeneas/WasmSegmentWrite.lean), [WasmSegmentMove](../verification/aeneas/WasmSegmentMove.lean)): the
  data section that Bald appends. It reads as these segments (`pieces_read`, `moved_read`).
- `static_memory` and `movable_memory`: so memory has these bytes when the module starts, if what the start function clears is zero (`Clears`).

- For strings, [WasmStringPlaced](../verification/aeneas/WasmStringPlaced.lean): in a pool, a string has the pool's address and its own place there (`pooled_placed`). In
  a segment that no pool has, it is where the input has it (`alone_placed`). `pooled_placed` needs that the pool holds the string at that place (`Holds`).
  `holds_row` gets this from the rows that `merge` returns, with [WasmLinkStrings](../verification/WasmLinkStrings.lean) for the claim's side.
- [MergeStringAll](../verification/aeneas/MergeStringAll.lean): `bald_wasm_strings::merge` finds every string of every segment and returns a place where the merged
  bytes hold it, on any schedule (`merge_ok`). [MergeStringPools](../verification/aeneas/MergeStringPools.lean): each segment is in the pool of its group (`pools_ok`) and starts inside it (`start_ok`), and an offset
  in a string leads to the same place of that string in the pool (`address_ok`). That offset may be the string's zero.
- [EndShareTable](../verification/aeneas/EndShareTable.lean): `bald_string_tail::lay_out` puts each name with a zero after it where it says (`lay_out_ok`). Names may share
  their ends. That the result is as short as it could be is not proved.

These proofs about strings assume:

- `LaysOut` in `merge_ok` is what `lay_out_wide` and `lay_out_only` prove for a 64-bit host. Each translation has its own copy of the types.
- Each segment is in one group, once.
- `Honest`: the workers of `lay_out` leave in the table what they wrote there. `UninitVec` is unsafe Rust, which Aeneas doesn't translate.

They assume that layout gives segments disjoint addresses. An empty segment may share the address of the next one, but has to come first. Otherwise joining the two would drop the
bytes of the other.

Tried with the Aeneas pin 189389ad97 on 2026-12-29:

- **Translate as they are:** `bald_wasm_resolution::link::resolve` and `same_function_type`.
- **Translates after a rewrite,** which also saved 6 to 12% of its instructions: `load_order::order`. Aeneas reports an internal error for a loop that calls a `&mut self`
  method without a result, if the structure holds borrows. It accepts the same loop if the method returns a value. Code after a branch is copied into each arm,
  so a long method is easier to prove as several short ones.
  `Patcher::value` and `patch_data` needed [smaller functions](aeneas.md#rust-that-aeneas-rejects), and links got faster.
- **Translate after a rewrite:** `select_comdats`. A loop that calls a method of a whole `Object`, or a function that changes some of its fields first, gives "Unreachable", or a
  translation with an argument for each of its 50 fields. Loops over the fields that change translate well.
- **Don't translate:** `select_definitions` (needs the body of `Lto`) and `segments::layout` ("Can't find abstraction").
- **Not known:** the entry points of the other steps. Their crates take minutes and gigabytes to extract, so start with the functions inside.

### What stays

`Keeps` follows from what the garbage collector marks. This has three layers. The first two are plain Lean. Only the last one reads Rust:

- [WasmLinkKept](../verification/WasmLinkKept.lean): `Marks` has the functions, globals, tables, tags and segments of files that are marked. `Marks.kept` adds what a field or an
  export asks for besides, such as imports and table entries. If the marks are closed (`Marks.Closed`), the stage holds (`Closed.keeps`). `Closed` mentions
  no type of relocation, only the definition of each symbol. A call with the wrong type uses nothing, as it traps.
- [WasmLinkWalked](../verification/WasmLinkWalked.lean): from Bald's rows of objects and symbols to `Marks`, on the records that all stages share (`Selected`). If each
  marked symbol has its definition marked, and marked functions and segments have what they name marked (`Walked.Reached`), then the marks are closed (`Reached.closed`).
  `Walked.Roots` says which symbols the exports need.
- [WasmReachWalk](../verification/aeneas/WasmReachWalk.lean): the ordered walk ([`reach`](../crates/bald-wasm-gc-walk/src/reach.rs)). If it returns without an error,
  the queue is empty and the marks are closed (`Inv`). All that was queued is marked. Each promoted archive member has its constructors, retained segments and local `used`
  symbols marked (`Rooted`). A member that waits has no live definition. Only files that were there from the start or have a live definition get anything marked (`Home`). `walk_exact` in [WasmReachMembers](../verification/aeneas/WasmReachMembers.lean) says all of
  this from the state before the walk.

`walk_exact` assumes three things: that an object's definitions are numbered after its imports (`Numbered`), which `numbered_said` gives,
that `resolve` always gives the same answer for a symbol, and that what is marked before the walk has its references queued.

`reached_exact` in [WasmReachRecords](../verification/aeneas/WasmReachRecords.lean) joins the last two layers: `Inv` gives `Walked.Reached` for Bald's objects and marks,
read as `Selected` and `Walked`. It assumes that each kept function and segment has the relocations of its file (`Reads`), which `reads_said` in [WasmReachSaid](../verification/aeneas/WasmReachSaid.lean) gives.

**From the options on.** `walk` first queues its roots, in two functions of [`roots`](../crates/bald-wasm-gc-walk/src/roots.rs). Between and after them it only queues more,
for names of exports. `begin_exact` in [WasmReachBegin](../verification/aeneas/WasmReachBegin.lean) joins them with the walk:

- `symbols` queues the definitions that flags, `--export-all` and `--export-dynamic` ask for (`root_exact`). `flagged_exact` in
  [WasmReachFlagged](../verification/aeneas/WasmReachFlagged.lean) says this as `Walked.Roots.flagged`. It takes from the reader that Bald's symbols are those of
  the files (`Mirrors`; `mirrors_said` gives it if what the files keep is active and not dropped), and from selection what happens to the names of chosen definitions (`Owns`).
- `files` queues what each file keeps (`files_exact`), and without `--gc-sections` marks all that no COMDAT group drops. An archive member waits under
  `--gc-sections`. So in the end, each file has its roots, or it is a member without a live definition (`Standing`).
  A file with anything marked is not such a member, so its constructors run (`runs_exact`).
  `walk` leaves out only archive members that it didn't promote, and those with something marked and no promotion have no constructors.

With these as checks at run time, the tests of `wasm_links` passed on 2026-12-29 (3,344 walks, 138 with `--wrap`). `Owns.free` failed only in tests with files that disagree on the type of
a function. The claim isn't about those links.

The names in `--entry`, `--export` and `--export-if-defined` come before that, in `gc_roots::prepare`. [`export_names`](../crates/bald-wasm-gc-roots/src/names.rs) queues
exactly the definitions that they lead to (`names_exact` in [WasmNames](../verification/aeneas/WasmNames.lean)). With `begin_exact`, these are marked (`asked_exact`).

If a link has `__start_` or `__stop_` symbols of sections without a live segment, `walk` makes them undefined and calls itself. The last call is the one
that returns, and the theorems are about any call. The queue that it starts with loses only such symbols.

**In parallel.** Links with 16,384 symbols and several threads take another walk. Its workers are the functions of [`worker`](../crates/bald-wasm-reachability/src/worker.rs),
which see the shared marks through a trait. `Contract` in [WasmShareWorker](../verification/aeneas/WasmShareWorker.lean) is what they rely on: marks stay, and one
call is the first to make each. Marks of other workers can appear between any two steps.

- `work_exact`: a worker that ends without a failure has settled its batch, and all that it was the first to mark, or gave it to another job.
- `jobs_exact` in [WasmShareJoin](../verification/aeneas/WasmShareJoin.lean): so if every job ends without a failure, the marks have the invariant of the ordered
  walk with an empty queue. The ordered walk then goes on from there.

This takes from [`reachability::mark`](../crates/bald-wasm-reachability/src/reachability.rs) that it starts a job for each batch, waits for all of them, and
drops the marks if one failed. From Rust's atomics, it takes the contract. [Aeneas can't translate `scope`](aeneas.md#parallel-code).

The walk doesn't check that a reference has a meaning, and `Keeps` doesn't ask for it. `Code` and `Data` owe that: every field of kept code and data has a claim
(`Link.Contents`). **Still open, for stream 135:** the proof of these stages assumes it (`Read.claims` in [WasmPatchContents](../verification/aeneas/WasmPatchContents.lean)). Bald reports undefined names after the walk, and
relocations that can't be done when it writes the field.

`--entry` and `--export` can ask for a name that no symbol has. If it is the linker's own, nothing has to be marked for it (`Marks.exports_made`). Bald refuses any other, as wasm-ld
does, also if a function has it as its `export_name`. `names_granted` in [WasmNames](../verification/aeneas/WasmNames.lean) says for which names a link can go on:

- The linker makes them (`quiet`), or they have a definition.
- A shared library has them.
- `--export` asks, not `--entry`, and they have only weak references or options ignore missing exports.

`Link.granted` gets `Walked.Roots.granted` from that. If only a shared library has a name that `--export` or `--entry` asks for, the claim wants no export (`Link.lent`):
wasm-ld 23 and Bald then write none, though wasm-ld 18 refuses the link. What stays assumed is what the methods of `Exporting` say (`Holds`), and that the caller stops if it has errors.

### The order of the files

`load_order::order` finds the order in which wasm-ld begins and ends reading files, and which archive members it loads. For links without LTO, `order_right`
in [WasmReplayMeaning](../verification/aeneas/WasmReplayMeaning.lean) proves that this is the Lean linker's order: if `order` returns and asks for no
more members, its lists begin with the files that `Loading.walk` reads for the same inputs, in the same order. Objects that neither reads come last.
Each object is in each list once (`order_layout`).
The proof has two layers:

- [WasmReplay](../verification/aeneas/WasmReplay.lean) says what the Rust does as a short procedure on plain lists (`order_exact`): `View.next` for a symbol,
  `Offers` for an archive member and `Follows` for all inputs.
- `WasmReplayMeaning` matches each step of that procedure with steps of the Lean linker (`Sim`, `At.next`, `same_order`).

The theorem assumes:

- The Lean linker's selection is the walk of the proof (`Links`). `resolved` in [WasmResolved](../verification/aeneas/WasmResolved.lean) proves this for each link that `resolveIn` returns, given `Chosen`, without
  `--wrap`, shared libraries and stub libraries. `resolves` shows that it returns [a small link](../verification/aeneas/WasmSmallResolved.lean).
- What the caller passes describes the files (`Setting.Good`, `Lists`, `Placed`). That is for the proof about [all rounds](#the-definition-of-each-name). Names that no file mentions and
  members that define nothing may be missing.
- Each name has one signature, and nothing asks for a trace (`Native`).
- **Files agree about COMDAT groups that they share** (`Agree`): a group has the same names in each file, equally strong.
- The Lean linker's walk succeeds, with later strong definitions allowed. The roots have the same order.

On 2026-12-29 all of this held, and so did the conclusion, for each of the 47 links of the corpus that call `order`: C++ with up to 1,948 definitions in groups, Rust with up to 1,241
archive members. A scratch copy of Bald wrote down the arguments and results, and a Lean program compared them with the files. None of these links has a shared library.

Without `Agree`, a copy that wasm-ld drops can leave a name undefined that the replay takes for defined. For example, `a.o` has the group `G` with `f`, the first archive
member has `G` with `f` and `g`, and the second has `g`. If `a.o` needs `f` and `g` and comes first, wasm-ld loads both members. Compilers don't write such files.
`agree` in [groups.rs](../crates/bald-wasm-replay-variants/src/groups.rs) looks for them after the last round. If it finds one, the replay is told which groups there
are (`Input::groups`) and follows wasm-ld in that, too:

- A file gets the groups that no other has when reading it begins. A definition in a group that another file has only refers to its name.
- wasm-ld asks a member that was needed at once only once. If the member had to drop its definition, a later member can supply the name (`Known.late` in the Lean linker).

No proof covers this part: `Native` asks for `groups = none`, and that `agree` finds every such link isn't proved. `disagreeing` in
[wasm_link_claim.py](../verification/wasm_link_claim.py) compares wasm-ld, Bald and the Lean linker on random links of this kind. They agree on all of 1,500, with one exception on
purpose: if a weak definition is dropped and nothing else defines the name, wasm-ld says nothing and writes a module in which each call traps. Bald and the Lean linker refuse the
link. That is so for the example if the archive comes before `a.o`. Links with bitcode still use the replay without groups.

### The definition of each name

Bald fills a table of definitions file by file in the order in which wasm-ld finished them (`record_definition`). A stronger definition replaces a weaker one. Of two weak ones
the first stays. That is wrong if a member that ended earlier was loaded in the middle of the file whose definition wasm-ld met first. The replay notes these names, and
`keep_first_definitions` gives them back to that file. These functions are in [winner.rs](../crates/bald-wasm-resolution/src/winner.rs).

- `definitions_right` in [WasmWins](../verification/aeneas/WasmWins.lean): what `order` returns says which definition the Lean linker chose. All other definitions of the name
  are weak. If the chosen one is weak too, the replay noted its file, or that file ended before all others that define the name. This has the premises of `order_right`.
- `winner_right` in [WasmWinner](../verification/aeneas/WasmWinner.lean): if that holds (`Wins`), then the two functions of Bald end with this definition. It needs a map from names to
  definitions that works (`Lookup`), no definitions from bitcode (`Native`), and files that agree on the kind and type of the name.

Definitions that a COMDAT group takes away count for neither. In Bald, `select_comdats` in [comdat.rs](../crates/bald-wasm-resolution/src/comdat.rs) says which these are.
`groups_right` in [WasmGroups](../verification/aeneas/WasmGroups.lean) proves that an object loses a member of a group exactly if an earlier object of the link has the group, as
`Link.keeps` says. It is about functions, data, globals and tags, not custom sections, and about files that have each group once and each member in one group (`Tidy`). LLVM
refuses files with a member in two groups. Bald reads them.

After `order`, Bald brings its records into the order of wasm-ld. These functions are in [comdat.rs](../crates/bald-wasm-resolution/src/comdat.rs) and
[reorder.rs](../crates/bald-wasm-resolution/src/reorder.rs):

- `reselect_comdats` gives the groups out again in the order in which wasm-ld begins to read the files. `regroups_right` proves of it what `groups_right` says of the first
  time. Bald marks the members only of objects whose groups changed.
- `permute` puts the objects in the new order in place, and `positions` says where each one is (`permute_exact` and `positions_exact` in
  [WasmPermute](../verification/aeneas/WasmPermute.lean)).
- `replay_definitions` updates the table. Usually it only moves the definitions with their objects. `follows` in [WasmReorder](../verification/aeneas/WasmReorder.lean) proves that
  this gives the table that `record_definition` would have made in the new order, if no name has two definitions that count. Otherwise Bald does record them again.
- `first_definitions` finds the symbols of the definitions that the replay noted: all of them and no others (`firsts_right` in
  [WasmFirsts](../verification/aeneas/WasmFirsts.lean)).

So `follows` gives `winner_right` its table, and `firsts_right` its notes.

[WasmChosen](../verification/aeneas/WasmChosen.lean) joins all of this. If a file defines a name, Bald's table ends with the definition that the Lean linker chose
(`chosen_right`). If none does, the table has nothing for the name (`nobody_right`). `resolve`, which every later step calls, takes a local symbol to itself and any other
to what the table has for its name (`resolve_exact`). The premises are left for others to prove:

- `Stands`, `Owned` and `Read`: an object says what its file says, with the same symbols, flags and groups, and marks no part as a member of a group yet. Bald may also mark a variable
  as thread-local where its segment is (`SameFlags`), and gives the symbols of sections no name. `stands_said`, `read_said` and `held_said` in
  [WasmChosenSaid](../verification/aeneas/WasmChosenSaid.lean) prove this for an object that [says what its file says](link-wasm.md#what-is-proved-about-balds-parser) (`Says`), given the two premises about files below and
  that code generation has rejected none of its groups. That the parser returns such objects is left.
- `Rows`: the rows that Bald recorded for a file are its global definitions. `record` in [rows.rs](../crates/bald-wasm-resolution/src/rows.rs) makes one row for each symbol
  that other files see, in their order (`rows_exact` in [WasmRows](../verification/aeneas/WasmRows.lean)), and from that follows `Rows` (`rows_right`).
  They are also the rows that `order_right` asks for (`Setting.Good.rows`, proved by `shows_right`): `select_comdats` marks exactly the members of groups (`grouped_right`), and `Object.grouped` reads
  that off (`grouped_is`).
- Definitions of one name have one kind and type, as in every link that the claim is about.
- No library offers the name, for `nobody_right`.

**Active objects.** Bald loads members ahead of the replay, some of which wasm-ld doesn't extract. `order` lists them in `unreached`, and `activate` drops them.
Without bitcode and stub libraries (`Input::complete`), these are the members whose objects the replay did not reach. Then an object is active exactly if the Lean
linker read its file (`active_right`). Objects of the command line are always read (`Follows.eager`). For other links the search in `unreached` is not proved.

**Numbers of names.** The replay knows names by numbers. `Names` gives them out: a name keeps its number, and no other name gets it (`Interned` in
[WasmNamed](../verification/aeneas/WasmNamed.lean)). `met_exact` in [WasmMeet](../verification/aeneas/WasmMeet.lean) proves that a file's rows have the numbers of its symbols' names
and that the numbers of earlier files stay right. Bald stops if there are more names or symbols than 32 bits can number. The row of each native archive member has the numbers of the names that its symbol table
defines, in their order (`offers_exact` in [WasmOffers](../verification/aeneas/WasmOffers.lean)), as `Setting.Good.definitions` asks. The first member that offers a name is the one
that `IdMemberOrder.first_provider` gives (`first_exact` in [ProviderChoice](../verification/aeneas/ProviderChoice.lean)). For many members Bald first numbers their names with several
threads (`parallel_inputs`). That is not proved.

**Members and objects.** A loaded member gets the next object (`admit_exact` in [WasmAdmitted](../verification/aeneas/WasmAdmitted.lean)). So each object that the command doesn't
name belongs to one member, as `active_right` and `Setting.Good` ask.

**All rounds.** Members are loaded in rounds: Bald decides on COMDAT groups, records what is new, chooses a member and loads it, until the order of the inputs asks for no other.
[`rounds`](../crates/bald-wasm-archive-rounds/src/lib.rs) is that loop. It owns the [state](../crates/bald-wasm-archive-rounds/src/state.rs): the objects, which of them are active, the
object of each member, and the recorded symbols. What decides, reports and compiles bitcode is behind the trait `Steps`, which `archive_resolve` implements. Each step gets just the part of the state
that it can change, so Rust's types say what the others would have to be read for. `rounds_right` in [WasmSteps](../verification/aeneas/WasmSteps.lean) proves of all rounds, whichever members the steps choose:

- Each object is that of a file of the command or of one archive member, and has the symbols and groups of that file (`Kept`).
- The groups are decided on as in one go over the objects, in the order in which they came (`Kept.settled`).
- The symbols of all objects are recorded with the numbers of their names before `order` gets them. Then the replay has what `order_right` asks for (`Kept.replays`).
- While Bald keeps a table of definitions, it has the definitions of all recorded files in the order of the objects (`Kept.table_`), as `follows` asks. `replay_definitions` begins with that.

It holds from the state that `State::new` makes (`started`). If no archive or library is there, `direct` ends the first round before anything is recorded (`Ended`).

What it asks of the steps is `Native`, for links without bitcode: they load what the reader of objects makes of the member, only add to the names, leave the table of definitions alone, reject no group, and compile nothing.
`Native` is about the states of the steps that this link can have (`ours`), which each step has to keep: in a state with a rejected group, `reject` does more.
**None of this is proved yet.** To see it in the code, read [steps.rs](../crates/bald-wasm-archive-resolve/src/archive_resolve/steps.rs): `reject` and `generate` do nothing without bitcode,
and names are only ever added with `Names::intern`. The reader of archives owes that the names which it finds in a member are those that the file defines for others (`scanned`).

Two premises are about files, and hold for what compilers make: no file has two COMDAT groups of one name (`Tidy.names`), and Bald adds no symbol of its own to an object (`Read.size`). It adds one if a
file has several tables but no symbol for `__indirect_function_table`, which LLVM leaves out in some links with LTO and assembly. The Lean linker selects the
same files and definitions with this reference as without it, if no file defines the table (`links_so` in [WasmTabled](../verification/aeneas/WasmTabled.lean)). **Open:** that Bald's object stands for the file with the reference.
The reader also owes that a new object has no rejected groups (`Tidy.unrejected`). Only the choice of COMDAT groups for bitcode adds some.

**Arranging the objects.** [`arrange`](../crates/bald-wasm-archive-rounds/src/arrange.rs) takes the replayed order and leaves out the objects of unreached members, decides on the COMDAT groups again
if that can change one, and moves the objects and the table of definitions. `arrange_right` in [WasmArrange](../verification/aeneas/WasmArrange.lean) proves that this ends in `Arranged`, which `chosen_right` and
`nobody_right` begin with. It joins the state after the rounds, what `order_right` says of the order, and the theorems about each part. Last, `insert` writes into each object what the order says of its symbols, and changes nothing else
(`insert_exact`), so the objects stay arranged (`Arranged.apart`). **Not proved yet:**

- If the rounds end without a table of definitions, Bald looks for each definition once more (`select::definitions`). The theorems about [the winner](#the-definition-of-each-name) are not joined with that.
- `archive_resolve` skips the replay if nothing can depend on it (`order` in [steps.rs](../crates/bald-wasm-archive-resolve/src/archive_resolve/steps.rs)): no member is loaded, no shared library is there, and so on. That the order is then the one on the command line is not proved.

**An example.** [WasmSmallLink](../verification/aeneas/WasmSmallLink.lean) and [WasmSmallOrder](../verification/aeneas/WasmSmallOrder.lean) take one link through all of this: `main` calls `f`, which a member of an archive defines, and a second
object has a COMDAT group. Every hypothesis of the theorems above is proved for it, given only that Bald's functions return, and running them in Lean shows that they do (`#guard`). [WasmModel](../verification/aeneas/WasmModel.lean) has the
sets and maps for that. The example ends with `linked`: the call goes to the function of the member. In [WasmSmallRuns](../verification/aeneas/WasmSmallRuns.lean) Lean runs Bald's steps on it to their end, so this holds without an assumption (`small_linked`). `ordered` says that Bald's replay finds the link that the Lean linker selects.
Looking for it showed that two hypotheses were wrong: `Sets` held for no set, and `Native` was about all states of the steps.

**For the later stages.** `selected` in [WasmSelected](../verification/aeneas/WasmSelected.lean) reads Bald's objects, table of definitions and `resolve` as a `Selected`, and
`selected_right` proves what `Selected.Fits` says about files, for links without `--wrap`: which symbol stands for which, and what it is. The reader of objects owes that a symbol of
Bald's object stands for what it does in its file (`held`).

**Names of the linker's own.** For data that no file defines, `bald_wasm_gc_roots::prepare` adds an object with names of its own. [made.rs](../crates/bald-wasm-gc-roots/src/made.rs)
chooses them. [WasmMade](../verification/aeneas/WasmMade.lean) proves that the fixed names are those that the claim has for each kind of output (`defines_exact`, `called_right`), and
that names for bounds belong to sections of active objects that C code can name (`bounded_exact`, `identifier_exact`). So the claim lets the linker define all of them
(`fixed_made`, `bounds_right`), as `Fits.rest` asks. The reader owes that a data segment has the name that it has in its file.

**Next:** the two points under "Arranging the objects". That `prepare` adds just these names, so `Fits.rest` and `Fits.made`. And how the inputs come in their order (`Lists`, `Placed`), from `bald_wasm_load::load::run`.

Incremental links are not part of the claim. They need an argument of their own, as [for ELF](lean-linker-roadmap.md#stream-11-incremental-equivalence).

### Which numbers functions have

`FinalFunctions::number` numbers all functions but the wrappers of commands. `layout_ok` in
[WasmFunctionIds](../verification/aeneas/WasmFunctionIds.lean) says that these are places in one list,
`space` in [WasmFunctionSpace](../verification/aeneas/WasmFunctionSpace.lean), which has each function once:

1. imports,
2. what calls the constructors, and what sets up a thread,
3. functions of objects that adapt a signature,
4. what stands for missing functions,
5. what relocates data, fills memory and relocates globals, and the start function,
6. all other functions of objects, in the order in which layout has them.

It also says that the module has as many functions as that. `Before.number` is the number of an object's function as a formula.

Given, but not proved yet: the list of live functions has each once. How these numbers get to the symbols of objects, and the wrappers of
commands after the end, are also left.

### Which numbers imports have

`imports::run` numbers imported functions, globals and tags with `numbers::intern`, which finds the import with some key in a list or adds it at the end.
`intern_ok` in [WasmIntern](../verification/aeneas/WasmIntern.lean) says that the number is the place of an import with that key, that each key has one
number, and that no other import moves.

Imports can move later: a loader's globals go after the others (`got_order::reorder`), and functions and tags get the order of the symbol table. All three end in
`numbers::arrange`. `arrange_ok` in [WasmPlaces](../verification/aeneas/WasmPlaces.lean) says that each import is then at the place that the returned table gives, and `reorder_ok` that this holds for a loader's globals.

Imports of functions and tags are then written in one order. `merge_ok` in [WasmImportOrder](../verification/aeneas/WasmImportOrder.lean) says that it has each once, and those of
one kind by their numbers.

Given, but not proved yet: the orders by symbol table have each import once (they are sorted ranges), and `imports::run` changes the numbers of all symbols by the
returned table. It adds a few imports without `intern`: the bases of a movable module, and weak definitions of a shared library.

### Table entries, and the module's own globals and tags

[WasmSlots](../verification/aeneas/WasmSlots.lean) is about two functions of `bald_wasm_values`. `slots_ok` says that each function in the table has the entry at its
place, counted from the first one, and that `TableIndices::get` finds it. Other functions have none. `numbered_ok` says the same of `IndexedValues::numbered`, which gives
the module's own globals and tags the numbers after the imports and the linker's globals.

The list of functions with entries is made by `Entries::add` alone, and `add_ok` says that it has each function once. So a function has one address, also if it is
imported under two names, where wasm-ld gives each name an entry (see [PARITY](../crates/bald-wasm/PARITY.md)).

Code for a loader reads addresses from globals. `AddressGlobals::add` alone gives a symbol such a global, unless a loader supplies one. In
[WasmOwnAddresses](../verification/aeneas/WasmOwnAddresses.lean), `address_ok` says that the module's own follow each other from the first number on, and
`Homes.apart` that two symbols share one only if they are the same missing thing: undefined, with one kind, name and value. The writer makes one global for
each symbol in the list `own`, in its order (`addresses_exact` in [WasmGlobalsAddress](../verification/aeneas/WasmGlobalsAddress.lean)), so each number leads to its global.

Given, but not proved yet: each global and tag is in its list once.

### The numbers of symbols

All numbers of symbols go into one table, `SymbolValues`. [WasmSymbolMap](../verification/aeneas/WasmSymbolMap.lean) says that it is a map: `get` finds what was last stored for a symbol
(`get_ok`), and `insert` changes no other one (`insert_ok`). That holds for all 64-bit numbers, though the largest one also stands for no number.

`assign` fills it. [WasmSymbolNumbers](../verification/aeneas/WasmSymbolNumbers.lean) is about the symbols that objects define:

- A function's symbol gets the number of the function (`defined_ok`).
- Symbols of data get the address of the segment with the offset added, or that of the string in the pool, if strings were merged (`defined_ok`).
- `number_symbols` stores this for each such symbol, and for the others what the rest of `assign` says (`symbols_ok`).
- Symbols of globals and tags get the number of the item (`items_ok`), and all others keep what they had.

Given, but not proved yet: the index of such a symbol is not that of an import.

Layout may then put functions of its own before the others. `move_symbols` gives each symbol of a function its new number (`moves_ok` in
[WasmFunctionMoves](../verification/aeneas/WasmFunctionMoves.lean)): imports stay, functions of objects have the numbers of [the final list](#which-numbers-functions-have), and what
stands for missing functions moves along. No symbol may be in the list twice.

### Which numbers tables have

`define` in [WasmTablePlaces](../verification/aeneas/WasmTablePlaces.lean) numbers the tables that objects define. `define_ok` says that each has one number, after those of the
imports and of the table of functions if that comes first. `Placed.distinct` says that two symbols have one number only if they name one table.

`define_imports` numbers the tables that objects import. `imports_ok` in [WasmTableImports](../verification/aeneas/WasmTableImports.lean) says that all references to one
symbol have one number. It is the place of an import with the module, the name and the type that the first reference asks for. Two imports with all of these the same have one
place (`Numbered.shapes`). Later references must agree on the kind of elements and the width, but not on the limits, as in wasm-ld.

An old object calls through table 0 without a relocation, so that must be the table of functions. `old_ok` in [WasmTableOld](../verification/aeneas/WasmTableOld.lean) says that
a link has no object that imports this table without a symbol for any table, unless the table of functions is table 0. The reader refuses other imported tables without a symbol.

`Tables::layout` puts these together. `layout_ok` in [WasmTableLaid](../verification/aeneas/WasmTableLaid.lean) says for its result that

- defined tables come after all imports, and two of them have one number only if they are one table;
- another table that nothing defines is an import with its elements and width, and all symbols of one name have one number;
- the table of functions is import 0, or it is the definition at the place that `indirect` says. Its symbols have this number and no other table does.

### Where Bald places data

`segments_ok` in [WasmPlaceAll](../verification/aeneas/WasmPlaceAll.lean) is about `place::segments`, which gives every live data segment its address. On a fresh
link, if it returns without an error,

- a segment is in a block of its own, at the first aligned address, or in the block of its pool of merged strings, which is placed when its first segment comes;
- the blocks are one after another, between the given address and the returned end;
- the table has the address of each live segment and of no other.

[WasmPlacing](../verification/aeneas/WasmPlacing.lean) says this without Rust (`Placing`). `laid` in [WasmPlaceLaid](../verification/aeneas/WasmPlaceLaid.lean) derives `Laid`
from it, and `numbers_of` in [WasmLinkNumbered](../verification/WasmLinkNumbered.lean) uses that for `apart` and `stack` of `Numbers`. The other conditions are still its
hypotheses.

`grouped` in [WasmDataGroups](../verification/aeneas/WasmDataGroups.lean) is about `by_output_segment`, which orders the list first. It only moves the segments, its
boundaries span the list, and the segments between two boundaries are all those with one name that are thread-local, or all that are not, in the order of the list.

That strings start inside their pool (`Sound`) is proved as `start_ok` in [MergeStringPools](../verification/aeneas/MergeStringPools.lean), about its own copy of the types.

Given, but not proved yet: every segment in the list exists and has an alignment below 2^64. Links with a saved plan (`replan`) are left out.

### The stack, the heap and the names of these places

[WasmEdges](../verification/aeneas/WasmEdges.lean) says that the stack is at the start of memory or behind the data (`stack_ok`), and that the heap starts behind the stack,
the data and the room that is kept for more data (`heap_ok`). [WasmNamedEdges](../verification/aeneas/WasmNamedEdges.lean) says which address each of the linker's own names
stands for (`edges_ok`). If memory is full to its last address, then the heap starts at 0, and `edges_ok` doesn't cover that.
`sizes_named` in [LimitClaim](../verification/aeneas/LimitClaim.lean) gives what the claim asks of `__heap_end` and `__wasm_first_page_end`. As an address, the end of 4 GiB is 0:
wasm-ld and Bald say so, and the claim did not until 2026-12-30.

`Laid.marks` in [WasmLinkNumbered](../verification/WasmLinkNumbered.lean) derives `marks` of `Numbers` from this, without Rust. `__rodata_start` and
`__rodata_end` depend on the data.

**The bounds of sections.** [`ranges`](../crates/bald-wasm-memory-values/src/range.rs) finds the first start and the last end of the live segments of each section that has
such names (`ranges_exact` in [WasmRange](../verification/aeneas/WasmRange.lean)). [WasmRangeNamed](../verification/aeneas/WasmRangeNamed.lean) gives what this means for the claim:

- `__rodata_start` and `__rodata_end` are around all read-only data (`read_only_ok`), which are the last two fields of `Named`.
- Nothing of a section `x` is outside `__start_x` and `__stop_x` (`bounds_within`).
- For a section without strings, `Run.walk` in [WasmPlaceWalk](../verification/aeneas/WasmPlaceWalk.lean) gives the claim's `Walk`, so there are no gaps. `segments_ok` says that
  each output segment without strings is such a run (`Runs`), and `grouped` that it has all segments of its name, in the order of the list.
- For merged strings, `encloses_strings` in [WasmLinkEnclosed](../verification/WasmLinkEnclosed.lean) gives the claim's `Encloses`. `pools_ok` in
  [MergeStringPools](../verification/aeneas/MergeStringPools.lean) says that a pool has all strings of its segments (`Pooled`) and nothing else (`Pure`).

They assume that each number lies in the range that `assign` passes for its segment (`Placed`). The output segment keeps a name
that C can spell (`name_kept` in [WasmSegmentName](../verification/aeneas/WasmSegmentName.lean)). Not proved yet: the list of live segments is in the order of the files. In all links of the tests in `wasm_links`, segments of such a section without strings were next to each other, in this order and without gaps.
A section in which only some segments have strings is left out.

**The block of thread-locals.** `segments_ok` also says where the thread-locals are: the output segment from which `Placed.tls` is taken starts at an address that is aligned for each
of them (`Threads`). With `grouped`, there is only one such segment, and `block_ok` in [WasmPlaceBlock](../verification/aeneas/WasmPlaceBlock.lean) gives `Begins.block`.
It assumes that `__tls_base`, `__tls_size` and `__tls_align` are taken from this place.

**Imported memory** can hold anything where the module does not write, so Bald stores zeros too. `written_ok` in
[WasmDataWritten](../verification/aeneas/WasmDataWritten.lean) gives `Begins.written`: each input is in a stored segment if its zeros may not be left out (`static_covers`), or the
start function fills shared memory with it (`shared_covers`).

### From these numbers to the stage

`numbers` in [WasmNumbers](../verification/aeneas/WasmNumbers.lean) proves stage `Numbers` from `Given`, which has only facts about the plain record `Assigned`. So each
of them can come from the proof of one function of Bald:

| In `Given` | Where it comes from |
| --- | --- |
| `items`: two globals, tables or tags never have one number | `Lists.items` in [WasmLinkCounted](../verification/WasmLinkCounted.lean), as `numbered_ok` gives places in a list, and `layout_ok` in [WasmTableLaid](../verification/aeneas/WasmTableLaid.lean) says it of tables. Read by the claim's rows, this is `counted_ok` in [WasmNumberRows](../verification/aeneas/WasmNumberRows.lean) and `rows_ok` in [WasmTableRows](../verification/aeneas/WasmTableRows.lean) |
| `slots`: nor do two functions have one table entry | `slots_ok` and `add_ok`: an entry goes by the function's number, and no two numbers have one. [WasmLinkSlots](../verification/WasmLinkSlots.lean) concludes this (`Entered.apart`), if functions have different numbers. It also gives stream 135 the entry that a field holds (`Records.Reads.entry`), for functions that no loader replaces |
| `placing`, `once`, `above`, `flag`, `data`: segments are in order, each at its address | `segments_ok`, and `segments_given` in [WasmSegmentNumbers](../verification/aeneas/WasmSegmentNumbers.lean) for the table of addresses. `flag_ok` in [WasmEdges](../verification/aeneas/WasmEdges.lean) is about the word behind the data that shared memory has. No pool has an address before (`unplaced`). Common symbols lie in between, but the claim's reader refuses objects with those |
| `string`: a string is in its segment, or in the pool of that | `pools_ok`, and `piece_ok` in [MergeStringPieces](../verification/aeneas/MergeStringPieces.lean): the string is in the pool up to its zero |
| `segment`: sizes and alignments are those of the file | The reader. Bald merges only strings without an alignment (`Object::mergeable`) |
| `stack` | `stack_ok` |
| `kept`, `live`: exactly what is kept has a number | `Assigned.Covers.kept` in [WasmLinkAsked](../verification/WasmLinkAsked.lean), if the lists of functions, globals, tables and tags have what the walk marked, exactly the marked segments have an address, and whatever a field or export asks for has a number (`Covers`). Numbers that nothing asks for don't matter: `Placed.only` leaves them out. `rows_ok` in [WasmFunctionRows](../verification/aeneas/WasmFunctionRows.lean) says that exactly the functions of the list have a number, all different ones, and `segments_marked` in [WasmSegmentNumbers](../verification/aeneas/WasmSegmentNumbers.lean) the same of addresses. Left: the rest of `Covers`, and that the lists have what is marked. Each list of kept items is made once and has an item once ([MarkEnd](../verification/aeneas/MarkEnd.lean), [RaggedOrder](../verification/aeneas/RaggedOrder.lean)) |
| `table`, `low` | `old_ok` is about old objects without table symbols. `start_ok` in [WasmRoomStart](../verification/aeneas/WasmRoomStart.lean) says that data doesn't start at 0, unless a loader places it or nothing has an address. Table entries start at `table_base`, and `parse_link` makes that at least 1 unless the module is movable |

The names of places are apart from that: `Named`, which `edges_ok` gives.

### From startup code to the stage

[WasmLinkStarted](../verification/WasmLinkStarted.lean) proves stage `Starting` from what the start function, the relocator and `__wasm_init_tls` do, which is proved of
[bald-wasm-runtime](../crates/bald-wasm-runtime/src/runtime.rs). `starting_shared` is for memory that threads share, and `starting_alone` for all other modules. Bald owes this,
which is about the numbers that its writers get:

| Left | What it says | What there is |
| --- | --- | --- |
| `Block.Ready`, `Laid`, `Block.Copies` | The pieces of memory and the block of thread-locals are those of the module's data, one after another | `segments_ok` and `join_ok` place them, and `number` gives each stored segment the number of its place in the module ([WasmSegmentNumber](../verification/aeneas/WasmSegmentNumber.lean)). From that, `laid_ok` and `filled_ok` in [WasmSegmentPieces](../verification/aeneas/WasmSegmentPieces.lean) prove `Laid` and that each piece can be filled. `flag_ok` gives the flag a word of its own. [`places_ok`](#globals-that-hold-the-addresses-of-symbols) gives the globals that each thread sets. Left: the numbers of the others |
| `Home.Loaded`, `Opens`, `Quiet` | The start function sets only globals of the linker's own | `opens_sets`. The list has `__tls_base` and [the globals for addresses](#globals-that-hold-the-addresses-of-symbols), each once. Left: that no name of the claim means one of these |
| `Relocates` | The relocator stores where the files have addresses | `listed_ok` and `others_ok`, [see below](#addresses-that-start-up-code-stores) |
| `start`, `code` | The start function, and what it calls, are at the numbers that others have for them | `number_ok` numbers them, and at its number each has its body (`parts_placed` in [WasmLinkerParts](../verification/aeneas/WasmLinkerParts.lean)). `inlined_two` joins two of them |
| `Owned.names` | The other names of the linker's own | Constructors (`call_constructors_made`, with the calls of `calls_ok`), globals (`made_ok`), the size of memory (`sizes_named`), bounds of sections (`Run.walk`, `encloses_strings`). Left: that there are no others |
| `Owned.inside` | `__heap_base` and `__dso_handle` are in memory | `Sized.inside`, as the data starts before the heap |
| `Owned.commands` | Wrapped commands | `wrapped_ok` in [WasmLinkerWraps](../verification/aeneas/WasmLinkerWraps.lean). `command_made` gives the code of one |
| `Owned.written`, `Owned.block` | An imported memory is written as a whole, and thread-locals are in the block | `written_ok` and `block_ok` |

### Addresses that start-up code stores

A segment cannot hold an address that a loader decides. The relocator stores it, or `__wasm_init_tls` in each thread's block. `Patcher::stores` in
[stores.rs](../crates/bald-wasm-patch/src/stores.rs) lists these stores:

- `target_ok` and `stores_ok` in [WasmPatchStores](../verification/aeneas/WasmPatchStores.lean): the list has every such field once, in order, with the address that
  `Records.target` in [WasmLinkStores](../verification/WasmLinkStores.lean) makes of the patcher's tables.
- `Loader.Fits.claimed`: that is the address that the claim asks for, if the tables mean what `Loader.Fits` says.
- `listed_ok` and `others_ok`: so every field that the claim leaves to such code is listed, and nothing else. No two share a place (`apart_ok`).
- `stores_hold`: then each of them holds its address before the program needs it. This is `stores` of `Records.Fits`, which stages `Code` and `Data` assume.

It assumes that fields in data for whole addresses have the fixed-width types that compilers use (2, 5, 16 and 19). On 2026-12-30 that and `Loader.Fits` held for the
1,953 such fields of 758 links that the test scripts make: programs and shared libraries, with and without threads. That took a dump of the patcher's tables, which is not in the
repository.

### Globals that hold the addresses of symbols

Position-independent code reads addresses from globals. [`AddressGlobals`](#table-entries-and-the-modules-own-globals-and-tags) says which global each symbol has. In a movable module
the start function sets the module's own, and if threads share memory, each thread sets those of its thread-locals. `global_addresses` and `thread_addresses` in
[addresses.rs](../crates/bald-wasm-patch/src/addresses.rs) list them:

- `sets_ok` and `places_ok` in [WasmPatchAddresses](../verification/aeneas/WasmPatchAddresses.lean): each list has the right symbols, with their globals, and with the address or the
  place in the block that the patcher's tables give.
- Symbols can share a global. So `image::image` sorts the first list by globals and drops repeats. `settles` says that this keeps each global, once. `lists_ok` puts it all together as
  `Records.Sets`. It assumes that the map from symbols to globals is one, and that symbols which share a global mean the same.
- `Pointers.hold` in [WasmLinkPointers](../verification/WasmLinkPointers.lean): so each global holds the address that the claim asks for, or null for a missing symbol. This is what
  `Records.Fits` assumes in `globals` about such symbols. In a module at a fixed address, the initial values say it (`Records.Leads.starts`).
- `sets_hold` and `pointers_hold` there: the start function and `__wasm_init_tls` do what the lists say.

`Pointers` has what this assumes: the initial values, that a symbol is marked as thread-local exactly if it is, that references which share a global mean the same, and that there is no
cooperative threading. On 2026-12-30 that held for all 1,367 symbols in 400 links that the test scripts make. A loader supplies 983 of them, and 36 are thread-local in shared memory.
That took a dump of the patcher's tables.

## What is assumed

- [What the meaning of a link assumes](wasm-link-meaning.md#what-is-assumed), such as which archive members wasm-ld loads. Tests compare that.
- The readers of command lines, archives and objects in Lean say what the files mean.
- The files don't change during a link (`Snapshot`).

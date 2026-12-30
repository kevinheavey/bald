# The claim about a whole Mach-O link

`EquivalentIf` in [MachoLinkClaim](../verification/MachoLinkClaim.lean) says what it means that a linker is correct for
Mach-O, from the command line and the files on the disk to the finished image. It is proved for the [Lean linker](macho-linker.md)
(`reference_equivalent`), on every command and without exceptions. For Bald, [some stages](#stages) are proved, each given what others owe:
[hints](#optimization-hints), [unwinding](#unwinding), [the header](#header-and-load-commands), [libraries](#libraries) and [reading the file](#reading-the-file).
[The stages](#stages) divide that work, for [stream 141](lean-linker-roadmap.md#stream-141-the-claim-for-mach-o) and those after it.

## What it says

A linker is a function from the files and the arguments to an image, or nothing if it refuses. For each command that can
be read (`Asks`):

- **It accepts** what the Lean linker links. A proof about Bald can name exceptions (`excused`). None is known.
- **It refuses** files that contradict each other: two strong definitions of one name (`Link.Twice`).
- **Each image that it writes is right** (`Link.Right`), whether or not the Lean linker takes the command.

[MachoLinkMeaning](../verification/MachoLinkMeaning.lean) defines `Right`. It names no linker and no layout. The inputs are cut into
pieces, which are the functions, variables and constants that Mach-O lets a linker move. An image is right if dyld, the
kernel and the unwinder can read it ([`Facts`](macho-image-check.md) and [`Valid`](macho-runtime.md)), and one choice of addresses for the pieces explains the rest:

- Memory at each address holds the piece. Each relocated field holds what [its formula](macho-link-relocations.md) gives, as a number or as
  a pointer that dyld fills in. dyld changes nothing else there, and needs no name that nothing uses.
- Everything that the program needs is in the image. Pieces overlap only if they are constants, or functions that
  no other image sees and whose address nothing takes but calls (`unseen`). A Swift function needs no address of its own unless
  Objective-C calls it. Such functions can share an exception table.
- Calls and loads go through any cell, stub or thunk that leads to the right symbol. A definition that dyld may replace by another image's is only used that way.
- The program starts at its entry point, also if that is a weak function of its own that another image may define: Apple's linkers and Bald
  start there, and LLD at a stub (`Enters`). Initializers and terminators run once each, in order.
- Other images find the names that the command says, and what these mean. dyld learns which definitions replace a library's weak ones.
- The unwinder finds each function's record, personality function and exception table.
- Libraries, in the order of the command, run paths, platform, file type, stack size and signature are those that the command asks for.

So a program that needs a name which nothing defines has no right image, and a linker that meets the claim refuses it.

## What is left free

- Order, padding, room for later edits, and anything that no piece accounts for.
- Pieces that nothing needs. Without `-dead_strip` all have to stay, apart from constants and definitions that lost to another.
- The order in which libraries that only objects ask for (`LC_LINKER_OPTION`) are loaded.
- Whether equal constants are merged, and equal functions as Apple's linker does it (`-deduplicate`), and initializers are pointers or `__init_offsets`.
- Which [optimization hints](#optimization-hints) are used. A group of arm64 instructions may differ from what its relocations say if it has the same effect.
  The compiler promises with the hint that nothing else uses the registers in between.
- Unwind programs may end in more `DW_CFA_nop`.
- Whether a name is visible if its largest tentative definitions have one size, and only some are hidden (`Claim.mixed`). Apple's linker follows the first of them, LLD and
  Bald the last. The Lean linker hides the name. If the sizes differ, all follow the largest (`c-common-hidden`).
- What dyld is asked for if a file uses an alias of a definition here (`Link.via`). The Lean linker asks for the definition. Bald and LLD ask for the alias by its own name, or not at
  all if it is hidden. They differ only if the definition is weak and another image has one of either name.
- With `-dead_strip`: unused parts of what `Job.parted` lists, if nothing pins them. These are non-lazy pointers and the lists `__objc_classrefs`, `__objc_classlist`, `__objc_catlist`,
  `__objc_nlclslist` and `__objc_nlcatlist`. They may go even from an object without `MH_SUBSECTIONS_VIA_SYMBOLS`, all other data of which stays ([measured](#what-stays)). In an object with it, unused
  interposing tables and thread-local initializers may go as well.
- Whether a program with `-dead_strip` exports a number that nothing uses (`Link.idle`). Bald and LLD leave it out.
- Whether a program exports a weak number with a name that Rust makes up. No image can replace a number.
- Symbol tables, as far as dyld doesn't read them. So `-x` and `-S` say nothing here, and neither do lists of data in code.

Linkers for macOS differ on what some commands select (`Rules`):

| Rule | The Lean linker and LLD | Apple's linker | Bald |
| --- | --- | --- | --- |
| An archive member has data for a name that is only tentative storage so far | Stays out | Loaded | Loaded |
| Contents and initializers of archive members | In the order of loading | As on the command line | As on the command line if an object follows an archive, else in the order of loading |
| Names that `-alias` renames load archive members | After the files | | Before them |
| Public libraries that others only pass on are searched (`passedLast`) | Together with the first library that passes them on | [After the whole command line](#which-library-a-name-comes-from) | As Apple's |

`Selects` allows each way for the first three. The last one could give a program another library than its command asks for, so the claim names the order: Bald has to follow Apple's,
and `EquivalentIf false` and `MachoLinkClaimMain --lld` judge LLD and the Lean linker by theirs. The Lean linker can follow either (`reference_equivalent`).

If the first rule makes a link impossible, since that member needs something undefined, Bald refuses what the Lean linker links. Hence `accepts` asks only for
links that work under every rule.

## Can a wrong image pass?

[The test](../verification/macho_link_claim.py) and `MachoLinkMeaningReplay` change one bit at a time in unsigned images of Bald and LLD. No
change of code, data, constants, stubs or relocated fields goes unnoticed. What nobody notices is padding, spare fields of headers and tables, names of unused sections, and:

- `__eh_frame` records of functions whose compact record already says how to unwind,
- values in cells that dyld overwrites,
- rows of the symbol table that only debuggers read.

`Link.Right.once` proves that no image is right if a name has two strong definitions.

## Which links

The claim is about programs, dylibs and bundles for arm64 and x86-64, with [the options of the Lean linker](macho-linker.md) and from the files that it reads. Commands
that it cannot read are outside: arm64e, LTO, `-r`, universal output, 32-bit files, and options that it does not know, such as `-init`, `-no_pie`, `-static`,
`-sectcreate` and `-order_file`. A proof about Bald also has to leave out DTrace probes: it replaces calls of `___dtrace_probe$...` by `nop`, and the claim
takes these names as undefined. Links over an earlier output, which Bald patches, are not part of the claim either.

Measured on 2026-12-29 with LLD 23, Bald and the Lean linker:

| Links | Bald | Lean linker | LLD |
| --- | --- | --- | --- |
| [The corpus](macho-programs.md) on Linux: C, C++, Objective-C and Rust | All right | All right | [Some differ](#where-lld-differs) |
| 3,000 random links of `macho_link_claim.py`, 912 of which Bald refuses | All right after two fixes | All right after two fixes | |

The fixes:

- Bald: tentative storage that replaces the weak definition of a library which `-dead_strip_dylibs` leaves out was not announced to dyld.
- Bald: the order in which members were loaded for an alias in an object (`N_INDR`) and its other references depended on whether Bald had parsed the member or only scanned its symbols.
- Bald: an archive member that is loaded for its data under a tentative name came before those that it needs, unlike any other member, and so did its initializers.
- The Lean linker: a name that several libraries define came from the first, even if its definition is weak there and a later library has a strong one. Bald and LLD take the strong one.
- The Lean linker: with `-undefined dynamic_lookup`, a pattern of `-exported_symbol` counted as a name, and exporting a name of no library was an error.
- The Lean linker: a name on the command line now counts as needed, even if all files can do without it. Bald and LLD already did that.

### Open

Bald runs initializers in an order that no other linker has if an archive member is loaded for its data under a tentative name, and then loads others itself: that
member comes before those that it needs. The claim refuses this. Random link 21096 shows it.

### Where LLD differs

By the claim, some images of LLD 23 are wrong. `macho_link_claim.py` lists them (`LLD`). The main ones:

- A function after an empty `__text` section gets no unwind record ([LLD #216154](https://github.com/llvm/llvm-project/issues/216154)).
- Functions are aligned as far as their own offset, not their section, asks. A loop or table inside one can then lose its alignment.
- Objective-C method lists become relative, and images with selector stubs have no `__objc_imageinfo`.
- Tentative definitions are exported although the command hides them.
- `__init_offsets` always names the image's own copy of a weak constructor, even if another image's definition replaces it.
- An exported number has the image's address subtracted.
- With `-dead_strip`, interposing tables (`S_INTERPOSING`) and `S_THREAD_LOCAL_INIT_FUNCTION_POINTERS` go unless something refers to them, although dyld finds them by their type.
  Of objects with `MH_SUBSECTIONS_VIA_SYMBOLS`, [Apple's linkers](#what-stays) and Bald drop them as well unless they are pinned, and the claim doesn't ask for them there.
- A library that only a weak library passes on is loaded strongly, unlike by [Apple's linkers](#libraries).
- The records of an object's `__eh_frame` after a length of zero are left out, so that their functions do not unwind. Only hand-written assembly has such zeros.
  Bald and the Lean linker read on. Bald leaves such zeros out, also those before the first record, since they would hide the records of all later objects from who reads `__eh_frame` in order (`zeros`).

## Checking an image

```sh
cd verification
python3 ../scripts/compile-lean.py --deps --exe MachoLinkClaimMain --opt 2 MachoLinkStages
"$LEAN_PATH/MachoLinkClaimMain" a.out -arch arm64 -platform_version macos 13.0 13.0 main.o -lSystem
```

It prints `right`, or what is wrong. `--lld` before the image is for images of LLD and the Lean linker. `Link.audit` proves that an image that passes is right. The addresses come from a search
(`MachoLinkMeaningFind`) that isn't trusted, so an error can also mean that the search failed. The Lean linker runs the same check on each
image before it delivers it, with its own addresses.

## Stages

[MachoLinkStages](../verification/MachoLinkStages.lean) cuts `Right` into conditions. `right_iff` proves that an image is right **exactly** if they all hold, so
no stage has to show more than the claim needs, and each image that the checker accepts meets all of them.

| Stage | Statement | About |
| --- | --- | --- |
| Selection | `Selects`, `Chosen` | The files that are linked, and the definition of each name |
| Liveness | `Keeps` | Everything that kept pieces need is kept |
| Addresses | `Laid`, `Places` | Aligned, apart, and in a section for them |
| Cells | `Cells` | Stubs, thunks and cells lead to their symbols |
| Fields | `Fields` | Each relocation can be carried out |
| Bytes | `Bytes` | The input's bytes with the numbers of `Fields` |
| Hints | `Hinted` | Instructions that hints name do what they did before, or have been made redundant (`Loosened`) |
| Pointers | `Pointers` | dyld is asked for the addresses that fields need, and for no name that it can't do without and nothing uses |
| Unwinding | `Unwinding` | |
| Startup | `Starting` | Entry point, initializers and terminators |
| Exports | `Exports` | |
| Header | `Asked` | File type, platform, name, run paths, flags, signature |
| Libraries | `Libraries` | |
| Validity | `Readable` | dyld, the kernel and the unwinder can read the file |

`join` proves the claim for a linker with four steps (`Pipeline`: `select`, `mark`, `place`, `write`) from what each step owes (`Pipeline.Correct`).
`Meanings` says what the linker's records stand for, and whoever proves a stage about Bald fills it in. `own_correct` shows that all assumptions of
`join` can hold at once, for steps made up from the Lean linker. That says nothing about Bald's.

### Bald's functions

The driver is `link_unique` in [bald-macho-link](../crates/bald-macho-link/src/lib.rs). It calls one function for each step.

| Stage | Functions of Bald | Theorems |
| --- | --- | --- |
| Arguments | `bald_args_parse_macho`, `bald_macho_driver_ld64` | [Single options](../scripts/crates-aeneas-macho.toml). None says that the result is that of `Options.parse` |
| Reading | `bald_args_macho_words`, `bald_macho_input`, `bald_macho_dylib`, `bald_macho_tbd_lines` | [The command line](#reading-the-command-line), [archives](#reading-archives), [dylibs](#reading-dylibs), [text stubs](#reading-text-stubs), [sections, relocations and symbols of objects](#reading-objects), [paired relocations](../verification/aeneas/MachoRelocPairs.lean), [universal files](../verification/aeneas/MachoFatChoice.lean) |
| Selection | `bald_macho_driver_selection::extract`, `ordered::extract`, `bald_macho_archive_tentative`, `bald_macho_symbol_plan::resolve` | [Which archive members are loaded, and in what order](#loading-archive-members) |
| Liveness | [`bald_macho_live::compute`](../crates/bald-macho-live/src/lib.rs), [the walk](../crates/bald-macho-live/src/walk.rs), `bald_macho_atoms` | [The walk](#what-stays) with `-dead_strip`, in parallel. Not yet what it starts with |
| Addresses | `bald_macho_section_merge::merge`, `bald_macho_layout::layout` | None |
| Cells | `bald_macho_discover::discover`, `bald_macho_link_image::addresses::resolve`, `bald_macho_thunks` | [The code of stubs](../verification/aeneas/MachoStubTable.lean) and [thunks](../verification/aeneas/MachoThunk.lean) |
| Fields, Bytes | `bald_macho_finish_relocate::relocate`, `bald_macho_reloc_field` | [Each relocation type](macho-link-relocations.md): formula, range and bytes |
| Hints | `bald_macho_loh` | [All of an object's hints](#optimization-hints) |
| Pointers | `bald_macho_finish_dyld::plan`, `bald_macho_chained`, `bald_macho_opcodes` | Both encodings are read back as the pointers that went in ([chains](../verification/aeneas/MachoChainedSegment.lean)) |
| Unwinding | `bald_macho_unwind_write::unwind_info`, `bald_macho_unwind_table` | [The whole stage](#unwinding), given what the objects and Bald's tables say |
| Startup | `bald_macho_init_offsets::convert`, `bald_macho_link_image` | None |
| Exports | `bald_macho_exports::collect`, `bald_macho_trie_node` | [The trie](../verification/aeneas/MachoTrieWhole.lean) of the exports that it gets, not the choice of exports |
| Header, Libraries | `bald_macho_commands`, `bald_macho_dylib_plan` | [The whole header](#header-and-load-commands) and [the list of libraries](#libraries) |
| Validity | `bald_macho_linkedit`, `bald_macho_sign` | [Places of tables](../verification/aeneas/MachoLinkeditPlace.lean), [the signature](../verification/aeneas/MachoSeal.lean) |

### Unwinding

By [`UnwindImage.unwinding`](../verification/aeneas/UnwindImage.lean), the stage `Unwinding` holds for each image whose `__unwind_info` is what `unwind_info` returns and whose `__eh_frame` is what `frames` read before. The proof has five parts:

1. [MachoLinkUnwindIndex](../verification/MachoLinkUnwindIndex.lean) and [MachoLinkUnwound](../verification/MachoLinkUnwound.lean) are about any linker: libunwind's search finds each row of a
   table that is made of pages like Bald's or LLD's, and it is enough that each function has the entry that the claim asks for (`Asked`), even if several functions share it.
2. `UnwindWhole.whole_run` says which entries Bald's table has.
3. `UnwindFits.answers` says that these are the ones that the claim asks for, if `Suits` holds and Bald's list of the records in `__eh_frame` is right.
4. `UnwindListed.frames_run` says that this list has one record of the finished section for each address, with its true offset and length. `Framed` is then about the section alone.
   [MachoLinkFramed](../verification/MachoLinkFramed.lean) gives it for any linker, from three steps: [MachoLinkFrameMoved](../verification/MachoLinkFrameMoved.lean) says that the unwinder reads
   from a record what the Lean linker read in the object, after a linker has moved it and filled in its pointers (`common_moved`, `frame_moved`). [MachoLinkFrameRuns](../verification/MachoLinkFrameRuns.lean)
   does all records that a linker kept of an object (`Read.reads`). `framed` puts the objects together.
5. `UnwindSuits.suits` gives `Suits`. In the words of the claim, [MachoLinkCompact](../verification/MachoLinkCompact.lean) says which functions of a file its compact records are about, and
   [MachoLinkBaldUnwind](../verification/MachoLinkBaldUnwind.lean) where a pointer leads after Bald has cut the file's sections. `UnwindHeld.leads_iff` says that the Rust follows it there.

These conditions are what other stages owe:

| Condition | Who gives it |
| --- | --- |
| `Known.object`, `means`: Bald's object is the one that the claim reads, cut where the Lean linker cuts, but `__compact_unwind` stays whole | [Reading](#reading-objects) |
| `Known.pointers`, `bare`, `tidy`, `once`, `agree`: each compact record has pointers of 8 bytes that lead into code or a table, and is the only one of its function; one in `__eh_frame` for the same function has the same length | Compilers. The Lean linker does not check all of this |
| `Known.sits`, `kept`, `Linked.above`, `merged`: pieces of the image are where Bald put their sections; the record of a merged function is left out only if an equal one stays | Addresses |
| `apart`, `rooms`: functions don't overlap, and those that were merged unwind alike | Addresses |
| `numbers`, `below`, and in `Known.cells` the cell of each personality function | The search for personality functions, and who writes the cells |
| `Keeps`: `__eh_frame` in the file has those records of the objects that stay, and the record of each function in the image stays, or that of the one it was merged into | Who writes `__eh_frame`, and which functions are alive |
| `Stands`: a record that stays is as in the object, but its pointers lead to the function, to its exception table and to the cell of its personality function | Who writes `__eh_frame` |
| `StandsFrame.long`: the data that a record says it has for the pointer to an exception table is at least as long as that pointer. `StandsCie`: the relocation of a CIE is at the pointer to its personality function | Compilers. The Lean linker does not check it |
| `Twins`: functions at one address are the same to the unwinder, and the two records of a function agree about its length | Addresses, and compilers for the length |
| `Comes.apart`: the Lean linker can read each object's part of `__eh_frame` by itself, since a part never uses a CIE of another | Who writes and pads `__eh_frame` |

On 2026-12-29 a temporary build of Bald printed its tables, and a Lean program compared them and the finished image with `Fits`: for all 179 images of Bald in [the corpus](macho-programs.md),
with Rust programs of up to 1,456 functions, also with `-dead_strip` and with `--icf=all`, which merged up to 83 functions of a program. All fit. The next day, a script read each object's part of
`__eh_frame` by itself, in the 100 images that have one. No part needed another. That day, the objects, addresses and dropped records of Bald were compared with `Known` and `Linked` in the same way, for the same images,
and also with `-dead_strip --icf=safe`. All fit, apart from the cells, which the first comparison had already confirmed.

**An example.** [`small_unwinds`](../verification/aeneas/UnwindLinkFrames.lean) shows the whole stage for [a small link](#a-small-link), without assumptions: Lean runs `unwind_info` and `frames` on
input written by hand after what Bald has for this link, however Rayon cuts the work of the former, and gets the bytes of the image. The example found two assumptions that no ordinary link met, although the comparison above had passed. It took the file as
it was read, but the theorem spoke of the one with the symbols and relocations that the Lean linker adds for `__eh_frame` (`ObjectFile.explicit`), and so of no object that has this section. `Object.means` now
speaks of the former, and [MachoLinkGrown](../verification/MachoLinkGrown.lean) says what the Lean linker leaves alone. And `Known.once` asked that two records of a function be equal, but nothing said which file they
belong to, so that no record met it. `Pieces.Says` now does. Both still leave out objects with functions that choose their code at load (`N_SYMBOL_RESOLVER`), whose symbols the Lean linker replaces
(`ObjectFile.expand`).

The proof found a mistake in Bald: a compact record can name a personality function or an exception table without saying how to unwind (encoding 0). Then
the unwinder could not get past the function, although `__eh_frame` has its rules. Bald now
leads the unwinder to `__eh_frame` there. Clang leaves such records out, so ordinary programs didn't have the problem.

### A small link

[MachoLinkExample](../verification/MachoLinkExample.lean) is a whole link to use in examples: a main object with two functions, another object, a library that has a function and a personality function, and the image that Bald makes.
It has no translated code, so each entry of the catalog can import it.

- `job`, `pieces` and `link` are what the Lean linker makes of the files. `linked` proves the step from `job` to `link`, `keeps` that the image has what it needs (`Link.Keeps`).
- `image`, `view`, `contents`, `x` and `found` are the file, what is in it, and where each piece went.
- [MachoLinkExampleParts](../verification/MachoLinkExampleParts.lean) has Bald's records of both objects in plain types (`mainStands`, `workStands`), what their compact records say, and the cell of the personality function.
- [MachoLinkExampleUnwind](../verification/MachoLinkExampleUnwind.lean) has what the unwinder reads, and [MachoLinkExampleFrames](../verification/MachoLinkExampleFrames.lean) where the records in `__eh_frame` come from.

`run_code` computes a value with compiled code, but proves nothing. So nothing says that the image is right or that `job` comes from the files; `MachoLinkClaimMain` confirms that outside of the proofs.
To prove more about these values, use `cbv`. It takes seconds where the kernel alone (`decide +kernel`, `by_kernel`) takes gigabytes or gets stuck in a hash map. Lookups by name work. For other maps,
add lemmas such as `Std.HashMap.getD_insert`, as MachoLinkExampleParts does.

### Bald's records

[MachoLinkBald](../verification/MachoLinkBald.lean) says how Bald's records are read in the words of the claim. All streams use it, so that a proof of one step
needs nothing of another but what these say:

- `Selected` is what reading and selection decide: the place of each file in Bald's list of objects, its numbers of symbols, and what each name means
  after aliases (a `Sense`). `Selected.Fits` says that this is the claim's `Link`.
- `Assigned` has the addresses that are given out: of functions and variables, tentative storage, cells and stubs, and the places of libraries. The layout owes
  `Assigned.Fits`, that these are the claim's `Image`. Who writes cells, stubs and load commands owes `Assigned.Written`, that the finished file has them there.

On 2026-12-29, a build of Bald that prints its tables was compared with this. A Lean program decided each condition for the finished image: all 179 images of Bald in the corpus fit,
as do 497 random links of `macho_link_claim.py`. These have 59,363 names, 47,814 pieces and 11,177 cells and stubs. If a number in the tables is changed, a condition fails, apart from the places of initializers
and `__eh_frame`.

That confirms `Selected.Fits`, `Assigned.Fits` and, of `Assigned.Written`, cells and stubs. For libraries it only confirms that the finished file loads those that Bald's list has at the end, in that order,
not how the list of the command becomes that one (`Assigned.library`). It says nothing about commands that Bald refuses.

Things to know:

- Bald numbers all rows of a symbol table, also those for debuggers. The claim leaves these out. The Lean linker adds local symbols for references in `__eh_frame`, which have no row.
- The table of definitions has an object and an address there, not a symbol.
- A name can be in several tables. Definitions count first, then tentative storage, then aliases of these and of imports, and imports last.
- With `-undefined dynamic_lookup`, a name in no table is looked up in all images.
- With `-dead_strip`, tentative storage and numbers leave the tables if nothing kept refers to them (`Selected.dropped`).
- The claim's choice of addresses can leave out what Bald keeps. Hence `Assigned.Fits` only says that what it has is where Bald put it. It never has `__eh_frame` or initializers that
  become `__init_offsets`: `Unwinding` and `Starting` are about those.
- A merged function or string has the address of the one that stays.
- The ordinals of imports change when `-dead_strip_dylibs` leaves out libraries. `Origin.library` counts those of the command, `Assigned.library` leads to the place in the image.

### Reading the command line

[bald-args-macho-words](../crates/bald-args-macho-words/src/lib.rs) reads the words of an ld64 command from the front, until one that only Bald's other handlers know. An ordinary
command, as compilers write it, has none. `command_ok` in [MachoWordsAll](../verification/aeneas/MachoWordsAll.lean) proves about the Rust: if this reader gets through a whole command and
the Lean linker accepts the words too, Bald's state stands for the Lean linker's `Options` (`Means` in [MachoWordsMeans](../verification/aeneas/MachoWordsMeans.lean)). That includes each file and
library with how it is loaded, the platform, folders, names, patterns and versions, that every other setting still has its default (`unchanged`), and the state that Bald begins with (`start_ok`).

- **Lists of symbols.** `-exported_symbols_list`, `-unexported_symbols_list`, `-reexported_symbols_list` and `-alias_list` name a file. `list_word` says that Bald finds the names in it that the
  Lean linker finds, if the file is UTF-8 text, which the Lean linker demands (`Content`). [SymbolLines](../verification/aeneas/SymbolLines.lean) compares the lines byte by byte with the lines of characters.
  The Lean linker puts the names of all files after those of the command, and Bald keeps the order, so the lists are equal up to their order.
- **What the theorem leaves out.** It says nothing about a command in which Bald refuses a value that the Lean linker takes, such as a pattern.
- **After the last word.** `parsed_command_ok` adds what Bald does then, for `Options.parse`, which also completes and checks the options of the Lean linker. `finish_syslibroots` leaves the same
  folders of SDKs, up to final slashes, and takes the version of the SDK from the name of the first (`MacOSX15.2.sdk`) if only `-macos_version_min` names a platform
  ([MachoWordsRoots](../verification/aeneas/MachoWordsRoots.lean)). `finish_for` reads the versions of a dylib from the words that count (`versions_ok` in
  [MachoWordsVersions](../verification/aeneas/MachoWordsVersions.lean)).
- **What is left for later.** A pattern is a call of `BytePattern::parse`, whose meaning isn't proved here.
- **`-needed_library`, `-needed-l` and `-needed_framework`** are ordinary requests to the Lean linker. Bald also notes that `-dead_strip_dylibs` must keep them, which `Means` leaves out.

Each kind of option has its own theorem. [MachoLinkBaldOptions](../verification/MachoLinkBaldOptions.lean) splits a step of the Lean linker into these kinds (`step_takes`).
A new option of the Lean linker goes into one of its tables, and then the proof for that table fails until Bald's reader agrees.

The proof led to these corrections:

- Bald: a list of symbols may have bytes that are not UTF-8 in a comment. `-alias_list` refused them.
- Bald: if a `.tbd` file names several parent umbrellas, it takes the first one for the target. It took the first of all.
- The Lean linker: `-noall_load` and `-search_paths_first` undo `-all_load` and `-search_dylibs_first`. A command for two platforms, an empty word, an empty name of the output or entry point, and a
  number of more than 64 bits are errors. `-syslibroot /` at the end takes back all roots. A folder like `MacOSX.sdk` names no version, and only the names of Apple's SDKs count. `-lazy...` and `-load_hidden` are not libraries. With `-macos_version_min`, the SDK is the one in the
  name of the root. In a list of symbols, form feeds and vertical tabs are space too, as in LLVM. `-no_weak_imports_warning` and `-ignore_auto_link_option_errors` are unknown, as in Bald and LLD.

Reading takes fewer instructions this way: 26 % fewer for a command of 19 words, and 63 % fewer with 100 more options (`parse_cost macho` in `bald-args`).

**What objects ask for** (`LC_LINKER_OPTION`) goes through `requests` in [bald-macho-autolink](../crates/bald-macho-autolink/src/lib.rs). `requests_ok` in
[AutolinkRequests](../verification/aeneas/AutolinkRequests.lean) proves: if the Lean linker accepts the words (`Options.requests_`), Bald knows them all and finds the same libraries and frameworks in the
same order. [AutolinkExample](../verification/aeneas/AutolinkExample.lean) runs it on an ordinary option. Both know `-l` and `-framework`, as ld64 and LLD do. Bald warns of any other option and links on.
The Lean linker refuses it. It used to accept options such as `-weak_framework` there, which no other linker does.

### Reading objects

`parse_ok` in [MachoInputWhole](../verification/aeneas/MachoInputWhole.lean) says about the Rust: if `parse_bytes_impl` and the Lean linker's `ObjectFile.parse` both
accept a file, Bald's record stands for the Lean linker's (`Held.Means`). [`Held`](../verification/MachoLinkBaldFile.lean) is Bald's record in plain types, and `held` in
[MachoInputHeld](../verification/aeneas/MachoInputHeld.lean) makes it from the Rust structure.
[MachoObjectExample](../verification/aeneas/MachoObjectExample.lean) runs the Rust on a small object in the kernel, reads and cuts it, and applies the theorems to the result. The two records differ in four ways:

- **Symbols.** Bald keeps the rows for debuggers, so its numbers count them. `Held.number` gives the Lean linker's number.
- **Relocations.** Bald keeps the records of the file. `joined` puts pairs together, and the result has to be the same fixups in the same order. `Held.Means.fold`
  says it with `Reloc.fold`, which the [proofs about single relocations](macho-link-relocations.md) use.
- **Alignment.** Literals of 4, 8 and 16 bytes are aligned to their size in Bald, whatever the file says.
- **Debug information.** Bald leaves out the relocations of `__DWARF`, because only debuggers read them.

Pointers that an assembler fills in through `.indirect_symbol` have no relocation in the file. Bald adds one for each and clears initial values, and `pointers_ok` in
[MachoInputFound](../verification/aeneas/MachoInputFound.lean) proves that this agrees with `addSlots`.

It assumes that `#[repr(C)]` records are laid out as they say (`Pods`). [MachoInputWitness](../verification/aeneas/MachoInputWitness.lean) has a world where that
holds and all reads return. In [MachoInputCases](../verification/aeneas/MachoInputCases.lean) the translated Rust takes a small object apart from end to end.
`parse_bytes` only adds the name of the file.

On 2026-12-29 a temporary build of Bald and the Lean linker agreed about 793 objects of Clang (C, C++, Objective-C and assembly) and Rust for both processors, with 84,462 fixups and
26,188 symbols. Neither refused an object that the other accepted.

`parse_rest_ok` in [MachoInputOthers](../verification/aeneas/MachoInputOthers.lean) says the same about linker options, data in code, optimization hints and the platform
([`Rest.Means`](../verification/MachoLinkBaldRest.lean)). Bald differs in three ways:

- **Hints.** Bald only keeps those that it can use, with a known kind and the right number of addresses.
- **Options.** Bald leaves out a command without arguments.
- **Platforms.** A file can have several. Bald's record has the last one, and the driver looks for the others in the file.

### Reading dylibs

`read_dylib_ok` in [MachoDylibRead](../verification/aeneas/MachoDylibRead.lean) says about the Rust: if `read_dylib` and the Lean linker's `Library.readImage` both accept a dylib,
Bald's record stands for the Lean linker's ([`Dylib.Means`](../verification/MachoLinkBaldDylib.lean)): the install name, the versions, the libraries that it passes on, who may link it, its umbrella,
whether an unused one may be dropped, and the names that it exports, with those of weak definitions and of thread-local variables.

- **Export tries.** Both linkers walk the tree, but the Lean linker takes the children of a node from last to first. So the lists have the same names, the same number of times, in another order.
  `decode_ok` in [MachoDylibTrie](../verification/aeneas/MachoDylibTrie.lean) proves that Bald's walk, which has a stack and one buffer for the name, gives the names of the tree in the file's order.
  Bald also accepts tries that share nodes. The Lean linker refuses them.
- **Old dylibs.** One without a trie exports what its symbol table defines for others.
- **Run paths.** Bald reads them only when it looks for a library that a dylib passes on. `run_paths_ok` in [MachoDylibPaths](../verification/aeneas/MachoDylibPaths.lean) proves that
  it finds the Lean linker's, in the same order.
- **Umbrellas.** If several commands name one, the last counts, as in ld64. The Lean linker took the first.
- **Universal files.** `dylib_slice_ok` in [MachoFatDylib](../verification/aeneas/MachoFatDylib.lean) says that `dylib_slice` takes the image that the Lean linker's `choose` takes, whether or not
  the file is universal. It assumes slices with contents, and subtypes 0 and 2 for ARM. If a file has other ones too, Bald prefers 0, and the Lean linker takes whichever of 0 and 1 comes first.
- **Platforms** aren't compared. Bald reads them elsewhere, and no stage of the claim uses those of a library.

[MachoDylibFileExample](../verification/aeneas/MachoDylibFileExample.lean) runs the Rust on a small dylib in the kernel and applies `read_dylib_ok` and `run_paths_ok` to the result.

The assumptions about records are those for objects, for two more commands. [MachoDylibWitness](../verification/aeneas/MachoDylibWitness.lean) shows that they can hold.

The proof led to two small corrections, both for dylibs without a trie. A symbol with an absolute value can be a weak definition, as in ld64 and LLD. One without a section isn't thread-local,
whatever the first section holds.

On 2026-12-30 both readers agreed about 48 dylibs for both processors: some that LLD wrote for old and new systems, the same ones without their tries, and all of these again with a client and an umbrella added.

### Reading archives

[bald-archive-walk](../crates/bald-archive-walk/src/lib.rs) finds the members of an archive for all formats, and `bald-input-archive` reads each one through it. `members_ok` in
[ArchiveMembers](../verification/aeneas/ArchiveMembers.lean) proves about the Rust: where Bald and the Lean linker's `Archive.read` both accept a regular archive, they find the same members, at the
same places in the same order, with the same contents. The names agree too if they stand in front of the contents, as Apple's `ar` writes long ones, or in the header itself.
They also agree if they stand in the table of a GNU archive, as long as there is one table and each line ends with a slash and a newline, as `ar` writes them.
[ArchiveWalkExample](../verification/aeneas/ArchiveWalkExample.lean) applies the theorem to such an archive.

`thin_ok` in [ArchiveOrigin](../verification/aeneas/ArchiveOrigin.lean) proves the same about thin archives, which have paths instead of contents: both linkers find the same members in the same order,
with the same paths if the lines of the table end as `ar` writes them, and the same place in another archive for a member that comes from one (`/POSITION:PLACE`).
[ArchiveThinExample](../verification/aeneas/ArchiveThinExample.lean) has one of each. The first name must not start with `__.SYMDEF`, since no tool writes the index of BSD into a thin archive.

The theorems leave out the code around them, which slices the contents out on several threads, opens the files of thin archives and makes the names for messages.

Its conditions are true of ordinary files. If the first name is written into the header and starts with `__.SYMDEF`, it has to be one of the three that tools write for an index, and
Bald must not imitate LLD, which takes it for a member. Every member's name has to be readable, or Bald refuses the archive.

The proof led to a correction. Bald left out a member whose name only starts like that of an index, such as `__.SYMDEFx.o`. LLD keeps it, as does the Lean linker.

On 2026-12-30 both readers agreed about 68 archives, with the 54 libraries that Rust has for both processors: places, sizes, sums of the contents and names of 1,993 members.
For 8,037 archives of this and other systems, Bald found the same members before and after the change, except in the ones written to show the mistake.

### Reading text stubs

A `.tbd` file describes a dylib in text, often with the libraries that it passes on. [bald-macho-tbd-lines](../crates/bald-macho-tbd-lines/src/lib.rs) reads the layout that Apple's tools write
in versions 1 to 4, line by line. It gives up on anything else, such as comments, escapes or lists in another form, and the older reader for all of YAML takes the file.

`stub_ok` in [TbdRead](../verification/aeneas/TbdRead.lean) says about the Rust: if this reader takes a stub and the Lean linker's `Library.readStub` accepts it too, they find the same libraries in
the same order (`SameFile`). That covers the install names, versions, exported names with those of weak definitions and thread-local variables, the libraries passed on, and the clients and
umbrella of the first library. Bald keeps only the names that the link asks for. [TbdExample](../verification/aeneas/TbdExample.lean) applies it to a small stub that the kernel reads.

The proof goes through three descriptions of the text:

1. **Lines.** `line_ok` in [TbdLines](../verification/aeneas/TbdLines.lean): Bald's reader and the Lean linker's lexer find the same keys, values and list entries.
2. **Tree.** `grow_ok` in [MachoLinkBaldStubTree](../verification/MachoLinkBaldStubTree.lean): these are the tree that the Lean linker parses, with no key twice.
3. **Meaning.** `run_says` in [MachoLinkBaldStubMeans](../verification/MachoLinkBaldStubMeans.lean) says what Bald has found, as a function of the tree. `choose_four` and `choose_old` in
   [MachoLinkBaldStubFour](../verification/MachoLinkBaldStubFour.lean) and [MachoLinkBaldStubOld](../verification/MachoLinkBaldStubOld.lean) compare that with the Lean linker's library.

Stubs of version 5 are JSON, which [`tree::read`](../crates/bald-macho-tbd-lines/src/tree.rs) reads from serde's tree. `tree_ok` in [TbdTree](../verification/aeneas/TbdTree.lean) says the same about them, given
that tree. `json_ok` says it about a file, if Lean's JSON parser makes the same tree of it. That can't have an example, because the kernel can't run the parser. Its loops go through the same entries as the Lean linker's lists (`walk`), so there is no description in between.
[TbdTreeExample](../verification/aeneas/TbdTreeExample.lean) applies it to a small tree.

**The driver's record.** The driver keeps a stub as it keeps a dylib, with the other libraries of the file inside (`yaml::record`). `record_ok` in
[MachoDylibStub](../verification/aeneas/MachoDylibStub.lean) proves that this record says what the libraries of the file do ([`Record.Means`](../verification/MachoLinkBaldStubFile.lean)):
the names and versions of each, and which exports are whose. The first library passes some of the others on, directly or through each other, and the record marks exactly those (`Passed`).
It also has the names of the libraries outside of the file that are passed on, each once. Both facts come from `reach_ok` in [TbdReach](../verification/aeneas/TbdReach.lean).

What the theorems leave out:

- stubs of versions 1 to 4 that go to the older reader. It makes a tree like that of JSON, and `tree::read` reads that too, but the theorem is only about version 5.
- an empty list of clients. Bald takes it as a rule that nobody may link the library directly unless told to, and the Lean linker as no rule. Apple's tools write none.
- `parse_deployment_version`, which `Versions` assumes to read versions as the Lean linker does. `deployment` in [MachoWordsRead](../verification/aeneas/MachoWordsRead.lean) proves that for the command line.

The proof led to these corrections:

- Bald: if an older stub names a parent umbrella, or one of version 4 or 5 names them for some targets only, Bald takes the right one. It ignored the first and the targets of the second.
- The Lean linker: an architecture with a dash and an entry without architectures are errors in versions 1 to 3, as in LLVM. The clients of any target may link the library, and Mac Catalyst takes what is for
  macOS only from libraries that the command doesn't name.

The new reader needs 31 % fewer instructions for a stub of 2.7 MB, and 38 % fewer for one with 300 documents. JSON takes 15 % fewer for three large stubs, and 5 % fewer for 300 small ones. On 2026-12-30 both linkers agreed about 400 random stubs of
versions 1 to 4 and 300 of version 5, for three targets, wherever both accept them.

### Cutting sections into pieces

The Lean linker always cuts sections at symbols and around records (`ObjectFile.divide`). Bald cuts there too for `-dead_strip`, and otherwise only around what can be merged. So each
of Bald's pieces is a run of the Lean linker's. `bald_macho_atoms` proposes the offsets, and `bald_macho_atom_cut::cut` cuts.

`read_split_ok` in [MachoCutSplit](../verification/aeneas/MachoCutSplit.lean) proves about the Rust, for an object that both linkers accept and each way of proposing offsets
(`CutFrom` in [MachoLinkBaldPieces](../verification/MachoLinkBaldPieces.lean)):

- The pieces of a section follow each other, start only where an atom of the Lean linker does (`Atomic`), and are numbered in order over the whole object.
- Each piece has its part of the contents, and an alignment that fits its address.
- Its relocations are the Lean linker's fixups in its range, in the same order (`piece_fixups`). One that named a section names the piece with the same address.
- Every symbol goes to the piece that has its address.
- An empty section has one piece.

Two offsets are exceptions in `Atomic`:

- A symbol at the end of a section (Rust's `compiler_builtins` has such labels) has an empty piece in Bald. The Lean linker leaves it to the last atom.
- Bald cuts a zero-filled section over 2 GiB at its symbols, also in an object without `MH_SUBSECTIONS_VIA_SYMBOLS`. ld64 does so too. The Lean linker keeps it whole.

The proof has two halves. `offsets_ok` says that every proposed offset is at a record or a symbol (`Proposed` in [MachoLinkBaldCuts](../verification/MachoLinkBaldCuts.lean)), and
`kept_ok` that Bald only cuts sections that the Lean linker divides. `Proposed.starts` compares that with `divide`. The proof is in the direction above only: it doesn't say that Bald cuts
everywhere it could. Where a relocation names a section without telling an address, the section stays whole (`protect_ok`), also for `-dead_strip`.

The proof led to three corrections of Bald, all for unusual objects:

- When identical functions are merged, a weak symbol let its exception table be cut in an object without `MH_SUBSECTIONS_VIA_SYMBOLS`.
- A weak symbol inside a string, a number or a `__cfstring` record cut the record in two.
- A section called `__cfstring` was cut every 32 bytes in every segment, and even if its type says that it holds strings or numbers.

On 2026-12-30 a temporary build agreed with the Lean linker about the pieces of the 793 objects, for all five ways of proposing offsets. Each one was a run of the
Lean linker's, with the same fixups and symbols.

### Loading archive members

[bald-macho-driver-selection](../crates/bald-macho-driver-selection/src/lib.rs) decides which archive members a link needs, and in what order. It gets a number for each name
that members define. Proved about the Rust is that Bald loads the members that the Lean linker chooses (`Resolved.run`), in the same order:

- `round_is` in [MachoLoadLink](../verification/aeneas/MachoLoadLink.lean): if no object follows an archive, `extract` finds them. In the image they come after the objects, in the order in which `extract` gives them.
- `round_line`: on any other command line, `ordered::extract` gives all files in the order of reading. In the image they have the order of the command.
- `run_reads` in [MachoLoadRounds](../verification/aeneas/MachoLoadRounds.lean): those are the files that the Lean linker reads (`Reads`), in both orders. The order of reading decides between weak definitions.
  The Lean linker reads a file of its own after all others, if a link needs selector stubs or a record in `__objc_imageinfo`. It makes no difference to the others (`without_last` in [MachoLoadLast](../verification/aeneas/MachoLoadLast.lean)),
  unless an archive has `_objc_msgSend`.

The steps:

1. [MachoLoading](../verification/aeneas/MachoLoading.lean) is the Lean linker's walk on plain numbers. Both functions follow it and never panic (`extract_is` in [MachoLoadAll](../verification/aeneas/MachoLoadAll.lean) and
   `ordered_is` in [MachoLoadListed](../verification/aeneas/MachoLoadListed.lean)). They share the proof of the inner loop (`follow_is`), which works for any way of keeping names that is `Lawful`. `extract_is` also covers members
   that are loaded because of tentative names (`forced`).
2. `go_is` in [MachoLoadWalk](../verification/aeneas/MachoLoadWalk.lean) proves that this walk and `Choosing.walk` load the same files step by step.
3. [MachoLoadRun](../verification/aeneas/MachoLoadRun.lean) and [MachoLoadMixed](../verification/aeneas/MachoLoadMixed.lean) apply that to command lines.

Objects can ask for more archives (`LC_LINKER_OPTION`). Then the driver calls `extract` again, with the files that it has read, the archive members that are left, and those of the new archives. The Lean linker begins from
the start with all archives. `loop_is` in [MachoLoadRounds](../verification/aeneas/MachoLoadRounds.lean) proves that any number of such rounds (`Loop`) gives the same files in the same orders, on any command line. That the
loop in `bald-macho-driver-load` is a `Loop` is read, not proved: it hands on the files in the order of reading and keeps the order of the members, and what an object asks for comes after the command line.
Links in which objects ask for a file that is loaded whole, or in which a member replaces tentative storage before the last round, are left out.

They assume that archives come in the order of their places, that a name's number leads to the first member that defines it, unless an earlier library has the name, and that no member replaces a tentative name
(`Rules.overrides`). Links where no name is left with only tentative storage never have one, so `run_reads` holds for them under these rules too (`run_idle` in [MachoLinkIdle](../verification/MachoLinkIdle.lean)).

[bald-macho-archive-numbers](../crates/bald-macho-archive-numbers/src/table.rs) gives the names those numbers, in a hash table. That is proved too:

- [MachoNameNumbers](../verification/aeneas/MachoNameNumbers.lean): on one thread, `number_all` numbers names in the order in which they come first, and knows the first member of each (`number_all_is`).
  `find` finds the number of a name, or that it has none (`fits_find`).
- [MachoNameWorld](../verification/aeneas/MachoNameWorld.lean): these are the numbers, definers and definitions of the world above, if Bald reads the same names from a member as the Lean linker (`Reads`).
- Links with 16,384 definitions in archives and several threads fill one table together. [MachoNameInsert](../verification/aeneas/MachoNameInsert.lean) proves `insert` for any order of the threads'
  steps. What it takes from Rust's atomics is in `Contract`: a load may see an older number, but a slot keeps its name. So in the end each name has one slot, with the place of its first definition (`threads_is`).
  Then threads turn these places into numbers. [MachoNameThreads](../verification/aeneas/MachoNameThreads.lean) proves that this gives the same as one thread (`passes_are`), although a thread may read a slot in
  which another has put the number already: a number is never above the place of the first definition, so no later definition takes itself for the first (`test_is`). What each pass writes is stated in `Passes`,
  since Aeneas doesn't translate the parallel iterators.

`driver_is` and `driver_line` in [MachoNameDriver](../verification/aeneas/MachoNameDriver.lean) join this with `round_is` and `round_line`. What the driver has to pass is there in plain lists of names (`Passes`, `PassesLine`):
what each file defines and refers to, the names of the command, and the first definers without those that a library hides (`Hides`).

What the driver puts in those lists is proved in three more places:

- [MachoLinkage](../verification/aeneas/MachoLinkage.lean): [`linkage`](../crates/bald-macho-object-checks/src/linkage.rs) says what a symbol means to the search. Bald asks it both when it parses a file and when it
  only scans an archive member. `search` goes through the symbols of a file for both. The names that it takes as
  defined and as wanted are those of the Lean linker (`file_is`), if a link has no output of LTO. Undefined symbols have section 0, or else Bald takes no notice of them.
- [MachoShadow](../verification/aeneas/MachoShadow.lean): [`shadow`](../crates/bald-macho-driver-selection/src/shadow.rs) keeps the first library that exports each name other than weakly. Bald enters the exports that
  several stubs share only once if it can (`firsts_are`). It loads no member for a name just when the Lean linker takes the name from a library before the archive (`hides_is`). That is `Hides`, without `-bundle_loader`.
- [MachoLists](../verification/aeneas/MachoLists.lean): [`lists`](../crates/bald-macho-driver-selection/src/lists.rs) makes the lists of numbers from these names (`passes_hold` for `extract`, `line_holds` for
  `ordered::extract`). The driver calls one of its functions for each file, on any thread, and joins the results with iterators of Rust's standard library. It sorts the files by their places on the command line, which
  gives only one order (`sorted_is`).

[MachoListsExample](../verification/aeneas/MachoListsExample.lean) goes through all of this for an object and two archive members, from the names of the files to the members that are loaded.

Names are compared by their hashes first. When Bald parses an object, it keeps the length, the first byte and the hash of each name's own bytes (`measured` in
[MachoNamesMeasured](../verification/aeneas/MachoNamesMeasured.lean)), so names with the same bytes have the same hash.

Not proved yet:

- later rounds if an object follows an archive;
- calls that pass on a selector (`_objc_msgSend$`). They can load an archive's own `_objc_msgSend`, which the proofs leave out. Bald loads it at the first such call, in the same order as Apple's new linker in all ten cases tried
  on 2026-12-30. The Lean linker loads it after everything else, so the same files come in another order;
- that `sym_name_hashed` finds the hash of a symbol by its address in the object's table.

### From loading to the later steps

[MachoSelected](../verification/aeneas/MachoSelected.lean) leads from the walk that Bald follows to `Selected.Fits`:

1. For every command, the Lean linker's choice ends with one run on all files that it has found (`jobOf_ends` in [MachoLinkEnds](../verification/MachoLinkEnds.lean)). In that run archives come in the order of their places, each
   file offers what it defines, and the only file of the linker's own that comes last asks for nothing but `_objc_msgSend`.
2. `chose_reads`: so if the command is `Plain`, the walk reads the files of the link, and `Ordered` says which one each is. `Plain` has three conditions: no member replaces tentative storage, the image has the order of the
   command if an object follows an archive, and no archive has `_objc_msgSend` if the link needs selector stubs.
3. `Ordered.fits` gives `Selected.Fits`, if each of Bald's objects stands for its file ([`parse_ok`](#reading-objects)) and the names mean the right things ([`names_fit`](#which-definition-a-name-has)). `Ordered.stands` gives
   what the proofs about names assume of the objects (`Objects`).

The Lean linker gives unwind records in `__eh_frame` relocations, and for those a file gets new symbols that only it sees. So a file of the link isn't quite what Bald read (`Held.Means`). `Held.Reads` in
[MachoLinkGrown](../verification/MachoLinkGrown.lean) allows for that, and proofs about files of the link should use it.

**All steps together.** `selected_fits` in [MachoSelectedNames](../verification/aeneas/MachoSelectedNames.lean) gives `Selected.Fits` from what the proofs about reading, loading and names say, and `all_fit` in
[MachoSelectedNamesExample](../verification/aeneas/MachoSelectedNamesExample.lean) goes through all of it for two objects with two aliases and a selector stub. What it still takes from elsewhere:

- that the arguments give the walk the same files, names and libraries, and that the driver's loop does the [rounds](#loading-archive-members) of `Loop`;
- that Bald's tables of definitions, tentative storage and libraries hold what is said of them (`Begins`): their entries come from threads and maps, each proved by itself;
- what no compiler makes ([below](#which-definition-a-name-has)): objects with aliases of their own, or with labels that Bald ignores.

Left out are links in which objects ask for a file that is loaded whole, or in which an archive has `_objc_msgSend`, and those in which a member replaces tentative storage (`load_overrides`). Aeneas can't translate the choice
of these members as it is. Bald looks for them in each round and the Lean linker only at the end, so the two can choose differently if objects ask for more archives.

Links with `-alias` are covered from the names on, but not by `chose_reads`: the Lean linker makes an object for the aliases, which Bald doesn't have.

### Which definition a name has

A name gets its first strong definition, or else its first weak one, in the order of the files. [`choose`](../crates/bald-macho-symbol-plan/src/choose.rs) finds it for objects that
threads read in any order: each name keeps the least position of its definitions, where every weak one comes after every strong one.

- [MachoLinkChoice](../verification/MachoLinkChoice.lean): that is what the Lean linker's table makes of all definitions of a name (`winner_best`). Tentative storage counts only without them.
- [MachoNameChoice](../verification/aeneas/MachoNameChoice.lean): what `offer` does with one definition (`offer_is`). From that follows what all threads leave together (`chosen_are`), what Bald reads from it
  (`choice_is`), and that it notices a name with two strong definitions, and only then (`repeated_is`). `Joined` is what these take from Rust's atomics.
- [MachoNameChosen](../verification/aeneas/MachoNameChosen.lean): so Bald binds the name to the Lean linker's choice (`chosen_same`), if its definitions are those of the files (`Stand`).

Tentative storage gets the largest size and the strictest alignment of all files, and is hidden if the largest is (`all_is` in
[MachoTentative](../verification/aeneas/MachoTentative.lean)). If no file states an alignment, the size gives one (`alignment_is`). That is proved for the usual `-max_default_common_align`, the only one that
the claim knows.

Bald counts the same symbols of an object as definitions as the claim, and finds the same ones weak and hidden (`defines_is` and `kind_is` in [MachoNameKinds](../verification/aeneas/MachoNameKinds.lean)).
Left out are weak numbers (`N_ABS`), which Bald and LLD take for strong, and visible weak symbols whose names begin with `l`, which they hide. No compiler makes these.

[`settle`](../crates/bald-macho-aliases/src/settle.rs) then gives each `-alias` the meaning of its target, in whatever order they are listed (`settle_is` in
[MachoAliasChains](../verification/aeneas/MachoAliasChains.lean)). So a name means to Bald what the name at the end of its chain does, which is what the Lean linker says (`means_same` in
[MachoAliasNames](../verification/aeneas/MachoAliasNames.lean)). Those whose chain leads nowhere are left over. Bald warns about them.

**All together.** `names_fit` in [MachoNamesFit](../verification/aeneas/MachoNamesFit.lean) gives what the later steps take from selection (`Selected.Fits.names`), if the tables say the right thing about each name that is
no alias (`Right`):

- `run_from` in [MachoLinkChosen](../verification/MachoLinkChosen.lean): the finished table of the Lean linker has, for each name, the winner among all definitions in the order of reading. That holds for every way to load files
  (`Rules`).
- `listed_is` in [MachoNamesListed](../verification/aeneas/MachoNamesListed.lean): the rows that Bald counts are the definitions of these files, in the same order, if its objects stand for the files, which
  [`parse_ok`](#reading-objects) proves.
- `right_is` in [MachoNamesRight](../verification/aeneas/MachoNamesRight.lean): so tables that hold what the steps above say (`Tables`) are `Right`.

They assume that no object defines a name that the linker's own files define, that an alias in an object (`N_INDR`) is the one that counts for its name, and that there are no weak numbers and no weak labels as above.
On 2026-12-30 that held in all 181 links of the corpus that the Lean linker accepts. Only links with `-alias` have aliases there. Linkers differ where an object's alias competes with another definition of its name: for the Lean linker
the alias is a strong definition, for Bald it is as weak as its target, and for LLD the other definition always wins. Two files with the same alias are an error only for the Lean linker. No compiler makes such
objects, so the claim keeps the Lean linker's rule. Hand-written ones don't get a wrong program unnoticed: in the cases tried that day, Bald gave an error for an alias and a strong definition of the same name, and for one with a weak definition it did as LLD.

A name that no file defines comes from the first library that doesn't have it weak, or else from the first one that has it. `library_is` in
[MachoProvide](../verification/aeneas/MachoProvide.lean) proves that Bald and the Lean linker take the same library, if they go through the same exports in the same order. A program given by
`-bundle_loader` comes before all libraries, but only if it doesn't have the name weak where a library has it otherwise (`loaded_is`).

Bald keeps the results in tables from names to anything else, [`NameMap`](../crates/bald-macho-name-map/src/lib.rs). [MachoNameMaps](../verification/aeneas/MachoNameMaps.lean) proves that this is a map: `get` returns
the value that `insert` last gave a name, until `remove` takes it out (`get_is`, `insert_is`, `remove_is`). It holds for names below 2^31 and fewer than 2^32 entries. `from_distinct`, which threads fill together, isn't covered.

[`globals`](../crates/bald-macho-symbol-plan/src/globals.rs) finishes the table of definitions before the aliases: an `-alias` takes out a weak definition of its name, the names of the Mach header come in, and with
`-dead_strip` numbers go that nothing kept refers to (`table_is` in [MachoGlobals](../verification/aeneas/MachoGlobals.lean)). So the tables hold what `right_is` asks for (`tables_hold` in
[MachoNameTables](../verification/aeneas/MachoNameTables.lean)). That assumes that no object defines a name of the header, and that objects refer only to the one for this kind of image. Bald and LLD have no
other, but the Lean linker takes all.

[MachoSymbolsExample](../verification/aeneas/MachoSymbolsExample.lean) and [MachoNamesExample](../verification/aeneas/MachoNamesExample.lean) go through these steps for two objects with each kind of name, two aliases and a stub that
passes on a selector.

The entries of that table come from threads that ask `choice` about each definition. So each name with definitions has exactly one entry, for the one that it gets (`entries_are` in
[MachoNameChoice](../verification/aeneas/MachoNameChoice.lean)).

Not proved: that Bald adds the aliases of objects to the list. The claim also has no rule for two kinds of external symbols that Bald takes for no definition, as ld64 does (`ignored_label`): those in `__LLVM`, and those in
sections of constants whose names begin with `l` or `L`. No compiler makes these. If another object refers to one in `__cstring`, Bald and LLD both say that it is undefined.

### What stays

[MachoLiveStage](../verification/aeneas/MachoLiveStage.lean) proves the stage `Keeps` of the walk that `-dead_strip` does in [bald-macho-live](../crates/bald-macho-live/src/walk.rs)
(`kept_all`), under the assumptions below. `Needs` is the least that a program needs by the claim, and the proof says that Bald has marked all of it. Bald can keep more. The layers:

- [MachoLinkWalked](../verification/MachoLinkWalked.lean), plain Lean: the graph of the walk by Bald's records (`Walked`). If the marks lead only to marked atoms
  (`Closed`), the stage follows (`Closed.stage`). `points` proves that a field leads where a record of Bald's atom does.
- [MachoLiveStep](../verification/aeneas/MachoLiveStep.lean): the translated `expand` asks for all that an atom refers to (`expand_exact`): atoms, names, literals that an offset leads to, and what its frames name.
- [MachoLiveRun](../verification/aeneas/MachoLiveRun.lean): when the workers of a scope have ended, the marks are closed (`walk_exact`), for any number of workers. What a worker hears from the marks
  is arbitrary, except that a mark is found set only if a worker set it or it was set before. So the proof needs no order of the steps.
- [MachoLiveSettle](../verification/aeneas/MachoLiveSettle.lean): a section marked `S_ATTR_LIVE_SUPPORT` stays if something that it refers to does. The rounds go on until none is left that should join (`settle_exact`).

What it assumes:

- **Rayon and atomics** (`Runs`, `Logged`): a scope runs each of its jobs to the end, and of those that set a mark, one alone hears that it is new. `Walk`, `Shared`, `Spawner` and `Waking` connect the
  proved functions with them, and are read, not proved.
- **The start** (`Starts`): the walk starts with the claim's roots and what the command asks for, which is mostly proved, see below. `UnwindEdges` has the personality function and exception table of each
  function, which is proved for functions with compact records.
- **Names** (`Agrees`): an alias of tentative storage has to use its name, and an offset that leads from one string to another has to be known (`additional_target`). That each name leads
  to the atom with its definition (`Agrees.leads`) is proved, see below.
- **Reading and cutting** (`Reads`, `Knows`): the atoms, records and symbols are those of the files. `reads_of` in [MachoLinkWalkedReads](../verification/MachoLinkWalkedReads.lean) proves for each object
  (`Parts.Reads`) that this follows from what is proved of [reading and cutting](#cutting-sections-into-pieces), although Bald then merges `__objc_imageinfo` and completes `__eh_frame` (`Merged`). It assumes that
  no alias is local, that no zero-filled section over 2 GiB is cut in an object without `MH_SUBSECTIONS_VIA_SYMBOLS`, and what the next item says about empty atoms.
- **Unusual references** (`Reads`, `Plain`): nothing refers to unwind records, no record leads to an empty atom at the end of a section, and `S_ATTR_LIVE_SUPPORT` isn't on something that refers to
  a selector stub or an alias of tentative storage.

A patched Bald printed its atoms, records, marks and names on 2026-12-30, and a Lean program compared them with the claim's link, always with `-dead_strip`: for the 179 links of the corpus that succeed and
1,389 random ones. The assumptions about the start, names, reading and references held in all of them. If a mark, a name, an atom or a record is changed in what Bald printed, one fails, apart from records in
`__compact_unwind`. That comparison withdrew four assumptions that real links don't meet, before they came here:

- An object can define an alias itself (`.set`), so a record can name one.
- Bald has put `__objc_imageinfo` of all objects into one section by then.
- Rust's `compiler_builtins` has symbols at the end of a section, which have an empty atom in Bald and none in the Lean linker. That broke two assumptions.

**The walk's own table of names.** The walk looks names up before the link gives them their meaning, in [bald-macho-live-definitions](../crates/bald-macho-live-definitions/src/lib.rs). `leads_is` in
[MachoLiveNames](../verification/aeneas/MachoLiveNames.lean) proves that this leads to the same definitions. Each object offers the names that it defines in its atoms, with numbers that put all strong
definitions before the weak ones (`offer_exact` in [MachoLiveNamed](../verification/aeneas/MachoLiveNamed.lean)). The least number of a name wins. Several threads keep it in an atomic and look
up its atom in the end (`target_exact`). One thread keeps only the atom, since the first strong definition, or else the first weak one, has the least number (`first_is`). Among the definitions in sections, the least is the one that [the link's table](#which-definition-a-name-has) has, if that is in a section (`chosen_is`). Aliases go through the same `settle`
as the link's. `leads_is` assumes what the proof of the link's table does, and:

- that the least number stays (`Table`), which is what an atomic minimum does, and that `settle` keeps the meanings and the waiting aliases as its two parameters should (`Settled`). Both are read, not proved;
- that the walk's objects stand for the files (`Stands`). `shares_is` proves from it that they offer exactly the link's definitions in sections;
- that no name leads to an empty atom at the end of a section.

A walk's worker used to take the definitions of a name out of a shared table. Now names have marks as atoms do, which is as fast. Sections marked `S_ATTR_LIVE_SUPPORT` are tried once more at the
end, and also stay if they use a name that is only used elsewhere, such as tentative storage.

**What each object starts the walk with.** `roots_exact` in [MachoLiveRooted](../verification/aeneas/MachoLiveRooted.lean) proves what is among the roots that `object_roots` in
[bald-macho-live-roots](../crates/bald-macho-live-roots/src/lib.rs) finds (`Rooted`):

- the atom of a definition that is pinned, or that other images may find. For a weak one that is the atom of the definition that the link chose;
- the atom of a replaced weak definition that is pinned or asked for, if a name that counts is there as well;
- each section of initializers or terminators, or that has `S_ATTR_NO_DEAD_STRIP` (`forced`), and most sections of an object without `MH_SUBSECTIONS_VIA_SYMBOLS` (`whole`), unless replaced definitions alone
  name them (`Only`);
- the name of tentative storage or of a number that is pinned or that other images may find, if no atom defines it.

It assumes that the names have the numbers that the table gives them, and what `collect` tells it of the command: which symbols other images may find, and which are labels (`Inputs`).
In [an example](../verification/aeneas/MachoLiveRootExample.lean) all of it holds: a replaced definition with a second name, and initializers.
Tests by a section's name (`root_by_name`, `cut_by_structure`) are not translated.

`started` in [MachoLiveStarted](../verification/aeneas/MachoLiveStarted.lean) puts the roots of all objects together (`Walked.Rooted`), and
[MachoLinkRooted](../verification/MachoLinkRooted.lean) proves that they include the roots of the claim (`Walked.Rooted.roots`, for `Starts.roots`). The names that the command asks for have marks from the start,
so what they mean stays (`Walked.Closed.asked`, for `Starts.asked`). That needs, for each root of the claim (`Fits`):

- its symbols lie in the same atom of Bald, and the walk's table has the definitions that the link chooses, as `leads_is` proves;
- if all names of an atom lose, then so do those of each piece in it;
- if other images may find a definition that the link chose, then one of its copies is neither hidden nor `.weak_def_can_be_hidden`.

**What Apple's linkers drop.** On 2026-12-30 the new and the classic linker of Xcode 16.4 linked small objects with `-dead_strip`, on arm64 and x86-64 Macs. Nothing referred to the data:

| Data | Without `MH_SUBSECTIONS_VIA_SYMBOLS` | With it |
| --- | --- | --- |
| Plain data | Stays | Goes |
| Interposing tables, `S_THREAD_LOCAL_INIT_FUNCTION_POINTERS` | Stay | Go |
| Pointers to initializers | Stay | Stay |
| Non-lazy pointers, `__objc_classrefs`, `__objc_nlclslist`, `__objc_nlcatlist` | Go | Go |
| `__objc_classlist`, `__objc_catlist`, with real classes | Go: the class and the category are missing at run time | Go |
| `__objc_superrefs` | Stay with the classic linker | Go |
| Literal pointers | Stay with the new linker. The classic one refused the object | Go with the new linker |

All of it stays if the section has `S_ATTR_NO_DEAD_STRIP`, except that the new linker still drops `__objc_classrefs` and non-lazy pointers. Compilers set it for lists of classes. `REFERENCED_DYNAMICALLY` on
a local symbol pins its data in the classic linker only. Bald drops what both drop, and where they differ it keeps the data.

**What a function needs by its unwind records.** A compact record names a function, its exception table and its personality function. `edges_exact` in
[MachoUnwindEdges](../verification/aeneas/MachoUnwindEdges.lean) proves of [bald-macho-unwind-graph](../crates/bald-macho-unwind-graph/src/lib.rs) that each function then leads to its table, and to
its personality function if that has no name for other files, for all records of 32 bytes in an object (`Kept`). It takes as given that sorting the relocations keeps the first one at each address (`Orders`), and
that the names of sections tell which ones have records. The walk itself follows personality functions with a name for other files.
In [an example](../verification/aeneas/MachoUnwindEdgesExample.lean) three functions have records, and all of it holds.

From that, `Walked.Closed.compact` in [MachoLinkHandlers](../verification/MachoLinkHandlers.lean) proves for each kept function with a compact record that the walk keeps what the claim's `Link.handlers`
says. It takes three facts about Bald (`Walked.Unwinds`) and three about the link:

- `edged` in [MachoUnwindEdged](../verification/aeneas/MachoUnwindEdged.lean) proves that the edges are those of the records (`Edged`). It assumes that `__eh_frame`, whose turn is next, only adds edges;
- `unwinds` in [MachoLiveUnwinds](../verification/aeneas/MachoLiveUnwinds.lean) proves that the walk follows the edges and uses all names of personality functions in a section with records;
- such a section has to be a root, which it is as part of `__LD` (`root_by_name`, read and not translated);
- Bald has all records of a section in one piece (`UnwindTable`). `table_of` proves the rest of that from `CutFrom`;
- compilers write one pointer in each field, about a place in a section (`Pointers`, `Pieces.Tidy`), and addresses in an object are below 2^63.

All of it holds in [a link](../verification/MachoLinkUnwindLink.lean) of `_main` and `own`, where each has a personality function and one an exception table.

Not proved yet: DWARF frames, and links without `-dead_strip`, where only weak copies and literals are left out (`bald-macho-coalesce`).

### Optimization hints

A hint of the compiler names two or three arm64 instructions that make an address and may use it. [bald_macho_loh](../crates/bald-macho-loh/src/lib.rs) replaces
them by cheaper ones, for example `adrp; add` by `adr; nop`, or leaves out an `adrp` that repeats another. `hints_loosened` in
[MachoHints](../verification/aeneas/MachoHints.lean) proves about the Rust that afterwards each piece of an object is as `Hinted` asks:

- `run` says what a group achieves: the value that it leaves in a register, or the access that it makes, with its address and what it stores.
  Each rewrite keeps that. [MachoHintWords](../verification/aeneas/MachoHintWords.lean) proves what the single words mean, and
  [MachoHintGroups](../verification/aeneas/MachoHintGroups.lean) that the groups do the same.
- [MachoLinkHints](../verification/MachoLinkHints.lean) and [MachoLinkHintAreas](../verification/MachoLinkHintAreas.lean) follow from one hint to all hints of an object: groups first, then repeated
  pages, and each piece on its own.

`object_hints` in [MachoHintObject](../verification/aeneas/MachoHintObject.lean) says it for a whole object and the bytes of the image: each section that has
code there is as `Loosened` asks, and no byte changes but those of instructions that hints name. So the part of `bald_macho_loh` that finds, reads and stores
instructions is proved too: [MachoHintFind](../verification/aeneas/MachoHintFind.lean) finds the section of an address, also if it remembers the last one,
[MachoHintSlot](../verification/aeneas/MachoHintSlot.lean) finds a slot, and [MachoHintCode](../verification/aeneas/MachoHintCode.lean) puts both together (`code_lawful`).

It assumes:

- **No instruction belongs to two groups** (`Separate`), and hints name whole instructions.
- **Layout** (`Setting.Sound`): code sections don't overlap, neither in the object nor in the file, and lie below 2^62. A slot in `rebased_slots` is
  outside of the code, and dyld only adds the slide to what it holds. The table of placements can be read
  ([`placement_get`](../verification/aeneas/MachoPlacedAt.lean)).
- Hints of different objects are about different bytes, since Bald carries them out at the same time. Folded functions are skipped for that reason.
- `ImageMut`, which hides a raw pointer, reads and writes the bytes that it is asked for.

On 2026-12-29 a temporary build of Bald checked this in [the corpus](macho-programs.md) on Linux: 14,956 hints in placed code, 166 slots, no exception.
An image that meets all of it at once is in [MachoHintExample](../verification/aeneas/MachoHintExample.lean).

### Addresses

[MachoLinkBaldAddresses](../verification/MachoLinkBaldAddresses.lean) says in plain terms how atoms lie in output sections and these in segments (`Packed`, `Stacked`, `Arranged`), and
proves what follows for the image: an atom's address leaves the remainder that it asks for (`Arranged.seat`), and no two atoms share a byte (`Arranged.apart`). Proved about the Rust:

- `append` in [bald-macho-section-merge](../crates/bald-macho-section-merge/src/lib.rs) puts an atom behind the others in its section (`append_keeps` in
  [MachoAppend](../verification/aeneas/MachoAppend.lean)). Both ways to merge sections use it, the one for many threads and the other.
- `settle`, which merges on one thread, gives each atom of its list a place (`settle_is` in [MachoSettle](../verification/aeneas/MachoSettle.lean)). `MachoPlacements` has the same place, and no
  other atom has one. The output section has the names that `section_names` gives, the same type or one that may share a section with it, and says that it has code if the atom does (`Suits`).
  The room is at least the atom's size, also in an incremental image.
- That section is one that the claim allows (`names_in` and `kind_in` in [MachoHouse](../verification/aeneas/MachoHouse.lean)), if no option renames sections.
- `place_folded` puts a folded atom where its representative is, and `place_within` moves an atom that shares only a part of another ([MachoFolded](../verification/aeneas/MachoFolded.lean)).
- `stack` in [bald-macho-layout](../crates/bald-macho-layout/src/lib.rs) gives the sections of a segment addresses behind each other (`stack_bands` in
  [MachoStack](../verification/aeneas/MachoStack.lean)). `__TEXT` and the segments of data use it.
- `layout` gives every output section an address (`layout_is` in [MachoPlaced](../verification/aeneas/MachoPlaced.lean)): no two share a byte, each is aligned, the segments lie on pages of their own
  behind each other with their sections inside, and the atoms keep their seats (`Arranged`). For that, its steps are functions of their own. `adjust`, `align_threads` and `reserve` only make sections
  larger and more aligned, and rename at most `__DATA` to `__DATA_CONST` ([MachoGrown](../verification/aeneas/MachoGrown.lean)). `order` has every section once
  ([MachoSorted](../verification/aeneas/MachoSorted.lean)), `groups` puts each into the segment with its name ([MachoGroups](../verification/aeneas/MachoGroups.lean)), and `place` gives the addresses.
  [MachoLayoutExample](../verification/aeneas/MachoLayoutExample.lean) runs all of them on three sections.

`folded_is` assumes that no representative is folded itself, and `settle_is` that names of sections fit into 16 bytes. In an incremental image, atoms are assumed to be smaller than 2^50 bytes.
On 2026-12-30, a temporary build of Bald compared this with its tables in all 2,277 links of the Mach-O tests, 168 of them with folds. All fit, and each atom that is kept had a place. With `--icf=all`,
functions of different alignment can share an address, which then has the strictest alignment of all copies. ld64.lld 18 does the same: for two functions of 4 and 128 bytes alignment, in either order of
the files, both linkers chose the same addresses. The Lean linker doesn't support that option.

The functions that these proofs are about are a temporary split of Bald's `merge` and `layout`, because Aeneas refused the originals. See [stream 156](lean-linker-roadmap.md#stream-156-mach-o-addresses).

Not proved yet: the merge with many threads, that the list has each kept atom, and that what the linker adds between merging and layout leaves the atoms alone. Then `Laid`, `Places` and
`Assigned.Fits` follow.

### Header and load commands

`header_asked` in [MachoHeaderStage](../verification/aeneas/MachoHeaderStage.lean) proves the stage `Asked` about `write_commands` in
[bald-macho-commands](../crates/bald-macho-commands/src/lib.rs): if it succeeds, what the system finds in the file is what the command asks for. The
libraries in the image are those of the writer's list, in its order and with its versions. The proof has three parts:

- [MachoLinkLoads](../verification/MachoLinkLoads.lean) and [MachoLinkCommands](../verification/MachoLinkCommands.lean) say what the checker reads from load
  commands with given numbers (`read_view`), and [MachoLinkBaldHeader](../verification/MachoLinkBaldHeader.lean) that this is what `Asked` wants.
- `commands_written` in [MachoCommandWhole](../verification/aeneas/MachoCommandWhole.lean) says that the Rust writes these commands.
- `stamp`: a file with another UUID is still right. Bald fills that in when it signs, with `put_uuid` (`uuid_put`) at the place that `write_commands` returns.

It assumes `Stands`: the writer gets the kind, platform, name, versions, run paths and flags of the command, sections are listed under the segment that they
name, and names have no zero byte. The file has to be [`Readable`](#reading-the-file). Options that the claim leaves out are left out here as well (`Plain`).

Intel images for simulators before iOS and tvOS 13 and watchOS 6 name the device's platform, as LLD's do. The claim allows that (`Job.platforms`).

### Pointers for dyld

`pointers_right` in [MachoSlotStage](../verification/aeneas/MachoSlotStage.lean) proves the stage `Pointers` and the cells of `Assigned.Written` about `plan` in
[bald-macho-finish-dyld](../crates/bald-macho-finish-dyld/src/lib.rs), for 64-bit images that dyld can move. In steps:

| Function | What it does | Theorem |
| --- | --- | --- |
| `collect_pointers` | One request for each pointer in the objects, and no other | `found` in [MachoPointerFound](../verification/aeneas/MachoPointerFound.lean), `table_right` in [MachoPointerStage](../verification/aeneas/MachoPointerStage.lean). The pointers are the Lean linker's: `finds` and `others` in [MachoPointerPairs](../verification/aeneas/MachoPointerPairs.lean) |
| `Slots` | One request for each cell of the linker | `share_is`, `slide_is`, `globals_is` and `threads_is` in [MachoSlotNamed](../verification/aeneas/MachoSlotNamed.lean) and [MachoSlotRows](../verification/aeneas/MachoSlotRows.lean) |
| `Coalesced` | Names that images share get the form that dyld's version needs | `chain_is` and `repeat_is` in [MachoSlotMerge](../verification/aeneas/MachoSlotMerge.lean) |
| `plan` | All of these reach the encoding, each once | `plan_is` in [MachoSlotPlan](../verification/aeneas/MachoSlotPlan.lean) |
| `build_impl` in bald-macho-chained | Orders the segments, numbers the imports, writes the chains and the table | Waits for [stream 157](lean-linker-roadmap.md#shared-parts): Aeneas can't translate it. One segment's chains are proved (`segment` and `segment_ends` in [MachoChainedSegment](../verification/aeneas/MachoChainedSegment.lean)) |
| `plan_chained`, `build_chained` | Each request gets one place in the chains, with its name's number, and a pointer into this image the address that the image holds | `planned_is` in [MachoSlotFixups](../verification/aeneas/MachoSlotFixups.lean), `chained_read` in [MachoSlotChained](../verification/aeneas/MachoSlotChained.lean) |
| `encode_rebase_for_width`, `encode_bind`, `encode_weak_bind` | A reader of the older tables finds these rows, and the definitions that replace a library's | `rebases_right`, `binds_right` and `weak_right` in [MachoTableReads](../verification/aeneas/MachoTableReads.lean), `classic_read` in [MachoSlotTables](../verification/aeneas/MachoSlotTables.lean) |

[MachoLinkBaldRequests](../verification/MachoLinkBaldRequests.lean) proves what dyld does with such requests in either form, and [MachoLinkBaldStage](../verification/MachoLinkBaldStage.lean) goes on
from there to the claim. Taken as given:

- The tables are in the file where the header says, and it describes the segments as they are (`Filed`, `Filled`). For the older tables there are at most 16 segments, and the tables fit into
  memory (`Small`).
- bald-macho-chained writes chains and a table in which a reader finds the pointers that it was asked for, if its caller sees to what `Sound` says (`Encoder`, with `Reads` in
  [MachoChainedWanted](../verification/aeneas/MachoChainedWanted.lean)). Commit b413d24d0d has a proof for a form of that crate that Aeneas can translate, which isn't Bald's now. It has to be moved
  to `build_impl` (`describe_reads` in `MachoChainedWhole.lean` there).
- For chains, segments follow each other in memory and in the file (`Arranged`). Each pointer is in the file. Relocation has put the address of its definition there (`Told`), and nothing changes it
  after the chains are written.
- Each name has one number, and a weak definition of this image has no library (`Tables.one`, `Tables.mine`). Only arm64e has signed pointers.
- Bald's relocations stand for the claim's fields (`Same`). `same_of` in [MachoPointerSame](../verification/aeneas/MachoPointerSame.lean) derives this from three things: what reading and cutting
  prove of each object (`Stood`, mostly `MachoLink.Bald.Cuts`), what the link finds for its sections and symbols (`Sound`), and where layout puts the sections (`Lies`).
  [MachoLinkBaldSites](../verification/MachoLinkBaldSites.lean) finds the cut section of each pointer. Of equal constants in several objects, Bald reads one, and the others ask for the same.
- Bald's tables stand for the names (`Named`, `Tables`). Reading and selection owe that.
- Layout says which symbol each cell is for (`Added`). The bytes of pointers are those of the stage `Fields` (`Stored`).
- A pointer that dyld only moves is for a definition that no other image replaces (`Settled`). Where an alias stands for itself, the explanation of the image has to say so.

The conditions fit real links: on 546 images (programs of the corpus and random links), the rows that Bald uses were compared with the claim's, and all agreed. That was 10,104 pointers, 4,368 cells and
229 initializers. Links with `--icf=all` weren't checked, because the Lean linker doesn't support that option.

Small examples show that the assumptions hold together. In `righted` in [MachoPointerExample](../verification/aeneas/MachoPointerExample.lean), `collect_pointers` runs on an object with a pointer to
another library and one to itself. `stands` in [MachoSameExample](../verification/aeneas/MachoSameExample.lean) applies `same_of` to the same object. In `finished` in [MachoSlotExample](../verification/aeneas/MachoSlotExample.lean), `plan` runs on such a library with a cell, and dyld finds in the file what the claim
asks for. That one uses the older tables. For chains, `chained` in [MachoChainedExample](../verification/aeneas/MachoChainedExample.lean) runs `chain_segment` on a segment with two pointers.

### Exports

`listed` in [MachoOfferStage](../verification/aeneas/MachoOfferStage.lean) says which names [bald-macho-exports](../crates/bald-macho-exports/src/lib.rs) exports, with addresses and flags.
With it, `exports_right` in [MachoLinkExported](../verification/MachoLinkExported.lean) gives the stage `Exports`. `added` in
[MachoOfferChains](../verification/aeneas/MachoOfferChains.lean) proves that `add_aliases` exports each alias as what its chain leads to, in whatever order they come. Taken as given:

- Reading and selection owe what the tables hold (`Offering.Fits`, `Announced`), and that the trie reads back, which is proved for the trie itself.
- Each alias has one target and no definition of its own, and the claim's table has the end of each chain (`Aliased`).
- An alias of a name without an export, such as a hidden definition, gets what the table of definitions says (`unlisted`). Selection and layout owe that.
- An alias that an object keeps to the image is among the names that Bald hides (`Announced.hides`).
- The table of definitions has each number that something uses (`Offering.Fits.numbers`, with `Link.idle`).

[MachoOfferWitness](../verification/aeneas/MachoOfferWitness.lean) has a small link where all of this holds together.

### Initializers

With `-init_offsets`, [bald-macho-init-offsets](../crates/bald-macho-init-offsets/src/lib.rs) turns the tables of pointers in `__mod_init_func` into offsets.
`convert_is` in [MachoStartOrder](../verification/aeneas/MachoStartOrder.lean) proves that it takes each table that stays once, in the order of the inputs, and each function in it once, by its
place in the table. `write_is` in [MachoStartWrite](../verification/aeneas/MachoStartWrite.lean) proves that the image then holds how far each function is from the header, and that nothing else changes.

`initializers_right` in [MachoStartStage](../verification/aeneas/MachoStartStage.lean) goes on from there to the claim: dyld runs the initializers of the inputs in their order, each once. Taken as given:

- The records of a table are the claim's initializers, and an address that Bald takes for a function leads there (`Reads`). Reading and the places of functions and stubs owe that.
- Layout puts the tables into `__init_offsets` one after the other, and nothing changes that section later.

`called` in [MachoStartExample](../verification/aeneas/MachoStartExample.lean) shows for an object with one initializer that this holds together.

Without that option Bald keeps the pointers, and the stage follows from the one about pointers (`kept_right` in [MachoLinkStarted](../verification/MachoLinkStarted.lean)).

### Reading the file

`header_readable` in [MachoReadableStage](../verification/aeneas/MachoReadableStage.lean) proves the stage `Readable` about the same `write_commands`: dyld, the
kernel and the unwinder can read the file, and find in it what the writer's input says. The claim has two readers for load commands, one that checks
images for dyld and one for the kernel, the unwinder and debuggers. Both find the same (`Commands.read_view` and `Commands.runtime_read`).

[MachoLinkBaldReadable](../verification/MachoLinkBaldReadable.lean) sorts what `Readable` asks for by who owes it (`Commands.readable`):

| Condition | About | Who shows it |
| --- | --- | --- |
| `Marked` | Flags, entry point, and name of a dylib | Proved (`marked`) |
| `Guarded` | What a program may do with its memory | Proved (`guarded`), given that of segments with data (`Sound.access`) and that nothing lies on the first page |
| `Closed` | Tables lie one behind the other in `__LINKEDIT`, which ends the file | Proved (`closed`). `place_follows` in [MachoLinkeditPlace](../verification/aeneas/MachoLinkeditPlace.lean) gives the places, and `CommandLinkedit::new` hands them to the writer (`tables_follow`) |
| `Used.signature` | The kernel accepts each page | Proved for `encode` in [bald-macho-sign](../crates/bald-macho-sign/src/lib.rs) (`signature_accepted` in [MachoSealAccepted](../verification/aeneas/MachoSealAccepted.lean)) |
| `Laid` | Segments and sections are apart, on pages, and in the file | Addresses |
| `Listed` | Pointers, exports, symbols, stubs and initializers | Fields, and pointers and startup |
| The rest of `Used` | Unwind rows, function starts and thread-local variables | Unwinding, and pointers and startup |

On 2026-12-30 all 179 images that Bald makes for the [programs](../verification/macho_link_programs.py) met `Sound`, `Marked` and `Closed`.

The hashes in the signature are those of the file's pages (`paired_are` in [MachoPagePairs](../verification/aeneas/MachoPagePairs.lean), and `rehash` for the pages with the UUID), if
Bald's SHA-256 is right.

By reading only: `emit_parts` in [bald-macho-finish-emit](../crates/bald-macho-finish-emit/src/lib.rs) and `with_strings` in [bald-macho-linkedit](../crates/bald-macho-linkedit/src/lib.rs)
call these functions with each other's results, and the signer gets the size of `__TEXT` and the kind of the image that the writer got.

### Libraries

`libraries_right` in [MachoLibraryStage](../verification/aeneas/MachoLibraryStage.lean) proves the stage `Libraries` about
[bald-macho-dylib-plan](../crates/bald-macho-dylib-plan/src/lib.rs), and `list_is` what its functions do with the list:

| Function | What it does | Theorem |
| --- | --- | --- |
| `combine` | Requests for one install name become one library at the place of the first, with the options of all | `combine_is` in [MachoDylibCombine](../verification/aeneas/MachoDylibCombine.lean) |
| `spread_weak` | Weakens all that only weak libraries pass on, and nothing else | `spread_is` in [MachoDylibSpread](../verification/aeneas/MachoDylibSpread.lean), `spread_all` in [MachoDylibReach](../verification/aeneas/MachoDylibReach.lean), and both together `spread_rows` |
| `unused` | Finds the libraries that no import comes from | `unused_is` in [MachoDylibUses](../verification/aeneas/MachoDylibUses.lean) |
| `weaken_optional` | Weakens a library if the link can do without all that comes from it | `weaken_is`, same file |
| `fulfil_previous` | A library is not needed any more if the image uses the older home of its names | `fulfil_is` in [MachoDylibHomes](../verification/aeneas/MachoDylibHomes.lean) |
| `leaving`, `remove`, `renumber` | Leaves out unused libraries that nobody insists on, and moves the others up | [MachoDylibLeave](../verification/aeneas/MachoDylibLeave.lean), [MachoDylibKeep](../verification/aeneas/MachoDylibKeep.lean) |

[MachoLinkBaldLibraries](../verification/MachoLinkBaldLibraries.lean) goes on from there to the claim. Taken as given:

- The requests are those of the command and its objects (`Lists`), and the older homes are those of the stubs (`Homes`). Reading gives that.
- The image imports only names that Bald counted, with the same mark for those that may be missing (`Imported`). Pointers give that.
- Each name has the ordinal of its library. `plan_with_previous` makes that table, which is part of selection.
- `bald_macho_dylib_merge` joins the names of two libraries and changes nothing else (`Merges`).
- `strip` calls `leaving`, `renumber` and `remove` one after another. It is not translated itself, since it changes the table of ordinals in a closure.

`places_right` gives the libraries of `Assigned.Written`, if a library of the command is looked up at the place of the row that stands for it (`Row.Is`).

The claim says how to load a library in some rare cases, each with a test in `libraries` of [macho_link_claim.py](../verification/macho_link_claim.py). What Apple's linkers do was
checked on a Mac on 2026-12-30, with the new one (ld-1167.5) and `-ld_classic`:

- **Passed on by a weak library:** weakly, as Apple's linkers and Bald do, unless the command names it itself. Other libraries that pass it on and objects that ask for it
  don't change that. LLD loads it strongly.
- **Both weak and re-exported:** re-exported, whichever option comes first, as Bald, LLD and Apple's new linker do.
- **Only unused code can't do without it:** with `-dead_strip`, either way (`insists`). Bald, LLD and Apple's classic linker ask for it, and Apple's new one doesn't.
- **An older home of its names is loaded** (`$ld$previous$`): then the newer one may be left out (`Linked.older`).

### Which library a name comes from

Apple's linkers search the libraries and archives of the command in their order, each together with the private libraries that it passes on, such as `/usr/lib/system/libsystem_malloc.dylib` in libSystem.
Public libraries that others only pass on come after all of them (`Inputs.arrange`, `exports_sorted` in [MachoLinkProvided](../verification/MachoLinkProvided.lean)). So an archive or a library after `-framework Cocoa` can define a name that Cocoa only passes on from AppKit. LLD takes
AppKit's.

If a library's file has names for an older version of another one (`$ld$previous$`), they are searched together with that library.

Among the public libraries that others pass on, the new linker goes level by level from the command. In each level, the libraries that pass on others come by install name, and what each one passes on in the order of its
list, which is sorted in a stub. The classic linker goes by install name alone. Bald does what the new one does. Both ways were measured on a Mac on 2026-12-30 with ld-1167.5 and
ld64-955.13:

What only objects ask for (`LC_LINKER_OPTION`) comes after all of this, in rounds: first the options of the command's own objects, and then those of each archive member that is loaded
later. A round takes its frameworks and then its libraries, each by name, whether they are archives or not. What these pass on follows, before the next round. A library that an option of the
first round names has its place there, even if one of the command passes it on. In later rounds it keeps its earlier place. LLD sorts in the same way, but starts after it has loaded members, and never puts off what a library passes on.

- 92 small command lines, with stubs and with dylibs. Bald takes the same library as the new linker in each, and loads the same ones in the same order.
- 78 small links with options in objects, where Bald takes the same library as the new linker in each. The classic one differs in 7, since it puts off all that libraries pass on to the very end.
- All 6,422 names that several libraries behind AppKit, Carbon or Cocoa have, over these three frameworks and 24 pairs of frameworks of the macOS SDK. The new linker followed the first rule for each name, and the classic one the second.
- The 79 programs of [the corpus](macho-programs.md), among them Swift, Objective-C and Rust, for both processors: Bald and the new linker import each of 5,535 names from the same library.
- `malloc` in an archive after `-lSystem` comes from libSystem, and in an archive before it from the archive.

The load commands are another matter: libraries of the command in its order, then those that objects ask for in any round by name, and then the others by install name. `search` in [macho_link_claim.py](../verification/macho_link_claim.py) has a case for each rule.

[`search`](../crates/bald-macho-dylib-plan/src/search.rs) goes through the levels in Bald. [MachoSearchOrder](../verification/aeneas/MachoSearchOrder.lean) proves that it gives the libraries in the order of the Lean linker's `levels`
(`order_is`), and that each library then has one turn, that of its first request (`all_is`). By reading only: `order` in [bald-macho-library-search](../crates/bald-macho-library-search/src/order.rs) calls it for each
round, and `plan_with_previous` offers the names of the libraries in that order, each older home with the library whose file has its names.

## What is assumed

- The readers of command lines, archives, objects and stubs in Lean say what the files mean.
- dyld and the unwinder work as [the image check](macho-image-check.md) and [the runtime check](macho-runtime.md) describe.
- An optimization hint tells the truth about registers.
- The files don't change during a link (`Snapshot`).

# Long histories of incremental PE links

The [relink fuzzer](../scripts/README.md#relink-fuzzing) edits a generated
program hundreds of times, relinks it through the cache after each edit and
compares the result with a link from scratch. On 2026-12-22 and 23 it ran on PE
files with the [Lean image checker](link-pe-image.md) judging every cached image, and then with
the one that [compares a file with its inputs](pe-link-meaning.md).

## What it covers

Programs for x64 and i386, with lld-link's and MinGW's command lines, and for
ARM64 with lld-link's. Wine runs all but ARM64's. They have

- imports by name through jumps and address slots, delay-loaded imports and,
  for MinGW, imported data;
- exports with their import library, DLLs (ARM64 only), resources, thread-local
  storage, COMMONs, weak symbols, jump tables, archives and symlinked inputs;
- PDBs, control-flow guard tables, `/merge`, `/order`, `/opt:ref` and fixed images.

One more x64 target names the objects as rustc does (`.rcgu.o`). A link takes such a unit as added or
removed where another object's would change the arguments, so its edits that add, remove or archive units patch.

A patch that moves code is compared by what the program prints, its exports,
its resources and its PDB's records: types written out, and each address and
line as the place in an object file that it stands for. An image with a PDB is
also compared by its parts, each relocated field by the place it refers to; that
is all there is for ARM64, so its links always write a PDB. Other links must
match byte for byte, patches in place included.

About a quarter of the links are patches. Most of the rest are full links because
the edit changed the arguments or could change what the archives supply.
`/order` and `/opt:ref` alone prevent patches, so most runs leave them out.

## What it found

| Bug | Effect | Test |
| --- | --- | --- |
| A patch moved `__delayLoadHelper2` but not the linker's calls to it | The program crashed at its next delay-loaded call | `a_moved_delay_load_helper_still_serves_its_thunks` |
| A patch in place kept a PDB's old x86 frame data | Debuggers unwound an edited i386 function by its old size | `i386_patches_in_place_rewrite_fpo_frame_data` |
| A patch adding an import used only through `__imp_` made no jump | The PDB lacked the function's name | `an_import_a_patch_adds_by_its_address_slot_gets_a_jump` |
| A patch gave the thread-local template only the alignment of the changed files | Windows could misalign each thread's copy | `patches_keep_the_tls_alignment_of_a_full_link` |
| Under GNU ld's rules, Bald did not search a library past a member that defines a name weakly | The program got another definition than with GNU ld | `members_with_weak_definitions_do_not_end_the_archive_search` |
| A patch dropped or repeated i386 frame data that name another object's code | The PDB differed from a full link's | `i386_patches_keep_the_frame_data_of_overridden_functions` |
| A patch moved a function that overrides a weak one, whose object's debug records also name it | The PDB gave the procedure and its lines the address of the jump left behind | `records_of_an_overridden_weak_function_follow_the_moved_one` |
| The first edit of an rlib member moved a function to another codegen unit, and a new static function took its place | The jump to the moved function overwrote the static function, so calls to it ran the other one | `a_new_static_function_keeps_clear_of_a_moved_functions_jump` |

The checker of inputs found the alignment and the library search. The comparison with a fresh link had missed them, since
the programs ran all the same, and a fresh link searched wrongly too. This checker also sees where a moved function's jump leads and that pointers to it stay
equal. CI runs a few edits with it on all five targets, in the `histories-pe` job.

Until 2026-12-23 the addresses in PDBs were not compared, and nothing at all
looked at ARM64 code after a patch that moved some.

The image checker refused none of Bald's images. The first three bugs left a well-formed image,
which the comparison with a fresh link caught and the checker cannot. Short runs
with it would therefore add little to CI, which already runs the fuzzer
on all five targets.

One difference is allowed. A patch appends its types to the PDB, so two modules
may describe one variable with different indices of equal types, and the PDB
lists the variable twice.

## Runs

Each seed is 300 edits. The seeds after each fix are new ones.

| Seeds | Minutes | Left out | Patches | Found |
| --- | --- | --- | --- | --- |
| 88 | 21 | `/order`, `/opt:ref`, `--gc-sections` | Not counted | The missing jump, and mistakes in the generator |
| 62 | 40 | The same | 4,729 | Nothing |
| 25 | 9 | Nothing | 384 | The x86 frame data |
| 64 | 41 | The same as the first | 5,037 | Nothing |
| 37 | 14 | Nothing | 864 | Nothing |

Runs with the checker of inputs also left out `/guard:cf`. The first two, with 6 seeds for each target and up to 200 edits, found
the last three bugs. After the fixes, 8 seeds of 300 edits for each target found nothing.

They ran on four cores. The first run stopped a seed at its first difference.
The delay-load bug was found and fixed before it, while the generator was being extended.

## Edits of single features

On 2026-12-23 another search changed small assembly files that each use one feature,
and compared every cached image, import library, symbol table and PDB with a fresh link's.
It covered lld-link for x64, i386 and ARM64, and both MinGW command lines.
Each patch below was wrong, and its test failed before the fix.

| Bug | Now | Test in `incremental_pe` |
| --- | --- | --- |
| Weak references kept or missed an import or an archive member that went or came | Followed | `weak_bindings` |
| A global in an empty section stayed listed at its old address too | Followed | `empty_section_symbols` |
| So did a local label at the end of a section, or an edit of the next object dropped it | Followed | `empty_section_symbols` |
| A name moved to a section that the image drops stayed in the symbol table | Followed | `empty_section_symbols` |
| A DLL that exports every name kept one its archive member had lost | Full link | `dropped_member_exports` |
| The image lacked the DWARF of the first object to have any | Full link | `gained_dwarf` |
| Laying out a grouped table again lost the value of a COMDAT kept for other objects | Full link | `kept_comdat_children` |
| The import library kept `DATA` for a variable that became a function | Full link | `export_kinds` |
| With GNU ld's rules, so it did for a label that gained a function type | Full link | `export_kinds` |
| The symbol table and the PDB kept the old end of a resized pseudo-relocation table | Followed | `pseudo_labels` |
| With `--gc-sections`, a patch dropped an edited object's compressed DWARF (`.zdebug_*`) from the image | Full link | `gained_dwarf` |
| An object before the one whose COMDAT copy the image keeps changed its own copy, and the image kept the old value | Full link | `shadowed_comdats` |
| The symbol table kept or lost a global at the very end of a section when its object changed | Followed | `empty_section_symbols` |
| The last thread-local went, and `.tls` stayed with a virtual size of zero, at the address of the next section | Full link | `ordered_tables` |
| Under lld-link, a common variable kept the value of an archive member that nothing asks for any more | Full link | `dropped_uses` |
| A switch table that assembly keeps in a code section pointed into the place its cases had left | Followed | `displaced_entries` |
| A TLS template lost a page, and the smaller `.tls` left a gap before the next section, with which Windows loads no image | Followed | `ordered_tables` |
| With MinGW's `.pdata$f` sections, a longer `$` table laid `.pdata` out again too, and the exception records of functions that earlier patches had added were zeroed | Followed | `ordered_tables` |
| The first edit of a library member with a COMDAT and a `$` entry that no symbol of the image names zeroed the entry | Followed | `ordered_tables` |
| With `--gc-sections`, the only used name of an archive member moved to another member, and the image went on running the first one's initializers | Full link | `dropped_uses` |
| With `--gc-sections`, code that nothing calls stopped referring to an archive member that had loaded another with initializers | Full link | `dropped_uses` |
| With `--gc-sections`, the last use of archive members that refer to each other went, and the image went on running their initializers | Full link | `dropped_uses` |
| With GNU ld's rules, `.bss` kept only commons, and the symbol table lost the names of its bounds | Followed | `empty_section_symbols` |

These always link in full, so no patch of them can be wrong: `/opt:ref` without `noicf`, `/opt:icf`, `/order`,
`/brepro`, `/release`, ARM64EC, ARM64X and images with DWARF.

Two differences are left alone, since neither changes what the image does:

- An output section that a patch empties stays in the image, so the warning about multiple sections of one name repeats.
- The PDB can keep an `<auto-import>` module that nothing uses any more.

## Edits that stay full links

On 2026-12-23 real projects (three Rust programs, Lua, SQLite and a C++ program) were edited and
relinked for MSVC and MinGW. These edits link in full, and should until what they lack is recorded:

| Edit | Why |
| --- | --- |
| Adds an import from a DLL the image did not use, for LLD | Descriptors follow the order in which the link found the DLLs. The state does not record it. |
| Drops a DLL's last import | The loader would still load the DLL and run its entry point. |
| Pulls in an import of a GNU import library | Its `.idata$N` parts must stay between the library's head and tail members, and several members share a DLL's terminator. A patch that reordered such parts once crashed programs at their first import (`7381fddbe`). |
| Changes an object with unusual DWARF that a MinGW image keeps | See [debug builds](#mingw-debug-builds). |
| Changes the frame of an i386 GCC function | Its `.eh_frame` changes: "fixed bindings or directives changed". Debug information plays no part. |
| Adds a weak symbol, export or other directive, or, with `--export-all-symbols`, a global | The full link decides what these bind and export, and writes the import library. |
| Adds, drops or resizes an entry of `.ctors` or `.dtors`, or changes its priority or alignment | See [below](#mingws-constructor-lists). A new C++ static object or `__attribute__((constructor))` does this; edits of the functions that the entries name patch. |
| Changes the shape of a `.CRT$`, `.rdata$` or other `$` table in a GNU link | The linker script's `___crt_xc_start__` and such mark the bounds of `.CRT$`, and code in unchanged objects uses them. The refusal covers the other tables too. Narrowing it to `.CRT$` was tried: GCC and Clang programs patched no more edits, as they then met one of the next two refusals or a change of archive members. |
| Adds or drops an inline function or vtable in a GCC program | Another contribution lies between the entries of `.xdata$`, so the table cannot be laid out alone. |
| Changes an object with GCC's inline or template data | GCC marks its COMDATs as selected by size or contents, and the state has no contents to compare. |
| Adds a Cargo dependency | The command line names another library, which may define anything. |

Release builds and `/opt:ref` (but for `/opt:ref,noicf`) leave no room for patches. That is their purpose.

Until 2026-12-24 a Rust program for Windows built on another system linked in full after every edit, as Cargo deletes
the image before each link and Bald kept a copy on Windows only. It now keeps one everywhere
(see [Rust debug builds](native-relinks.md#rust-debug-builds)).

## MinGW's constructor lists

GCC's C++ and `crtend.o` put function pointers in `.ctors` and `.dtors`, and so does Clang for MinGW. The linker
puts -1 before each list and 0 after it, and the runtime reads up to the first 0. Until 2026-12-24 a link through
LLD's driver with any such section recorded no patch state, so nothing patched. GNU's driver already patched them.

The state needs no list of its own. Each entry's place follows from what the state already has:

- Every contribution to a list never moves (`fixed_position`). One without a recorded place, such as a new object's, refuses the patch.
- Each object's invariants hold the name, size and alignment of its list sections, in order. A change of any links in full, so the
  marks and all other entries stay where they are. Alignment is new there: padding that a full link would close up reads as the end of the list.
- The entries' relocations are applied again, so an entry follows its function, or names another.

Anything else in the lists' sections (code, zero-filled data, names such as `.ctors_a`, or an i386 section without an
alignment, where BFD's default differs from LLD's) still records no state. The digest changed, so the state's format did too.

Behind it lay a second refusal, "COFF local symbol has no contribution owner": the members of import libraries have
labels in empty sections, and one past the last contribution of an output had no owner. The policy records such labels already.

`runtime_lists` in `incremental_pe` tests both.

Lua and zstd were replayed with MinGW GCC 13 at `-O0`, `--incremental` and no `-g`, each program run under Wine. Links that did not change are left out.

| History | Edits | Patched before | Patched now |
| --- | --- | --- | --- |
| Lua, LLD's driver | 57 | 0 | 57 |
| Lua, GNU's driver | 57 | 57 | 57 |
| zstd, LLD's driver | 41 | 0 | 36 |
| zstd, GNU's driver | 41 | 36 | 36 |

The other five zstd edits change which archive members are needed. No link differed from a clean one, and PeLinkMeaningReplay accepted
those through LLD's driver.

The first link with `--incremental` through LLD's driver now writes the state it used to give up on: 91 million instructions instead of
61 for zstd, about 0.3 ms of 12. An edit then takes 8 million instead of 59. Links without `--incremental`, null links and GNU's driver cost what they did.

## Which driver a MinGW build uses

- GCC from Ubuntu and Debian has its linker's full path compiled in (`--with-ld`), so `-B` and `-fuse-ld=lld` run GNU ld whatever the
  directory holds. A directory with a `collect2` that starts Bald gets round that. Upstream's own search does honour `-B`:
  as `ld` or `ld.bfd` Bald follows GNU ld, and with `-fuse-ld=lld` LLD.
- Clang runs what `--ld-path` names: `ld.lld` follows LLD, and `ld` or `bald` GNU ld.
- Rust's `windows-gnu` targets link through `x86_64-w64-mingw32-gcc`, so the same holds. rustc passes `--gc-sections`, with which every edit
  linked in full until 2026-12-24; now they patch by default ([Rust debug builds](native-relinks.md#rust-debug-builds)).
  `windows-gnullvm` needs llvm-mingw's Clang, which defaults to LLD. No Rust program was built for it, but a regression test links units
  like rustc's as LLD's driver would.

By default a link prepares for patches only if its objects have debug information. Programs without it need
`--incremental` or `BALD_INCREMENTAL=1`.

## MinGW debug builds

Until 2026-12-24 every edit of a `-g` program linked in full, as its DWARF changed size. Such links kept no room either:
2 MB for a hello-world, which `strip` cannot take out. Now they patch by default, with every driver, from an output's third link on:
as on ELF, the first link leaves no room and no cache, and the second links in full and leaves both.

A patch does what ELF's do (`bald-dwarf-retire` is shared). It adds the changed objects' contributions behind the others, and empties the old
ones: units become empty ones, address ranges, frames and public names lose their entries, and all sections still read from start to end.
Old line tables stay, but no unit names them. What differs from ELF:

- `.debug_*` are the image's last sections, and nothing that is loaded says where they are. So a patch lays them out again
  (`bald-pe-incr-dwarf`): exact sizes, no gaps between addresses, and a new SizeOfImage. A section that outgrows its place in the file goes to
  the file's end with room for more.
- When a debug section passes three times its size in the last full link and 8 MiB, the next edit links in full.
- A jump left by a moved function has a unit, a line table and a symbol (`_ZThn0_...`). Without the symbol gdb's `step` stopped in the jump.
- When a variable moves that an unchanged object's DWARF names, that object's DWARF is written again too.

These link in full: a section behind the debug ones; a debug section Bald does not know; COMDAT debug sections other than `.debug_frame$...`;
a changed object that loses its copy of a COMDAT to another; and section alignments under 4 KiB.

By default a section leaves room for its own size, from 16 KiB up to what `--incremental` leaves, and for a quarter of the objects
to move rather than all (`bald-pe-incr-reserve`). Without a cache a default link leaves none, as nothing could patch it.
Sizes of programs, with GCC 13 at `-O0 -g` and LLD's driver:

| Program | First link, and before | Second link | After one or two edits | Cache |
| --- | --- | --- | --- | --- |
| C hello-world | 226 KB | 476 KB | 476-656 KB | 0.3 MB |
| zstd | 3.7 MB | 7.0 MB | 7.0-8.2 MB | 1.8 MB |

Instructions, in millions:

| Program, driver | First link before | now | Second link | Edit before | now |
| --- | --- | --- | --- | --- | --- |
| C hello-world, LLD's | 28.6 | 19.9 | 50.1 | 26.0 | 5.0-6.0 |
| C hello-world, GNU's | 29.0 | 20.3 | 66.1 | 26.6 | 6.8-7.6 |
| zstd, LLD's | 53.0 | 43.2 | 124.4 | 49.5 | 10.6-15.9 |
| zstd, GNU's | 52.3 | 42.6 | 141.1 | 48.8 | 18.7-23.8 |

A first link is cheaper as it no longer writes a cache. An unchanged second link costs a full one, as on ELF, where it used to do nothing;
later unchanged links cost 2 million.

Lua and zstd were replayed as above, but with `-g` and default settings:

| History, with either driver | Edits | Patched before | Patched now |
| --- | --- | --- | --- |
| Lua | 67 | 0 | 66 |
| zstd | 55 | 0 | 51 |

The first edit of each is an output's second link. The other three zstd edits change which archive members are needed. No link differed
from a clean one, and all programs passed their tests under Wine. `scripts/pe_dwarf.py` compares the debug information of a patched image with
a clean one's: units, lines, frames and ranges, whatever the addresses.

### GCC with `-O2 -g`

GCC tells the linker its `-O` in `COLLECT_GCC_OPTIONS`, and that turned the room for patches off, so nothing in CMake's RelWithDebInfo
patched. For MinGW programs that keep DWARF it no longer counts, as [on ELF](default-incremental-builds.md#gcc-with--o2--g),
and with the same limits: LTO, `-s`, `-Wl,-O1`, no cache and no debug information still mean no room.

With `-O2 -g`, instructions in millions; the driver's `-O2` is on both command lines:

| Program, driver | First link | Second before | now | Edit before | now | Size of 1st, 2nd link, after two edits |
| --- | --- | --- | --- | --- | --- | --- |
| C hello-world, LLD's | 20 | 20 | 49 | 20 | 5 | 226 KB, 476 KB, 549 KB |
| C hello-world, GNU's | 20 | 20 | 63 | 20 | 7 | 230 KB, 471 KB, 545 KB |
| zstd, LLD's | 60 | 60 | 196 | 60 | 12-18 | 6.6 MB, 8.5 MB, 10.6 MB |
| zstd, GNU's | 60 | 60 | 214 | 60 | 18-26 | 6.6 MB, 8.5 MB, 10.5 MB |

Caches are as large as at `-O0` (0.3 and 1.4 MB); before there were none. The second link costs about what three edits save.

| History at `-O2 -g`, default settings | Edits | Patched before | Now, LLD's driver | Now, GNU's |
| --- | --- | --- | --- | --- |
| Lua | 66 | 0 | 56 | 60 |
| zstd | 55 | 0 | 50 | 50 |

Before, a link with nothing changed ran in full too. Most of the others change which archive members are needed, which `-O2` makes more
common. The rest are the output's second link, an object with the program's first `.text.unlikely`, and one zstd edit that found
`.debug_loclists` past its limit. No link differed from a clean one, and the programs' tests passed.

The first link of an output is byte for byte what it was, and what `--no-incremental` writes: `-O1` to `-Ofast`, `-Os`, `-static`, i386,
DWARF 4, `--gc-sections`, DLLs, and the links that get no room. Random edits, with inlined functions and split `.cold` parts,
gave the same behaviour and DWARF as clean links. So did gdb under Wine: breakpoints in inlined functions, stepping, locals, backtraces.

## Warnings about directives

A full link records the warnings it prints about `.drectve` options, and relinks repeat them. GNU ld's text does not name the object, so the
record does: an edit of an object with such a warning links in full, as the edit may drop the option.
So does an edit that may drop the last use of an archive member a warning names, whatever the warning (`dropped_uses`).

## A patch that was held up

A patch held up for seconds, by a disk that flushes, used to make the recorded cost of a patch exceed that of a full link for good. No later
edit was patched, as only patches corrected it. After four links that this prediction stopped, a patch is now tried, then after 8, and so on to 64.

## Many edits of one object with a PDB

Patches write a changed object's public symbols and procedure references over its old ones of the same names (2026-12-26). They used to be
appended, so the PDB of a program of 1300 functions, with 1000 in the edited object, grew from 0.7 to 22 MB in 200 edits. It is now 0.8 MB,
and random edits of functions, statics and names left the same publics and globals as clean links.
In a PDB of 4 MiB or more, an edit whose public symbols take less than 1/64 of the symbol stream still appends them, which saves reading the stream.
Records of names that are gone, and old item and type records, still stay. When they have made the PDB more than three times as large as
the first patch found it, and 8 MiB, the next changed link runs in full.

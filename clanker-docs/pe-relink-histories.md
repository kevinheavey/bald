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
`/order`, `/opt:ref` and `--gc-sections` prevent or limit patches, so most
runs leave them out.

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
| An object before the one whose COMDAT copy the image keeps changed its own copy, and the image kept the old value | Full link | `shadowed_comdats` |
| The symbol table kept or lost a global at the very end of a section when its object changed | Followed | `empty_section_symbols` |
| The last thread-local went, and `.tls` stayed with a virtual size of zero, at the address of the next section | Full link | `ordered_tables` |
| Under lld-link, a common variable kept the value of an archive member that nothing asks for any more | Full link | `dropped_uses` |
| A switch table that assembly keeps in a code section pointed into the place its cases had left | Followed | `displaced_entries` |

These always link in full, so no patch of them can be wrong: `/opt:ref`, `/opt:icf`, `/order`,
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
| Changes an object whose DWARF a MinGW image keeps | A patch would leave holes in `.debug_*`. Such links keep no room by default; `-S` and `--pdb` links do patch. See [debug builds](#mingw-debug-builds). |
| Adds a weak symbol, export or other directive, or, with `--export-all-symbols`, a global | The full link decides what these bind and export, and writes the import library. |
| Adds, drops or resizes an entry of `.ctors` or `.dtors`, or changes its priority or alignment | See [below](#mingws-constructor-lists). A new C++ static object or `__attribute__((constructor))` does this; edits of the functions that the entries name patch. |
| Changes the shape of a `.CRT$`, `.rdata$` or other `$` table in a GNU link | The linker script's `___crt_xc_start__` and such mark the bounds of `.CRT$`, and code in unchanged objects uses them. The refusal covers the other tables too. Narrowing it to `.CRT$` was tried: GCC and Clang programs patched no more edits, as they then met one of the next two refusals or a change of archive members. |
| Adds or drops an inline function or vtable in a GCC program | Another contribution lies between the entries of `.xdata$`, so the table cannot be laid out alone. |
| Changes an object with GCC's inline or template data | GCC marks its COMDATs as selected by size or contents, and the state has no contents to compare. |
| Adds a Cargo dependency | The command line names another library, which may define anything. |

Release builds, `/opt:ref` and `--gc-sections` leave no room for patches, or little. That is their purpose.

A Rust program for Windows built on another system links in full after every edit,
because rustc deletes the image before each link. The proof of the side outputs needs the image's file identity, and only a hard
link kept beside the cache preserves that. Bald keeps one on Windows only (`bald-pe-driver-relink-commit`).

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
- Rust's `windows-gnu` targets link through `x86_64-w64-mingw32-gcc`, so the same holds. But rustc passes `--gc-sections`, and an edit then
  links in full with either driver: "the patch could change the GNU PE live section set". With `-C link-dead-code`, `--incremental` and
  the image kept, some edits patch. `windows-gnullvm` needs llvm-mingw's Clang, which defaults to LLD; it was not tried.

By default a link prepares for patches only if its objects have debug information, and then the next section applies.
So `--incremental`, or `BALD_INCREMENTAL=1`, is what makes a MinGW program patch.

## MinGW debug builds

DWARF does block ordinary `-g` builds, with every driver, unless `--incremental` is given. With it, an edit
patches only while each section of the object, DWARF included, keeps its size. This is left as it is:

- Room for patches costs about 2 MB in each program, and `strip` keeps it. With `-g`, a hello-world of 100 KB becomes 2.1 MB, and
  after `strip` 2.0 MB rather than 15 KB. That is too much for links that may never be repeated.
- Only `--incremental` links could gain from patching DWARF. New contributions could go behind the old ones, and the old units become
  dummy units, as in gold's incremental links. Line tables, `.debug_aranges` and `.debug_frame` are read from start to end too and need the same. Nobody has tried it.

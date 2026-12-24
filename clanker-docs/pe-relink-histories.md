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
| Changes an object whose DWARF a MinGW image keeps | A patch would leave holes in `.debug_*`. Such links keep no room by default; `-S` and `--pdb` links do patch. |
| Adds a weak symbol, export or other directive, or, with `--export-all-symbols`, a global | The full link decides what these bind and export, and writes the import library. |
| Any edit of a MinGW link through LLD's driver whose inputs have `.ctors` or `.dtors` sections | No patch state is recorded. LLD lays the list out between generated end marks, and only an empty list is known to stay as it was. A patch would need each entry's place and the marks' bounds. |
| Changes the shape of a `.CRT$`, `.rdata$` or other `$` table in a GNU link | The linker script's `___crt_xc_start__` and such mark the bounds of `.CRT$`, and code in unchanged objects uses them. The refusal covers the other tables too. Narrowing it to `.CRT$` was tried: GCC and Clang programs patched no more edits, as they then met one of the next two refusals or a change of archive members. |
| Adds or drops an inline function or vtable in a GCC program | Another contribution lies between the entries of `.xdata$`, so the table cannot be laid out alone. |
| Changes an object with GCC's inline or template data | GCC marks its COMDATs as selected by size or contents, and the state has no contents to compare. |
| Adds a Cargo dependency | The command line names another library, which may define anything. |

Release builds, `/opt:ref` and `--gc-sections` leave no room for patches, or little. That is their purpose.

A Rust program for Windows built on another system links in full after every edit,
because rustc deletes the image before each link. The proof of the side outputs needs the image's file identity, and only a hard
link kept beside the cache preserves that. Bald keeps one on Windows only (`bald-pe-driver-relink-commit`).

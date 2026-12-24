# Long histories of incremental Mach-O links

The [relink fuzzer](../scripts/README.md#relink-fuzzing) edits a generated
program hundreds of times, relinks it through the cache after each edit and
compares the result with a link from scratch. On 2026-12-22 and 23 it ran on
Mach-O files with the proved checkers of [images](macho-image-check.md) and of
their [runtime tables](macho-runtime.md) judging every cached file.

## What it covers

Programs in C and C++ for arm64 and x86-64, C++ dylibs with a program that
uses them, and for arm64 also programs of rustc-like codegen units. They have

- weak and hidden definitions, overrides, COMMONs, thread-locals, archives,
  symlinked inputs and debug maps;
- in C++, exceptions, vtables, inline functions with static variables, jump
  tables, arrays of pointers, Objective-C classes and selector stubs;
- `-dead_strip`, chained and classic fixups, and other flags that edits toggle.

`macho_dyld_emulator.py` runs the programs on Linux. They do not send
Objective-C messages, so only the comparison and the checkers see selector stubs.

After a patch, which may move code, the files are compared by symbols,
arm64 instructions, initial values, fixups, exports and unwind entries, and by
what the program prints. Other links must match byte for byte.

About a quarter of the links are patches. The runs left out `--no-incremental`,
`-export_dynamic` (which has since become patchable), order files and changes of the compiler's flags, which make
every link full.

## Dylibs that change

A program holds nothing of a dylib's code or data. When a dylib named on the
command line changes, the relink compares what a link reads of it: its exports
and their kinds, its header flags, every load command that does not just say
where its own contents lie, and the imports of a dylib without `MH_TWOLEVEL`, for
which a `-flat_namespace` program loads archive members
(`bald-macho-dylib-interface`). If those are equal, the dylib is no change to the
program. If not, the program links in full.

Text stubs and universal files are not compared: a change of one links in full.

## Edits that still link in full

Editing the body of an Objective-C method is patched, on arm64 and x86-64. These
edits are not, and for a reason:

- **Fixed runtime arrays.** The Objective-C runtime and dyld walk class,
  category and initializer lists and selector references to their advertised end.
  They have no spare room, and a gap would be read as an entry. So a new class,
  category, method or selector links in full, as does dropping an entry
  ("a section that keeps no room", "would contain an internal gap").
- **Several weak copies.** Which copy of a weak name wins depends on the order in
  which objects load. The state does not record the order of the losing copies,
  so an edit after which another copy may win links in full.
- **An import that lost its last use.** The patch takes out its GOT entry and its
  undefined symbol, and turns its chained-fixup record into a copy of another
  import's: dyld looks up every record, so the name may be missing at run time.
  It links in full when a fresh link may treat the library differently (this was
  the last strong import from it, or the import is weak or found by a flat
  lookup), when the image also defines the name, and for thread-locals. It also
  does when an edited object names an imported personality routine, as C++ with a
  `catch` does: a fresh link may drop that routine too, and only the unwind table
  tells. With `-dead_strip`, it also does when dead code that the
  patch keeps still names the import ("is no longer reached").
- **A dead definition that others can see.** With `-dead_strip`, a patch keeps the
  code and data that an edit leaves without a use, and refuses if anything outside
  the image could tell ("is no longer reached"). An executable without an export
  list does not export strong definitions with Rust's mangled names, so a dead one
  has no effect and is patched. The patch then follows what it alone kept, in
  other objects too, by placing them again. These still link in full:
  - A C name, which an executable exports; a weak definition, which dyld may merge
    with another image's; and any name an export list leaves out, for which it has
    not been shown. (Names on the list, and all of a dylib's or bundle's, are never
    dead: a full link keeps them too.)
  - A Rust name where a linked library exports a weak definition with one: a strong
    definition overrides it and is then exported.
  - An import that the dead code names and nothing else uses any more. The record
    marks such imports, and counts no reference of dead code as a use. So the
    edit that drops the last real use of an export or import still finds it.

  One case is not noticed at all: dead definitions in two unchanged objects that
  use each other count as used, so the patch keeps them, and what they export or
  import, until the next full link.
- **A weak definition that comes or goes in C++.** ("defines weak", "loses its weak
  export".) A new one needs an export, a weak bind for every use and the image's
  weak flags, all of which agree with what dyld merges between images. When one
  goes, other images may still have bound to it. This was not shown right for a
  patch.
- **A data pointer to a weak name in a classic image.** ("a changed object's old
  pointer is weak-bound".) Classic images list these pointers in a weak-bind
  stream. A patch writes the entries of imported names again, but not those of
  names the image defines itself. Writing those again too was not tried.
- **Another command line.** rustc passes the objects by name, so an edit that
  changes the number of codegen units or drops a library changes it.
- **An edit too large for its program.** `bald-performance-policy` weighs the
  changed objects against the whole link ("performance policy"). That is about
  time, not about what a patch can do. A release build with one codegen unit
  meets it at every edit; without the limit, most such edits of one program ran
  out of room in `__unwind_info` instead.
- **A new output path.** Cargo names a program's file after its dependencies, so
  adding one starts a new cache. The next edit is patched.
- **An archive member that comes or goes.** This needs a new selection. An edit
  that only drops one of several references to a member is patched, also when
  rustc replaced codegen units: a proof from the link's roots shows that the same
  members load.

## What it found

| Bug | Effect | Test |
| --- | --- | --- |
| A patch that added a selector zeroed the reference of another | Code sent a null selector | `a_selector_a_patch_adds_leaves_the_others_and_keeps_its_symbol` |
| A later patch dropped the added stub's symbol | Backtraces lacked its name | The same |
| Bald opened its output while it held a lease on it | SIGIO ended the link without a message, about once in thousands | `opening_a_file_while_it_is_checked_does_not_end_the_process` |
| A weak definition became strong, and lookups of the weak one stayed | The image's flags no longer named weak definitions, which dyld's weak lookup needs | `a_definition_weak_no_longer_leaves_no_weak_lookups` |
| A patch left zeros in the slack of `__eh_frame` | Debuggers that walk the section missed later functions | `frames_walk_through_slack_and_moved_functions_keep_one_fde` |
| Of two archive members with one name, the one the link left out was recorded as the linked one | Editing the unused member put its code in the image | `archive_members_of_one_name_are_patched_apart` |
| A definition moved from an object before an archive to one after it, and a patch did not ask the archive for it | The image lacked the member a full link loads | `a_definition_moved_past_an_archive_selects_its_member` |
| A weak or tentative copy that a later strong definition beat was edited, and a patch looked only at the winner | The image kept or lacked a member a full link leaves out or loads | `copies_that_lost_decide_what_archives_load` |
| With `-undefined dynamic_lookup`, dead code used a name nothing defined, and an archive member came to define it | The image lacked the member a full link loads | `a_member_that_defines_a_name_only_dead_code_uses_is_loaded` |
| A variable became a function, and a patch left a branch where the variable was | Other objects read an instruction as data | `a_variable_that_becomes_a_function_leaves_no_thunk` |
| Off macOS, two links of one output at once both checked its file, and the second patched it over the first | An edit applied twice, in an image later links called up to date | `an_output_another_link_is_patching_is_left_alone` |
| A patch that recounted a library's users missed weak uses of weak definitions, whose binds name no library, and uses in dropped code | A library the image can do without became required, or the reverse | `weak_uses_of_weak_definitions_keep_a_library_optional` |
| Under `-flat_namespace`, full links and patches credited a library's exports to an earlier library that re-exports it | A library with only weak uses was required | `a_flat_link_credits_a_library_over_its_reexporter` |
| A patch bound a new import to a library whose stub reaches, through a private one, a stub that inlines the public library | The import was lost with an optional library that does not define it | `a_public_library_inlined_two_stubs_down_is_bound_by_name` |
| A new reference to a common bound to it, though an archive read before it has a function of that name | The member was left out, and the reference went to the common | `a_new_reference_to_a_common_selects_an_archive_member` |
| A patch put pointers of `__mod_init_func` that have names back in their old places, though the source or the inputs had them in another order | Initializers and terminators ran in the wrong order | `named_pointers_run_in_the_order_of_the_inputs` |
| An archive's first member with a name that is otherwise only a common dropped it, or went, and a patch did not ask the next member | The image kept the common where a full link loads the next member's variable | `a_common_asks_the_next_member_when_the_first_drops_its_name` |

The lease is taken in links of every format, and another program that opened the
output at that moment could end the link too.

These histories name every member differently, never change what kind of symbol
a name is, and run one link at a time, so other fuzzers found the last eight.
Members are told apart by where their bytes lie in the archive. If the link took
several members of one name, an edit to one of them that changes more than plain
bytes still links in full; edits to other objects patch.

A Mach-O link now claims (`flock`) an output that it is about to patch, reuse or
call up to date. A link that finds the file claimed leaves it alone and writes a
new one. Links of other formats take no claim: an ELF patch refuses a file that
another process has open, and has a short gap between that check and its first write.

The image checker found the weak definition and the runtime checker the
frames. The comparison with a fresh link found the selectors.

These differences from a fresh link are allowed: with `-dead_strip`, a patch
keeps functions and data a fresh link drops, with their fixups; and a GOT slot that nothing loads any
more may stay bound to a name the image defines.

## Runs

Each seed is 300 edits, or fewer where the fuzzer stopped it at a difference. The runs used four cores.

| Seeds from | Minutes | Patches | Found |
| --- | --- | --- | --- |
| 4000 | 45 | 4,055 | The weak lookup, and mistakes in the comparison |
| 5000 | 45 | 4,717 | The selectors, the lease, and mistakes in the comparison |
| 6000 | 63 | 9,508 | The fixups of kept data, which the comparison now allows |
| 7000 | 42 | 6,103 | Nothing, in 70 seeds |

The seeds that stopped pass since the fixes. The frames were found by a shorter run before these.

A short run in CI, [`macho_link_histories.py`](../verification/macho_link_histories.py), replays six
fixed histories of 60 edits with the checkers.

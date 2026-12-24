# Long histories of incremental ELF links

In December 2026 real programs were edited and relinked with `--incremental`,
to find edits that link in full although a patch would do. The output is right
in such a case, so other tests pass, and only `--stats` shows it.

## What was edited

- C and C++: Lua, SQLite and LevelDB, with GCC and Clang, at `-O0` and `-O2`,
  as PIE, non-PIE, shared and static, with loose objects and archives, under
  `ld`, `ld.bfd` and `ld.lld`.
- Rust: ripgrep, fd and hexyl, in debug and release builds.

Each history has 25 to 30 edits of one source file: a function body, a string,
a constant, a log line, new functions and data, thread-local data, templates,
vtables, constructors, new imports, and undoing it all. After each edit the
program was linked through the cache and again from scratch, and both had to
behave alike. Random C++ histories add and remove inline functions, templates
and vtables that several objects share.

Set `BALD_INTERNAL_REPLACE_SPACING=0` in such a run. After refusals the linker
otherwise stops trying for some links, which hides the reasons of later ones.

## What a patch now does

| Edit | Test |
| --- | --- |
| Calls more of an archive member that has initializers | `a_member_with_a_constructor_gives_one_function_after_another_to_patches` |
| Uses zero-filled data of an unchanged object that the link had discarded | `a_zero_filled_variable_the_link_discarded_comes_back_once` |
| Leaves dead code that names a hidden function | `a_hidden_name_only_dead_code_uses_is_patched_around` |
| Drops one function of an object after another | `an_object_loses_one_function_after_another` |
| Takes away the last use of an import | `an_import_goes_with_its_last_use` |
| Calls an indirect function, as `strlen` is in static glibc programs | `a_call_of_an_indirect_function_is_patched` |
| Adds an object's first initializer or removes its last | `replace_initializers.rs` |

An import's row in `.rela.plt` cannot go, since the PLT's stubs push its index
and glibc's lazy binding accepts no empty row. The patch points it at another
import of that table.

Eight configurations of Lua, SQLite and LevelDB, 198 links in all, had 68 full
links with the first six of these changes and 37 with all of them. Half of that
gain is in one of them, static LevelDB, whose objects call indirect functions
and have initializers. Configurations that the size budget below stops are not
counted. Every image behaved as the clean link's did.

## What still links in full, and why

| Reason in `--stats` | Why it stays |
| --- | --- |
| (The first link of an output, and the second) | The first has no cache, and prepares none, since most outputs are linked once. A new Cargo dependency changes the output's name, so its first link is one of these. |
| The last import a shared library was linked for goes | A full link drops the library with `--as-needed`. A patch does not rewrite `DT_NEEDED`. |
| An import lost its last strong reference | A weak reference is left, which changes what the loader reports, or the image holds a copy of the library's variable (`stderr`, `environ`), which a patch cannot take out. |
| A non-call PC-relative import reference | The image needs such a copy, or a canonical PLT entry, which decides the symbol's address for every library. |
| No thread-local segment to lay out again; the last thread-local data goes | The image gains or loses a segment. |
| The address of an image indirect function | The function must have one address in the whole program. Calls are patched. |
| `.init_array` changes size, which the loader does not read | The startup code of a static program has the array's end in its instructions. See [initializers](elf-relink-initializers.md). |
| A symbol no longer demands its archive member | A full link would not load the member, with its initializers and data. |
| Selected archive properties | The new member's notes or thread-local data change what the image declares. |
| The image exports a symbol, which goes | A shared library of the link may refer to it. |
| The GNU ABI mark may go with the last unique symbol | What decides the mark in LLD's mode is every input. |
| A first call to a hidden GNU PIE target | The symbol turns local in `.symtab`, whose locals come first. |
| Could not finish tracing the callers | The search is bounded, so that a refusal costs little. |
| The edit changes more than its share of the image | A full link is sooner. See `replace_sooner_bytes`. |

The budget refuses every edit of a large C++ object in a small program, such as
the 1.2 MB object that GCC makes of LevelDB's edited file with debug information,
where the limit is 1 MiB. One such edit was timed without the limit: the patch
took 71 ms and the full link 22 ms. That is too little to choose another limit,
so it stays.

For Rust the limit is 5 MiB. The debug builds of fd, ripgrep and hexyl were
linked through the same 21 edits with and without it, once each, timed until
the linker returned. A clean link took about 100, 75 and 45 ms. Without the
limit, two more edits of fd were patched, in 95 and 121 ms, where the full
links had taken 134 and 102 ms. In ripgrep and hexyl most edits over a limit
took longer to patch than to link in full, up to 242 ms against 124 ms. So
this limit stays too.

Edits of Rust release builds all linked in full, for three reasons:

- Without debug information and without `--incremental`, a changed object is
  not placed again.
- With `--incremental`, an edit of ripgrep's binary made rustc write 13 to
  18 MB of other objects, over the limit.
- With `lto = true` Cargo deletes the program before the link, and no input
  has a name that tells Bald to keep a copy (`driven_by_rustc`). A copy would
  not help: with hexyl's old program left in place, an edit of its one 5 MB
  object still linked in full, in 20 ms, and a clean link took 13 ms.

These reasons came up in the same histories and were not studied: a dropped
undefined visibility, a full moved `.eh_frame`, code that runs on into the next
section, no `.debug_rnglists` to add to, an unknown order of competing COMDAT
copies, and an archive whose membership changed.

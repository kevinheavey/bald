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

## Where a patched image may differ from a full link

A patched image runs as the full link's would, but is not the same file.
These differences were looked at in December 2026 and left:

- `.comment` keeps the strings of the last full link. If an edited object
  names another compiler or `#ident`, only the next full link shows it. No
  program reads the section, and rewriting it means collecting the strings of
  every input, which a patch does not read.
- Incremental sections and segments with nothing left in them
  (`.bald.text`, `.bald.rodata`, `.bald.data`) stay as spare room for the next
  patch. Taking them out would move the section table and the program headers,
  which is a full link.
- Dynamic tags are not rewritten. An edit that would change one (a library no
  longer needed, a first text relocation, a new `DT_FLAGS` bit) links in full;
  see the next section. An audit reported stale tags, but histories written to
  provoke one (imports, constructors, indirect functions, text relocations and
  thread-local access models coming and going) found none.
- `.symtab` can miss an undefined weak name that an edited object is the first
  to use (LLD mode, static), and `.symtab` and `.dynsym` can keep one that
  nothing uses any more (GNU mode, dynamic). The references themselves are
  bound right, and a program sees no difference. To list the names exactly, a
  patch would look for them in the whole table and in every input.
- A function that moved is listed twice: under its name, and as a thunk
  (`_ZThn0_1f`) for the jump in its old place. This is on purpose; see
  [compatibility.md](compatibility.md). The `STT_FILE` entry of an edited
  object can be repeated too.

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
| A shared library of the link changed ("a shared library now exports or needs other symbols") | Its symbols, versions and dependencies decide what the program imports. This holds only if they changed: [a new library with the same interface](shared-library-interface.md) counts as unchanged. |
| A symbol no longer demands its archive member | A full link would not load the member, with its initializers and data. |
| A new reference to a common that an unselected archive member defines | A common keeps no member out: a full link loads it for a reference read before the common. |
| Selected archive properties | The new member's notes or thread-local data change what the image declares. |
| An edited object defined a string that others may share | A weak string merged with other objects' stays in the image, which cannot tell whose it is. An edit that keeps it is patched. |
| `--undefined-glob` with `--gc-sections` | The glob keeps every definition it matches in an archive, new ones included. A patch knows the kept names one by one, and dropped a new match. MinGW links do the same, for objects too. |
| `--gc-keep-exported` with `--gc-sections`, in an executable | The option keeps every global definition, new ones included, also where the image exports none. |
| ld.lld with `--gc-sections` and `--symbol-ordering-file` or `--call-graph-ordering-file`, without `--no-warn-symbol-ordering` | The link warns of a listed symbol that it discards, and an edit can drop its last reference. |
| An edited object no longer refers to an exported symbol that the link defines, such as `end` | A full link defines most of these for a reference only, and then exports them. Other inputs may have no reference. |
| The edit changes how the link binds a weak reference nothing defines | GNU ld binds such a name by all its references: zero for every object where non-PIC code takes the address; in an x86 PIE, words of data are the loader's only if an object loads the name through the GOT or calls it. So objects the edit left alone read another value. |
| The image does not show how its link binds a weak reference nothing defines | The options decide whether the loader binds it. Only the image's other such names show which: a weak import that a shared library of the link defines, as libc.so does `__cxa_finalize`, is imported either way. |
| An edited object defines a name that `--defsym` does | `--defsym` replaces the object's definition. A patch of that object and of one that calls the name bound the call to the object's. |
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

## Replayed Git histories

In December 2026 real projects were also built commit after commit with their
own build systems, each build on top of the last, by a scratch version of
`scripts/replay-git-history.py`. The chains held 50 or more commits where the
build was quick enough, and jumped back as `git bisect`, a branch switch and a
revert do. After each link the output was compared with a clean link of the
same inputs: symbols, code, and what the format has of unwind records and
debug information. The project's tests ran on it as well. The Lean checker
accepted all 1,132 x86-64 ELF links that were re-placed. It did not run on
links patched in place, or on other targets.

No link was wrong. "Unchanged" links kept the output as it was. "Patched" counts both kinds of patch.

Small programs that a build links to probe for libraries are left out.

| History | Links | Patched | Unchanged | Full |
| --- | --- | --- | --- | --- |
| Lua, archive and program | 73 | 55 | 6 | 12 |
| Lua, raised | 73 | 57 | 6 | 10 |
| Lua, shared, Clang | 156 | 63 | 15 | 78 |
| Lua, changing flags | 78 | 25 | 3 | 50 |
| Lua, AArch64 | 36 | 15 | 2 | 19 |
| tinyxml2, shared and static | 234 | 86 | 76 | 72 |
| Ninja, Clang debug | 75 | 27 | 25 | 23 |
| Ninja, raised | 77 | 42 | 26 | 9 |
| LevelDB, shared | 92 | 27 | 10 | 55 |
| LevelDB, raised | 92 | 33 | 12 | 47 |
| fmt | 90 | 1 | 4 | 85 |
| fmt, raised | 90 | 38 | 4 | 48 |
| spdlog, raised | 80 | 16 | 2 | 62 |
| yaml-cpp | 246 | 35 | 36 | 175 |
| yaml-cpp, raised | 246 | 40 | 36 | 170 |
| libuv | 232 | 160 | 9 | 63 |
| Redis | 237 | 195 | 0 | 42 |
| jq, output kept | 139 | 70 | 2 | 67 |
| tmux, output kept | 33 | 13 | 0 | 20 |
| zstd | 117 | 6 | 6 | 105 |
| zstd, `--incremental` | 117 | 73 | 6 | 38 |
| fd, debug | 71 | 18 | 2 | 51 |
| fd, raised | 71 | 21 | 1 | 49 |
| ripgrep, debug | 91 | 40 | 3 | 48 |
| hexyl, release | 86 | 22 | 1 | 63 |
| hexyl, raised | 86 | 24 | 1 | 61 |
| Lua, Mach-O (arm64 and x86-64) | 234 | 179 | 52 | 3 |
| Lua, MinGW, LLD's driver | 234 | 0 | 106 | 128 |
| Lua, MinGW, GNU driver | 162 | 51 | 71 | 40 |
| zstd, MinGW, LLD's driver | 58 | 0 | 20 | 38 |
| zstd, MinGW, GNU driver | 51 | 30 | 19 | 2 |
| tinyxml2, Wasm | 78 | 2 | 49 | 27 |
| **All** | 3835 | 1464 | 611 | 1760 |

Two runs differ from an ordinary build. jq and tmux ran with an `rm` that
spares their outputs, since Libtool and Automake delete the output before each
link: unmodified, both always linked in full, as did all 378 links of
Oniguruma. Bald now patches a copy of such outputs from 1 MiB on; smaller
ones, as most of Oniguruma's, link in full as fast ([deleted outputs](deleted-outputs.md)). "Raised" runs lift the size limits below, to patch what would
otherwise link in full.

Full links that may surprise:

- Every user of a changed shared library linked in full then (see the table above).
  This was the most common refusal in yaml-cpp, spdlog, fmt and LevelDB, and is
  now limited to [changes of the interface](#shared-libraries-with-the-same-interface).
- zstd passes its compiler flags to the link, and `-O3` there turns the
  incremental layout off, as documented. Only edits that keep each object's
  size are then patched. The message is "an input could not be proven unchanged
  or stable", though the reason is the changed size.
- Most C++ edits, above all of headers, change more than the size limits allow.
- A MinGW link through LLD's driver never patched an edit when this ran. It does
  now (see [PE histories](pe-relink-histories.md#mingws-constructor-lists)).

### A check before a push

[check-history-patches.py](../scripts/check-history-patches.py) replays short histories of five projects in both modes and compares the number of
patches with the expected one. Run it before a push that changes when a patch is refused: a check can be right and still turn
ordinary edits into full links. Each history takes one to three minutes on four cores. On 2026-12-25, debug builds with GCC 13 and Rust 1.100, with the linker from
before [stream 95](lean-linker-roadmap.md) and after its checks of changed names:

| History | Links | Patched before, GNU / LLD | Patched after, GNU / LLD |
| --- | --- | --- | --- |
| Lua | 73 | 59 / 62 | 66 / 62 |
| LevelDB | 47 | 21 / 22 | 22 / 22 |
| yaml-cpp | 88 | 42 / 46 | 46 / 46 |
| hexyl | 86 | 19 / 20 | 20 / 20 |
| ripgrep | 47 | 19 / 20 | 20 / 20 |

No output differed from a clean link. GNU mode gained patches since it now sees that a member which another loaded member asks for stays.

### Shared libraries with the same interface

Four of the histories were replayed again on 2026-12-24, each once before and once after a relink could tell that a
library's [interface](shared-library-interface.md) did not change. Debug builds with GCC, Ninja,
`BUILD_SHARED_LIBS=ON` and `--incremental`, the last 60 commits (40 of spdlog and fmt), with the jumps
back. Other commits and targets than in the table above, so the counts differ.

| History | Links | Full before | Full after | Programs' full links before | After |
| --- | --- | --- | --- | --- | --- |
| LevelDB | 92 | 54 | 18 | 41 | 5 |
| yaml-cpp | 325 | 264 | 168 | 236 | 140 |
| spdlog | 53 | 48 | 43 | 27 | 22 |
| fmt | 281 | 235 | 140 | 212 | 117 |
| **All** | 751 | 601 | 369 | 516 | 284 |

No link differed from a clean link in either run. The relinks that
are still full, but for first links, were refused for the size of the
changed inputs.

### Room in proportion to the program

Seven histories were replayed on 2026-12-25, before and after the room for patches became smaller for small programs
([how much](compatibility.md#incremental-layout)): the last 40 to 60 commits, with the jumps back, by default and not
with `--incremental`. "MB" is the mean over all links of the output's length, and of what it takes on disk, where
the areas for patches are partly holes.

| History | Links | Patched before | After | Length before | After | On disk before | After |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Lua, GCC | 60 | 48 | 48 | 10.9 MB | 8.2 MB | 5.9 MB | 5.7 MB |
| Lua, Clang | 47 | 40 | 40 | 8.2 MB | 5.6 MB | 3.8 MB | 3.7 MB |
| tinyxml2, static, Debug | 63 | 45 | 45 | 8.1 MB | 5.2 MB | 4.2 MB | 3.9 MB |
| tinyxml2, shared, RelWithDebInfo | 83 | 38 | 38 | 5.0 MB | 2.9 MB | 2.3 MB | 1.9 MB |
| Ninja, Clang, Debug | 43 | 24 | 24 | 12.5 MB | 11.5 MB | 9.6 MB | 9.4 MB |
| LevelDB, static, RelWithDebInfo | 40 | 17 | 17 | 6.2 MB | 4.9 MB | 4.6 MB | 4.3 MB |
| LevelDB, shared, Debug | 58 | 21 | 21 | 5.5 MB | 4.3 MB | 3.7 MB | 3.4 MB |

No link differed from a clean one in either run. Two smaller choices lost patches, so they were not kept: four times
`.eh_frame`'s size after it, and 256 KiB for code. The limit on the size of an edit used to count the room as part
of the program. It now adds 2 MiB to the size instead, or small programs would have been refused more edits than before.

Two differences from a clean link are harmless. After patches of a Rust
program, the `STT_FILE` symbols can name old codegen units. And when one edit
drops an object's copy of an inline function and adds another function, the
old copy can stay in the image, with a jump to the new one and its old unwind
record. The Lean checker used to refuse this; it now accepts it
(see [Moved functions](system-link.md)).

# Relinks on real systems

`scripts/verify-native-relinks.py` edits programs in C, C++, Rust, Objective-C
and Swift, compiles what changed with the platform's compilers, and links each
version three times: through Bald's cache, by Bald without one, and by the
platform's linker. All three must behave alike after every edit, and the
previous version must go on if it is still running. With `--debug`, LLDB or CDB
steps into functions from callers that did not change, and must report the same
functions, lines, locals and backtraces for the cached link as for a clean one.

```sh
python3 scripts/verify-native-relinks.py --bald target/debug/bald --debug
gh workflow run native-relinks.yml -f systems=macos -f options='--only ^c$ --edits 0'
```

| | Mac | Windows x64 and ARM64 | MinGW |
| --- | --- | --- | --- |
| Compilers | Clang, rustc, swiftc | `cl.exe`, rustc | GCC |
| Checks of the file | `codesign`, `dyld_info` | The loader | The loader |
| Debugger | LLDB | CDB | None: links that keep DWARF are always full |

The programs are in `scripts/native_relink_programs.py`. Each has knobs, such as the
length of a function or the size of a thread-local, and an edit is a new value for one.
`cargo` is the Rust program built as Cargo does it: its image and PDB are deleted before each link and
hard-linked after it, rustc chooses the number of codegen units, and Bald gets no option or variable that asks for incremental links.
MinGW also works from Linux, with Wine, which is how to try a change of the script.

The [relink fuzzers](../scripts/README.md#relink-fuzzing) make many more kinds of edits, but
compare files, and run their programs in emulators or Wine. This makes few edits, and
finds what depends on the system: signatures, locks on running files, compilers, debuggers.

## What it found

- An incremental Mach-O image with a constructor or a C++ static initializer kept no
  state for patches that move code, because its `__init_offsets` did not allow for them.
- A Mach-O patch took `___dso_handle`, which every object with a static destructor names,
  for a definition that had gone, and `__StaticInit`, where clang puts C++ initializers,
  for a new section, though a full link adds it to `__text`.
- A PE patch refused any replaced Rust codegen unit with a thread-local, for lack of a
  reserve that `.tls` never has.
- A null link on Windows failed if the program was running: it opened it for writing to
  set its time.
- A PE patch could not move a function compiled without `/Gy`, as the exception funclets
  (`.text$x`) of MSVC's CRT come after it.

Each of these linked in full instead, with a right result, except the null link, which
failed.

ARM64EC links are always full.

LTO through Xcode's libLTO crashed on Intel Macs for C++ with debug information:
`lto_codegen_dispose` uses freed memory, so Bald no longer calls it for a generator that
has linked modules.

## Rust debug builds

rustc 1.100 gives the linker these options, whichever edit is linked:

| Target | Debug, and tests | Release |
| --- | --- | --- |
| `*-pc-windows-msvc` | `/DEBUG /OPT:REF,NOICF` | `/OPT:REF,ICF`, `/DEBUG` |
| `*-windows-gnu`, `*-windows-gnullvm` | `-Wl,--gc-sections` | also `-Wl,-O1 -Wl,--strip-debug` |

Cargo, not rustc, deletes the image, the PDB and a DLL's import library in `target/<profile>/` before a rebuild,
as each has a second name there. Bald keeps its own copies beside the cache. On Windows they are hard links.
Elsewhere a copy is made only once a link found the image deleted, as for ELF. Where the old program still runs,
its link is full, as Windows locks the image. The copy, by then its last name, cannot be deleted either, so Bald
renames it to `.output.old` and removes it in a later link. Otherwise the link after that one would be full too.

If the link then fails, Bald removes the image, PDB and import library that it put back, since 2026-12-25 with MSVC
options too. Left there, they passed for the failed build's. Each goes by itself: one that was there when the link
began stays, and so does a file that another process put there meanwhile (`bald-output-restored`). A signal that can be
handled, or Ctrl-C on Windows, removes them too, and the link's working files. The Windows handler runs beside the link's
threads, so `WorkingFileGuard` holds these from then on, and an output that is still mapped, which Windows does not
delete, gets a working name that a later link sweeps. No thread waits for ever: the handler ends the process itself, and
a held thread does after 5 s. A worker whose first process is gone cleans up in the same way. After SIGKILL the unchanged old files can stay; after
`TerminateProcess`, also ones a patch had begun to write. All
formats follow this rule since 2026-12-26 (see [deleted outputs](deleted-outputs.md#when-the-link-then-fails)).

### Which volume

There are no hard links across volumes, so the copies need the cache to be on the output's. The user's cache in
`%LOCALAPPDATA%` is usually on C:, but in a directory with a `CACHEDIR.TAG` the cache is beside the output. Cargo writes
that file only if it makes the target directory itself. With one that was there before, such as
`mkdir D:\target` for `CARGO_TARGET_DIR` or the root of a Dev Drive, programs and DLLs on another volume than C: linked in full every
time until 2026-12-25. Test binaries were patched, as nothing deletes them. Bald now also takes a directory
`deps/`, `build/` or `examples/` beside Cargo's `.cargo-lock` for a cache directory (`bald-default-cache`).

`scripts/verify-cargo-volumes.py` checks this with Cargo's own builds, with and without the tag. The workflow
runs it on C:, on D: (NTFS) and on a Dev Drive (ReFS) that it makes in a virtual disk.
Its input `tests` runs tests of `bald` with their outputs on D: and the user's cache on C:.

There is no fallback to a real copy. Cargo's outputs no longer need one, unless the file system has no hard links at
all, as exFAT, where links stay full. A copy would be another file than the one the cache describes, so
Windows would need the stamps and proofs that copies have elsewhere, and writing it costs every link the size of the image and PDB.

A patch of a link that removes unused code (`bald-pe-incr-live`) works like this:

- A full link records which definitions it left out, which object has each, and which objects refer to them (`bald-pe-incr-collected`).
- A patch reads the changed objects whole, so archive members are chosen as in a full link. It then walks
  from what the rest of the image may use of them, and drops what it does not reach.
- Where the walk reaches a definition that the image lacks, the unchanged object that has it joins the patch.
- What only the old contents of the changed objects used stays in the image if it belongs to an unchanged object.
  Nothing refers to it, and it costs room until the next full link. The exception is a COMDAT that brings an entry of a
  list that a program walks, such as a `.CRT$XCU` initializer associated with it: the entry takes effect by being
  there. While an unchanged object has one that no `/INCLUDE` keeps, an edit that stops using a definition of an
  unchanged object links in full. A `$`-suffixed `.rdata` or `.data` section counts as an entry too, unless the
  suffix is the name of its COMDAT or one that MSVC gives type information.
- The fallback of a weak name that changed code uses stays or returns even if another object defines the name
  strongly, as the records do not say how strong that definition is. A thread-local one adds its bytes to each
  thread's block, unused.
- Likewise an import stays while any code in the changed objects still names it, reached or not. A DLL that only
  such code uses is therefore still loaded, where a full link would leave it out.
- A variable whose section changes to one the image lacks links in full, and so does one that needs other
  permissions than its section has. Until 12-25 the first such edit of an archive member after a full link left the
  variable where it was, writable though its new section was read-only.
- A name that the records do not explain links in full. So does a definition that goes while unused code still names it,
  as a full link reports an undefined symbol even there.

On Linux, a program that Wine still runs is not patched but linked in full, into a new file: Wine maps the sections that are
page-aligned in the file, so the running program would see the patch. What counts is a mapping in `/proc/*/maps`, looked for
only if the output's lease is refused. One that only has the file open (an indexer, a Wine server after the program ended) does
not count, nor does a process whose mappings Bald may not read.

For each `raw-dylib` block of a `windows-gnu` program, rustc has dlltool write an import library into the link's own temporary
directory, and dlltool names the library's symbols after that path. A library that differs only in this counts as unchanged.
Until 12-25 every link of such a program was full.

rustc writes `-exclude-symbols` for each hidden symbol of a `windows-gnu` object. It only matters to a link that exports
every definition by itself, so otherwise a patch ignores changes to it.

Commits of three programs were replayed with `cargo build` for two targets and default flags, on Linux with
stand-in system libraries (2026-12-24). Each patched program was run under Wine beside a clean link of the same inputs,
and none behaved differently.

| Program | Target | Links that could patch | Patched before | Patched now |
| --- | --- | --- | --- | --- |
| hexyl | msvc | 16 | 0 | 12 |
| ripgrep | msvc | 13 | 0 | 11 |
| fd | msvc | 16 | 0 | 12 |
| hexyl | gnu | 19 | 0 | 10 |
| ripgrep | gnu | 13 | 0 | 8 |
| fd | gnu | 14 | 0 | 9 |

The first link of each output directory and links that changed nothing are left out. With MSVC all that did not patch are the
second links of an output, which make the room. With GNU 10 are, and 9 others linked in full: an edit changed the size of the CRT's
sorted tables (3), changed which archive members are needed or their order (4), or filled the room for base relocations (2).
In the patched ripgrep, 134,305 addresses in 31,891 functions had the same function, file, line and inlined calls as in the clean link. Cargo picks a new directory when `Cargo.lock` changes. Attempts were not spaced
(`BALD_INTERNAL_REPLACE_SPACING=0`), and by default the prediction from earlier link times also declines some in links of
0.1 to 0.2 s, where a patch of the 40 to 50 codegen units that a commit changes takes about as long.
On real Windows, x64 and ARM64, 13 of the 14 edits after the second link of the `cargo` program above were patched
(12-25); the other needs a function of `core` whose own needs the image lacks. In one patch `grow` moved, and cdb
stepped into it and showed the same lines, frames and locals as in the clean link.

With a small `codegen-units`, such as the 16 of the `rust` program of the script above, rustc merges units, and an edit can move
many functions to other objects. Then most links are full: a COMDAT's kept copy or `main` would change its object.
Before, a Cargo binary's link (but no test's or library's) could patch on Windows itself, as it kept all unused code.

# What ordinary builds get from incremental linking

Measured on 2026-12-24 on Linux (4 cores), with Bald set up as the README says and no Bald settings. Each project
was built, then edited: the body of a function, a new function, a library, a header, a new file, a test. After each
edit the programs were run, except Mach-O's and Wasm's, and none failed.

The C++ project has 24 to 36 small files that use the standard library, a static library, a shared library and a
test program. Its links take 10 to 100 ms, and other work ran at the same time, so its times say little. Times below
come from one larger program, linked alone: 801 objects of `g++ -O2 -g`, 151 MB.

The Mach-O and MSVC-style projects are freestanding: they were linked with a generated `.tbd` and import library, as
neither Apple's SDK nor Microsoft's was there.

## Rules that hold for every build

- The first link of an output prepares nothing, as most outputs are linked once. So the first edit after a clean
  build, `make clean`, a lost cache or a fresh container links in full, and the second is patched. (Mach-O and PE
  prepare at the first link, except MinGW links that keep DWARF.)
- A build with nothing changed runs no links under any build system tested.
- A new file changes the command line, so the program links in full. Cargo is the exception.
- A header that most files include changes more than a patch places sooner. The full link is right there.
- An edit of a shared library's code keeps the programs that use it ([why](shared-library-interface.md)), except with
  Clang's ASan and TSan. A new export links each of them in full.

## Results

"Any size" means that edits that grow or add functions were patched too. "Same size" means that only edits were
that keep the size of the changed code.

| Build | Patched | Why not more |
| --- | --- | --- |
| CMake (Ninja, Make), Clang: Debug, RelWithDebInfo | Any size | |
| CMake (Ninja, Make), GCC: Debug | Any size | |
| CMake, GCC: RelWithDebInfo | Same size | GCC runs the link with `-O2`, which turns the room for patches off |
| CMake, either: Release | Same size | No debug information, by design |
| Meson, either: debug, debugoptimized | Any size | Meson passes no `-O` to the link |
| Meson, either: release | Same size | As CMake's |
| Make, `-g`, either; also `--gc-sections`, `-rdynamic`, UBSan, ccache | Any size | |
| Distribution flags (`-O2 -g`, PIE, hardening, `--as-needed`, build ID), Clang | Any size | |
| The same, GCC | Same size | `-O2` on the link's command line |
| `-Wl,-O1` with `-g` | Clang none, GCC same size | An optimized link, by design |
| Split DWARF | Any size | Before this change Clang none, GCC same size (DWARF 5) |
| Split DWARF and `--gdb-index` | Clang none, GCC same size | The index would name old units |
| `-gz` | None | The drivers also compress the output's debug information |
| `-Wl,-Map` | Clang none, GCC same size | The map has to be written again |
| ASan, TSan | Same size | Clang: old COMMON symbols, and one array of initializers for all objects. GCC was given `-O1` |
| `--coverage` | Clang none, GCC same size | Clang's functions run on into the next section. GCC adds an initializer with a priority |
| Lua's makefile: as shipped; with `-g` | Same size; any size | |
| Automake, libtool, curl | None when measured; now some | The output is deleted before each link. Bald now [keeps a copy](deleted-outputs.md); with stock `-g -O2`, same size only |
| Bazel (Clang) | None | The output is deleted, and there is no home directory for a cache |
| Go with cgo | None | Each link is in a new temporary directory |
| Swift packages, debug and release | The program's own files | Public stored properties, see below |
| Cargo, debug: programs, tests, cdylibs, build scripts' users, new files | Any size | |
| Cargo, `debug = "line-tables-only"` | Any size | |
| Cargo, release, also with `debug = true` | Same size, few | rustc passes `-O1` |
| Cargo, a proc macro or build script itself | Few | Its metadata is in merged data |
| `clang-cl`, `lld-link`: `/DEBUG`, `/DEBUG /INCREMENTAL` | Edits of bodies | A new function changes the object's symbols |
| `clang-cl`: `/OPT:REF /OPT:ICF`, or no `/DEBUG` | None | As with Microsoft's linker |
| MinGW, GCC or Clang, `-g` | Any size | Not a new inline or template function, static object or import, or i386 frame ([list](pe-relink-histories.md)) |
| MinGW without `-g` | None | No debug information, by design |
| Mach-O, `-g` or `-O2 -g` | Any size | |
| Mach-O, `-O2`, `-dead_strip` | Same size | |
| Wasm (wasi-sdk) C++, `-g` | None | Template and inline functions, see [Wasm relinks](wasm-relink-histories.md) |
| Wasm (wasi-sdk) C++, `-O2` | None | Clang runs `wasm-opt` on the output if it is on `PATH` |

The caches of the small programs take 0.2 to 7 MB, those of Cargo's debug binaries about as much as the binary, as
they hold a copy of it (59 MB for 51). Patched outputs grow: 6.4 to 16.7 MB (CMake Debug), 32 to 51 MB (Cargo).

A command after the link can stop patches too. Copying the output (`install`, `cp`) does no harm. After `strip`,
`touch`, a move or a deletion the next link is full. So it is after `chmod` or a new hard link to the output, and
those builds also pay for a cache each time.

Emscripten, Xcode, Buck, a Microsoft SDK and `zig cc` were not measured. `zig cc` ignores `--ld-path` with a warning.

## The gaps, ranked

The order is a judgement from two things: how many projects use the build in its default form, and what each edit
loses. The first is not measured: it rests on the defaults of the tools. The second is, on the program of 801 objects:

| Link | Time |
| --- | ---: |
| Full | 127 ms |
| Full, with room for patches | 133 ms |
| Patched, one object changed | 16 ms |
| Nothing changed | 7 ms |

So each edit that is not patched loses about 110 ms here, and more in larger programs.

1. **GCC with `-O2 -g`.** CMake's RelWithDebInfo with GCC, the common choice for large C++ programs that are too slow
   without optimization. Clang's builds with the same flags are patched. (Package builds use these flags too, but link once.)
2. **Outputs deleted before each link.** All of Automake and libtool, and Bazel. More projects than the first, but
   most programs of Automake are small: curl's take 40 to 80 ms.
3. **The first edit after a clean build.** Every project, but one link for each output.
4. **New exports of shared libraries.** Large C++ projects with many of them, such as LLVM with
   `BUILD_SHARED_LIBS`: one new function links every user in full.
5. **Wasm C++.** No edit of an ordinary C++ program is patched.
6. **New files in C and C++.** Every project, but a rare edit, and the build runs CMake or Meson again anyway.
7. **Sanitizers and coverage with Clang.** Common in test builds. Compiling and running them takes far longer.
8. **Swift on Linux.** Edits of any module with a public stored property.
9. **`-gz`, `--gdb-index`, map files.** Only where a project asks for them.
10. **`chmod` or a hard link after the link.** Rare.

## Options for the large ones

**GCC with `-O2 -g`.** Let `-g` on the same command line keep the room, as Clang's builds do. First links do not
change. The output of later links grows by half (151 to 225 MB), and people do ship RelWithDebInfo binaries. Full
relinks took 4% longer, which is within the noise of ten runs. The rule is `compiler_optimized` in `bald-args-incremental`.

**Deleted outputs.** rustc deletes its outputs too, and Bald keeps a copy of those beside the cache
(`bald-output-retain`). Since this was written the same is done for ELF outputs that any build deletes:
[deleted outputs](deleted-outputs.md) says how, and what it is worth. The concerns were:

- Cost: disk for a second copy, and the time to write it on file systems that cannot clone (ext4). The next link
  has to copy it back, so for small programs a full link is as fast.
- Risk: a build deletes an output to be sure of a new one, and would get a patched one. The copy also has to be
  told from one that belongs to an earlier output of that name.
- It does not help Bazel, which has no cache directory either, nor Go, whose output has a new path each time.
- libtool also links a program again when it is first run from the build directory, under a name with the
  process ID in it. No cache can serve those.

**New exports.** The interface's hash says only that it changed. A record of the names could show that names were
only added. If the link neither lacks nor defines any of them, the user stays as it is. That needs the names each
link looked up in vain, and care with versions, copy relocations and `--as-needed`.

**The first edit.** The first link could prepare the cache where the build seems to be a developer's. That makes
clean builds slower and larger, which is why it does not.

**Swift.** The compiler puts descriptors of public stored properties in merged constants, under strong global names.
A patch cannot tell whether a changed object still owns one. If the new object defines the same name with the same
bytes the old address stays right, but the proof that drops old definitions would have to learn it.

**`chmod`.** Compare a digest when only the change time moved. A hard link has to stay refused: a patch
would write through it into the other name.

## Changed with this measurement

- Objects with split DWARF 5 are patched. Clang's never were, and GCC's only by edits of the same size.
- A shared library's compressed debug sections are not part of its interface, so with `-gz` its users stay.
- A link that has no place for a cache (no home directory, as in Bazel's and Nix's sandboxes) leaves no room for patches.
  Its outputs were about twice as large for nothing.
- The reasons for `-gz`, for a library's new interface and for a cache that the last link did not prepare say so.

The tests are `compiler_defaults.rs` and `default_first_link.rs` in `crates/bald/tests/incremental_elf`.

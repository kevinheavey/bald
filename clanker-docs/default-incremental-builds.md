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
  prepare at the first link, except MinGW links that keep DWARF and links with `/OPT:REF,NOICF`, such as rustc's.)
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
| CMake (Ninja, Make), GCC: Debug, RelWithDebInfo | Any size | Before this change RelWithDebInfo same size |
| CMake, either: Release | Same size | No debug information, by design |
| Meson, either: debug, debugoptimized | Any size | Meson passes no `-O` to the link |
| Meson, either: release | Same size | As CMake's |
| Make, `-g`, either; also `--gc-sections`, `-rdynamic`, UBSan, ccache | Any size | |
| Distribution flags (`-O2 -g`, PIE, hardening, `--as-needed`, build ID), either | Any size | Before this change GCC same size |
| `-Wl,-O1` with `-g` | Clang none, GCC same size | An optimized link, by design |
| Split DWARF | Any size | Before this change Clang none, GCC same size (DWARF 5) |
| Split DWARF and `--gdb-index` | Clang none, GCC same size | The index would name old units |
| `-gz` | None | The drivers also compress the output's debug information |
| `-Wl,-Map` | Clang none, GCC same size | The map has to be written again |
| ASan, TSan, `--coverage`, GCC | Any size | Before 2026-12-25 same size: they add an [initializer with a priority](elf-relink-initializers.md) |
| TSan, MSan, `--coverage`, Clang | Any size | As GCC's |
| ASan, Clang | None | Every object defines a COMMON symbol. No room is left |
| `-fprofile-instr-generate -fcoverage-mapping`, Clang | None | Every object defines a symbol in a section that is not loaded. No room is left |
| Lua's makefile: as shipped; with `-g` | Same size; any size | |
| Automake, `-g` or stock `-g -O2` | Any size | The output is deleted before each link, so none when first measured. Bald now [keeps a copy](deleted-outputs.md) of those from 1 MiB on |
| libtool, curl | None when measured | As Automake; not measured again |
| Bazel (Clang) | None | The output is deleted, and there is no home directory for a cache |
| Go with cgo | None | Each link is in a new temporary directory |
| Swift packages, debug and release | The program's own files | Public stored properties, see below |
| Cargo, debug: programs, tests, cdylibs, build scripts' users, new files | Any size | |
| Cargo, debug, for Windows (`*-msvc`, `*-windows-gnu`): programs, tests, cdylibs | Any size | Adding or removing an export of a DLL links in full. A few edits change which archive members are needed ([more](native-relinks.md#rust-debug-builds)) |
| Cargo, `debug = "line-tables-only"` | Any size | |
| Cargo, release, also with `debug = true` | Same size, few | rustc passes `-O1` |
| Cargo, a proc macro or build script itself | Few | Its metadata is in merged data |
| `clang-cl`, `lld-link`: `/DEBUG`, `/DEBUG /INCREMENTAL` | Edits of bodies | A new function changes the object's symbols |
| `clang-cl`: `/OPT:REF /OPT:ICF`, or no `/DEBUG` | None | As with Microsoft's linker |
| MinGW, Clang or GCC, `-g`, also with `-O2` (RelWithDebInfo) | Any size | Not a new inline or template function, static object or import, or i386 frame ([list](pe-relink-histories.md)) |
| MinGW without `-g` | None | No debug information, by design |
| Mach-O, `-g` or `-O2 -g` | Any size | |
| Mach-O, `-O2`, `-dead_strip` | Same size | |
| Wasm (wasi-sdk) C++, `-g` | None | Template and inline functions, see [Wasm relinks](wasm-relink-histories.md) |
| Emscripten, `-g`; wasip2 programs | None | Another tool rewrites the module, or it is linked under a new name each time. No room is left |
| Wasm (wasi-sdk) C++, `-O2` | None | Clang runs `wasm-opt` on the output if it is on `PATH` |

The caches of the small programs take 0.2 to 7 MB, those of Cargo's debug binaries about as much as the binary, as
they hold a copy of it (59 MB for 51). Patched outputs grow: 6.4 to 16.7 MB (CMake Debug), 32 to 51 MB (Cargo).

A command after the link can stop patches too. Copying the output (`install`, `cp`) does no harm. After `strip`,
`touch`, a move or a deletion the next link is full. So it is after `chmod` or a new hard link to the output, and
those builds also pay for a cache each time.

Mach-O outputs are patched on Windows too, in the same way. The copy kept beside the cache is a hard link of the output
there, and links take no claim on it, so a patch looks once more whether the output changed after it moved it aside.

Measured on GitHub's `windows-2025` and `windows-11-arm` runners on 2026-12-26: a dylib of 300 objects with 18,000 functions and
debug maps, 12.9 MB, patched and full links in turn, medians of 13 rounds. All edits were patched. Signed and unsigned
outputs, and `--incremental` and the default cache, took the same time within 3 ms on x64.

| Link | x64, patched | x64, full | ARM64, patched | ARM64, full |
| --- | --- | --- | --- | --- |
| Nothing changed | 22-23 ms | 63-65 ms | 34-36 ms | 70-71 ms |
| A constant changed | 26 ms | 65-67 ms | 38-39 ms | 71 ms |
| Code added | 36-39 ms | 67-68 ms | 48-49 ms | 70-72 ms |
| Changed, and the output deleted | 34 ms | 66-70 ms | 46 ms | 71-73 ms |

A first link takes no longer than one without a cache. As for PE, a deleted output is linked in full where
the cache is on another volume (`native-relinks.md`).

Emscripten is in [WebAssembly toolchains](wasm-toolchains.md#debug-builds). Xcode, Buck, a Microsoft SDK and `zig cc` were not measured. `zig cc` ignores `--ld-path` with a warning.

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

1. **Outputs deleted before each link.** All of Automake and libtool, and Bazel. Many projects, but
   most programs of Automake are small: curl's take 40 to 80 ms.
2. **The first edit after a clean build.** Every project, but one link for each output.
3. **New exports of shared libraries.** Large C++ projects with many of them, such as LLVM with
   `BUILD_SHARED_LIBS`: one new function links every user in full.
4. **Wasm C++.** No edit of an ordinary C++ program is patched.
5. **New files in C and C++.** Every project, but a rare edit, and the build runs CMake or Meson again anyway.
6. **ASan and source-based coverage with Clang.** Common in test builds. Compiling and running them takes far longer.
7. **Swift on Linux.** Edits of any module with a public stored property.
8. **`-gz`, `--gdb-index`, map files.** Only where a project asks for them.
9. **`chmod` or a hard link after the link.** Rare.

## Options for the large ones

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

**New exports.** Not now: the replayed histories gave no sign that it matters. Measure it first on a project with
many shared libraries. The interface's hash says only that it changed. A record of the names could show that names were
only added. If the link neither lacks nor defines any of them, the user stays as it is. That needs the names each
link looked up in vain, and care with versions, copy relocations and `--as-needed`.

**The first edit.** The first link could prepare the cache where the build seems to be a developer's. That makes
clean builds slower and larger, which is why it does not.

**Swift.** The compiler puts descriptors of public stored properties in merged constants, under strong global names.
A patch cannot tell whether a changed object still owns one. If the new object defines the same name with the same
bytes the old address stays right, but the proof that drops old definitions would have to learn it.

**`chmod`.** Compare a digest when only the change time moved. A hard link has to stay refused: a patch
would write through it into the other name.

## GCC with `-O2 -g`

GCC tells the linker its `-O` in `COLLECT_GCC_OPTIONS`, and that alone used to turn the room for patches off, from a
time when the first link of an output left room. Now objects with debug information keep it, as with Clang, unless
the link is an LTO link ([the rule](compatibility.md#incremental-layout)). The instructions of each link, on one thread:

| Link | 801 objects, before | After | 2 objects, before | After |
| --- | ---: | ---: | ---: | ---: |
| First | 2,199 M | 2,200 M | 30.4 M | 30.4 M |
| Second, which prepares the cache | 3,644 M | 3,769 M | 50.2 M | 50.7 M |
| Edits that change sizes | 3,500 M | 47 to 50 M | 41 M | 5 M |
| Nothing changed | 4.8 M | 5.2 M | 1.9 M | 2.0 M |
| Output after the first link | 151 MB | 151 MB | 0.21 MB | 0.21 MB |
| Output after the second link | 151 MB | 225 MB | 0.21 MB | 1.24 MB |
| Output after the first patch | 151 MB | 230 MB | 0.21 MB | 5.38 MB |

Since 2026-12-25 the room is in proportion to a small program ([how much](compatibility.md#incremental-layout)). Another program of
two objects, before and after that, with eight edits after the second link. The same edits are patched:

| Output, length (on disk) | `g++ -O2 -g`, before | After | `clang++ -g`, before | After |
| --- | ---: | ---: | ---: | ---: |
| First link | 0.06 MB | 0.06 MB | 0.05 MB | 0.05 MB |
| Second link | 1.02 (1.02) MB | 0.20 (0.20) MB | 1.00 (1.00) MB | 0.18 (0.15) MB |
| First patch | 5.20 (1.08) MB | 1.31 (0.28) MB | 5.15 (1.05) MB | 1.23 (0.20) MB |
| Last patch | 6.13 (1.39) MB | 2.07 (0.80) MB | 5.57 (1.16) MB | 1.79 (0.65) MB |

No link took more instructions than before, of such a program or of the one with 801 objects, which keeps its room.
The [replayed histories](elf-relink-histories.md#room-in-proportion-to-the-program) patch as many edits as before.

- The first link of an output wrote the same bytes as before in 28 kinds of link: `-O1` to `-Ofast`, `-Os`, distribution flags,
  static, shared, split DWARF, `-gz`, sanitizers, coverage, LTO, Fortran. So did every link with `BALD_CACHE=0` or
  without a place for a cache. `-s`, `-Wl,-O1`, LTO and objects without debug information get no room later either.
- A package that links an output twice, or a RelWithDebInfo program shipped from a developer's build directory, is
  larger now. `--no-incremental` makes it small.
- Rust with GCC as its linker is unchanged at every `opt-level`, as rustc passes GCC no `-O`.
- Random edits of a RelWithDebInfo program gave the same behaviour, gdb sessions and `readelf` warnings as clean links.

## Clean builds

Is a clean build in the same directory as small as `--no-incremental` makes it? Two objects of `g++ -O2 -g`, edited a
few times and then built again, with the cache still there:

| Clean build | Output |
| --- | --- |
| New directory, or empty cache | Small |
| `make clean` or a deleted build directory, so that all objects are new; also through ccache | Small |
| The same, where the build deletes its output before each link (Automake, libtool) and was edited before | Small: what [counts as a clean build](deleted-outputs.md#what-counts-as-a-clean-build) drops the copy. Large when first measured |
| Only the output deleted, objects kept | Large |

The first link of an output leaves no room only for ELF on Unix, WebAssembly, and MinGW with DWARF. So the README advises
`--no-incremental`, which is right everywhere, for what is shipped.

## Changed with this measurement

- Objects with split DWARF 5 are patched. Clang's never were, and GCC's only by edits of the same size.
- A shared library's compressed debug sections are not part of its interface, so with `-gz` its users stay.
- A link that has no place for a cache (no home directory, as in Bazel's and Nix's sandboxes) leaves no room for patches.
  Its outputs were about twice as large for nothing.
- GCC's builds with `-O2 -g` are patched, see above.
- A first link that leaves no room has no `.eh_frame_hdr` that nobody asked for (`-static`).
- The reasons for `-gz`, for a library's new interface and for a cache that the last link did not prepare say so.

The tests are `compiler_defaults.rs` and `default_first_link.rs` in `crates/bald/tests/incremental_elf`.

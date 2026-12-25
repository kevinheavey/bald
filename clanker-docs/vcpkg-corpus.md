# Windows packages from vcpkg

[`scripts/vcpkg-corpus`](../scripts/vcpkg-corpus/README.md) builds popular C and C++ packages
with Microsoft's compiler, with `link.exe` and with Bald, and compares the results.

## Coverage

At vcpkg `5d4a3dc90c`, MSVC 14.44 and SDK 10.0.26100, in December 2026. All of these build and work alike with Bald,
apart from the differences below; the test suites of `suites.toml` have the same results.
OpenEXR's suite runs only for static libraries: with DLLs its tests hang, with `link.exe` too.

| Triplet | Batches of `ports.toml` |
| --- | --- |
| `x64-dynamic` | all |
| `x64-ltcg` | `pilot`, `images`, `network`; of `cxx`, those that `link.exe` can link |
| `x86-dynamic` | `pilot`, `images`, `network` |
| `x64-static`, `arm64-dynamic` | `pilot`, `images`, `network` |

abseil, libffi, protobuf, re2, snappy and tbb do not build as `x64-ltcg` with `link.exe` either.
For most links of `x64-ltcg` there is no third opinion, as LLD does not read `/GL` objects.

## Differences that are not faults

lld-link shares all of these but the second. `settle` in `facts.py` leaves them out.

- For `name @1` in a `.def` file, the import library of `link.exe` imports by number. Bald's
  imports by name, which works with the same DLL. Images that use the library differ alike.
- Import libraries of Bald mark exported variables as data even if the export does not say `DATA`. A
  program that names one without `dllimport` then gets an error instead of the bytes of a jump.
- `link.exe` calls a DLL that contains a function `main` a console program (gtest_main).
- The compiler names lambdas after the path of their source, so two builds of one package export
  different names (abseil). Only the links of the same inputs compare those.
- An incremental link of `link.exe` puts room between thread-locals, and lets exports point to jumps
  that have no line numbers.
- The PDB of `link.exe` has public names for import descriptors and delayed imports, which nothing looks up, and
  for `__volatile_metadata`, a table that lets ARM64 Windows run x64 code faster. Bald and LLD do not make it.
- MSBuild names `odbccp32.lib` on every link, and that library has old copies of four objects of the C runtime
  (`guard_support.obj` and others). `link.exe` looks for what a library's member needs in that library first, and so
  takes them from `msvcrt.lib`. Bald reads libraries in LLD's order, and like LLD takes the old copies (`_wmi.pyd`,
  libusb). The DLLs load and work. Kevin decided on 2026-12-25 to keep LLD's order.
- With `/guard:cf` (Qt, ICU), `link.exe` also sets the flags for a protected table of delayed imports and for
  export suppression, and lists a few functions fewer as targets of indirect calls. LLD's table is as Bald's.
- The PDBs of the others list functions whose code was discarded, at address 0 (`_InterlockedAdd` on ARM64). Bald's do not.
- Equal functions from different source files are folded into one, and a debugger then shows the
  file of the one that the linker kept.
- A DLL without code, such as `python3.dll`, has a load configuration only if Bald or LLD made it.
- An image for ARM64 says by default that it needs Windows 6.2 if `link.exe` made it, and 6.0 otherwise.
- `link.exe` also folds equal read-only data, and then functions that differ only in which copy they name.
  Bald and LLD keep data apart, whose address a program may compare.
- On x86, LLD and Bald number the exports of a .def file with decorated names (lcms) in another order than `link.exe`.
  Only exports without a number of their own are concerned.
- With `/DEBUG:FASTLINK`, the PDB of `link.exe` only points to the objects; that of the others is complete.
- `link.exe` leaves second names of a place in the C runtime (`memcpy_$fo$`) out of the PDB's public names.
- CMake links debug builds twice, first with an empty manifest. `link.exe` leaves an empty manifest
  out of the image. The second link replaces that file.

## Faults found

- With `/GL` and `/LTCG`, all generated code belonged to one module of Bald's PDB, while its symbols
  and lines were in others: a debugger found no line of any function (zeromq). Test:
  [`sections_belong_to_the_module_with_their_symbols`](../crates/bald-pe-image-pdb/tests/ltcg.rs);
  `scripts/probe-msvc-ltcg.py` checks real links.
- CMake's `COMPILE_PDB_NAME` can give the compiler's PDB the name of the target's (c-ares). Bald refused
  to replace that input. `link.exe` keeps its GUID, raises its age and appends to it, so the objects still find
  their types. Bald now does the same if no type index changes, and otherwise writes another GUID.
  LLD always does the latter: its second link warns and loses the debug information. Test:
  [`pdb_can_replace_the_compiler_pdb_of_its_objects`](../crates/bald/tests/pe/options_debug.rs).
- After a link with `/INCREMENTAL`, or a large one, Bald's worker process goes on to write its relink state. It
  still had a writable view of a PDB of 4 MiB or more. Until that is gone, Windows lets nobody open the file who
  lets nobody else write to it, even if no handle is left. CMake's `file(INSTALL)` of the PDB failed so (Boost, SDL2).
  Bald now unmaps such views before it reports the link done. The first fix unmapped them right after the report
  instead, which only a large PDB showed: one of 115 MB could not be opened for another 12-24 ms under Wine.
  Tests: `a_published_pdb_has_no_writer` in [`windows_mapping.rs`](../crates/bald-output-io/tests/windows_mapping.rs)
  and `large_outputs_have_no_writer_when_the_link_returns`; `probe:after_link` measures real links.
- The same worker set the time of the image anew, up to 0.3 s after the link was reported done, as if Windows
  moved times when it writes pages back (`probe:views` shows that NTFS does not). A file that the build made with
  the image meanwhile was then older than its input, and Ninja makes it again next time. The time is now settled
  before the link returns on local NTFS and ReFS volumes. Test: `outputs_are_final_when_the_link_returns` in
  [`lld_link_options.rs`](../crates/bald/tests/pe/lld_link_options.rs).
- Every link with a `.res` file made a temporary directory that only an external converter needs. Windows
  refused one once, and the link failed (SDL2). Test:
  [`resources_need_no_temporary_directory`](../crates/bald/tests/pe/lld_link_options.rs).
- `link.exe` itself expands `*` and `?` in the names of inputs, and LuaJIT links `lj_*.obj`. Bald, like LLD, looked
  for a file of that name. Test: `wildcards_name_inputs` in the same file; `probe:wildcards` shows the rules.
- `MSVCRT.lib` has a `_tzname` that is only another name of `__imp__tzname`, which nothing defines. Bald made
  that import point to `_tzname`, and so to itself. A program that uses it linked, but got the address of that
  pointer instead of names; ICU's configure step believed that `_tzname` exists. Both other linkers report it as
  undefined, and now Bald does.
  Test: `local_imports_through_aliases_and_commons_match_lld` in
  [`imports.rs`](../crates/bald/tests/pe/imports.rs).
- Tcl links with `-opt:icf,3`, an older spelling of `/OPT:ICF=3` that `link.exe` still reads. Bald, like LLD, refused
  the number. Test: `icf_takes_an_iteration_count_in_both_spellings` in
  [`lld_link_options.rs`](../crates/bald/tests/pe/lld_link_options.rs).
- An object can have a weak default for `__imp_f` while an import library defines it. Bald used the default, and
  the program jumped into code read as a pointer. Test: `an_imports_pointer_wins_over_a_weak_default_of_it` in
  [`imports.rs`](../crates/bald/tests/pe/imports.rs).
- `C2` makes copies of functions for callers that pass constants (`walk$s$0`), and does not say which source
  file they are from. Bald refused such a link with `/DEBUG` (Tcl). It now takes the file of the
  original, whose section precedes them. Test:
  [`owners.rs`](../crates/bald-pe-msvc-ltcg/tests/owners.rs); `probe:c2_copies`.
- `/LTCG` splits a library with `/GL` members into the native members that `C2` chose, loaded whole, and the
  others, of the same name. Since deb606d526 Bald did not search the latter, and their functions were undefined.
  Test: [`whole_archives.rs`](../crates/bald-pe-driver-inputs/tests/whole_archives.rs); the real links are in
  `scripts/probe-msvc-ltcg.py`.
- MSBuild follows the files that a tool uses with a DLL, which writes its lists as each process exits, and deletes them
  once the linker is done. Bald's worker still had one open, and CPython's build failed. A tracked link now
  has no worker. `probe:tracked` checks the lists.
- CMake writes a .def file with a DLL's symbols, up to the first `@@`. For a precompiled header's
  `__@@_PchSym_...` that leaves `__`, and only `link.exe` finds the symbol by it (simdjson). `link.exe` drops
  a first `?` or `@` (or, on x86, `_`) and all from the next `@` on, and refuses a name that several
  symbols then have. Bald, like LLD, knew few of these spellings on x64; now it tries them all, after LLD's. Test:
  `msvc_exports_find_every_decoration_of_a_name` in
  [`exports.rs`](../crates/bald/tests/pe/exports.rs); `probe:spellings` shows what `link.exe` takes. If a name
  fits a C++ symbol and also `name@@8`, `link.exe` takes the latter, and Bald still the C++ one, like LLD.
- On x86, no two functions with destructors to run after an exception were folded: Bald looked for their
  tables in `.xdata` only, and Microsoft's are in `.xdata$x`. The DLL of OpenEXR was 5 % larger than the other
  linkers'. Test: `icf_folds_i386_functions_with_equal_exception_tables` in
  [`icf/main.rs`](../crates/bald/tests/pe/icf/main.rs).
- harfbuzz has a table in an inline function that no code uses in the end. With `/LTCG` each file's copy still has a
  debug record, and `C2` says only in its own `.ipdb` whose it is. Bald refused the link. Its PDB now leaves out
  such data; functions without a known file are still refused. Test: `static_data_without_a_known_file_has_no_debug_record`
  in [`owners.rs`](../crates/bald-pe-msvc-ltcg/tests/owners.rs).
- Microsoft's STL gives imports second names: `/ALTERNATENAME:__imp___std_init_once_complete=__imp_InitOnceComplete`.
  Bald's PDB lacked such names, which both other linkers' have (OpenEXR on ARM64). Now full links and patches
  write them. Test: `pdb_publics_name_aliases_of_imports` in
  [`lld_link_options.rs`](../crates/bald/tests/pe/lld_link_options.rs).
- libusb links with `/ASSEMBLYRESOURCE:libusb-1.0.rc`, an option for .NET assemblies, which Bald and LLD did not know.
  `link.exe` ignores this and its relatives for other images, and does not open the files (`probe:assembly`). Now Bald
  does so too. Test: `link_exe_compatibility_options_are_ignored` in
  [`lld_link_options.rs`](../crates/bald/tests/pe/lld_link_options.rs).

## Limits that remain

- The copies of deleted outputs that let Bald patch after Cargo's deletion are hard links beside the
  relink cache, in `%LOCALAPPDATA%`. For a project on another volume than that there are none, and each such link is a
  full one. `probe:deleted` shows both cases.

## The dataset

`scripts/vcpkg-corpus/dataset.py` makes a dataset of the captures, so that they outlive the 14 days of artifacts.

- One capture is kept for each port and triplet: that with most whole links, and then the newest.
- LLD records no inputs of a link that it refuses, such as all with `/GL` objects, so the first revision has no `x64-ltcg` link.
  The shim now asks link.exe for them, with a second link: `/linkreprofullpathrsp:FILE` lists what the command line names and the
  type databases, and `/verbose:lib` the libraries that objects ask for, which the first leaves out. `/linkrepro:DIR` would copy
  all of it, but also Microsoft's libraries and the whole environment (`env.setting`), and without paths (`probe:linkrepro`).
  Such a link has `ltcg` in its record and can be repeated only on Windows: its code comes from Microsoft's C2.
- LGPL, GPL and MPL ports are left out (such as cairo, glib and zeromq). Import libraries of such ports are among
  the inputs of others and stay: they hold names only.
- vcpkg has `"license": null` for ports whose terms are only in their copyright file. `licences.toml` has the ones that were read:
  snappy, quirc and opencv4 with its default features. qtbase and ffmpeg stay out: they are under the LGPL.
- opencv4's portfile collects the notices of SoftFloat, MSCR, KAZE and AKAZE by a pattern, which `licences.py` does not follow: `MORE` names
  them. `gapi` is a default feature but is not built without `ade`.
- A static library brings its port into another port's links: utf8-range in protobuf, abseil in re2, quirc in opencv4. The first
  revision had utf8-range's objects without its licence text (MIT). The second has it, and `check` looks for both.
- A unit stays as the published revision has it unless a new capture adds links or a version: every build has other objects,
  so that taking all new captures would have added gigabytes without a new case.
- Second revision, 2026-12-25: 1,320 links of 196 units. Linux repeats 1,237 without a difference that is not known. 83 results
  of LLD there are not as recorded, all in links with other versions of Microsoft's libraries. The 83 `/GL` links were
  repeated on Windows: all as recorded with link.exe, and with Bald all but openjph.0.32.dll, whose PDB has two more functions.
- The images that `link.exe` made are not kept, only their facts: they contain Microsoft's runtime.
- LLD on Linux makes from the same inputs what it made on Windows, so it shows whether a machine is fit for a comparison.
- First full replay on Linux, 2026-12-25: 926 links of 132 units. LLD gave the recorded results for 923. The other
  three (bzip2 and sqlite3 for `x64-static`) link code of the Universal C Runtime, of which xwin has another build than
  GitHub's machines. `pdb_facts.py` agrees with `dbghelp.dll` on all 923. Of Microsoft's 102 files, 93 were the same.
- Under Wine, 437 runs of 312 files that Bald and LLD linked gave equal results: 274 succeed, and 163 end with the same error
  with both, such as a missing DLL of another port or an unknown option.
- GitHub's x64 and ARM64 machines have the same version of the SDK and yet different files, so the list of digests has both.

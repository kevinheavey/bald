# Windows packages from vcpkg

[`scripts/vcpkg-corpus`](../scripts/vcpkg-corpus/README.md) builds popular C and C++ packages
with Microsoft's compiler, with `link.exe` and with Bald, and compares the results.

## Differences that are not faults

lld-link shares all of these. `settle` in `facts.py` leaves them out.

- For `name @1` in a `.def` file, the import library of `link.exe` imports by number. Bald's
  imports by name, which works with the same DLL. Images that use the library differ alike.
- An incremental link of `link.exe` puts room between thread-locals, and lets exports point to jumps
  that have no line numbers.
- The PDB of `link.exe` has public names for import descriptors, which nothing looks up, and
  for `__volatile_metadata`, a table that lets ARM64 Windows run x64 code faster. Bald and LLD do not make it.
- Equal functions from different source files are folded into one, and a debugger then shows the
  file of the one that the linker kept.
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

# Windows packages from vcpkg

[`scripts/vcpkg-corpus`](../scripts/vcpkg-corpus/README.md) builds popular C and C++ packages
with Microsoft's compiler, with `link.exe` and with Bald, and compares the results.

## Differences that are not faults

lld-link shares all of these. `settle` in `facts.py` leaves them out.

- For `name @1` in a `.def` file, the import library of `link.exe` imports by number. Bald's
  imports by name, which works with the same DLL.
- An incremental link of `link.exe` puts room between thread-locals, and lets exports point to jumps
  that have no line numbers.
- The PDB of `link.exe` has public names for import descriptors, which nothing looks up, and
  for `__volatile_metadata`, a table that lets ARM64 Windows run x64 code faster. Bald and LLD do not make it.
- Equal functions from different source files are folded into one, and a debugger then shows the
  file of the one that the linker kept.
- CMake links debug builds twice, first with an empty manifest. `link.exe` leaves an empty manifest
  out of the image. The second link replaces that file.

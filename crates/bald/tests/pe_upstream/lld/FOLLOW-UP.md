# Follow-up on the 24 unresolved LLVM LLD PE cases

Eight fixtures reproduce six Bald issues. Three fixtures establish two compatibility gaps in auxiliary output and library discovery. Two fixtures reflect linker policy, and eleven differ in diagnostics, metadata, or layout with equivalent results in the targeted probes.

The follow-up compares Bald with LLVM LLD 23.1.8 on Linux using the pinned LLVM 23.1.1 fixtures and matching LLVM 23.1.8 tools and LTO adapter. All 24 fixtures pass their strict FileCheck assertions with LLD and fail at least one assertion or expected command status with Bald. The findings below use produced artifacts and control inputs to check the behavior behind those failures. Native MSVC linker and debugger behavior was outside the probes. [Bald revision tested](https://github.com/kevinheavey/bald/commit/8b26d38f12)

## Confirmed issues

| Issue | Evidence | Fixture |
| --- | --- | --- |
| Long COFF section warning controls | With `/WX`, both linkers reject the fixture under normal warning settings. Bald still emits two warnings and fails when either `/IGNORE:LONGSECTIONS` or `/LLDMINGW` should suppress them. LLD succeeds in both variants. | [long-section-name.test](fixtures/lld/test/COFF/long-section-name.test) |
| ThinLTO cache expiry across configurations | With `prune_interval=0s:prune_after=1h`, build once, backdate the two resulting native objects, and link again with `/mllvm:-max-devirt-iterations=1`. Bald removes a backdated sentinel from the active namespace and retains both expired objects from the first namespace. LLD removes the old objects on the second link. Bald reuses unchanged entries and invalidates the affected entry after an IR edit. | [lto-cache.ll](fixtures/lld/test/COFF/lto-cache.ll) |
| CodeView procedure ID recovery | All three inputs link with `/DEBUG` absent. With it enabled, Bald aborts on an out-of-range ID or a type/item namespace mismatch. LLD emits the procedure symbol with type `0x0007 (<not translated>)`. For the type-server case, a sibling compiler PDB with the matching GUID and age 1 isolates the invalid procedure ID from path and age validation. Removing that PDB instead takes the recoverable LNK4099 path in both linkers. | [pdb-invalid-func-type.yaml](fixtures/lld/test/COFF/pdb-invalid-func-type.yaml), [pdb-invalid-func-type-2.yaml](fixtures/lld/test/COFF/pdb-invalid-func-type-2.yaml), [pdb-type-server-invalid-signature.yaml](fixtures/lld/test/COFF/pdb-type-server-invalid-signature.yaml) |
| Distributed ThinLTO with a thin archive | Bald's index refers to a synthetic name such as `members.libbar.obj208` for an import whose bitcode lives in `bar.obj`. Clang reports a missing imported file and leaves a zero-byte backend output. LLD emits the real member path and the same backend invocation produces a valid COFF object. Both produce valid backend objects when given `bar.obj` directly. | [thinlto-index-only.ll](fixtures/lld/test/COFF/thinlto-index-only.ll) |
| Ordinary weak alias to an anti-dependency | Add a relocation to `sym` in the `chain-bad2` input. Bald follows the ordinary weak alias through the anti-dependency and writes `03 00 00 00` into the image. LLD rejects the unresolved `sym`. Both reject the referenced anti-dependency-to-anti-dependency control and bind the strong-definition controls to `02 00 00 00`. | [weak-antidep-chain.test](fixtures/lld/test/COFF/weak-antidep-chain.test) |
| Wrapped i386 DLL import overrides an explicit weak alias | The input explicitly weak-aliases `__imp____wrap_bar` to absolute zero. Bald replaces that binding with a local pointer to `___wrap_bar`. LLD's jump operand is zero. Removing the weak declaration makes both linkers route the jump through a local pointer to `___wrap_bar`. | [wrap-dllimport.s](fixtures/lld/test/COFF/wrap-dllimport.s) |

## Compatibility gaps

| Fixture | Evidence |
| --- | --- |
| [lto-obj-path.ll](fixtures/lld/test/COFF/lto-obj-path.ll) | In index-only mode both linkers write the requested COFF object with `@feat.00`. In the ordinary ThinLTO link with `/LLDSAVETEMPS` and `/LTO-OBJ-PATH`, both produce the PE and the per-module native objects. LLD also saves an `out.exe.lto.obj` containing only `@feat.00`. |
| [print-search-paths.s](fixtures/lld/test/COFF/print-search-paths.s), [print-search-paths-arm64.s](fixtures/lld/test/COFF/print-search-paths-arm64.s) | LLD searches the Clang runtime directories relative to its own installation. A synthetic toolchain under a temporary directory with a required archive only in `lib/clang/23/lib/windows` links with LLD on x86, x64, and ARM64. Bald requires an explicit `/LIBPATH` for that archive. Placing it in the corresponding Windows SDK directory under `/WINSYSROOT` works in both linkers. Bald's suite gates the ARM64EC branch. |

## Linker policy

| Fixture | Evidence |
| --- | --- |
| [associative-comdat-order.test](fixtures/lld/test/COFF/associative-comdat-order.test) | Bald links acyclic forward and backward chains, keeps all three contributions when rooted, and discards them when unrooted. It rejects an actual cycle. PE/COFF permits associations by section number with an acyclic chain that ends in a non-associative COMDAT. LLD rejects the fixture's forward reference. [PE/COFF COMDAT section selection](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format#comdat-sections-object-only) |
| [incremental.test](fixtures/lld/test/COFF/incremental.test) | Bald's explicit `/INCREMENTAL` chooses incremental layout with GC disabled by default. Explicit `/OPT:REF` and `/INCREMENTAL:NO` disable that layout. Bald preserves the unchanged import library on a `/DEBUG` relink even with incremental layout disabled. With `/OPT:NOREF` and explicit `/INCREMENTAL`, Bald can keep incremental state in the fixture's `/ORDER`, `/PROFILE`, and ICF combinations where LLD disables it. When the contents of the order file change, both linkers produce the new function order. |

## Artifact and reporting differences

| Fixture | Evidence |
| --- | --- |
| [autoimport-gnu-implib.s](fixtures/lld/test/COFF/autoimport-gnu-implib.s) | Both PEs import `foo.dll!data` and emit the same load from IAT slot RVA `0x2070`. Bald also shows `data` at that slot in the COFF symbol table. |
| [pdb-empty-sec.s](fixtures/lld/test/COFF/pdb-empty-sec.s) | LLD records the public label on the omitted section at `0000:0000`. Bald omits the label. A label in a retained section has a public record in both PDBs. For a referenced empty grouped contribution, both PDBs record section 3, offset 4, matching the PE relocation to RVA `0x3004`. |
| [pdb-file-static.test](fixtures/lld/test/COFF/pdb-file-static.test) | The PDB string offsets differ. Decoding the records gives the same `x` and `y` names, source paths, types, and flags. |
| [savetemps.ll](fixtures/lld/test/COFF/savetemps.ll) | Both produce four verifiable IR stages and the same entry instructions. FileCheck differs on Bald's extra `dso_local` attribute in the saved IR. |
| [thinlto-archives.ll](fixtures/lld/test/COFF/thinlto-archives.ll) | The resolution report's flags differ. Both distinguish the archive members by identity, complete the in-process link, and emit the same entry instructions. |
| [weak-external-cycle.test](fixtures/lld/test/COFF/weak-external-cycle.test) | With a real relocation, the pure weak cycle is unresolved in both linkers. In all three strong-definition input orders the relocation points to the same data RVA. The failure diagnostic lists different symbols. |
| [weak-external.test](fixtures/lld/test/COFF/weak-external.test) | Map lines differ. The entry is at RVA `0x1000` in the native link and `0x1010` in the mixed LTO link in both images. The entry instruction bytes agree in each pair. |
| [weak-external3.test](fixtures/lld/test/COFF/weak-external3.test) | Map lines differ. Both output pairs enter at RVA `0x1000`. The bitcode-only entry begins with `c3` and the mixed entry begins with `00`. |
| [wrap-i386.s](fixtures/lld/test/COFF/wrap-i386.s), [wrap.s](fixtures/lld/test/COFF/wrap.s) | Both use the wrapper value `0x11010` for the first two relocations and the real value `0x11000` for the third. Bald keeps the original unreferenced absolute `__real_foo` definition (with an additional underscore on i386) in the COFF symbol table. The PE export directories are empty. |
| [wrap-lto-1.ll](fixtures/lld/test/COFF/wrap-lto-1.ll) | The resolution flags differ. Full LTO and ThinLTO both preserve `entry → __wrap_bar → bar` in the final code. |

## Reproducing the behavioral differences

For the ThinLTO failure, use the fixture directory for `fixtures`, and set `linker` to a full path named `lld-link`. Use a fresh output directory for each linker. Bald needs the matching LLVM LTO adapter.

```sh
opt -thinlto-bc "$fixtures/thinlto-index-only.ll" -o foo.obj
opt -thinlto-bc "$fixtures/Inputs/thinlto.ll" -o bar.obj
llvm-ar rcsT members.lib bar.obj
"$linker" /thinlto-index-only /entry:main /out:noimage.exe foo.obj members.lib
llvm-dis foo.obj.thinlto.bc -o -
clang --target=x86_64-pc-windows-msvc -Wno-override-module -x ir -O2 -c \
  -fthinlto-index=foo.obj.thinlto.bc foo.obj -o backend.obj
llvm-nm backend.obj
```

Inspect the backend object even if Clang exits successfully. The missing import path produces a diagnostic and may leave an empty file with exit status zero.

For the anti-dependency failure, split the fixture and give the existing weak chain a live relocation. Linking `chain-good2.s` with `globals-good.s` and the same added relocation provides a strong-definition control.

```sh
split-file "$fixtures/weak-antidep-chain.test" parts
cd parts
printf '\n.section .refs,"r"\n.long sym\n' >> chain-bad2.s
llvm-mc -triple=x86_64-windows-msvc -filetype=obj chain-bad2.s -o chain.obj
llvm-mc -triple=x86_64-windows-msvc -filetype=obj globals-bad.s -o globals.obj
"$linker" /dll /noentry /out:chain.dll chain.obj globals.obj
llvm-objdump -s -j .refs chain.dll
```

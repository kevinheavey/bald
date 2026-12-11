# Follow-up on the 24 unresolved LLVM LLD PE cases

Eight fixtures reproduce six Bald issues. Three fixtures establish two compatibility gaps in auxiliary output and library discovery. Two fixtures reflect linker policy, and eleven differ in diagnostics, metadata, or layout with equivalent results in the targeted probes.

The six issues are repaired. The original long-section, wrapped DLL import, and distributed ThinLTO fixtures are enabled. Focused tests verify cache pruning, the recovered PDB records, and rejection of invalid weak chains. [Baseline](baseline.tsv) · [Follow-up regressions](follow_up_repairs.rs)

The integrated PE harness reported 266 passed and zero failures with LLVM 23.1.8 on Linux, including the harness entries for ten host or SDK gates. [Integrated revision tested](https://github.com/kevinheavey/bald/commit/39fbf65ffe)

The LLVM helper runs the cache sweep at the configured pruning interval. Rebuilding a separately installed helper picks up the sweep and gives its first link a new cache namespace under the existing helper fingerprinting rules.

The audit compared Bald with LLVM LLD 23.1.8 on Linux using the pinned LLVM 23.1.1 fixtures and matching LLVM 23.1.8 tools and LTO adapter. At the audited revision, all 24 fixtures passed their strict FileCheck assertions with LLD and failed at least one assertion or expected command status with Bald. The findings below use produced artifacts and control inputs to check the behavior behind those failures. Native MSVC linker and debugger behavior was outside the probes. [Bald revision audited](https://github.com/kevinheavey/bald/commit/8b26d38f12)

## Confirmed issues

| Issue | Evidence | Fixture |
| --- | --- | --- |
| Long COFF section warning controls | With `/WX`, both linkers reject the fixture under normal warning settings. Bald still emits two warnings and fails when either `/IGNORE:LONGSECTIONS` or `/LLDMINGW` should suppress them. LLD succeeds in both variants. | [long-section-name.test](fixtures/lld/test/COFF/long-section-name.test) |
| ThinLTO cache expiry across configurations | With `prune_interval=0s:prune_after=1h`, build once, backdate the two resulting native objects, and link again with `/mllvm:-max-devirt-iterations=1`. Bald removes a backdated sentinel from the active namespace and retains both expired objects from the first namespace. LLD removes the old objects on the second link. Bald reuses unchanged entries and invalidates the affected entry after an IR edit. | [lto-cache.ll](fixtures/lld/test/COFF/lto-cache.ll) |
| CodeView procedure ID recovery | All three inputs link with `/DEBUG` absent. With it enabled, Bald aborts on an out-of-range ID or a type/item namespace mismatch. LLD emits the procedure symbol with type `0x0007 (<not translated>)`. For the type-server case, a sibling compiler PDB with the matching GUID and age 1 isolates the invalid procedure ID from path and age validation. Removing that PDB instead takes the recoverable LNK4099 path in both linkers. | [pdb-invalid-func-type.yaml](fixtures/lld/test/COFF/pdb-invalid-func-type.yaml), [pdb-invalid-func-type-2.yaml](fixtures/lld/test/COFF/pdb-invalid-func-type-2.yaml), [pdb-type-server-invalid-signature.yaml](fixtures/lld/test/COFF/pdb-type-server-invalid-signature.yaml) |
| Distributed ThinLTO with a thin archive | Bald's index refers to a synthetic name such as `members.libbar.obj208` for an import whose bitcode lives in `bar.obj`. Clang reports a missing imported file and leaves a zero-byte backend output. LLD emits the real member path and the same backend invocation produces a valid COFF object. Both produce valid backend objects when given `bar.obj` directly. | [thinlto-index-only.ll](fixtures/lld/test/COFF/thinlto-index-only.ll) |
| Unresolved weak anti-dependency chains | Bald accepts both invalid chains when the object declares them without a relocation. LLD rejects the unresolved `sym` based on the declaration. With a separate object that relocates against `sym`, both linkers reject both chains. An earlier probe appended the relocation to the alias's own assembly, where the assembler redirected it to `sym2`. Both linkers accept the strong-definition controls. | [weak-antidep-chain.test](fixtures/lld/test/COFF/weak-antidep-chain.test) |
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

For the anti-dependency failure, split the fixture and link the object that declares the invalid chain. Linking `chain-good2.s` with `globals-good.s` provides a strong-definition control.

```sh
split-file "$fixtures/weak-antidep-chain.test" parts
cd parts
llvm-mc -triple=x86_64-windows-msvc -filetype=obj chain-bad2.s -o chain.obj
llvm-mc -triple=x86_64-windows-msvc -filetype=obj globals-bad.s -o globals.obj
"$linker" /dll /noentry /out:chain.dll chain.obj globals.obj
```

## Repair timings

Linux cross-link timings use optimized `ci-test` binaries, LLVM 23.1.8, four workers, warm inputs, and `--no-fork`. Bald's relink cache and automatic incremental layout are disabled. The LLVM object cache is warm in the cached ThinLTO workload. The native workloads use one object or Clang-generated x64 COFF objects with chained calls and CodeView records. The ThinLTO workloads use a root module and 96 bitcode modules in a thin archive.

Each row reports the median of randomized before/after pairs and a bootstrap 95% interval for wall time. Native workloads use 100 pairs, the first ThinLTO run uses 80 pairs, and the distributed-index repeat uses 320 pairs. Every wall-time interval includes zero. The measured repair build applies both repair patches to the runtime at `bf5224fe21`, which matches the before build. [Before revision](https://github.com/kevinheavey/bald/commit/c6be32964f) · [Repair build base](https://github.com/kevinheavey/bald/commit/bf5224fe21)

| Workload | Before wall median | After wall median | Paired wall change (95% interval) | Paired CPU change |
| --- | ---: | ---: | ---: | ---: |
| One object | 4.618 ms | 4.460 ms | −2.81% (−6.07% to +0.08%) | −3.28% |
| 1,501 objects | 19.765 ms | 19.386 ms | −2.37% (−4.80% to +1.20%) | −1.16% |
| 1,500 selected archive members | 21.256 ms | 21.233 ms | −0.32% (−3.02% to +2.78%) | −0.26% |
| 1,501 objects with PDB output | 36.492 ms | 36.148 ms | +0.55% (−2.35% to +2.59%) | −0.01% |
| Cached ThinLTO | 233.565 ms | 232.426 ms | +0.21% (−2.73% to +3.22%) | +1.11% |
| Distributed ThinLTO index | 34.417 ms | 34.908 ms | +3.22% (−2.41% to +6.15%) | +1.92% |
| Distributed ThinLTO index, repeat | 37.884 ms | 38.813 ms | +1.15% (−1.82% to +4.80%) | +0.85% |

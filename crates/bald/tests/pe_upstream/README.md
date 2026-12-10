# Windows linker test inventory

Audited on 2026-12-10 against Bald `cfe214f6bd` plus 34 draft Rust tests for the `pe_upstream` integration target. The draft fixtures are cited by filename and were pending at publication. Coverage labels include those fixtures. A port can cover the same behavior with different inputs, and a partial port leaves the named upstream assertion or configuration open. The RAD section uses the later Rust migration in Bald `300b28d02c`.

| Upstream | Scope | Inventory |
| --- | --- | --- |
| GNU binutils 2.44 | All six PE-specific drivers in `ld/testsuite/ld-pe` | [GNU case tables](#gnu-binutils) |
| Zig | All seven cases in `test/link/windows.zig` and their target variants | [Zig case table](#zig) |
| MinGW-w64 | 183 registered CRT test programs and DLL TLS subcases | [CRT register](mingw-crt.tsv) |
| Rust | 64 Windows link, link-driver, loader, and related cases from `run-make` | [Rust register](rust-run-make.tsv) |
| LLVM LLD 23.1.1 | All 565 lit tests in `lld/test/COFF` and `lld/test/MinGW` | [LLD register](llvm-lld.tsv) |
| RAD Linker | All 159 declarations at upstream revision `5b0d5f67a4`, mapped to `pe_rad` or documented exceptions | [RAD register](rad-linker.tsv) |

In the registers, **Open** means the upstream assertion still needs a port. **Related** points to coverage of a similar behavior. A `-` cell indicates an inapplicable field or an unavailable reference.

Run the checked-in Rust ports with `cargo test --profile ci-test --locked -p bald --test pe_upstream -- --nocapture`. The PE32 runtime and executable process-detach assertions in the inventory require a native Windows run.

## GNU binutils

Source revision [binutils-2_44, `ld/testsuite/ld-pe`](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/tree/binutils-2_44/ld/testsuite/ld-pe). The generic DejaGnu harness supports `--target`, and the checked-in [nightly targets](../../../../scripts/nightly.sh) are Linux targets. The tables below cover the PE-specific drivers.

### pe.exp

| Case | Existing Bald coverage and remaining assertions |
| --- | --- |
| `.secrel32`, `.secidx`, `.secrel32 w/ relocs`, `.secidx w/ relocs` | **Ported for MinGW targets.** The draft Rust relocation case in `binutils.rs` checks index and byte offset, with and without a base relocation, on i386, x64, and ARM64. The Cygwin x86/x64 `--disable-auto-import` variants and ARM WinCE branches are open. |
| `Empty export table`, `TLS directory entry` | **Partial.** x64 semantic ports exist. The PE32 tables and original target-specific TLS header values remain open. ARM WinCE requires a supported linker target. |
| `pe-aarch64` | **Open.** The default-layout immediate, branch and return disassembly fixture is absent. |
| `aarch64` | **Partial.** The existing port checks `SECTION`, `SECREL` and `ADDR64`. The 0x1000-image-base matrix remains open. It covers `ADDR32`, `ADDR64`, `ADDR32NB`, branch and call `BRANCH26`, `BRANCH19`, `BRANCH14`, `PAGEBASE_REL21`, `REL21`, scaled `PAGEOFFSET_12L` from 8 through 128 bits, and `PAGEOFFSET_12A`, with signed addends. [Related ARM64 tests](../pe/arm64.rs) |
| `image_size` | **Partial.** The Rust fixture checks aligned PE image bounds. The upstream script and data layout are open. |
| `export_dynamic_warning` | **Ported.** The Rust fixture checks the warning, cancellation, and the export table when using `--export-all-symbols`. |
| `longsecn` | **Partial.** [GNU name tests](../pe/mingw_gnu.rs) exercise final-image defaults. The original mix of long, short, and grouped input sections and its header dump are open. |
| `longsecn-1`, `longsecn-2` | **Partial.** Explicit final-image disable/enable has a Rust port. The original multi-section, code/data/grouped-name matrix is open. |
| `longsecn-3`, `longsecn-4`, `longsecn-5` | **Blocked.** Relocatable output with default, disabled, and enabled long names, respectively. Bald's [PE frontend](../../../bald-pe-frontend/src/lib.rs) rejects `-r`. |
| `orphan`, `orphan_nu` | **Partial.** The port checks broad orphan placement. The exact two `.foo` placements around `.rdata`, mixed flags and sizes, and the `--no-leading-underscore` variant remain open. The COFF input audit covers ordering by kind. [Audited checkout](https://github.com/kevinheavey/bald/blob/cfe214f6bd51b48c5c889ac08d084250a01af695/crates/bald/tests/audit34_coffin.rs) |
| `reloc` | **Partial.** Other Rust tests check base relocation presence and targets. The original relocation blocks, counts, padding, and loader type encodings across GNU targets are open. |
| `weakdef-1` | **Ported.** A PE32 weak definition stays live under GC and the instruction resolves to the selected data. |
| `pr19803` | **Partial.** The x64 startup entry is kept under GC without an export. The original decorated startup names and target-specific symbol-table positions remain open. |
| `PR 19803: not exporting swept symbols` | **Partial.** The port checks the live entry and dead section. The upstream xfail uses the linked DLL/import output and its specific negative symbol check. |
| `pr26659-weak-undef-sym` | **Partial.** [GNU weak external coverage](../pe/mingw_gnu.rs) checks a guarded call to an undefined weak function. The exact two independent `.refptr` slots and disassembly of both guarded call sites remain open. |
| `cfi`, `cfi32` | **Ported for MinGW x64 and i386.** One CIE/FDE survives a duplicate COMDAT. The original unwind register sequences and Cygwin i386 run remain open. |
| `non-C aligned common` | **Partial.** C commons are checked by the aligned-common port. The hand-assembled non-C symbol and exact symbol-table alignment are open. |
| `exclude-symbols-embedded-i386`, `exclude-symbols-embedded-x86_64` | **Open as upstream cases.** The two embedded `.drectve` fixtures and their precise export sets are absent. [Export exclusions](../pe/exports.rs) exercise related flags. |
| `exclude-symbols-def-i386`, `exclude-symbols-def-x86_64` | **Partial.** The x64 `.def` exclusion and explicit ordinal case is ported. PE32 and the full upstream export lists remain open. |
| `symbols-ordinals-hints-exports-ld`, `symbols-ordinals-hints-imports-ld` | **Partial.** The x64 named hints and `NONAME` ordinal round trip is ported. The original table snapshots, i386, and additional eligible targets remain open. |
| `symbols-ordinals-hints-exports-dlltool` | **Open.** Build the export object with `dlltool -e` and check the resulting DLL name-pointer table. |
| `symbols-ordinals-hints-imports-dlltool` | **Partial.** A `dlltool -l` x64 import archive is exercised. Other architecture variants and the original complete table dump remain open. |

### pe-compile.exp

| Case | Existing Bald coverage and remaining assertions |
| --- | --- |
| `vers-script-1` | **Open.** Anonymous `global: *` and complete `--output-def` export list. |
| `vers-script-2` | **Open.** Anonymous `local: *` and empty `--output-def` export list. |
| `vers-script-3` | **Partial.** [GNU option tests](../pe/mingw_gnu.rs) check wildcard-based locality. The original anonymous mixed patterns and full definition-file listing remain open. |
| `vers-script-4` | **Partial.** A single named node is covered. The ordered two-node export/hide case and complete definition-file listing remain open. |
| `basefile-secrel` | **Partial.** [Base-file tests](../pe/core_runtime.rs) check positive addresses. The assertion that a `.secrel32` field leaves a zero-byte base file is open. |
| `aligned common 1` through `aligned common 4` | **Partial.** The Rust port covers four alignments from Clang. The four original compiler-specific common fixtures and exact `nm` output across target variants remain open. |

### Direct DLL drivers

| Driver | Existing Bald coverage and remaining assertions |
| --- | --- |
| `pe-run.exp` | **Ported for x64.** The direct `.dll` and `.sl` links and both archive-named symlinks have import-table and runtime checks. Windows hosts use a copy for the archive-named case. Native symlink runs and original compiler/target variants remain open. |
| `pe-run2.exp` | **Partial.** [DLL input tests](../pe/dll_inputs.rs) and [runtime tests](../pe/core_runtime.rs) cover i386 fastcall/stdcall decoration, `--kill-at`, and fixups. The decorated `.dll` and `.sl` direct and symlink links, each followed by a loader run, remain open as a matrix. |
| `pe-run2-def.exp` | **Partial.** Existing i386 `.def` decoration and library-search tests cover related behavior. The upstream `.def` provider matrix needs the `-l` import-library case, direct `.dll` and `.sl`, both symlinks, and its four runtime checks. |

### pdb.exp

| Case | Remaining assertions |
| --- | --- |
| `test1` / `pdb1` | **Partial.** Current fixture checks the PE RSDS GUID and age against the PDB and reads public symbols. Original CodeView filename, exact info stream and named-stream fields, TPI/IPI headers, DBI substreams, section stream, and public hash/address-map bytes remain open. |
| `test2` / `pdb2` | **Partial.** Current fixture checks the selected archive member and a live section contribution. Original module record values, names/order for loose and archived objects, and exact section contribution substream remain open. |
| `test3` / `pdb-strings` | **Open.** Merge two object string tables and verify deduplication and complete `/names` stream contents. |
| `test4` / `pdb3` | **Open.** Exact DBI source-file substream and both modules' C13 file/checksum/line data after GC. |
| `test5` / `pdb-types1` | **Open.** TPI type index range, merged records, bucket/hash sizing, hash values, and index-offset skip list. |
| `test6` / `pdb-types2` | **Open.** IPI type index range, remapping, merged records, bucket/hash sizing, hash values, and skip list. |
| `test7` / `pdb-types3` | **Open.** Further IPI remapping, record deduplication, hash list, and skip list. |
| `test8` / `pdb-syms1` | **Open.** Exact GSI, shared symbol record stream and both module symbol streams. |
| `test9` / `pdb-syms2` | **Partial.** [Existing PDB tests](../pe/options_debug.rs) and [LLD option tests](../pe/lld_link_options.rs) cover related module records. The GNU fixture's module symbols and synthetic linker `S_OBJNAME`, `S_COMPILE3`, and `S_ENVBLOCK` checks remain open. |
| `test10` / `pdb-inlineelines1` | **Open.** C13 inlinee line records in the second module after type, file and checksum remapping. |

## Zig

The pinned Zig tests exercise x64 GNU and MSVC, with and without libc, through Zig's native path or LLVM/LLD. Bald's Rust ports check the same linker and loader behavior with Rust, C and assembly inputs. Snapshots assert the corresponding PE/COFF fields for these inputs. The original Zig code-generation snapshots and Zig compiler/backend/libc matrix remain upstream. [Bald tests](zig.rs) · [Zig cases at `18ce961fca33`](https://github.com/ziglang/zig/blob/18ce961fca33704095d3d09ddbc34703164812d0/test/link/windows.zig) · [Zig target matrix](https://github.com/ziglang/zig/blob/18ce961fca33704095d3d09ddbc34703164812d0/test/tests.zig#L3905)

| Case | Bald coverage |
| --- | --- |
| `static-lib` | **Ported.** x64 GNU and MSVC archives with C and Rust members. The filtered symbol check covers the weak fallback, array and strong data alias. The Rust consumer checks their combined result. |
| `tls` | **Ported.** x64 GNU and MSVC object symbols and section-relative TLS relocations, the linked TLS template, and read/write checks of the scalar, array element and executable-local slot. |
| `dynamic-lib-code` | **Ported.** x64 GNU and MSVC DLL exports, import library indexes, MSVC short-import records, and a consumer that calls through both a thunk and an IAT slot. |
| `dynamic-lib-data` | **Ported.** x64 GNU and MSVC data exports, import library indexes, MSVC short-import records, and runtime imports of an array, a datum and its alias. |
| `abs-symbol` | **Ported.** The object has an `ADDR32` relocation against an undefined symbol. A successful link copies the constant without a base relocation. An out-of-range `REL32` reference diagnoses the absolute symbol in both driver modes. |
| `explicit-extern-lib-name` | **Ported with a GNU `.def` binding.** The bound import selects the same DLL for both the main object and an unqualified reference in an extracted archive member. Both calls resolve to the second provider and sum to 84. |
| `ctor-dtor` | **Ported.** A Rust `main` observes a C constructor and the C destructor determines the process exit status. Both GCC and Clang objects link against the x64 MinGW CRT. |

The fixtures use Clang and LLVM utilities. The mixed-language archive cases use the installed Rust `x86_64-pc-windows-gnu` and `x86_64-pc-windows-msvc` targets. The constructor case also requires `x86_64-w64-mingw32-gcc`. Execution checks use native Windows or Wine.

## MinGW-w64 CRT

Source revision [`6bbf64ca2c67`](https://github.com/mingw-w64/mingw-w64/tree/6bbf64ca2c67b4571e8bd46024f6cdfe2f9c4875/mingw-w64-crt/testcases). The [register](mingw-crt.tsv) distinguishes direct linker/loader cases from generic CRT behavioral tests and inventories conditional and compile-only targets too.

The register covers the main runtime programs, the complex-math targets, compile/link-only programs, and the eleven DLL TLS subcases. Upstream disables the unregistered `t_try1.cpp` fixture due to broken exception macros.

Run the Rust ports with `cargo test --profile ci-test --locked -p bald --test pe_mingw_crt -- --nocapture`. They compile Rust fixtures for `x86_64-pc-windows-gnu`, link them with Bald and the MinGW CRT selected by the compiler driver, and run them under Wine or on Windows. The tests look for `x86_64-w64-mingw32-clang` from LLVM-MinGW or `x86_64-w64-mingw32-gcc` and use LLVM tools to inspect the images. Some startup assertions require a recent MinGW-w64 CRT. The complex-math ports also use `i686-pc-windows-gnu` and the corresponding MinGW driver. They link PE32 fixtures when those tools are installed and run them when a reference PE32 probe succeeds. The register identifies assertions that require native Windows.

## Rust run-make

Source revision [`e25a27c333ec`](https://github.com/rust-lang/rust/tree/e25a27c333ec51e8c440bb867f8f2995dcca69c3/tests/run-make). The [register](rust-run-make.tsv) lists 64 PE/COFF cases, including Windows branches of cross-platform tests, loader smoke tests, and compiler-driver cases. The pinned tree contains 439 top-level and 124 nested harnesses. The inventory excludes generic cross-platform compiler tests without a Windows link expectation.

Run the Rust ports with `cargo test --profile ci-test --locked -p bald --test pe_rust_run_make -- --nocapture`. The freestanding MSVC cases use Rust-generated COFF objects and archives. The standard-library MSVC cases require the target and an MSVC SDK. The GNU cases require the `x86_64-pc-windows-gnu` Rust target and x86-64 MinGW GCC. Several cases also use Clang, LLVM binary tools, or GNU dlltool. The shared PE runner executes images on Windows or through Wine. The PE32 runtime, restricted System32 PATH, and executable TLS process-detach assertions run on native Windows. The PE32 import matrix also runs on cross hosts with the relevant i686 Rust target and MinGW toolchain.

The Rust target includes all 18 cases originally marked Open and the two cases that cited pending draft ports. Partial and Related entries track remaining upstream assertions or target configurations. Compiler-driver and code generation entries describe rustc behavior independently of the PE linker.

## LLVM LLD

Sources [COFF](https://github.com/llvm/llvm-project/tree/llvmorg-23.1.1/lld/test/COFF), [MinGW](https://github.com/llvm/llvm-project/tree/llvmorg-23.1.1/lld/test/MinGW), and [lit configuration](https://github.com/llvm/llvm-project/blob/llvmorg-23.1.1/lld/test/lit.cfg.py). The [register](llvm-lld.tsv) lists 562 COFF tests and three MinGW tests with their feature directives. Auxiliary `Inputs` files are excluded as lit excludes them.

The [`pe_lld_upstream` Cargo target](lld/main.rs) has a Rust test for each of the 565 paths in the register. The ports run Bald via its `lld-link` and `ld.lld` personalities. The [pinned fixtures](lld/fixtures) retain the original assembly, IR, YAML, binary inputs and FileCheck expectations. Rust executes the command sequences, including dependent link steps, in a separate temporary directory per case. The Cargo target runs directly from the checked-in fixtures.

Put the LLVM 23 tools and GNU-compatible utilities (`echo`, `sed`, `tar`, etc.) on `PATH`. For LTO cases, install Bald's matching LLVM 23 helper beside the test binary or set `BALD_LTO_ADAPTER` to its path. A few upstream fixtures use Python 3 for data generation or as a distributed ThinLTO worker.

```sh
BALD_REQUIRE_PE_LLD=1 cargo test --profile ci-test --locked -p bald --test pe_lld_upstream
```

The [Linux baseline](lld/baseline.tsv), measured with LLVM 23.1.8 tools, records 227 passing cases, nine host or SDK gates, and 329 ignored cases with upstream assertions that fail against Bald. Ignored cases keep the upstream checks and can be run by name with `--include-ignored`. Set `BALD_PE_LLD_FEATURES` to the comma-separated capabilities of the linker under test when exercising `diasdk`, `libxml2`, or `manifest_tool` variants. The native Windows driver case is gated on Windows.

For a reference run, set `BALD_PE_LLD_REFERENCE` to the directory containing LLVM's `lld-link` and `ld.lld`, then use `-- --include-ignored`. LLVM builds linked with libxml2 should also set `BALD_PE_LLD_FEATURES=libxml2,manifest_tool`. The [port generator](../../../../scripts/port-pe-lld-tests.py) uses the shell parser from the pinned LLVM checkout to regenerate the Rust source. Lit is needed only for regeneration and the separate [differential harness](../../../../scripts/difftest-lld-lit.py).

## RAD Linker

The maintained suite is [`pe_rad`](../pe/rad/main.rs). [Bald `1abcb3814b`](https://github.com/kevinheavey/bald/commit/1abcb3814b6c17d8cfed1766409b3578b61ba3ed) ported the remaining linker fixtures and re-enabled cases with assertions for Bald's behavior. [Bald `300b28d02c`](https://github.com/kevinheavey/bald/commit/300b28d02c5ad58a5288a23140c994516f51deaa) retired the C harness and moved nightly validation to the Rust suite. Linux CI installs Wine, runs `pe_rad`, and exercises the x64 `kernel32` fixture through the shared PE runner. [Nightly script](../../../../scripts/nightly.sh) · [Linux CI](../../../../.github/workflows/ci-linux.yml)

The [RAD register](rad-linker.tsv) inventories all 159 declarations in the [upstream revision pinned by the Rust fixtures](https://github.com/EpicGamesExt/raddebugger/blob/5b0d5f67a46af5fffa52322e95a116dabf393103/src/linker/tests/linker_tests.c). Of these, 128 have a same-named Rust fixture and 18 map to grouped or adapted fixtures. The other 13 are eight RAD-internal unit cases, four upstream-disabled cases, and a Windows case that invokes MSVC `link.exe` directly. The Rust suite covers the linker behavior with Bald's assertions where policies differ. For example, the delay-import fixture expects Bald's optional bound and unload tables to be empty, and the shared weak-resolution fixture covers all 16 combinations of weak search modes. [Delay-import fixture](../pe/rad/imports.rs) · [Weak-resolution fixture](../pe/rad/weak.rs)

The older 76-case Linux gate applied to the retired C harness at the 137-declaration RAD revision `bf7e2f7655`. Its results remain available as historical compatibility data. [Archived register](https://github.com/kevinheavey/bald/blob/728f9622a3e06a98227eabb6b7cf7bf74a9e3e73/crates/bald/tests/pe_upstream/rad-linker.tsv) · [Wine report](../../../../scripts/rad-wine.md)

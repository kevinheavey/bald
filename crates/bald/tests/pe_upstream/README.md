# Windows linker test inventory

Audited on 2026-12-10 against Bald `cfe214f6bd` plus 34 draft Rust tests for the `pe_upstream` integration target. The draft fixtures are cited by filename and were pending at publication. Coverage labels include those fixtures. A port can cover the same behavior with different inputs, and a partial port leaves the named upstream assertion or configuration open. The RAD section tracks the upstream revision listed below.

| Upstream | Scope | Inventory |
| --- | --- | --- |
| GNU binutils 2.44 | All six PE-specific drivers in `ld/testsuite/ld-pe` | [GNU case tables](#gnu-binutils) |
| Zig | All seven cases in `test/link/windows.zig` and their target variants | [Zig case table](#zig) |
| MinGW-w64 | 183 registered CRT test programs and DLL TLS subcases | [CRT register](mingw-crt.tsv) |
| Rust | 64 Windows link, link-driver, loader, and related cases from `run-make` | [Rust register](rust-run-make.tsv) |
| LLVM LLD 23.1.1 | All 565 lit tests in `lld/test/COFF` and `lld/test/MinGW` | [LLD register](llvm-lld.tsv) |
| RAD Linker | All 166 linker declarations and five DWARF tests that invoke the linker at `d33d0a4966` | [RAD register](rad-linker.tsv) |

In the registers, **Open** means the upstream assertion still needs a port. **Related** points to coverage of a similar behavior. A `-` cell indicates an inapplicable field or an unavailable reference.

Run the checked-in Rust ports with `cargo test --profile ci-test --locked -p bald --test pe_upstream -- --nocapture`. The PE32 runtime and executable process-detach assertions in the inventory require a native Windows run.

## GNU binutils

The Rust tests use the original [binutils 2.44 fixtures](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/tree/815d9a14cbbb3b81843f7566222c87fb22e7255d/ld/testsuite/ld-pe) and link them with Bald. Run the suite with Clang and LLVM's COFF tools.

```sh
cargo test --profile ci-test --locked -p bald --test pe_upstream -- --nocapture
```

The orphan, non-C common, weak reference pointer, CFI, and `dlltool` cases also use the corresponding i686 or x86-64 MinGW binutils programs. Direct DLL cases inspect import tables on every host. The loader checks use native Windows or Wine for x64 and native Windows for PE32. Symlink variants need host symlink support.

| Upstream driver | Rust coverage |
| --- | --- |
| `pe.exp` section relocations | [`layout.rs`](layout.rs) checks the original `.secrel32` and `.secidx` fields across sections and objects on i386, x64, and ARM64, with base relocations enabled and disabled. The Cygwin `--disable-auto-import` flag is covered on the same x86 COFF inputs. ARM64 uses the default relocation setting and explicit enable. |
| `pe.exp` headers and layout | [`layout.rs`](layout.rs) covers empty exports, PE32 and PE32+ TLS headers, both AArch64 instruction fixtures, the `image_size` script, final-image and relocatable long section names, the mixed-flag orphans, and base relocation blocks. |
| `pe.exp` symbols | [`symbols.rs`](symbols.rs) covers the export-dynamic diagnostic, weak definitions under GC, PR 19803 startup and swept symbols, PR 26659's independent reference pointer slots, both CFI register sequences, and the decorated non-C commons. |
| `pe.exp` export and import tables | [`symbols.rs`](symbols.rs) checks the i386 and x64 embedded and definition-file exclusions. It checks the name order, ordinals and hints from Bald-generated and `dlltool`-generated export and import data. |
| `pe-compile.exp` | [`compile.rs`](compile.rs) covers all four version-script output definition lists, the empty SECREL base file, and all four aligned-common C inputs. |
| `pe-run.exp`, `pe-run2.exp`, `pe-run2-def.exp` | [`direct_dll.rs`](direct_dll.rs) links and checks direct `.dll`, direct `.sl`, and both archive-named symlinks. The decorated cases keep the upstream stdcall/fastcall value checks, and the `.def` provider also tests `-l`. |
| `pdb.exp` | [`pdb.rs`](pdb.rs) ports all ten cases. It reads MSF streams directly for PE/RSDS identity, the info and DBI headers, publics, modules and section contributions, names, source files, TPI/IPI, module and global symbols, and inlinee records. |

The ignored tests can be selected with `--ignored`. Their annotations describe the remaining GNU compatibility differences.

- ARM WinCE, ARM64 `--disable-reloc-section`, and the three relocatable long-name variants require unsupported link modes.
- The orphan snapshots expect two `.foo` output sections, which Bald coalesces. The enabled test verifies the original input bytes and their placement.
- Seven exact PDB checks cover GNU's public and global indexes, module symbols, section contributions, the unreferenced `/names` entries, DBI source and C13 data, and TPI/IPI encodings. The enabled tests check the decoded records where Bald emits an equivalent representation.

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

Run the Rust ports with `cargo test --profile ci-test --locked -p bald --test pe_mingw_crt -- --nocapture`. They compile Rust fixtures for `x86_64-pc-windows-gnu`, link them with Bald and the MinGW CRT selected by the compiler driver, and run them under Wine or on Windows. The tests need the mingw-w64 CRT they come from: older CRTs lack functions such as `stat64`, `feenableexcept` and `_recalloc`, and differ in formatting and TLS behavior. [`scripts/build-mingw-crt.sh`](../../../../scripts/build-mingw-crt.sh) installs LLVM-MinGW 20261202 with the mingw-w64 headers and CRT rebuilt at that revision under `/opt/bald-test`, with the legacy `msvcrt.dll` CRT by default or UCRT on request. The tests use that toolchain when it is installed, or the `bin` directory `BALD_TEST_MINGW_BIN` names, and otherwise `x86_64-w64-mingw32-clang` or `x86_64-w64-mingw32-gcc` on `PATH`. They skip when that driver's mingw-w64 is older than 15. LLVM tools inspect the images. Wine 9 lacks `%Z` formatting (Wine 11.6) and the UCRT `_aligned_recalloc` (Wine 11.20), so those runs are skipped on older Wine. The complex-math ports also use `i686-pc-windows-gnu` and the corresponding MinGW driver. They link PE32 fixtures when those tools are installed and run them when a reference PE32 probe succeeds. The register identifies assertions that require native Windows. Entries marked **Rust harness** retain upstream C or C++ inputs for frontend-specific behavior. The Rust test target builds those inputs and links them with Bald. The register also records the upstream `cpow` skips.

## Rust run-make

Source revision [`e25a27c333ec`](https://github.com/rust-lang/rust/tree/e25a27c333ec51e8c440bb867f8f2995dcca69c3/tests/run-make). The [register](rust-run-make.tsv) lists 64 PE/COFF cases, including Windows branches of cross-platform tests, loader smoke tests, and compiler-driver cases. The pinned tree contains 439 top-level and 124 nested harnesses. The inventory excludes generic cross-platform compiler tests without a Windows link expectation.

Run the Rust ports with `cargo test --profile ci-test --locked -p bald --test pe_rust_run_make -- --nocapture`. The freestanding MSVC cases use Rust-generated COFF objects and archives. The standard-library MSVC cases require the target and an MSVC SDK. The GNU cases require the `x86_64-pc-windows-gnu` Rust target and x86-64 MinGW GCC. Several cases also use Clang, LLVM binary tools, or GNU dlltool. The shared PE runner executes images on Windows or through Wine. The PE32 runtime, restricted System32 PATH, and executable TLS process-detach assertions run on native Windows. The PE32 import matrix also runs on cross hosts with the relevant i686 Rust target and MinGW toolchain.

The Rust target has a test for each register entry. Tests that check rustc argument construction, diagnostics, or object generation retain that attribution in the register. Set `BALD_TEST_RUSTC` to the absolute path of a Rust 1.102 compiler to run the cases that depend on fixes newer than the workspace toolchain. The December 10, 2026 nightly is one such toolchain.

## LLVM LLD

Sources [COFF](https://github.com/llvm/llvm-project/tree/llvmorg-23.1.1/lld/test/COFF), [MinGW](https://github.com/llvm/llvm-project/tree/llvmorg-23.1.1/lld/test/MinGW), and [lit configuration](https://github.com/llvm/llvm-project/blob/llvmorg-23.1.1/lld/test/lit.cfg.py). The [register](llvm-lld.tsv) lists 562 COFF tests and three MinGW tests with their feature directives. Auxiliary `Inputs` files are excluded as lit excludes them.

The [`pe_lld_upstream` Cargo target](lld/main.rs) has a Rust test for each of the 565 paths in the register. The ports run Bald via its `lld-link` and `ld.lld` personalities. The [pinned fixtures](lld/fixtures) retain the original assembly, IR, YAML, binary inputs and FileCheck expectations. Rust executes the command sequences, including dependent link steps, in a separate temporary directory per case. The Cargo target runs directly from the checked-in fixtures.

Put the LLVM 23 tools and GNU-compatible utilities (`echo`, `sed`, `tar`, etc.) on `PATH`, or name an LLVM 23 prefix such as `/usr/lib/llvm-23` in `BALD_TEST_NEWER_LLVM`. For LTO cases, install Bald's matching LLVM 23 helper beside the test binary or set `BALD_LTO_ADAPTER` to its path. A few upstream fixtures use Python 3 for data generation or as a distributed ThinLTO worker.

```sh
BALD_REQUIRE_PE_LLD=1 cargo test --profile ci-test --locked -p bald --test pe_lld_upstream
```

The Linux baseline records 259 passing cases, ten host or SDK gates, and 296 ignored cases with upstream assertions that fail against Bald using LLVM 23.1.8 tools. Ignored cases keep the upstream checks and can be run by name with `--include-ignored`. Set `BALD_PE_LLD_FEATURES` to the comma-separated capabilities of the linker under test when exercising `diasdk`, `libxml2`, or `manifest_tool` variants. The native Windows driver case is gated on Windows. [Baseline](lld/baseline.tsv)

The Bald issue inventory records the initial audit of 329 ignored cases. The follow-up records the findings and repairs for the 24 initially unresolved cases. Focused regressions exercise repaired behavior where the upstream assertions also require LLD-specific output. [Issue inventory](lld/ISSUES.md) · [Follow-up](lld/FOLLOW-UP.md) · [Initial regressions](lld/repairs.rs) · [Follow-up regressions](lld/follow_up_repairs.rs)

For a reference run, set `BALD_PE_LLD_REFERENCE` to the directory containing LLVM's `lld-link` and `ld.lld`, then use `-- --include-ignored`. LLVM builds linked with libxml2 should also set `BALD_PE_LLD_FEATURES=libxml2,manifest_tool`. The [port generator](../../../../scripts/port-pe-lld-tests.py) uses the shell parser from the pinned LLVM checkout to regenerate the Rust source. Lit is needed only for regeneration and the separate [differential harness](../../../../scripts/difftest-lld-lit.py).

## RAD Linker

The maintained suite is [`pe_rad`](../pe/rad/main.rs). [Bald `1abcb3814b`](https://github.com/kevinheavey/bald/commit/1abcb3814b6c17d8cfed1766409b3578b61ba3ed) ported the remaining linker fixtures and re-enabled cases with assertions for Bald's behavior. [Bald `300b28d02c`](https://github.com/kevinheavey/bald/commit/300b28d02c5ad58a5288a23140c994516f51deaa) retired the C harness and moved nightly validation to the Rust suite. Linux CI installs Wine, runs `pe_rad`, and exercises the x64 `kernel32` fixture through the shared PE runner. [Nightly script](../../../../scripts/nightly.sh) · [Linux CI](../../../../.github/workflows/ci-linux.yml)

The [RAD register](rad-linker.tsv) covers 166 declarations in [linker_tests.c](https://github.com/EpicGamesExt/raddebugger/blob/d33d0a496648feb97f7fcfcdb75ea2b8be0d61be/src/linker/tests/linker_tests.c) at `d33d0a4966`. Of these, 140 have a same-named Rust fixture and 18 map to grouped or adapted fixtures. The other 13 are eight RAD-internal unit cases, four upstream-disabled cases, and a Windows case that invokes MSVC `link.exe` directly. The register records differences in linker policy. For example, Bald roots `_load_config_used` even without `/GS` and rejects repeated explicit export ordinals. [Imports](../pe/rad/imports.rs) · [Exports](../pe/rad/imports/exports.rs)

Five additional cases in [dwarf_tests.c](https://github.com/EpicGamesExt/raddebugger/blob/d33d0a496648feb97f7fcfcdb75ea2b8be0d61be/src/dwarf/tests/dwarf_tests.c#L278-L306) link an AMD64 object with `/debug:full` and read the resulting PE. The [Rust fixtures](../pe/rad/dwarf.rs) use RAD’s DWARF v5 records, put the abbreviation table at a nonzero offset to exercise `IMAGE_REL_AMD64_SECREL`, and decode the linked sections with `gimli`. They cover DWARF32 and DWARF64 lengths, line instructions and rows, and nested type references.

The older 76-case Linux gate applied to the retired C harness at the 137-declaration RAD revision `bf7e2f7655`. Its results remain available as historical compatibility data. [Archived register](https://github.com/kevinheavey/bald/blob/728f9622a3e06a98227eabb6b7cf7bf74a9e3e73/crates/bald/tests/pe_upstream/rad-linker.tsv) · [Wine report](../../../../scripts/rad-wine.md)

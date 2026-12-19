# Upstream Linux ELF test inventory

[cases.csv](cases.csv) contains 1,848 rows with upstream source links, Bald test links where identified, the type of coverage, and the available target or option information. Filter by `suite` and `status` to work through the remaining cases. The newer mold rows have their own suite value so they can be filtered separately from the v3.0.0 runner baseline.

Bald coverage was reviewed at [`a31f997928`](https://github.com/kevinheavey/bald/tree/a31f9979285851808ffbd5e0c059b9c016d6880a). This is a source inventory. The glibc, GCC C LTO, LLVMgold, and binutils LTO rows also include subsequent Rust ports. Pass results in the mold baseline column come from Bald’s checked-in expectations. The other statuses describe fixture and test coverage.

## Coverage by suite

| Suite | Inventory unit | Rows | Coverage found |
| --- | --- | ---: | --- |
| Zig Linux ELF | Named case family | 13 | 13 Rust adaptations. The upstream Linux matrix also includes freestanding and musl configurations. |
| mold v3.0.0 | Shell case | 646 | Existing upstream runner. 446 cases have at least one checked-in passing configuration across its architecture and linker-mode matrix. |
| Newer mold ELF | Added shell case versus v3.0.0 | 21 | 13 adaptations, 3 partial adaptations and 5 cases with existing Rust overlap. |
| glibc ELF | Make test target or generated DSO scenario | 556 | 429 adapted targets, 121 partial mappings, 1 existing overlap, and 5 unmapped. Several targets map to the same Rust test. |
| GCC C LTO | DejaGnu source family | 224 | 213 adapted families and 11 compile-only families with Rust tests. |
| LLVMgold | lit test file | 91 | 90 adaptations and 1 ignored gap. |
| binutils `ld-plugin/lto.exp` | Declared driver entry or standalone check | 261 | 179 adaptations and 82 preparation entries exercised in Rust. |
| binutils `ld-plugin/plugin.exp` | Declared driver entry or standalone check | 36 | Arbitrary GNU linker-plugin harness and companion tool checks. Bald supports the compiler LTO plugins. |

## How to read the status

- **Adapted** means an identifiable Rust test covers the source case’s central behavior. The Rust implementation may use different fixtures or run fewer variants than the upstream harness.
- **Adapted partial** or **existing overlap** means the linked Bald test covers some of the behavior. Use the case note and linked assertions to determine what remains.
- **Ignored gap** means the regression is present as an ignored test. The LLVMgold gap is the upstream ThinLTO alias expected failure. The two mold cases that differ from GNU ld or ld.lld (`openbsd-randomdata`, the short-named BSD index) assert Bald's GNU ld or ld.lld behaviour. [Bald mold tests](https://github.com/kevinheavey/bald/blob/a31f9979285851808ffbd5e0c059b9c016d6880a/crates/bald/tests/elf_mold_upstream.rs)
- **Upstream runner** means Bald’s existing harness uses the upstream shell case. A checked-in pass is specific to the architecture and linker mode shown in the row. [Runner](https://github.com/kevinheavey/bald/blob/a31f9979285851808ffbd5e0c059b9c016d6880a/scripts/difftest-mold-testsuite.py) · [Expected passes](https://github.com/kevinheavey/bald/blob/a31f9979285851808ffbd5e0c059b9c016d6880a/scripts/expectations/mold-testsuite/bald-passes.txt)
- **Unmapped** means this inventory found no confirmed case-by-case Rust mapping. Equivalent coverage may exist under a different test name or with independent inputs.
- **Compile-only**, **preparation**, and **unsupported plugin** identify entries to consider separately when estimating the linker port. Preparation is inferred from compiler commands and object/archive build labels. Some named driver entries include more than one assertion. [Bald plugin compatibility](https://github.com/kevinheavey/bald/blob/a31f9979285851808ffbd5e0c059b9c016d6880a/clanker-docs/compatibility.md#lto)

Run the [LLVMgold Rust ports](../../crates/bald/tests/elf_llvmgold/README.md) with `cargo test -p bald --test elf_llvmgold -- --nocapture`. Run the [binutils LTO Rust ports](../../crates/bald/tests/elf_binutils_lto/README.md) with `cargo test --locked -p bald --test elf_binutils_lto` on x86-64 Linux.

Run the glibc runtime ports on x86-64 GNU/Linux with
`cargo test --locked -p bald --test 'elf_glibc_*'`. Run the ELF hash
port with `cargo test --locked -p bald-elf-hash --test glibc_hash`.
The [DSO ordering fixtures](../../crates/bald/tests/elf_glibc_ordering/README.md)
also include the opt-in extended graph.

## Upstream snapshots and enumeration

- **Zig** uses the last archived GitHub change to `test/link/linux.zig`, which matches the source used for the Rust port. The three upstream Linux configurations are x86-64 freestanding, musl, and GNU, all in Debug mode. The CSV records each case’s libc restriction and the material differences in the Bald fixture. [Linux cases at `4135c83e`](https://github.com/ziglang/zig/blob/4135c83ef7202af76c0fc208177046831256000d/test/link/linux.zig) · [Link test matrix](https://github.com/ziglang/zig/blob/4135c83ef7202af76c0fc208177046831256000d/test/tests.zig#L3732)
- **mold** compares the 646 upstream shell case names at v3.0.0 with the 667 ELF shell case names at `331ac663`. All 646 old names still appear in the newer tree. The 21 additions are the delta in this inventory. Changes to assertions inside older scripts require a separate diff for a runner refresh. [v3.0.0 tests](https://github.com/rui314/mold/tree/8de38c35a2df16a25f7ff87ac3ad07156a925beb/tests) · [Newer ELF tests](https://github.com/rui314/mold/tree/331ac663668dc0b1f4949403854613b9b1913025/tests/elf)
- **mold `main` runner pass (2026-12-19):** `scripts/difftest-mold-testsuite.py WORK --version main` runs mold's 709 x86-64 shell cases at `fd9252ad5` against each reference. Bald passes 387 in GNU mode and 384 in LLD mode; GNU ld passes 327, ld.lld 348 and mold 602. Eight cases pass with the mode's reference but not with Bald:
  - Fixed: `warn-rwx-segments` (GNU's RWX warning text).
  - Deliberate:
    - `unresolved-symbols`: Bald imports an ignored strong undefined symbol wherever a loader runs.
    - `output-is-input`: an incremental link writes `.eh_frame_hdr`.
    - `section-start-overlap`: refused, with Bald's own wording.
  - Layout or order only, with the same runtime behaviour: `arch-x86_64-mergeable-strings-nonalloc`, `arch-x86_64-tbss-only`, `symbol-version-order`.
  - Help text: `help` (Bald prints `USAGE:`).
- **glibc ELF** uses the union of named ELF test registrations in `elf/Makefile` and Linux-relevant sysdeps Makefiles that add tests to the ELF subdirectory. The 556 rows include 75 DSO-ordering scenarios, with both handwritten definitions and the output of the upstream 2-, 3-, and 4-object graph generator. A named executable and a distinct `.out` comparison can appear as separate targets. The union preserves build conditions and excludes the Hurd-only fragments and tests registered in other subdirectories, such as `misc`. It does not multiply rows by every architecture, tunable, or generated link-order permutation. [ELF Makefile at `04e750e7`](https://github.com/bminor/glibc/blob/04e750e75b73957cf1c791535a3f4319534a52fc/elf/Makefile) · [Graph generator](https://github.com/bminor/glibc/blob/04e750e75b73957cf1c791535a3f4319534a52fc/elf/dso-sort-tests-all.py)
- **GCC C LTO** counts one row per `*_0.c` case discovered by `gcc.dg/lto/lto.exp`. Companion translation units sharing the case stem are in the inputs column. Directives from the primary source are included where present. The separate `g++.dg/lto` driver is outside this C suite. [GCC runner at `153da3d1`](https://github.com/gcc-mirror/gcc/blob/153da3d1078db47d96156e85a92d94e8a7e8a265/gcc/testsuite/gcc.dg/lto/lto.exp) · [Option and file conventions](https://github.com/gcc-mirror/gcc/blob/153da3d1078db47d96156e85a92d94e8a7e8a265/gcc/testsuite/gcc.dg/lto/README)
- **LLVMgold** counts files with lit `RUN` directives under `llvm/test/tools/gold`, including PowerPC and version-specific subdirectories. Fixture files in `Inputs` are associated resources. Each row carries its local lit requirements where present. [Suite at `b4d23e0a`](https://github.com/llvm/llvm-project/tree/b4d23e0a796150dcbf54902944ea5437841f24e7/llvm/test/tools/gold)
- **binutils** inventories entries in the two `ld-plugin` drivers at the same binutils 2.44 tag Bald’s upstream GNU runner uses. It includes conditional driver lists, standalone checks, and the explicit parameterized PR 20103 checks. Location links distinguish separate declarations sharing a display name. Entries only selected on particular hosts or compiler versions remain visible. [`lto.exp`](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/815d9a14cbbb3b81843f7566222c87fb22e7255d/ld/testsuite/ld-plugin/lto.exp) · [`plugin.exp`](https://github.com/RTEMS/sourceware-mirror-binutils-gdb/blob/815d9a14cbbb3b81843f7566222c87fb22e7255d/ld/testsuite/ld-plugin/plugin.exp)

The existing GNU ld, GNU gold, LLD, and Wild runners are outside this case inventory. Their suite-level entry points explain the earlier coverage baseline. GNU ld’s runner excludes `ld-plugin` by default, so these driver entries are inventoried separately. [GNU ld runner](https://github.com/kevinheavey/bald/blob/a31f9979285851808ffbd5e0c059b9c016d6880a/scripts/difftest-gnu-ld-testsuite.py) · [Nightly stages](https://github.com/kevinheavey/bald/blob/a31f9979285851808ffbd5e0c059b9c016d6880a/scripts/nightly.sh)

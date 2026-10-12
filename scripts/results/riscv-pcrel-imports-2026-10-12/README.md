# RISC-V executable PC-relative import repair

Executable PC-relative references to shared-library functions and data previously linked successfully while resolving to zero. Register-computed addresses, direct branches and relative words now request the import address the output needs. Function-address references create canonical PLT entries; data-address references create copy relocations; branch calls retain ordinary PLT support for protected functions. RV32 and RV64 share the implementation.

Twenty RV64 QEMU process checks cover five forms in both executable/PIE modes: direct calls, function-address calls and equality, shared data reads/writes and equality, and data/function relative words. All ten old outputs fail; all ten corrected outputs return the modeled result. Sixteen release regression cells record missing and restored fixups, and 57 Rust tests cover both widths, protected/default definitions, direct and partial links, exact decoded addresses, shared-output refusals, relaxation and relinking. RV32 dynamic runtime was not available; its checks are structural.

GNU ld and LLD agree on the tested non-PIE register-address and JAL imports. GNU refuses the relative-word and PIE direct-import cases which LLD accepts. Candidate loader execution and metadata checks support Bald’s retained acceptance for those cases; there is no reference-consensus claim for the splits. [LLVM’s RISC-V scanner](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/RISCV.cpp) routes all six forms through its PC-relative import processing.

The scan specializes PIC/import handling once per file. It reuses exact symbol classification and compares r_info against a cached global-symbol boundary to skip harmless local fields in fixed images. This removes repeated pointer chasing from dense local scans while retaining the moving-image binding checks. Earlier variants failed performance qualification and are retained as rejected evidence.

The immutable baseline is the verified release pair for `e00d516bfb229fe9a8be652301994029b86da916`. Its hashes match the preceding binding fix’s candidate receipts, and its scanner source hash matches that commit. The candidate uses the same ordinary locked release recipe and compiler. `build-receipts.json` records the exact binaries/source; `source.patch.gz` records the tested patch. No linker-script support was edited.

Twelve valid workloads use fixed 2,000 balanced AB/BA pairs, warm inputs, fresh disk-backed outputs, one worker, no fork and disabled cache. Every invocation checks its exact output hash. Both widths cover tiny/dense static links, dense PIE/shared links, and executables importing a library while carrying dense local branches/address pairs. Each dense branch cell contains 32,768 branches and 8,192 relative words; dense address cells contain 8,192 pairs and 8,192 words. Shared and RV32 dynamic outputs are checked structurally; static/PIE outputs and RV64 dynamic outputs run under QEMU. Runtime regressions are checked separately from these valid timed workloads.

Eleven cells clear the 1% latency margin in the initial suite. The predeclared fresh 4,000-pair confirmation clears RV64 tiny linking with the same held candidate; its samples are not pooled with the initial run. Both stages use Holm correction at alpha 0.025. The table reports the qualifying stage for each cell; raw data retain the initial inconclusive result.

| Workload | Pairs | Latency change | 95% interval | Instruction change |
| --- | ---: | ---: | ---: | ---: |
| riscv32-static-tiny | 2000 | +0.852% | +0.726% to +0.978% | -0.026% |
| riscv32-static-dense | 2000 | -0.044% | -0.125% to +0.037% | -0.001% |
| riscv32-pie-dense | 2000 | +0.195% | +0.127% to +0.263% | +0.199% |
| riscv32-shared-dense | 2000 | +0.274% | +0.206% to +0.343% | +0.198% |
| riscv32-dynamic-branches | 2000 | +0.112% | +0.049% to +0.175% | +0.742% |
| riscv32-dynamic-highs | 2000 | +0.373% | +0.276% to +0.470% | +0.519% |
| riscv64-static-tiny | 4000 | +0.857% | +0.764% to +0.951% | -0.026% |
| riscv64-static-dense | 2000 | +0.175% | +0.101% to +0.250% | -0.001% |
| riscv64-pie-dense | 2000 | +0.350% | +0.279% to +0.422% | +0.433% |
| riscv64-shared-dense | 2000 | +0.414% | +0.341% to +0.487% | +0.432% |
| riscv64-dynamic-branches | 2000 | -0.050% | -0.114% to +0.015% | +0.791% |
| riscv64-dynamic-highs | 2000 | -0.067% | -0.162% to +0.028% | +0.567% |

All twelve final cells clear the 1% gate. The maintained seven-workload instruction gate passes too. This is a scoped Linux x86-64 linker measurement; it does not establish native RISC-V linker speed or universal zero overhead. Earlier timing variants contribute no samples to the final verdict; after a clean early cell failed qualification, rebuilding overlapped the remainder of those rejected runs.

Clippy for the root package and all targets with warnings denied, formatting, crate size (617 crates), wildcard-import and whitespace guards pass. Fixtures, profiles, runtime and regression runners, exact input receipts, raw pairs, confirmation results, and logs are archived here.

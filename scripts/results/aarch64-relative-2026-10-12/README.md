# AArch64 relative fields and conditional branches

Executable PREL16/32/64 fields previously resolved shared-library imports to zero or failed unnecessarily. They now request canonical PLT addresses for functions and copy relocations for data. Moving images also reject absolute object symbols and shared relative fields that would bind a preemptible export locally. Conditional and test branches now request and use PLT entries for imports, preemptible exports, and loader-bound weak calls; weak symbol addresses remain zero. Only CALL26/JUMP26 use the existing long-branch veneer machinery.

PREL16/32 now enforce signed displacement limits, as required by [Arm’s AAELF64 specification](https://github.com/ARM-software/abi-aa/blob/main/aaelf64/aaelf64.rst). GNU agrees at all 18 tested boundary cells; installed LLD 18 also accepts the positive unsigned upper half. ABS16/32 retain their permitted unsigned values. PREL64 checks all eight bytes before writing, replacing four truncated-field panics with ordinary diagnostics.

Imported relative-word references agree with GNU and LLD for the tested non-PIE forms. GNU refuses some PIE imports and accepts writable shared self-relative fields that LLD rejects. Conditional PLT classification follows [LLVM’s AArch64 scanner](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/AArch64.cpp). The recorded reference splits are explicit; there is no consensus claim for those cases.

73 Rust tests pass: 69 root integration tests across AArch64 linking, protection, errata, features, runtime, TLS/IFUNC, veneers, byte order, and the new regressions; four relocation-writer tests include little/big-endian signed ranges, full storage, and unchanged ABS ranges. The new suite also checks canonical pointer equality, shared data reads/writes, weak values, IFUNC collection, and conditional branch batches.

The release comparison records 64 binding cells, 18 range cells, and five field lengths. Thirty comparative QEMU executions cover imported function/data pointers and interposition; ten baseline address executions fail, two additional baseline PREL16 executable links refuse, and all twelve corrected address executions return 42. Conditional replacements return 99 after the fix instead of the old 42. Four further QEMU executions validate compact CREL conditional branches.

The final immutable baseline is current main `665d145b4db15c6704bdf000d1a25ea3f43cd1ca`, including the concurrent archive/parser and script fixes. Both release pairs use the same checkout path, target cache, compiler, locked recipe, and companion binary. `build-receipts.json` and `source.patch.gz` identify the exact final pair and tested source. No linker-script support changed.

Relative-word classification skips inert references and caches exact per-file symbol binding. The instruction patch helper is inlined; short branches share a bounded encoder and bypass unrelated GOT/TLS and veneer selection. Repeated shared calls cache the exact symbol’s PLT target within each section. Runtime tests switch between non-preemptible and distinct preemptible targets to verify cache invalidation. Full PREL64 storage validation stays in its own arm. Earlier routing and section-specialization variants failed performance qualification; their data are retained separately and contribute no final samples.

Ten final workloads each use a fixed 2,000 balanced AB/BA pairs, warm inputs, fresh disk-backed outputs, one worker, no fork, and disabled cache. Every invocation verifies the identical output hash for both arms. Three alternating callgrind pairs profile each workload. Static/PIE and dynamic executable controls run under QEMU; shared controls are checked structurally. The latency verdict uses paired log ratios and Holm correction at alpha 0.025 against a 1% margin. The predecessor’s predeclared fresh 4,000-pair confirmation remained inconclusive for shared calls. After caching was added, the final candidate was rebuilt and all ten cells received fresh 2,000-pair qualification; no earlier samples are pooled.

| Workload | Pairs | Latency change | 95% interval | Instruction change |
| --- | ---: | ---: | ---: | ---: |
| static-tiny | 2000 | +0.200% | +0.056% to +0.344% | -0.006% |
| static-prel16 | 2000 | -2.026% | -2.140% to -1.911% | -11.096% |
| static-prel32 | 2000 | -1.670% | -1.771% to -1.568% | -12.978% |
| static-prel64 | 2000 | -1.520% | -1.614% to -1.425% | -10.781% |
| static-branches | 2000 | -5.833% | -5.935% to -5.732% | -36.004% |
| pie-mixed | 2000 | -3.653% | -3.768% to -3.538% | -20.816% |
| shared-mixed | 2000 | -3.257% | -3.374% to -3.140% | -18.066% |
| dynamic-mixed | 2000 | -3.904% | -4.028% to -3.781% | -21.472% |
| shared-calls | 2000 | -1.900% | -2.010% to -1.790% | -7.856% |
| shared-hidden | 2000 | -1.149% | -1.255% to -1.042% | -3.422% |

All ten cells clear the 1% latency margin. The maintained seven-workload instruction gate passes too. These are scoped Linux x86-64 linker measurements, with AArch64 execution validated under QEMU; they do not establish universal zero overhead.

Formatting, Clippy for the root and writer packages with all targets and warnings denied, crate-size checks (619 crates), wildcard-import checks, and whitespace guards pass. `fixtures.tar.gz`, `callgrind.tar.gz`, the runners, exact receipts, raw paired samples, regression metadata, and logs retain the final evidence. Rejected experiments against the earlier e120823c control and the excluded refreshed-main field-only profile are clearly labeled.

Publication integrates `9e9d31ad1`, whose changes since the measured baseline are limited to tests, benchmark tooling, and evidence. Shipping Rust, Cargo files, and build scripts are unchanged; exact tested patch hashes match the published implementation.

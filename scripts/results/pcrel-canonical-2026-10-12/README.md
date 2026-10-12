PC-relative references to imported functions previously requested PLT entries without marking their addresses as canonical. The executable and the defining library could therefore observe different function pointers. The common scan now requests both direct binding and address identity. PowerPC and SPARC conditional branches retain ordinary PLT entries, including calls to protected functions. A small existing import filter suppresses repeated demands without changing first-occurrence ordering; exact final deduplication still handles collisions.

Publishing an SH-4 canonical address also exposed its PIC PLT's dependence on the caller's r12 GOT register. PIC entries now locate their own GOT slots relative to their literal pools, so callbacks from a different library work. The normal PIC entry executes five instructions, matching the previous entry; its indexed load combines address addition and loading. PLT0 grows from 16 to 20 bytes to compute its own GOT address. Absolute entries retain their existing addressing. Lazy and immediate binding both pass real-loader checks.

Seven new Rust regression tests execute for ten ELF target variants, including both SH-4 byte orders. They check canonical dynsym values, shared-output refusals, protected-symbol policy, all six affected PowerPC/SPARC conditional branch forms, pointer equality and SH-4 callbacks. The same suite passes against the final release binary and fails six of seven tests against the old binary. Existing i386 PIE canonical-PLT refusal and the m68k/SH-4 protected-function warning policies are preserved. Big-endian SH-4 and the additional target variants receive structural checks; their runtime is not established here.

The comparative runtime runner performs 42 QEMU executions with actual glibc loaders: baseline, corrected and reference outputs, each with lazy/immediate binding. i386 covers fixed-address executables; ARM, m68k and SH-4 cover both executable and PIE modes. All fourteen old outputs return the failure result; all fourteen corrected and fourteen reference outputs return 42. Reference outputs use LLD for i386/ARM and GNU ld for m68k/SH-4. No host package installation was needed; extracted tool/runtime package identities and hashes are recorded.

Cargo reports 293 passing tests across the new suite and the selected architecture/shared/relocatable suites. Existing GNU cross-toolchain cases include documented skips because their compilers/sysroots are absent; all seven new tests execute without skips in the configured validation run. Two existing i386 cross-arch cases needing unavailable crti.o are filtered. Clippy for the root package and all targets with warnings denied, formatting, crate size (619 crates), wildcard-import and whitespace checks pass.

The immutable control is the preceding LoongArch fix's verified release pair. Its hashes match that report's candidate receipts. Shipping Rust, Cargo manifests/lock and build scripts are unchanged between that publication and this fix's parent; intervening updates contain benchmark scripts and experiment evidence. The final candidate uses the same compiler, target cache and ordinary locked release recipe. Build receipts and the exact tested source patch are archived. No linker-script implementation changed.

The final performance suite contains 27 valid workloads: nine architectures, each with 16,384 local PC-relative fields, 16,384 imported-data fields, and one imported-data field. Imported-data outputs carry copy relocations, verified by readelf. These inputs already linked correctly before the function-address fix, and both arms produce identical output hashes. Corrected function-address behavior is checked separately by the regression and loader matrices.

Each cell uses fixed 2,000 balanced AB/BA pairs, five independently copied release pairs, warm inputs, fresh disk-backed outputs, one worker, no fork and disabled cache. Every measured invocation verifies its output hash. Three alternating Callgrind pairs profile each cell. The 1% latency noninferiority margin uses Holm correction at alpha 0.025. The script declares a fresh fixed 4,000-pair confirmation for inconclusive cells, without pooling or early stopping. Initial candidates were exploratory; candidate 5's partial latency run was superseded to retain the five-instruction SH-4 entry. No preliminary or superseded sample contributes to the final verdict.

All 27 final cells clear the 1% latency gate. No confirmation was needed.

| Workload | Latency change | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| i386-static-dense | -0.143% | -0.357% to +0.071% | +0.000% |
| i386-dynamic-dense | -5.176% | -5.407% to -4.945% | -14.487% |
| i386-dynamic-tiny | -0.326% | -0.581% to -0.070% | +0.028% |
| arm-static-dense | -0.327% | -0.596% to -0.058% | -0.234% |
| arm-dynamic-dense | -5.288% | -5.547% to -5.028% | -11.954% |
| arm-dynamic-tiny | -0.125% | -0.371% to +0.121% | +0.035% |
| la32-static-dense | -0.303% | -0.563% to -0.042% | -0.362% |
| la32-dynamic-dense | -5.485% | -5.735% to -5.235% | -16.869% |
| la32-dynamic-tiny | -0.330% | -0.573% to -0.087% | +0.026% |
| la64-static-dense | -0.239% | -0.494% to +0.017% | -0.398% |
| la64-dynamic-dense | -5.144% | -5.388% to -4.899% | -18.153% |
| la64-dynamic-tiny | -0.318% | -0.596% to -0.039% | +0.027% |
| s390-static-dense | -0.081% | -0.342% to +0.181% | +0.511% |
| s390-dynamic-dense | -5.476% | -5.721% to -5.231% | -12.301% |
| s390-dynamic-tiny | -0.331% | -0.582% to -0.080% | +0.027% |
| ppc32-static-dense | -0.528% | -0.643% to -0.413% | -0.389% |
| ppc32-dynamic-dense | -5.210% | -5.327% to -5.093% | -16.745% |
| ppc32-dynamic-tiny | -0.204% | -0.444% to +0.037% | +0.032% |
| sparc-static-dense | -0.120% | -0.227% to -0.012% | +0.000% |
| sparc-dynamic-dense | -5.021% | -5.114% to -4.928% | -13.497% |
| sparc-dynamic-tiny | +0.050% | -0.056% to +0.156% | +0.033% |
| m68k-static-dense | -0.021% | -0.144% to +0.103% | +0.000% |
| m68k-dynamic-dense | -5.249% | -5.341% to -5.157% | -14.419% |
| m68k-dynamic-tiny | -0.227% | -0.339% to -0.115% | +0.028% |
| sh4-static-dense | -0.055% | -0.172% to +0.062% | -0.001% |
| sh4-dynamic-dense | -5.401% | -5.529% to -5.273% | -18.786% |
| sh4-dynamic-tiny | -0.105% | -0.327% to +0.118% | +0.033% |

The maintained seven-workload instruction gate passes its 1.5% limit. These are Linux x86-64 linker measurements with cross-target output checks; native cross-target linker speed and linked-program latency are not measured. The SH-4 steady-state entry instruction count is retained, while its first-binding setup and PLT header gain the self-relative address calculation described above. Fixtures, runtime comparisons, input hashes, raw pairs, profiles, build receipts and validation logs accompany the runners. Release binaries, extracted runtime/tool libraries and timing copy blocks are omitted.

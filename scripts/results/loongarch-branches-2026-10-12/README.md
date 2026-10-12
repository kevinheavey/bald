LoongArch B16/B21 conditional branches now request PLT entries for imported functions, preemptible exports, and loader-bound weak symbols. The writer routes all branch forms through their correct PLT addresses. Undefined weak calls in executables previously branched to zero even when the loader supplied a function; their unresolved link-time symbol values remain zero. CALL36 now rejects misaligned displacements before discarding low bits. [LLVM’s LoongArch scanner and writer](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/LoongArch.cpp) generate PLT references for these branches and enforce CALL36 alignment.

The release matrix contains 138 binding links and 15 alignment links across Bald’s old and corrected binaries and LLD 18. Both ELF widths cover conditional exports, hidden/protected and Bsymbolic binding, imports, and executable/PIE weak calls. CALL36 uses its LA64 instruction set. All corrected decisions and decoded targets match LLD; the control fails 34 of its 46 binding cells and accepts all three tested misalignments.

Thirty-nine comparative QEMU executions use the actual glibc loader for preload interposition and executable/PIE weak calls, plus absolute/relative/GOT pointer equality. The old linker ignores two replacements and crashes in eight weak-call runs. Corrected and LLD outputs return the same expected values. The runtime package was downloaded with apt, checked against its metadata digest, and unpacked under /tmp. Its exact version, source and hashes are recorded; no host installation was required.

72 active Rust tests pass. The seven new tests cover partial links, exact signed ranges, preserved register/opcode bits, symbol changes invalidating positive and negative cache entries, IFUNC collection, weak dynsym zero values, and runtime binding. Twenty-six existing GNU-toolchain LoongArch tests skip because the compiler/sysroot are absent. Two existing i386 cases requiring absent crti.o are filtered from the available ELF suite. LA32 dynamic outputs are checked structurally, without a native LA32 loader. Clippy with all targets and warnings denied, formatting, crate size (619 crates), wildcard-import and whitespace checks pass.

The writer handles branches before the general GOT/TLS dispatch. A bounded four-byte instruction view avoids duplicate field accesses. Exact per-file symbol classification and per-section PLT-address caches remove repeated lookups; tests cover switches between hidden/exported targets and IFUNC collection. The first two instruction screens were rejected; the third candidate’s latency run was stopped after five completed LA32 cells because dense branches regressed about 5%. Its source patch and raw samples remain separate. None contributes final qualification samples.

The immutable control is the published s390x candidate pair, representing 5b224f613 shipping sources. Both pairs use the same checkout, compiler, target cache, locked release recipe and companion binary. Publication includes evidence-only changes through 138390517; shipping sources are unchanged. Exact final source and binary hashes are in build-receipts.json. No linker-script implementation changed.

Thirteen valid-input workloads each use fixed 2,000 balanced AB/BA pairs, five independently copied release pairs, warm inputs, fresh disk-backed outputs, one worker, no fork and disabled cache. Every invocation verifies its identical output hash. Three alternating callgrind pairs profile each workload. Ten LA64 static/PIE performance outputs execute under QEMU. All thirteen final cells clear the 1% latency noninferiority margin with Holm correction at alpha 0.025; no confirmation was needed.

| Workload | Latency change | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| la32-static-tiny | +0.664% | +0.554% to +0.774% | -0.033% |
| la32-static-mixed | -2.578% | -2.675% to -2.480% | -14.317% |
| la32-static-addresses | -0.870% | -0.984% to -0.757% | -4.918% |
| la32-pie-mixed | -2.816% | -2.940% to -2.693% | -14.411% |
| la32-shared-hidden | -2.670% | -2.775% to -2.566% | -12.761% |
| la32-shared-calls | -4.395% | -4.588% to -4.201% | -23.169% |
| la64-static-tiny | +0.650% | +0.536% to +0.764% | -0.038% |
| la64-static-mixed | -3.608% | -3.712% to -3.504% | -14.639% |
| la64-static-addresses | -1.260% | -1.411% to -1.109% | -5.429% |
| la64-static-call36 | -1.670% | -1.781% to -1.560% | -9.960% |
| la64-pie-mixed | -3.747% | -3.853% to -3.641% | -14.829% |
| la64-shared-hidden | -4.079% | -4.179% to -3.979% | -15.556% |
| la64-shared-calls | -4.495% | -4.597% to -4.392% | -24.292% |

The maintained seven-workload native instruction gate passes its 1.5% limit (largest increase: W5, +1.04%). These are Linux x86-64 linker measurements with LoongArch output checks; they do not establish native LoongArch linker speed. Fixtures, input receipts, raw pairs, profiles, source patch, regression records and logs accompany the runners. Release binaries, temporary runtime libraries and timing copy blocks are omitted; runtime package and individual library hashes retain their identities.

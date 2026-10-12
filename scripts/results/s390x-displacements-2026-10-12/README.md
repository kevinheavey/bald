The s390x writer now checks the signed 20-bit displacement range for `R_390_20`, `R_390_GOT20`, `R_390_GOTPLT20`, and `R_390_TLS_GOTIE20`. The first three previously refused valid negative values and accepted positive overflow: +524288 became an instruction addressing -524288. The TLS form previously truncated without checking either limit. Range failures now precede any write; register and opcode bits remain intact.

The signed range agrees with [LLVM’s SystemZ relocation writer](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/SystemZ.cpp) and installed LLD 18. The comparative release matrix records 161 boundary checks across four forms and executable/PIE modes. The old linker makes 30 wrong acceptance decisions in its 56 boundary cells. Candidate and LLD agree on every jointly supported boundary cell. LLD refuses the zero-symbol absolute R_390_20 PIE fixture for a separate PIC policy reason, recorded explicitly; no consensus is claimed for that policy. Two freestanding negative-field programs fail to link before the fix, then return 42 under QEMU with both Bald and LLD (four recorded executions).

76 active Rust tests pass, including 56 new integration boundary cells, exact instruction decoding, negative-displacement execution, and writer checks that overflow leaves every byte unchanged. Eight existing s390x glibc tests skip without the GNU cross toolchain/sysroot. Two existing i386 glibc integration cases fail because the environment lacks crti.o; the available-suite rerun excludes them. Formatting, Clippy with all targets and warnings denied, crate size (619 crates), wildcard-import, and whitespace checks pass.

The control is the immutable published AArch64 cand-13 release pair whose hashes match its receipts, representing a86bce269 shipping sources. The candidate uses the same checkout, compiler, target cache, locked release recipe and companion binary. Publication also integrates 30bb37cb4, whose intervening changes are evidence only. Exact source and binary hashes are in build-receipts.json. No linker-script implementation changed.

Each valid-input latency cell uses fixed 2,000 balanced AB/BA pairs, five independently copied release pairs, warm inputs, fresh disk-backed outputs, one worker, no fork and disabled cache. Every invocation verifies the identical output hash. Three alternating callgrind pairs profile each cell. Twelve static/PIE performance outputs also execute under QEMU; shared outputs are checked structurally. All seven cells clear the 1% noninferiority margin with Holm correction at alpha 0.025; no confirmation or optional stopping was needed.

| Workload | Latency change | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| static-tiny | -0.059% | -0.176% to +0.058% | +0.000% |
| static-absolute | +0.248% | +0.159% to +0.336% | +0.291% |
| static-got | +0.125% | +0.037% to +0.213% | +0.323% |
| static-gotplt | +0.125% | +0.037% to +0.213% | +0.322% |
| static-tls | +0.159% | -0.016% to +0.334% | +0.775% |
| pie-mixed | +0.018% | -0.124% to +0.160% | +0.409% |
| shared-mixed | +0.199% | +0.120% to +0.277% | +0.406% |

The maintained seven-workload native instruction gate passes. These measurements cover Linux x86-64 linker latency with s390x outputs executed under QEMU; they do not establish native s390x linker performance. Raw pairs, input receipts, regression metadata, profiles, fixtures, source patch, and logs accompany the runners. Release binaries and timing copy blocks are intentionally omitted.

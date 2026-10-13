A weak declaration in an object previously bypassed TLS relocation and selected branch range checks even when symbol resolution found a real definition. PowerPC32, SPARC64 and LoongArch32/64 now distinguish an unresolved weak symbol from a weak declaration that binds to another object or library. A resolved global flag records this distinction without a new allocation. Writers only consult it when needed; PowerPC caches the result and LoongArch folds it into the existing call destination cache. Truly unresolved weak TLS fields keep their previous behavior.

The missed TLS relocations made a variable at offset 64 return zero, crash or hang, depending on architecture and TLS model. The real-loader runner records 216 process comparisons: 72 old outputs fail to return 42, while all 72 corrected outputs and 72 reference outputs return 42. PowerPC and SPARC use GNU ld references; LoongArch64 uses LLD. Local definitions cover local-exec, initial-exec, local-dynamic and global-dynamic; shared-library definitions cover initial-exec and global-dynamic. Each runs as an executable and PIE, with eager and lazy binding. LoongArch32 receives structural tests, without a loader runtime claim.

Resolved weak branches now enforce the same overflow checks as strong references, including definitions at address zero. Tests cover twelve relocation/target combinations, PowerPC alignment and signed endpoints, actual undefined weak TLS, transitions between symbols and a local symbol following an unresolved global. The ten new tests execute and pass against the final release binary; eight fail against the old binary. The selected existing integration suites report 244 additional passes, including existing cross-toolchain skips; two i386 cases needing unavailable crti.o are filtered. Fifteen unit tests pass. Root-package all-target Clippy with warnings denied, formatting, the 619-crate size check, wildcard-import and whitespace checks pass.

PowerPC's existing inline PLT .got2 cache uses a one-word sentinel instead of an Option to offset the extra weak-status state. A repeated inline PLT fixture with two .got2 addends produces identical old/new outputs in executable, PIE and shared modes. The sentinel is outside the PPC32 address space.

The control release pair is the preceding fix's verified binary pair at 764796834. The candidate uses the same compiler and locked release recipe. During validation main advanced to 16a2411f8; the production additions are guarded for Linux ARM hosts. Integrating and rebuilding produced byte-identical x86 candidate binaries, recorded in the build receipts. The exact changed sources and final patch are archived. Linker-script implementation is unchanged.

Performance uses 32 valid workloads, eight per PowerPC32, SPARC64 and both LoongArch widths: tiny absolute-zero, strong and weak dense absolute references, unresolved weak references, bound weak absolute-zero references, bound and unresolved weak branches, and strong TLS. Both arms produce identical output hashes. The corrected TLS and overflow behavior is verified separately by regression and loader comparisons.

Each timing cell has fixed 2,000 balanced AB/BA pairs, five copied release pairs, warm inputs, fresh disk-backed outputs, one worker, no fork and disabled cache. Every invocation checks the output hash. Three alternating Callgrind pairs profile each cell. The 1% latency noninferiority margin uses Holm correction at alpha 0.025. Fresh fixed 4,000-pair confirmations are predeclared for inconclusive cells, with no pooling or early stopping. Preliminary implementations were screened with instruction profiles only; those results and patches do not contribute to the final latency verdict.

All 32 cells clear the 1% latency gate. 1 cell(s) required the fresh 4,000-pair confirmation; these replace their initial estimates in the table. No samples are pooled.

| Workload | Latency change | 95% interval | Instruction change | Final pairs |
| --- | ---: | ---: | ---: | ---: |
| ppc32-tiny | +0.033% | -0.107% to +0.174% | +0.071% | 2000 |
| ppc32-strong-dense | +0.757% | +0.639% to +0.876% | +4.778% | 2000 |
| ppc32-weak-defined-dense | +0.559% | +0.445% to +0.674% | +3.543% | 2000 |
| ppc32-weak-undefined-dense | +0.718% | +0.603% to +0.833% | +3.548% | 2000 |
| ppc32-weak-zero-dense | +0.481% | +0.347% to +0.615% | +3.547% | 2000 |
| ppc32-weak-branches | +0.533% | +0.423% to +0.643% | +2.528% | 2000 |
| ppc32-undefined-branches | +0.872% | +0.797% to +0.947% | +6.613% | 4000 |
| ppc32-strong-tls | +0.771% | +0.618% to +0.923% | +5.656% | 2000 |
| sparc64-tiny | +0.664% | +0.555% to +0.774% | +0.064% | 2000 |
| sparc64-strong-dense | +0.357% | +0.243% to +0.471% | +0.011% | 2000 |
| sparc64-weak-defined-dense | +0.095% | -0.019% to +0.208% | -1.370% | 2000 |
| sparc64-weak-undefined-dense | +0.106% | -0.023% to +0.236% | -1.373% | 2000 |
| sparc64-weak-zero-dense | +0.068% | -0.045% to +0.182% | -1.371% | 2000 |
| sparc64-weak-branches | +0.499% | +0.391% to +0.607% | -1.702% | 2000 |
| sparc64-undefined-branches | +0.342% | +0.237% to +0.448% | -1.701% | 2000 |
| sparc64-strong-tls | +0.363% | +0.256% to +0.470% | +1.000% | 2000 |
| la32-tiny | +0.396% | +0.265% to +0.527% | +0.068% | 2000 |
| la32-strong-dense | +0.089% | -0.013% to +0.191% | -2.284% | 2000 |
| la32-weak-defined-dense | -0.161% | -0.278% to -0.044% | -3.234% | 2000 |
| la32-weak-undefined-dense | -0.178% | -0.282% to -0.073% | -3.237% | 2000 |
| la32-weak-zero-dense | -0.141% | -0.258% to -0.023% | -3.238% | 2000 |
| la32-weak-branches | +0.313% | +0.205% to +0.421% | -0.671% | 2000 |
| la32-undefined-branches | +0.223% | +0.092% to +0.354% | -1.376% | 2000 |
| la32-strong-tls | -4.050% | -4.161% to -3.940% | -1.439% | 2000 |
| la64-tiny | +0.338% | +0.219% to +0.458% | +0.069% | 2000 |
| la64-strong-dense | +0.024% | -0.088% to +0.137% | -2.886% | 2000 |
| la64-weak-defined-dense | -0.015% | -0.178% to +0.147% | -4.074% | 2000 |
| la64-weak-undefined-dense | +0.060% | -0.058% to +0.177% | -4.078% | 2000 |
| la64-weak-zero-dense | +0.068% | -0.047% to +0.184% | -4.080% | 2000 |
| la64-weak-branches | +0.190% | +0.072% to +0.308% | -0.715% | 2000 |
| la64-undefined-branches | +0.241% | +0.129% to +0.352% | -1.467% | 2000 |
| la64-strong-tls | -4.135% | -4.260% to -4.011% | -1.585% | 2000 |

The maintained seven-workload instruction gate passes its 1.5% limit. Focused instruction counts rise by up to 6.62% for PowerPC, while other cases range from decreases to small increases; the table makes these costs explicit. These are Linux x86-64 linker measurements, not native cross-target linker speed or linked-program latency. Fixtures, input and package hashes, raw pairs, profiles, build receipts and validation logs accompany the runners. Release binaries, extracted libraries and timing copies are omitted. GNU/LLD branch range policies can also be inspected in [LLD PowerPC](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/PPC.cpp) and [LLD SPARC](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/SPARCV9.cpp).

SPARC RELA instruction relocations previously ORed their new values into the stored immediate. Bits from the old field survived, producing wrong constants, addresses or branches. The writer now clears each relocation's exact field mask before inserting the computed value. Split WDISP16 fields preserve the intervening register bits, and narrow fragments preserve adjacent bits. GOT and TLS fields receive the same treatment, including retained and relaxed sequences. The defining module's documentation now describes replacement rather than assuming a zero field. [LLD's SPARC writer](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/SPARCV9.cpp#L210) provides primary source examples of these masks.

Three new integration tests cover twenty absolute fragments, twelve displacement forms, all four compiler TLS models in valid executable/PIE/shared modes, GOT fields, and partial links. They preserve opcode/register bits and compare clean versus stale immediates. All three pass against the final release binary and fail against the control. Cargo reports 192 passes across the selected architecture, shared, TLS, relocatable and regression suites; existing compiler/sysroot cases retain their availability skips. Root-package all-target Clippy with warnings denied, formatting, the 619-crate size check, wildcard-import and whitespace checks pass.

The comparison runner records 262 successful links for 39 clean/stale input pairs with baseline, candidate, GNU and supported LLD forms. Candidate clean/stale text always agrees. GNU agrees for 34 pairs; it leaves HIPLT22, LOPLT10, PCPLT10 and PCPLT22 unapplied and retains stale bits for WDISP16. These five differences are recorded separately. The installed LLD rejects 25 forms as unsupported; those are explicit coverage limits rather than successes. LLD agrees for the fourteen forms it accepts. Independent expected-value tests cover all masks, including the split displacement.

The real-loader matrix performs 128 QEMU executions. Twenty-five baseline executions with stale fields fail, while all twenty-five corrected stale-field executions, twenty-five GNU stale-field executions, twenty-five baseline clean controls and twenty-five GNU clean controls return 42. Three additional clean immediate controls also return 42. The immediate reproduction makes the old output return 43 rather than 42. TLS exercises local-exec, initial-exec, local-dynamic and global-dynamic for local definitions, IE/GD for DSO definitions, executable and PIE, and eager/lazy binding. Tool/runtime package identities and loader/libc hashes are retained; no host package installation was needed.

The immutable baseline is the verified release pair from ee5dc33ae. Its hashes match the preceding fix's candidate receipts. The candidate uses the same compiler, target cache and ordinary locked release recipe. Only the SPARC writer and its defining-module documentation change in production. Build/source receipts and the exact patch are archived. No linker-script implementation changes.

Nine valid workloads cover a tiny LO10 field, 16,384 immediate-13/high-22/low-10 fields, split-16 and full-30 branch displacements, GOT13 fields, 8,192 pairs of local-exec TLS fields, and 16,384 unchanged wide fields. Both arms produce identical output hashes. Each latency cell uses fixed 2,000 balanced AB/BA pairs, five copied release pairs, warm inputs, fresh disk-backed outputs, one worker, no fork and disabled cache. Every invocation verifies its output. Three alternating Callgrind pairs profile each cell. The 1% noninferiority margin uses Holm correction at alpha 0.025, with a predeclared fresh fixed 4,000-pair confirmation for inconclusive cells and no pooling or early stopping. All nine cells clear the gate; no confirmation was needed. Validation jobs briefly overlapped the initial timing cells. All pair orders and raw samples are retained.

| Workload | Latency change | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| tiny | -0.137% | -0.264% to -0.009% | +0.000% |
| imm13 | +0.230% | +0.114% to +0.346% | +0.939% |
| hi22 | +0.367% | +0.225% to +0.509% | +0.646% |
| lo10 | +0.188% | +0.072% to +0.304% | +0.322% |
| wdisp16 | +0.142% | +0.028% to +0.256% | +0.312% |
| wdisp30 | +0.113% | +0.003% to +0.224% | +0.302% |
| got13 | +0.015% | -0.088% to +0.117% | +0.328% |
| tls | +0.311% | +0.203% to +0.419% | +0.326% |
| wide | +0.139% | +0.035% to +0.244% | +0.000% |

The maintained seven-workload instruction gate passes its 1.5% limit. These are Linux x86-64 linker measurements, not native SPARC linker speed. Fixtures, raw pairs, profiles, comparison results, receipts and validation logs accompany the runners. Release binaries, extracted system libraries and timing copies are omitted.

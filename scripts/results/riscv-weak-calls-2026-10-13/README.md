A weak declaration in a RISC-V object previously qualified for the distant unresolved-weak call rewrite even after another object supplied a real definition. For a call whose symbol plus addend is zero, this silently bypassed RV64's AUIPC/JALR range check. On RV32 it replaced the normal wrapping call pair with the special zero-register pair, although strong references to the same resolved definition kept the normal form. The writer now consults the resolved undefined-weak flag through the existing layout helper. The lookup remains behind the existing distant-zero-target conditions and adds no allocation or persistent loop state.

The comparison runner checks 640 links: both widths, CALL/CALL_PLT, low/high text addresses, strong/weak references, missing symbols, strong/weak zero definitions, and nonzero definitions whose addend cancels the address to zero, with relaxation enabled/disabled. The candidate agrees with GNU ld and LLD on acceptance throughout. Sixteen RV64 cells accepted by the baseline are correctly refused. [LLD's RISC-V writer](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/RISCV.cpp#L560) demonstrates the width-dependent rounded high-part check. This fix corrects classification and diagnostics; it does not claim a new wrong-result runtime reproduction for the rejected inputs.

Three new tests check direct and partial links, unchanged base/destination registers in normal pairs, RV32 wrapping, and the retained zero-register rewrite for truly unresolved weak calls. All pass against the final release binary; two fail against the baseline. Cargo reports 214 passing tests across the new suite and selected RISC-V, shared, relocatable and preceding regression suites. Existing cross-toolchain cases retain their availability skips. Clippy for the root package and all targets with warnings denied, formatting, the 619-crate size check, wildcard-import and whitespace checks pass.

Sixty-four QEMU executions verify valid controls for RV32 and RV64, CALL and CALL_PLT, unresolved weak pointer guards and calls to real weak definitions, with both relaxation modes. Baseline, candidate, GNU and LLD outputs all return 42. These static programs need no foreign libc or loader. The broader 90-second discovery campaigns on the baseline were clean: 1,324 semantic COMDAT cases and 1,560 emit-relocs cases checking 31,904 retained records. Their logs are retained as audit context.

The immutable baseline is the verified release pair from 5fce8804c, with hashes matching that fix's candidate receipts. The candidate uses the same compiler, target cache and ordinary locked release recipe. Only the RISC-V call writer changes in production. Exact source/test patches, compiler identities and binary receipts are archived. Linker-script implementation is unchanged.

Ten valid performance workloads cover both widths: 16,384 ordinary calls, calls to defined zero within range, distant unresolved weak calls and PC-relative word fields, plus one distant unresolved weak call. Every arm produces the same output hash. Each timing cell has fixed 2,000 balanced AB/BA pairs, five copied release pairs, warm inputs, fresh disk-backed outputs, one worker, no fork and disabled cache. Every invocation verifies its output. Three alternating Callgrind pairs profile each cell. The 1% latency noninferiority margin uses Holm correction at alpha 0.025, with predeclared fresh fixed 4,000-pair confirmations for inconclusive cells and no pooling or early stopping. All ten cells clear the gate; no confirmation was needed.

| Workload | Latency change | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| rv32-ordinary | +0.020% | -0.079% to +0.120% | -0.005% |
| rv32-defined-zero | +0.055% | -0.050% to +0.161% | -0.005% |
| rv32-undefined-far | +0.156% | +0.016% to +0.297% | +0.854% |
| rv32-pcrel | +0.099% | -0.004% to +0.203% | -0.009% |
| rv32-tiny-undefined-far | -0.011% | -0.132% to +0.110% | -0.036% |
| rv64-ordinary | -0.016% | -0.113% to +0.082% | -0.006% |
| rv64-defined-zero | -0.103% | -0.306% to +0.101% | -0.006% |
| rv64-undefined-far | +0.186% | +0.087% to +0.285% | +0.938% |
| rv64-pcrel | -0.107% | -0.219% to +0.005% | -0.010% |
| rv64-tiny-undefined-far | +0.019% | -0.104% to +0.143% | -0.036% |

The maintained seven-workload instruction gate passes its 1.5% limit. These are Linux x86-64 linker measurements, not native RISC-V linker speed. Fixtures, raw pairs, profiles, comparison results, receipts and validation logs accompany the runners. Release binaries and timing copies are omitted.

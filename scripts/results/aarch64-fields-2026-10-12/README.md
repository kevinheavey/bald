AArch64 relocation application previously discarded significant bits without reporting an error. Checked MOVW_UABS_G0/G1/G2 fields accepted values beyond their unsigned 16/32/48-bit range, including negatives. LDST16/32/64/128_ABS_LO12_NC fields discarded address bits below their access size without checking alignment. The writer now validates S + A before inserting the field. The unchecked MOVW forms and full-width G3 retain their existing slices; valid instruction bytes are unchanged. The checks follow [LLD's AArch64 range and alignment rules](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/AArch64.cpp#L694), and the local GNU/LLD comparisons agree on every case.

The comparison runner performs 464 links across baseline, candidate, GNU ld and LLD: both ELF byte orders, late-bound absolute symbols, positive/negative addends, checked endpoints, alignment repair/breakage by addends and unchecked fragments. All 74 valid matrix inputs retain byte-identical baseline/candidate output hashes. The baseline accepts invalid values; the candidate and both references agree on acceptance for all 116 inputs. Three new integration tests also cover relocatable links and exact instruction bits. All pass against the final release binary; two fail against the baseline. Cargo reports 201 passes across the selected architecture, big-endian and shared suites; existing cross-toolchain cases retain their availability skips. Clippy for the root package and all targets with warnings denied, formatting, the 619-crate size check, wildcard-import and whitespace checks pass.

There are 32 additional link/runtime outcomes, including 20 actual QEMU executions. In each byte order the old binary links an unaligned load that reads the preceding address and a checked MOVW that loses high bits. Those outputs return the wrong result. The candidate, GNU and LLD reject both invalid inputs. All sixteen valid controls run correctly: aligned load returns 42, and the complete MOVW sequence retains the high bits and returns 1. These static tests need no foreign libc or loader.

Broader discovery ran the existing semantic campaigns for 120 seconds each, seed 962796193, against the baseline: 1,066 TLS cases, 1,510 dynamic-binding cases and 1,808 symbol-resolution/archive cases were clean. TLS and dynamic cases exercised x86-64, AArch64 and RISC-V. Their logs are retained as audit context, separate from qualification of this patch.

The immutable baseline is the verified release pair from 962796193; its hashes match the preceding fix's candidate receipts. The candidate uses the same compiler, target cache and locked release recipe. Only the AArch64 writer changes in production. Build receipts, the exact source patch and fixture hashes are archived. No linker-script implementation changes.

Performance covers eighteen valid workloads: for each AArch64 byte order, 8,192 relocations of each of the seven modified forms, 8,192 unchecked MOVW fragments, and one checked MOVW fragment. Every arm produces the same output hash. Each cell uses fixed 2,000 balanced AB/BA pairs, five independently copied release pairs, warm inputs, fresh disk-backed outputs, one worker, no fork and disabled cache. Every invocation verifies its output. Three alternating Callgrind pairs profile each cell. The 1% latency noninferiority gate uses Holm correction at alpha 0.025, with predeclared fresh fixed 4,000-pair confirmations for inconclusive cells, no pooling and no early stopping.

All eighteen cells clear the 1% latency gate. No confirmation was needed.

| Workload | Latency change | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| a64-mov0 | +0.021% | -0.089% to +0.131% | +0.646% |
| a64-mov1 | +0.045% | -0.060% to +0.150% | +0.966% |
| a64-mov2 | -0.173% | -0.280% to -0.065% | +0.970% |
| a64-ldst16 | -0.078% | -0.181% to +0.026% | +0.655% |
| a64-ldst32 | -0.149% | -0.259% to -0.038% | +0.655% |
| a64-ldst64 | -0.138% | -0.240% to -0.036% | +0.655% |
| a64-ldst128 | -0.244% | -0.346% to -0.142% | +0.655% |
| a64-unchecked | +0.042% | -0.061% to +0.145% | +0.000% |
| a64-tiny | -0.147% | -0.261% to -0.032% | +0.000% |
| a64be-mov0 | +0.196% | +0.094% to +0.298% | +0.623% |
| a64be-mov1 | +0.177% | +0.072% to +0.283% | +0.931% |
| a64be-mov2 | -0.036% | -0.179% to +0.108% | +0.934% |
| a64be-ldst16 | -0.032% | -0.137% to +0.074% | +0.632% |
| a64be-ldst32 | +0.063% | -0.047% to +0.173% | +0.630% |
| a64be-ldst64 | +0.040% | -0.067% to +0.146% | +0.630% |
| a64be-ldst128 | -0.020% | -0.123% to +0.084% | +0.630% |
| a64be-unchecked | +0.074% | -0.068% to +0.217% | +0.000% |
| a64be-tiny | -0.198% | -0.306% to -0.090% | +0.000% |

The maintained seven-workload instruction gate passes its 1.5% limit. These are Linux x86-64 linker measurements with AArch64 output checks; native ARM linker latency is not measured. The complete comparison and timing data, raw profiles, fixtures, source/build receipts and validation logs accompany the runners. Release binaries and timing copies are omitted.

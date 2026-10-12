# RISC-V direct PC-relative binding validation

Direct jumps to replaceable shared-library symbols previously bypassed runtime interposition. The fix rejects these inputs rather than producing a library tied to its own definition. It also rejects symbolic absolute targets from allocated PC-relative fields in PIEs and shared libraries. RV32 and RV64 share the validation.

The QEMU loader regression returns 42 for the old direct jump even with an override returning 99. A proper CALL_PLT reference returns 99; the fixed linker rejects the direct jump. Hidden/protected definitions and symbolic binding retain their exact decoded targets. Static executables, PIE-local definitions, partial links and debug differences are covered.

The five affected forms are JAL, BRANCH, RVC_BRANCH, RVC_JUMP and 32_PCREL. CALL/CALL_PLT retain their PLT policy. [LLVM’s RISC-V scanner](https://github.com/llvm/llvm-project/blob/main/lld/ELF/Arch/RISCV.cpp) likewise classifies the five forms as direct PC-relative references. GNU agrees on the two unconditional jump forms, but accepts some conditional branches and relative words that LLD rejects. No reference-consensus claim is made for those splits.

The final scan validates without entering the demand hooks, specializes static/PIC processing once per file, and reuses a successful exact symbol check within that file. Debug metadata cannot prime the cache. Earlier full-hook validation had measurable instruction overhead and was rejected; those profiles are retained separately.

Baseline `b358ba2a1accf3fef0404cce16d7824015cfc378` and candidate use the same worktree, target cache and ordinary locked release recipe in `build-receipts.json`. The integration onto `e1d94599c67c7304fe7a1fc5e921d896bf4b78af` adds only independent validation records: no shipping source or benchmark helper changed. No linker-script support was edited.

54 targeted Rust tests and 90 release matrix checks pass. Forty previously accepted invalid PIC bindings are rejected; all 44 successful unchanged matrix outputs are byte-identical. Five QEMU loader checks pass. Root all-target Clippy with warnings denied, formatting, crate size (617 crates), wildcard-import and whitespace guards pass.

Eight focused workloads use fixed 2,000 balanced AB/BA pairs with warm inputs, fresh outputs, one worker, no fork and disabled cache. Every output hash is checked. Each dense workload has 32,768 branches plus 8,192 relative words. Static and PIE outputs execute under QEMU; shared workloads are structurally checked. All cells clear the 1% latency margin with Holm correction at suite alpha 0.025. No follow-up run was needed.

| Workload | Latency change | 95% interval | Instruction change |
| --- | ---: | ---: | ---: |
| riscv32-static-tiny | -1.743% | -1.858% to -1.627% | +0.010% |
| riscv32-static-dense | -0.634% | -0.701% to -0.568% | +0.000% |
| riscv32-pie-dense | +0.309% | +0.242% to +0.375% | +3.600% |
| riscv32-shared-dense | +0.043% | -0.029% to +0.115% | +3.599% |
| riscv64-static-tiny | -1.731% | -1.857% to -1.605% | +0.011% |
| riscv64-static-dense | -0.561% | -0.635% to -0.488% | +0.001% |
| riscv64-pie-dense | +0.238% | +0.167% to +0.308% | +3.935% |
| riscv64-shared-dense | -0.069% | -0.146% to +0.007% | +3.935% |

The maintained seven-workload instruction gate also passed; its largest measured increase was +0.01%. Dense PIC validation adds about 3.6–3.9% instructions in the focused corpus while staying within the latency margin. This is a scoped Linux-host linker measurement, not a universal no-overhead claim or native RISC-V linker-speed result.

`measure.py` reproduces the focused profile and timing phases. The before/reference matrix, release checks, runtime runner, compiler/binary receipts, exact tested source patch, logs, raw timing pairs and fixture/Callgrind archive are retained here.

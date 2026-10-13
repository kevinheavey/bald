# Linux ARM bounded string-table scanning investigation

Baseline: committed main `16a2411f8d3d5e0b996bb95c0be586307ac434f3`, same isolated native build as the output-unmap investigation. No GitHub CI.

Current source uses a scalar byte-at-a-time NUL scan on ARM, including symbol and section-name parsing. X86 already selects libc strlen when the slice ends in NUL. Prototype grants Linux AArch64 the same proved-terminated libc path; unterminated slices retain the bounded scalar fallback. Apple ARM and x86 retain their original implementation. Existing exhaustive hash/name tests cover terminated, unterminated, empty, misaligned and truncated inputs.

Independent of the unmap prototype. Discovery: sixteen balanced pairs in all four modes of LibreOffice release, Clang release and TensorFlow debug; exact output hashes before timing. No early stopping or pooling into final qualification. Only independently qualified gains may be adopted. Production unchanged pending evidence.

Independent qualification plan (declared before discovery completes): seven workloads (LibreOffice release, Clang release/debug, Blender release, Godot release, TensorFlow release/debug), all four output/fork modes, twenty-four rounds each against current-main control and Mold. No interim stops; Holm across all 56 matrix comparisons with a 1% practical margin. Require an incumbent gain and no established incumbent regressions. A separate fixed 24-round canonical fourteen-workload four-thread control/Mold scorecard checks short-link overhead and executes its native fixtures. Report its separate 28-comparison family; require no established control regressions there. X86 loaded-code/layout proofs, native/local tests, Clippy and crate guards remain required. Discovery samples are excluded from final qualification.

Before independent qualification starts, also declare a conservative joint Holm reporting family over all 84 incumbent/Mold comparisons from the two confirmation matrices. Adoption additionally requires at least one incumbent win and zero incumbent losses in that joint family; report the originally declared separate families as well. No discovery samples enter any confirmation family.

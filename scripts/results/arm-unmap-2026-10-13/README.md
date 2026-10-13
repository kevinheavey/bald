# Linux ARM output unmap investigation

Baseline: committed main `16a2411f8d3d5e0b996bb95c0be586307ac434f3`, plain native release, current frozen source archive. Scaleway N1, 32 vCPUs, ext4, warm input pages, BALD_CACHE=0. No GitHub CI.

Diagnostic profiles use twelve fresh/no-fork links per workload at 199 Hz; sampled shares include teardown and are not caller-time savings. LibreOffice has 17.70% of sampled cycles in kernel __flush_tlb_range. Test an isolated Linux AArch64 candidate that omits preparatory MADV_DONTNEED chunk passes, retaining the owned mapping's ordinary unmap and existing background join semantics. Other architectures retain their original route.

Discovery: sixteen balanced pairs for all four modes of LibreOffice release, Clang release and TensorFlow debug; exact whole-output hash equality required before timing. No early stops or pooling into later confirmation. A promising candidate must complete a separate fixed qualification against incumbent and Mold with structural and poisoned-reuse checks, and pass native tests and Clippy. Retain rejected data. Production unchanged pending evidence.

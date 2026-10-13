# Linux ARM output unmap investigation

Baseline: committed main `16a2411f8d3d5e0b996bb95c0be586307ac434f3`, plain native release, current frozen source archive. Scaleway N1, 32 vCPUs, ext4, warm input pages, BALD_CACHE=0. No GitHub CI.

Diagnostic profiles use twelve fresh/no-fork links per workload at 199 Hz; sampled shares include teardown and are not caller-time savings. LibreOffice has 17.70% of sampled cycles in kernel __flush_tlb_range. Test an isolated Linux AArch64 candidate that omits preparatory MADV_DONTNEED chunk passes, retaining the owned mapping's ordinary unmap and existing background join semantics. Other architectures retain their original route.

Discovery: sixteen balanced pairs for all four modes of LibreOffice release, Clang release and TensorFlow debug; exact whole-output hash equality required before timing. No early stops or pooling into later confirmation. A promising candidate must complete a separate fixed qualification against incumbent and Mold with structural and poisoned-reuse checks, and pass native tests and Clippy. Retain rejected data. Production unchanged pending evidence.

Completed discovery: twelve cases, 384 timed links, initial whole-output hashes match in every case. The candidate is rejected: no established gains and 2 established regressions after Holm across twelve comparisons. Clang reuse is 5.2–6.8% slower, and LibreOffice reuse/no-fork is 5.1% slower by paired point estimates. Native output-unmap tests and Clippy pass. Private source was restored before testing the independent name scanner. Kernel TLB sample share alone did not predict a caller-time gain. See summary.json and complete compressed raw samples.

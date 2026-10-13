# Linux ARM giant-output writer-width investigation

Baseline: committed main `16a2411f8d3d5e0b996bb95c0be586307ac434f3`, native plain release on Scaleway N1. Current TensorFlow debug diagnostics attribute 2.562 s of 4.740 s phase time to output writing, with considerable kernel lock/page-fault work. Instrumented phase durations are diagnostics rather than paired results.

Isolated prototype limits streaming writers for prepared outputs >=2 GiB to sixteen on Linux AArch64, retaining chunk sizes and all other policies. X86 and Apple ARM retain their existing width. The policy threshold test follows the platform width; correctness is established by unchanged output hashes and existing output validation.

Discovery: eight fixed balanced pairs in all four output/fork modes of TensorFlow debug and native ARM Chrome debug. No early stopping or pooling with later confirmation. Independent qualification against incumbent and Mold is required before adoption. No GitHub CI.

# Grouped existing-API ARM seeding

Status: adopted after fixed qualification and final integration checks.

Production eligibility: one-shot Linux AArch64 ELF, full command-input estimate in [1, 2) GiB, 512–16,383 command inputs, actual initial pool 16/32 workers, 4-KiB base pages and aligned reservations. The full estimate includes nominal library allowances, not only resolved object bytes. Each worker gets an 8-MiB block from an owned eight-worker group. Unsupported routes retain their existing policy. No dependency changes or fields in hot storage types are added.

The outlined 8-MiB seed passed its archived-baseline matrix and stronger safety check. On current-main snapshot 9fe55b03c51851a21fde49c789948ab426b684e5, LibreOffice fresh/fork improved but the fixed 256-pair Clang check has wider uncertainty and does not exclude a >0.5% slowdown. No extension of that candidate's sample is permitted.

This distinct implementation retains 8-MiB blocks but removes added dependency edges and the new mapping primitive from `bald-input-storage`. Use its existing 64-MiB reservation API for groups of eight workers, two/four groups for 16/32-worker pools. A small advisory-range accessor allows existing native memory-advice calls. The rare group-building routine is cold and not inlined. Require 4-KiB base pages and aligned group reservations; validate all groups before consuming advice budget. Existing budgets and normal growth remain unchanged. Current-main baseline, toolchain, profile, source path and harness are reused, with an immutable current-main control.

Native affected tests/Clippy and forced rebuilding precede discovery: 24 fixed rounds in eight LibreOffice/Clang modes, three arms (current-main control, prior outlined current-main candidate, grouped candidate). Advance only if each LibreOffice control/candidate point >1 and each Clang ordinary 95% control/candidate upper bound >=1. No discovery data is pooled into confirmation.

Independent confirmation uses 512 fixed balanced Clang reuse/fork pairs and 64 LibreOffice fresh/fork pairs; both finish before the verdict. The larger predeclared sample addresses the variation observed in the previous current-main run and belongs to a different implementation. Require one-sided 99% lower control/candidate >0.995 and ordinary 95% upper >=1 for Clang, with no extensions. If it passes, run current-main six-workload/four-mode/24-round control/Mold qualification. Adoption requires no joint established losses and an independent primary >1% win under the same 50-comparison Holm reporting, x86 code/data/layout isolation, and affected current-main checks. Full 84-case geomean is unchanged. No GitHub CI.

Native tests (25) and Clippy pass; local affected tests (24) and Clippy pass. Native/local grouped source hashes match. Forced rebuilding is byte-identical. An untimed syscall trace confirms two 64-MiB MADV_HUGEPAGE reservations for a fresh 16-worker LibreOffice link. Dependency declarations and the entire lockfile match the immutable current-main control. The fixed eight-case three-arm screen completed with clean validation and A/A controls, passing its advance rule. All discovery samples are retained separately from independent confirmation.

EPYC/Ryzen builds against the same current-main control have identical loaded machine code, addresses and sizes. Six loaded read-only words change only panic source line numbers by six lines in `bald-input-storage`; build-ID notes differ. The binary hash pair matches on both hosts. The checks use private directories, preserving the main workspace and previous private source snapshots.

The grouped patch applies cleanly to the shared workspace without touching Cargo.lock or unrelated edits. Candidate crate sizes are 801 input-storage lines, 185 memory-advice lines and 779 native-runtime lines; arena-core remains unchanged. X86 private sources/default binaries have been restored after proof; immutable grouped binaries and comparisons remain retained.

The predeclared independent confirmations are complete: 1,024 Clang samples and 128 LibreOffice samples. Clang control/candidate is 0.998788 [0.996368, 1.001215], one-sided 99% lower 0.995914 >0.995. It passes the stricter 0.5% noninferiority and no-established-zero-margin-slowdown checks. Its point estimate is about 0.12% more time, with parity inside the interval; this does not prove exact equality. LibreOffice fresh/fork candidate/control is 0.960411 [0.952899, 0.967982], about 3.96% less time. No sample extension or pooling is used. Current-main-snapshot wider qualification is now running; no production adoption yet.

Fixed qualification completed: 24 matrix cases / 1,728 timed samples, 128 primary samples and 1,024 safety samples. Joint Holm reporting over 50 comparisons has 30 wins, zero established losses and 20 not established: 24 Mold wins, five matrix incumbent wins and the independent primary win. Structural validation has 72 records and 18 poisoned-reuse passes; A/A controls have no false win/loss. Applications were not executed.

LibreOffice matrix:

| Case | Control/candidate [95% interval] | Less time |
|---|---:|---:|
| libmergedlo.so-release.ext4.fresh.no-fork | 1.015248 [1.004371, 1.026242] | 1.50% |
| libmergedlo.so-release.ext4.fresh.fork | 1.056547 [1.033283, 1.080335] | 5.35% |
| libmergedlo.so-release.ext4.reuse.no-fork | 1.094320 [1.064709, 1.124755] | 8.62% |
| libmergedlo.so-release.ext4.reuse.fork | 1.079591 [1.069502, 1.089775] | 7.37% |

Final shared-workspace affected tests (24), Clippy, crate-size guard (619 crates) and wildcard guard pass. Unrelated dirty files are preserved. The integrated three source hashes match the native measured grouped source. All GitHub workflows remain manual-only; none was dispatched.

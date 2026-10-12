# Existing compact-seed API experiment (conditional)

Status: predeclared only. This experiment is built only if the outlined design fails its stronger independent Clang safety criterion. Production remains unchanged.

Hypothesis: avoid the new dependency edges and larger huge-reservation routine in `bald-input-storage`. Reuse its existing `reserve_with_block` API with 2-MiB first blocks (32/64 MiB total for 16/32 workers), expose the owned mapping's advisory range, and apply existing arena advice from native startup. Only Linux ARM on 4-KiB base pages with a 2-MiB-aligned reservation opts in. Unsupported page geometry declines before reserving; unaligned reservations decline before installation. Existing memory-advice quota remains authoritative. Link eligibility is otherwise identical to startup seeding. All manifests and dependency edges match the archived incumbent.

This intentionally tests a smaller huge-backed prefix. A smaller LibreOffice gain is acceptable if it removes the ineligible Clang cost. The architecture change is separate from repeated sampling of a fixed candidate.

Finish and retain the outlined 256-pair and 64-pair confirmations first. Then native affected tests/Clippy and a forced rebuild precede a fixed 24-round, eight-cell, three-arm discovery screen (incumbent, original 8-MiB seed, compact 2-MiB seed). Advance only if each LibreOffice mode has control/candidate point >1 and each Clang mode's ordinary 95% control/candidate upper bound >=1. Discovery is exploratory.

Independent 256-pair Clang reuse/fork safety and 64-pair LibreOffice fresh/fork confirmation both finish before the safety verdict. Require one-sided 99% lower control/candidate >0.995 and ordinary 95% upper >=1 (no established zero-margin slowdown). No sample extension or pooling. If safety passes, run the independent six-workload/four-mode/24-round control/Mold matrix. Adoption requires no joint established losses, a primary win at 1% practical margin under the same 50-comparison Holm reporting, x86 runtime isolation checks, and affected checks on current main. Full-suite geomean is not replaced by focused data. No GitHub CI is run.

The outlined design passed its stronger independent safety criterion. Therefore this conditional fallback is not built or measured; it remains an unused research plan. No source changes from this plan were applied.

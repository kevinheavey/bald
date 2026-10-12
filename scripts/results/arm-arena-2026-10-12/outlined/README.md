# Outlined startup-seed experiment

Status: predeclared, not built or measured yet. Production remains unchanged.

Startup seeding recovered LibreOffice gains with unchanged x86 machine code, but its fixed 256-pair Clang reuse/fork result still measures about 0.49% more time. The next hypothesis is to mark the rare huge reservation routine `cold` and `inline(never)`, reducing its influence on the common startup function's code generation. A 4-KiB base-page guard declines seeding on other Linux ARM page configurations. Block size, link eligibility, ownership and huge-page budget remain the same.

The first seeded candidate's fixed matrix and primary confirmation finish before this source is built or benchmarked. No compiler competes with benchmarks. All previous samples are retained and kept separate.

Discovery is fixed 24 rounds across all four LibreOffice release and Clang release modes, with three interleaved arms: archived 6ddb12cc6582335766f7e91fbc58d9231aa87e16 control, original seeded candidate, outlined candidate. Native affected tests/Clippy and a forced rebuild precede measurement. This is screening, without adoption claims.

If discovery supports the design, independent confirmation uses 256 balanced Clang reuse/fork pairs and 64 LibreOffice fresh/fork pairs against the pinned incumbent. The Clang gate is stronger than the previous 1% bound: one-sided 99% lower control/candidate must exceed 0.995, and its ordinary 95% control/candidate interval must have an upper bound at least 1 (no established zero-margin slowdown; established gains also pass). No extension to obtain a pass. Adoption additionally requires the independent six-workload/four-mode/24-round matrix against control and Mold, a primary confirmation win at 1% margin under joint Holm reporting (50 comparisons), no joint established losses, runtime isolation checks for x86, and affected checks on current main. Discovery and independent samples are never pooled. Focused runs do not replace the 84-case geomean.

No GitHub CI is invoked. All source changes remain private during qualification.

The private outlined source is 877 lines in `bald-input-storage`; `bald-arena-core` stays unchanged. Local affected tests (24) and Clippy pass. The exact candidate patch and source hashes are recorded before native building.

Before native building and discovery, the stage script fixes the screening rule: every LibreOffice mode has control/candidate point ratio >1, and each Clang mode's ordinary 95% control/candidate upper bound is >=1. The independent 256-pair safety and 64-pair primary runs both finish before evaluating the stronger safety gate; neither is omitted because of an unfavorable safety result. The six-workload matrix runs only after that gate passes. This screening decision is exploratory; primary and safety claims use independent samples.

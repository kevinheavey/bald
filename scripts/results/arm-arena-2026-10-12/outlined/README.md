# Outlined startup-seed experiment

Status: fixed qualification passed on the archived baseline; current-main validation pending. Production remains unchanged.

Startup seeding recovered LibreOffice gains with unchanged x86 machine code, but its fixed 256-pair Clang reuse/fork result still measures about 0.49% more time. The next hypothesis is to mark the rare huge reservation routine `cold` and `inline(never)`, reducing its influence on the common startup function's code generation. A 4-KiB base-page guard declines seeding on other Linux ARM page configurations. Block size, link eligibility, ownership and huge-page budget remain the same.

The first seeded candidate's fixed matrix and primary confirmation finish before this source is built or benchmarked. No compiler competes with benchmarks. All previous samples are retained and kept separate.

Discovery is fixed 24 rounds across all four LibreOffice release and Clang release modes, with three interleaved arms: archived 6ddb12cc6582335766f7e91fbc58d9231aa87e16 control, original seeded candidate, outlined candidate. Native affected tests/Clippy and a forced rebuild precede measurement. This is screening, without adoption claims.

If discovery supports the design, independent confirmation uses 256 balanced Clang reuse/fork pairs and 64 LibreOffice fresh/fork pairs against the pinned incumbent. The Clang gate is stronger than the previous 1% bound: one-sided 99% lower control/candidate must exceed 0.995, and its ordinary 95% control/candidate interval must have an upper bound at least 1 (no established zero-margin slowdown; established gains also pass). No extension to obtain a pass. Adoption additionally requires the independent six-workload/four-mode/24-round matrix against control and Mold, a primary confirmation win at 1% margin under joint Holm reporting (50 comparisons), no joint established losses, runtime isolation checks for x86, and affected checks on current main. Discovery and independent samples are never pooled. Focused runs do not replace the 84-case geomean.

No GitHub CI is invoked. All source changes remain private during qualification.

The private outlined source is 877 lines in `bald-input-storage`; `bald-arena-core` stays unchanged. Local affected tests (24) and Clippy pass. The exact candidate patch and source hashes are recorded before native building.

Before native building and discovery, the stage script fixes the screening rule: every LibreOffice mode has control/candidate point ratio >1, and each Clang mode's ordinary 95% control/candidate upper bound is >=1. The independent 256-pair safety and 64-pair primary runs both finish before evaluating the stronger safety gate; neither is omitted because of an unfavorable safety result. The six-workload matrix runs only after that gate passes. This screening decision is exploratory; primary and safety claims use independent samples.

Native affected tests pass (26), including aligned disjoint zeroed 16/32-worker huge seeds and declining other base-page geometry. Native affected Clippy passes. Forced rebuilding before discovery is byte-identical; both build logs are retained. All three source hashes match the pre-build patch.

The fixed three-arm discovery completed all eight cases, with clean validation and no A/A false verdict. It passed the predeclared advance rule. Independent confirmations completed without extensions: Clang candidate/control is 0.995975 [0.992689, 0.999271] (about 0.40% less time). Control/candidate is 1.004042 [1.000729, 1.007365]; one-sided 99% lower is 1.000105. It passes both the tighter >0.995 noninferiority bound and the zero-margin slowdown check, with a favorable point estimate. LibreOffice fresh/fork candidate/control is 0.952372 [0.939882, 0.965028], about 4.76% less time. These independent samples are separate from discovery. Wider independent qualification is now running; no production adoption yet.

The independent matrix completed all 24 cases and 1,728 timed samples. Joint reporting has 30 wins, zero established losses and 20 not established: 24 Mold wins, five matrix incumbent wins and the independent primary win. It has 72 structural validation records, 18 poisoned-reuse passes and clean A/A controls. Applications were not executed. The conditional compact-seed fallback was not built because this design passed its stronger gate. Current-main validation is separate and mandatory before adoption.

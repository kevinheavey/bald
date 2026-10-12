# Section validation metadata experiment

The candidate was rejected by the screening rule. It establishes no new lead over Wild and is absent from main. Source commit `8eaaed331e501291d01a7af6646dd415a914da30` remains on `perf/cloud-section-validation`; `candidate.patch` preserves the change.

The candidate computes section names, classes, GC facts and byte totals during the initial validation walk when no loaded cache exists. Loaded caches retain their deferred metadata path. It preserves section range checks, lazy metadata names, NOBITS handling, slim-LTO detection and saturating totals. A separate helper crate keeps the parser below the repository size limit.

## Fixed screen and decision

`plan.json.gz` predates measurement. The primary screen has 16 independent units, 16 rounds per assignment and three one-thread cases: 3,072 verified links. The broader screen has eight units, four rounds per assignment and 16 cases at one and four threads: 4,096 verified links. The audit checks all 7,168 observations, uniqueness, output verification, frozen hashes and zero quota-throttling deltas.

The predeclared continuation rule requires a primary point ratio of at least 1.02 and no broad simultaneous screen interval wholly below 0.97. None of the primary points reaches 1.02. No long qualification or reference-linker confirmation was run. Screening observations are not qualifying evidence and are not pooled with earlier experiments.

Ratios are baseline elapsed time divided by candidate elapsed time. These are simultaneous 95% intervals across the three primary contrasts:

| Case | Ratio | Interval |
| --- | ---: | --- |
| C++ debug with GC | 1.008136 | [0.968013, 1.049922] |
| Dense archive | 0.979223 | [0.922592, 1.039329] |
| 12,288 custom sections | 1.007377 | [0.963245, 1.053531] |

All primary and all 32 corpus cells are inconclusive under their simultaneous intervals. A nominal individual-cell result for the tiny relative-link case at four threads is not a qualified win. Inconclusive screens do not demonstrate parity or absence of regressions. The candidate is not retained.

Baseline source is `9e9d31ad1dcaa8c772ce6d50cb504e1ad0b9176e`; its ordinary release binaries were built from `bdfd3033c`, with identical production sources. Candidate and baseline binaries are exact default-profile bytes, with matching dynamic companions. `receipts.json.gz` records hashes. Each independent unit reverses source assignments to the same backing files, with balanced arm ordering, fixed two-CPU affinity, warm inputs, fresh processes and output paths, and `BALD_CACHE=0`. The exec clock runs from ready/go through parent exit; staging, verification and removal are outside timing. No rejected interference cohort occurred in this screen.

## Validation and next investigation

The candidate passes ten parser tests on Rust 1.99 and MSRV 1.98, 149 integration/cache tests, Clippy for changed crates, formatting, crate-size and wildcard checks. Its ordinary release pair passes 28 corpus smoke links and explicit declined-fat/selected-slim LTO checks. The primary remains static PIE and its companion dynamic PIE.

A separate baseline-only diagnostic runs 16 links for each of four cases (64 verified links) with `--stats`. The median resolve-labelled interval is 2.233 ms for the dense archive and 5.562 ms for the custom-section case. Those clocks close the preceding interval: selected archive-member materialization occurs after the extract boundary, and the resolve boundary follows symbol resolution plus overlapping pre-layout classification/merge work. These are aggregate intervals, not pure symbol-resolution measurements. Separate parse clocks measure a different preparation step. This diagnostic has no controlled speedup claim, excludes pre-main libc work and has no quota guard. The next useful profile should split or sample this larger region before another parser micro-optimization.

## Reproduction and storage

Source `/workspace/tooling/bald-env.sh`. Corpus and captures are under `/workspace/reference/bench`; helper `run.py` uses `/workspace/bench-cloud`. Decompress reports into a working campaign directory before rerunning `audit.py`. Frozen pairs are under `/tmp/bald-section-validation-final-20261012`; exact helpers and SHA256SUMS accompany the reports. Adapt paths consistently. The audit checks binary bytes before accepting reports. Generated crossover staging files were removed after completion to free disk space; they contain no unique source or evidence.

Six older rejected experiment binaries were compressed to `/tmp/bald-frozen-cold-storage-20261012` with decompressed SHA verification before removing their raw copies. `cold-storage.json.gz` records paths, hashes, modes and timestamps, and `restore-cold-snapshots.py` restores them. Ensure enough space before invoking it: it restores all six images. This storage change does not modify any measured ELF bytes. Current experiment frozen images remain available uncompressed.

The CPU-sampling follow-up verifies 256 baseline links per case (512 total). Software `cpu-clock:u` sampling at 997 Hz reports zero lost samples: 929 Bald samples for dense archive and roughly 2,500 for the section-heavy case. These profiles are diagnostic only; percentages are sampled CPU shares, not elapsed-time savings. Dense archive attributes 8.93% to full object parsing and 7.00% to static-PIE relocation. The section-heavy case attributes 7.36% to the output-section map, 6.80% to output-name/rank hashing, 5.40% to `linker_made` and 4.84% to chunk insertion. The percentages are approximate and do not establish achievable speedups.

`bald_layout_bin_script::linker_made` separately scans all output sections for each built-in name. That repeated traversal is a concrete next experiment: detect large output-section sets from actual workload structure and reduce repeated lookups while preserving first-match order and backend metadata behavior. Name interning and chunk capacity are additional profile targets. Any candidate must still pass controls, corpus checks and independent reference confirmation before promotion; no threshold changes follow from these samples.

## Final main integration

Remote AArch64 fixes through `30bb37cb4` were preserved. This revision passed 156 selected integration/cache tests, affected-crate Clippy, formatting, size and wildcard checks. Its ordinary release pair built in 11m37s, then passed all 28 corpus smoke links and explicit declined-fat/selected-slim LTO checks. `main-smoke.json.gz` records the exact release hashes and built source revision.

Main subsequently advanced to `c8d2c69b1`, adding an s390x displacement fix and ARM experiment records. Those commits were preserved by fast-forward. The two s390x regression tests, affected-crate Clippy, formatting, size and wildcard checks pass. The environment's release pair is the validated `30bb37cb4` pair, not a build of the later s390x source. Frozen performance reports measure only their stated baseline/candidate revisions; they make no current-main or new Wild performance claim. Rebuild with `cargo build --release --locked -p bald --bins -j2` before benchmarking a later main revision. No production optimization from this rejected experiment was merged.

# One-worker producer experiment: rejected — 2026-10-12

Baseline: `7294689f5a87910166a19fd7d6af424bba98d7ef`. Candidate: `3e81a73a4b12de209c1503bfeb6fca280ce8ead7`, pushed on `perf/cloud-serial-collector`. **The code experiment is not merged into main.** It directly collected a Rayon's indexed producer into a sequential iterator only inside an installed one-worker pool; calls outside a pool and multiworker calls retained the existing collector. Both routes retained full evaluation and first-error selection in input order. `rejected-source.patch` preserves the complete source and tests.

## Decision and the confirmed existing lead

The producer shortcut produced **no demonstrated improvement**, so it is rejected. The focused dense-archive test's prior/candidate ratio was 0.990120 (nominal 95% CI 0.974341–1.006154): point estimate about 1% slower. The independently prepared comparison corroborated the absence of a useful gain: prior/candidate ratio **0.988437**, simultaneous interval **[0.973773, 1.003323]**. This is not a confirmed regression or parity claim; it does not support retaining a speed optimization.

The independent-copy run **did qualify the existing Bald baseline's previously inconclusive dense-archive / one-thread lead over Wild**. Wild/prior Bald ratio **1.086918**, simultaneous CI **[1.065579, 1.108685]**: **8.0% less elapsed time** at the point estimate. The independently copied baseline control ratio is 1.001351, interval [0.984893, 1.018083]; its uncertainty bound is 1.018083. Dividing the reference lower bound by that bound yields 1.046652, leaving a conservative **4.5% time-saving lower bound**, above the 1% win margin.

The archived candidate also nominally/qualifiably beats Wild in that same reference test, but there is no incremental gain over existing Bald. Do not attribute the existing win to the rejected patch, call the new point estimate a larger lead than earlier campaigns, or pool the different source revisions and cadences. This focused confirmation uses four prespecified simultaneous contrasts after the target was selected from the earlier, separate corpus study; its narrower inference is not a retrospective rewrite of that earlier 112-contrast result.

## Controls and regression checks

The fixed plan required both identical-code control intervals to fit [0.99, 1.01]. Dense archive passed: ratio 1.000252, interval [0.993567, 1.006983]. Tiny link missed: ratio 1.006406, interval [0.999190, 1.013675]. The combined gate therefore failed; it was **not retried for statistical significance**. Source-only results remain diagnostics, and the failed gate independently blocks promotion under the recorded plan.

The eight-unit broad screen had one nominal C++ debug / four-thread loss (ratio 0.931511, interval [0.887373, 0.977844]); the fixed larger corpus run did not corroborate it. All 32 larger-corpus cells were inconclusive. This is not a claim that every case is within +/-1%, and no nominal isolated cell is an accepted gain.

The independent preparation inference uses 48 cluster means, four simultaneous Student-t/Bonferroni contrasts at family alpha .05, and the same-code-control uncertainty adjustment. It qualifies only supported positive lower bounds over 1.01; negative upper bounds must be below .99. Repeated links within a preparation are not treated as independent cluster observations. No fast-copy selection, outlier trimming, count extension or pooling.

## Validation and environment handling

**75,776 links in complete cohorts were verified**, with every recorded compiler/quiet-host check passing and zero guarded cgroup throttle deltas. All six frozen executable receipts were rechecked afterward. All 4,003 recorded corpus/runtime inputs still matched their hashes. Correctness: 12 storage tests on Rust 1.99, the same 12 on minimum Rust 1.98, 100 integration tests across ELF, PE and Mach-O/malformed inputs, plus a fresh-process 257-item comparison checking that outside-pool worker context matches the original collector. Storage/root Clippy, formatting, crate-size and wildcard checks passed. The two new unit tests cover owned values, zip/enumerate/chain/reverse/length hints, full evaluation after errors and first-input-error choice at one/four workers. No unsafe code or PIE/ASLR change was introduced by the experiment.

Two build attempts ran out of RAM-filesystem space before timing. Their logs are retained. Only named completed diagnostic/build caches were removed, after confirming the compact corpus did not refer to the removed debug path. Integration builds then used no debug symbols and no incremental cache; **both timed release builds retained the same default release settings**, Rust 1.99, locked dependencies, ordinary two-bin build and configured LLVM SDK. The release baseline was fully built and frozen before any source edit.

The initial calibration attempt stopped at unit 31 / epoch 0 after **10 throttle events** and about 0.925 seconds of cgroup throttle time; its 8,064 already-verified links are preserved but **excluded from all inference**. No active compiler/build remained on inspection; the brief CPU spike was not isolated. The invalid control was restarted from zero with the same sources, seeds, counts and affinity. Shell progress polling was removed as avoidable co-tenant work; stdout was streamed through the existing session. This restart was for an invalid interference cohort, not a failed statistical gate. The completed restarted cohort's failed gate was retained without another retry.

The rejected candidate is kept only as a frozen experiment/branch. The workspace is switched back to main and its ordinary release pair is refreshed before completion. The later main build is a functional environment refresh, **not a performance qualification of later source changes**. Its final source/artifact receipt and smoke results are recorded separately when complete.

## Protocol and evidence

Warm inputs; fresh process and output; `BALD_CACHE=0`; `--no-fork`; explicit one/four-thread choices; two allowed CPUs; outputs on workspace overlayfs. Timed executables are exact ordinary copies on common tmpfs with original names. Crossover units average both source-to-inode assignments, with writes/hashes outside timing. Independent preparations are balanced in complete cycles, in batches of three; 48 preparations, four blocks, 24 rounds, four arms (prior, candidate, independently copied prior control, pinned Wild). The ready/go clock includes exec/startup through parent exit, followed by descendant drain and output verification outside timing.

These are grouped runs on this cloud host, not default-thread, cache-enabled, idle-cadence or cross-host claims. The narrower reference confirmation does not establish every corpus cell as a win.

`plan.json`, `decision.json`, `receipts.json`, `audit.json`, scripts and complete raw JSON (losslessly compressed when large) preserve the protocols and decisions. `manifest.json` records original and archive hashes/lengths; `helpers/` contains the measured common harness. Reproduction requires restoring the pinned builds and compact corpus, adapting all paths together, and decompressing raw JSON into a separate execution root. `campaign.sh` includes snapshot preparation; the restarted script omits that already-completed step. Do not mix the invalid attempt with the completed campaign or substitute a different main head.

The next profiling target remains full archive-member parsing: simply replacing Rayon's collector did not deliver the expected gain. Investigate reuse of already prepared parser metadata and aligned symbol tables before changing additional scheduling paths. This report does not claim that follow-up is implemented or measured.

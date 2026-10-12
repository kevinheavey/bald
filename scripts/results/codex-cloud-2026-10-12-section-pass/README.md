# Section metadata pass experiment

The fused section-name/classification pass was rejected under the predeclared
promotion rule. It does not establish a larger qualified lead over Wild.
The compiler guard fix and two portable cache-test fixtures were retained.

## Source and behavior

Frozen baseline: `e81b4ef97d0a5c8dbd563512e7df2ea2338d1657`; its ordinary
release pair was built from `46880df18` with identical production sources.
Frozen candidate production source: `a9b232cec`, preserved on
`perf/cloud-section-pass`. The campaign checkout `f543a0fed` adds only the
compiler-guard fix; its production sources are identical to the candidate build.
`receipts.json.gz` records full revisions and exact frozen binary hashes.

The full parser originally computed section-name lengths, then separately
walked section headers to compute classes, GC name facts and byte totals.
The candidate combined those two passes while retaining cached lengths,
validation, lazy metadata names, GC behavior and saturating byte accounting.
A focused fixture covers those fields, including an allocated metadata section
whose name is lazy. Existing alignment and slim-LTO checks remain intact.
The candidate stays on the experiment branch and is absent from main.

## Fixed plan and results

`plan.json.gz` was written before measurement. Completed cohorts contain
**81,920 verified links**, all with zero quota-throttling deltas:

| Cohort | Units | Rounds per assignment | Cases / threads | Links |
| --- | ---: | ---: | --- | ---: |
| Same-source control | 128 | 32 | 2 primary cases / 1 | 32,768 |
| Focused source comparison | 128 | 32 | 2 primary cases / 1 | 32,768 |
| Corpus screen | 16 | 8 | 16 cases / 1 and 4 | 16,384 |

Ratios are baseline elapsed time divided by candidate elapsed time; values above
one favor the candidate. Each primary family uses simultaneous 95% intervals
(two contrasts, Bonferroni adjustment). The practical gain criterion is a lower
bound above 1.01. Both control intervals must lie inside [0.99, 1.01].

| Case | Control ratio / interval | Source ratio / interval |
| --- | --- | --- |
| Dense archive, one thread | 1.001624 [0.993708, 1.009603] | 0.998673 [0.991318, 1.006082] |
| 12,288 custom sections, one thread | 0.999885 [0.993228, 1.006587] | 1.009757 [1.003179, 1.016378] |

The controls pass. Dense archive linking is practically unchanged. The
section-heavy case's point estimate is about 0.97% less elapsed time; its interval
supports a smaller directional benefit but does not establish the required
minimum 1% gain. The predeclared independent-copy/reference confirmation trigger
therefore fails; no artifact confirmations ran. There is no new reference-linker
measurement or qualified Wild lead from this experiment.

All 32 broader corpus cells are inconclusive under simultaneous family intervals.
There is no qualified screen loss; this does not establish broad parity.
`audit.py` checks exact counts, unique observations, verification, quota guards,
frozen hashes, simultaneous intervals, confirmation triggers and retention.
The resulting retention decision is false.

The experiment uses exact ordinary build bytes with matching companions,
balanced arm orders, reversed source assignments to the same backing files in
every unit, fresh processes/output paths, warm inputs, `BALD_CACHE=0`, two-CPU
affinity and the shared ready/go exec clock through parent exit. Verification,
staging and output removal occur outside timing. Intervals cluster by independent
unit, rather than treating every link as an independent preparation.

## Excluded interference cohorts

A preliminary control stopped at unit 94, epoch 0 after one quota event lasting
4,883 microseconds. Its 24,192 observations are excluded and preserved in
`invalid-calibration-quota.json.gz`. No persistent compiler or CPU load remained;
the quiet-host check reported zero busy CPUs. The full control restarted with
unchanged binaries, counts, seeds, affinity and thresholds and completed.

The first corpus screen stopped at unit 12, epoch 1 after two quota events totaling
3,504 microseconds. Its 13,312 observations are excluded and preserved in
`invalid-corpus-quota.json.gz`. No persistent load remained, and placement code
was checked to narrow the inherited affinity. Only the invalid screen restarted
with unchanged settings. Completed controls and focused comparisons were not
repeated. No completed statistical cohort was retried, pooled, trimmed or used
to relax a threshold. The transient co-tenant causing the quota events was not
identified; the reports do not claim stronger isolation than the guards provide.

## Retained fixes and validation

`f543a0fed` (main equivalent `81ef7aaf6`) fixes a false positive in the compiler
interference guard: unreaped zombies and dead compiler children cannot execute
work, while running, sleeping or stopped compilers remain disallowed. Two tests
exercise seven process states. Two real rustc zombies exposed this before
measurement; no accepted sample bypasses an active-compiler check.

`9ffb9d865` (main equivalent `bdfd3033c`) makes two existing cache tests portable:

- GCC 14 emits 11-byte then 12-byte functions for the original shared-library
  edit fixture. Their slot requirements are 64 then 66 bytes, which cross the
  64/96 boundary, so the observed full-link fallback is correct. The test assumed
  both bodies occupied the 96-byte slot. Fixed assembly now guarantees 22- and
  23-byte bodies and still checks actual patching, symbol sizes, strip modes,
  large symbol tables and byte identity against a cold link.
- The hard-link/mode test assumed 0700 was an unusual output mode. With umask 077
  it is normal. The test now toggles a permission bit from the actual normal mode
  and verifies that a full link restores that normal mode.

Original failures, baseline reproductions, GCC disassembly and repaired-test
logs are retained. The compiler-bound failure reproduced on the frozen baseline;
the mode test passed on both versions under umask 022 before its fixture repair.
Candidate parser tests (six) passed on Rust 1.99 and 1.98; Clippy and repository
checks passed. The candidate release pair passed all 28 corpus smoke links and
explicit declined-fat/selected-slim LTO checks.

Main advanced during the campaign. Archive-provenance, script indexing and ARM
policy commits through `665d145b4` were preserved. Main `bdfd3033c` contains the
guard and portable-test fixes and excludes the parser experiment. Its five parser
tests and all 149 integration/cache tests pass under this host's normal compiler
and umask, as do root Clippy, formatting, crate-size (619 crates), wildcard and
guard checks. The frozen performance cohorts do not measure those remote changes
or claim current-main performance.

Main’s ordinary release pair built successfully from `bdfd3033c`. All 28 corpus
smoke links passed at one and four threads; the primary remains static PIE and
the companion dynamic PIE. The fresh main pair also links and runs declined fat
LTO and rejects the selected slim member. These final release checks carry no
performance claim. Raw reports/logs are gzip-compressed with exact helper scripts,
binary receipts, the fixed plan and `SHA256SUMS`. Reproduction uses
`source /workspace/tooling/bald-env.sh`, the corpus under
`/workspace/reference/bench`, and frozen pairs under
`/tmp/bald-section-pass-final-20261012`; adapt local paths and decompress the
reports into the working campaign directory before running `audit.py`.

# Overflow output-name ordinal experiment

The experimental build establishes a qualified gain for **12,288 custom sections at one thread**, but is **not merged into main**. Broader regression validation is blocked by three quota-invalid corpus attempts. No absence of regressions, overall Wild lead, or current-main speedup is claimed.

## Change and source

Baseline source/build: `30bb37cb4db5fe6779b3c82a4dc5c4bd2028e03f`.
Candidate: `246ad4743fc1e11ba24964a3fb858f0c7e071b11`, preserved on `perf/cloud-name-ordinals`. `candidate.patch` contains the implementation and focused fixture.

Classification previously retained only the first 251 distinct output-name/rank IDs in the compact active stream. Packing recomputed later names and hashed them again. The candidate retains the original stream, records full overflow IDs in a side table, and uses a direct chunk-index table for files with more than 251 distinct name/rank pairs. It consumes overflow IDs before GC-discard skips so holes cannot shift the remaining IDs. Geometry/arithmetic moves into a small inline helper crate to satisfy the 1,000-line limit. The final arena copy uses the existing allocation batch, including for empty side tables.

The first source revision `0a7b07260` was superseded before timing to remove an extra arena acquisition on the ordinary path. Its release build was interrupted; that revision contributes no performance observations. The final ordinary pair builds successfully in 8m49s. Counts, cases and thresholds were unchanged. The final plan was committed and pushed in `80d8852e2` before measurement, following the initial predeclaration `c70116d5f`. Full source revisions and exact binary hashes are in the receipts.

## Completed evidence

Accepted cohorts contain **58,368 verified links**:

| Cohort | Independent units | Rounds | Cases / threads | Links |
| --- | ---: | ---: | --- | ---: |
| Primary screen | 16 | 16 per assignment | 3 primary cases / 1 | 3,072 |
| Initial corpus screen | 8 | 4 per assignment | 16 cases / 1 and 4 | 4,096 |
| Same-source control | 128 | 32 per assignment | Custom sections / 1 | 16,384 |
| Focused source comparison | 128 | 32 per assignment | Custom sections / 1 | 16,384 |
| Independent-copy confirmation | 48 preparations | 4 blocks × 24 | Baseline, candidate, control, Wild / 1 | 18,432 |

Every accepted cohort completes with zero quota-throttling deltas and all outputs verified. The completed cohorts are not repeated, pooled, trimmed or replaced. Screens trigger qualification only when the fixed primary point ratio reaches 1.02 and the broad screen has no simultaneous upper bound below 0.97. Only the custom-section case triggers. Screen estimates never qualify a win.

Ratios are baseline elapsed time divided by candidate elapsed time. Simultaneous 95% intervals account for the three predeclared primary contrasts:

| Case / comparison | Ratio | Interval |
| --- | ---: | --- |
| Custom-section same-source control | 0.999838 | [0.992645, 1.007083] |
| Custom-section focused source comparison | 1.095797 | [1.087821, 1.103832] |

The control lies inside [0.99, 1.01], and the source lower bound exceeds the fixed 1.01 practical-gain criterion. Primary discovery points for dense archive and C++ debug/GC favor the baseline, with inconclusive intervals. Those signals remain unresolved; the wider screen is required before promotion.

## Independent copies and Wild

All 48 predeclared preparations run, with balanced preparation/execution orders and independent ordinary copies of the primary images. Matching dynamic companions are retained. No fast copy is selected. Intervals cluster by preparation and use simultaneous family adjustment across 12 predeclared contrasts. The worst same-source control interval supplies the bias bound, 1.015506.

| Comparison | Ratio | Simultaneous interval | Bias-corrected lower |
| --- | ---: | --- | ---: |
| Baseline / candidate | 1.081840 | [1.069085, 1.094747] | 1.052760 |
| Same-source control / baseline | 1.001679 | [0.988041, 1.015506] | — |
| Wild / candidate | 2.103458 | [2.068661, 2.138840] | 2.037074 |
| Wild / baseline | 1.944334 | [1.912783, 1.976405] | 1.883576 |

The candidate uses approximately **7.6% less elapsed time than baseline**, with a conservative minimum improvement of **5.0%** after the control correction. Against pinned Wild, it uses about **52.5% less elapsed time**, with a conservative lower bound of **50.9%**. The baseline point already uses about 48.6% less elapsed time than Wild on this case; the experiment increases that lead. These figures apply only to this workload and one-thread setup.

The reference confirmation runs after two corpus failures because its predeclared trigger depends only on completed control/focused results. This completes the unaffected one-thread evidence. The stage's counts, contrasts, methods and thresholds are unchanged. It is not a substitute for corpus safety validation.

## Excluded corpus attempts and blocked promotion

The larger corpus plan is 16 independent units, eight rounds per assignment, 16 cases at one and four threads (16,384 links). All three attempts fail the unchanged quota guard:

| Attempt | Observations excluded | Quota events in failing epoch | Throttled time |
| --- | ---: | ---: | ---: |
| First | 4,608 | 1 | 10.115 ms |
| Second | 1,536 | 2 | 56.670 ms |
| Third | 16,384 | 8 | 673.808 ms |

All **22,528 observations** from these attempts are excluded and preserved. The third produces the full planned observation count, but its final epoch fails the quota guard; its data are not reclassified as a completed cohort, and earlier epochs are not salvaged. Each restart changes only the invalid cohort, with the same binaries, counts, flags, affinity, orders and guard thresholds. The accepted control, focused and independent-copy cohorts remain intact.

Host checks find no active compiler and little or no busy CPU after failures. No active leftover linker process or OOM event is found. A separate diagnostic samples both frozen linkers' worker masks as CPUs 0–1, including a four-thread ripgrep-debug invocation. This verifies the observed affinity, not stronger host isolation. The quota-event cause is unidentified. The primary/reference result remains valid, but a complete corpus regression check cannot be claimed.

`partial-audit.py` verifies exact completed-cohort counts, uniqueness, frozen hashes, verification, zero quota deltas and the independent confirmation trigger. It separately checks the three excluded datasets and reports the corpus loss status as unknown, retention false and source code unmerged. The original full `audit.py` remains intact and cannot pass without a completed valid corpus cohort. No threshold is relaxed to promote this candidate.

## Functional validation

The final candidate passes 157 selected integration/cache tests, including a new two-object fixture with 9,000 distinct names per object, reversed per-file section order, GC holes among overflow IDs, execution checks, section size/alignment checks and byte identity at one/four threads. Changed-crate Clippy, MSRV 1.98 crate tests, formatting, wildcard and size checks pass (620 first-party crates). Two existing classification unit tests execute on MSRV; the new helper has no unit tests of its own and is exercised by integration tests.

Its ordinary release pair passes 28 corpus smoke links and declined-fat/selected-slim LTO checks. A separate 56-link comparison finds all 28 corpus output pairs byte identical to baseline. A script fixture with 300 repeated output descriptions and distinct contribution ranks plus 8,192 filler sections verifies eight more links, all byte identical to baseline at one/four threads with and without GC. The primary stays static PIE, and the companion dynamic PIE.

Additional script validation is not fully passing: the other script suite completes with 50 passes and its two known baseline failures. A broader semantics invocation times out after 120 seconds with one previously exhaustive test excluded; that run is incomplete, and no passing-test count is claimed. A separate targeted run reproduces all 12 known semantics failure names on the candidate. The baseline reproductions from the earlier lookup experiment remain available. These differential failures are not turned into passes, and this experiment does not diagnose or fix their root causes.

## Main, storage and reproduction

Later main changes through `d0dafcf96` are preserved. The implementation remains on its experiment branch. The environment's release pair is restored byte-for-byte to the validated baseline built from `30bb37cb4`, with hashes in `restored-release.json.gz`. It is not a build of later main; rebuild before timing another source revision. This evidence adds no production optimization to main.

Source `/workspace/tooling/bald-env.sh`. Corpus and captures remain under `/workspace/reference/bench`; runner helpers use `/workspace/bench-cloud`. Current frozen pairs are under `/tmp/bald-name-ordinals-final-20261012`. The baseline snapshot is hard-linked to the prior frozen baseline, while timed backing files and independent artifact copies are separate ordinary copies. Adapt paths consistently, decompress reports into a working campaign directory, and run the partial audit for completed evidence. Current frozen images remain uncompressed and hash-checked.

The prior rejected lookup pair is compressed with decompressed SHA verification before raw removal; `cold-storage.json.gz` records paths, hashes, modes and timestamps. Superseded generated debug executables are reclaimed while retaining profile binaries and all live executable inodes; the cache-reclamation manifest identifies these generated files. No dependency library or frozen benchmark image is deleted. Generated crossover and artifact backing copies are removed only after their raw observations and receipts are saved. Exact helpers, source patch, receipts and SHA256SUMS accompany the report.

The refreshed main passes the available LoongArch, canonical PC-relative import and s390x displacement test targets, plus formatting, size and wildcard checks; exact runner counts are retained in `main-affected-tests.log.gz`. These are functional checks and do not extend the frozen performance claim to current main.

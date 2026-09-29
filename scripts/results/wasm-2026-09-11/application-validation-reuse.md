# Validation executor reuse: gains confirmed, regression gate inconclusive

Measured 2026-09-12. The benchmark simplification is already shipped in
`01aaf0d5`. This separate linker candidate removes redundant worker creation
and unnecessary CLI alias scans. Correctness checks pass and the fixed
confirmation supports two application gains, but does not establish the 0.5%
regression budget. The candidate is preserved as a patch, not shipped.
Production sources are restored to `01aaf0d5`.

## Candidate

- Pass an existing two-worker archive pool from linking to output validation.
  Wider pools are dropped before validation; validation remains bounded to two
  lanes and respects serial eligibility and worker overrides.
- Above the existing 128 KiB body-size boundary, reuse that pool if present.
  Otherwise use the caller plus one scoped helper, with serial fallback when
  helper creation fails. Small eligible jobs retain the existing scoped route.
  The existing code-size-dependent validator loop forms remain unchanged.
- Skip the single-dash GNU alias table for ordinary paths, canonical double-dash
  options and short flags. Skip attached-short-option matching when it cannot
  apply. Explicit aliases still take precedence.

No new section probe, operator decoder, adaptive scheduler, tuned cutoff or
benchmark orchestration is introduced. In particular, the previously rejected
serial-shape probe and custom validator loops remain rejected. Full output
validation, feature flags, first-error ordering and atomic publication remain.

## Evidence

Baseline is `f42a0649`, identical in Wasm production sources to the starting
`01aaf0d5`, SHA-256
`e29992eee9bff826d13dbca396ea869e79d77a64a738497db8455699dfdf27b5`.
Candidate SHA-256:
`3cd081f95d18de0efecf889d1485d2eea7993fa3218485b0228e30a10b7d5cce`.

The [complete ten-workload screen](application-validation-reuse-screen.json.gz)
uses the existing captured inputs and Rust runner: eight independent-copy
blocks, two arms, three warmups and four timed rounds, CPUs 24/25 and two
environment-selected workers, with explicit one-thread control overrides.
All 1,120 linked outputs matched their reference hashes; each arm/workload's
reference passed the Node 24 compilation check. The run took 12.8 seconds.
Builds, correctness tests and profiling did not overlap this measurement.

| Workload | Candidate versus previous |
| --- | ---: |
| Final Lua32 | -1.635% |
| Final zlib64 | +0.290% |
| Direct JSON32 | -1.129% |
| Direct Lua32 | -0.290% |
| Tiny / 1 thread | +0.789% |
| Above cutoff / 2 threads | +0.100% |
| Balanced / 2 threads | +0.869% |
| Single / 1 thread | +0.094% |
| Single / 2 threads | +0.034% |
| Dominant / 2 threads | -0.216% |

These are descriptive point estimates, not confidence bounds. An earlier
three-workload CLI screen measured tiny at -0.169%, demonstrating why its
sign must not be interpreted as a settled result. Final Lua's improvement
persisted across targeted screens; that does not certify the controls.

Separate syscall traces on the pool-reuse prototype reduced direct JSON's
worker-creation calls from four to two. Separate five-sample user instruction
counts on the final candidate reduced the tiny command from 848,241 to 843,631
(about 0.54%, including the same taskset launcher; 100% counter coverage).
Cycle measurements were noisy and do not establish a cycle improvement.
The prior single/dominant-body instruction difference is not claimed solved.

## Correctness

- All 30 Rust unit tests pass. The validator oracle covers serial overrides,
  small and large bodies, exact/above 128 KiB, supplied and absent pools,
  SIMD, structural errors and the first body error in either range.
- Formatting and Clippy pass (with the existing items-after-test-module lint
  allowance).
- Runtime integration: 164 tests, 155 passed, nine existing LLVM-dependent
  skips, using Node 20. Existing tests exercise GNU aliases, attached short
  options, library aliases and option precedence.
- Malformed input comparison: 2,694 cases, zero failures, against wasm-ld-18.
- Injected pthread_create failure: balanced and uneven fixtures preserve exact
  output for one- and two-thread requests; only the two-thread requests attempt
  helper creation. Comparison uses the same output path because the Wasm name
  section contains its basename.

## Fixed confirmation and disposition

The [complete confirmation](application-validation-reuse-confirmation.json.gz)
ran exactly 32 blocks, four arms, ten workloads, three warmups and eight timed
rounds: 14,080 links in 137.5 seconds. It compared the unchanged candidate with
both the previous binary and original `4e6312fc`, plus an independently copied
previous binary for A/A equivalence. The original 95% family confidence and
0.5% slowdown budget were retained. All outputs, reference compilation checks
and fingerprints passed. No builds, tests or profiling overlapped timing.

The table reports candidate/previous percent changes with the gate's adjusted
bounds. Negative means faster. The original-baseline column is a point estimate;
the full original-baseline bounds and all raw samples are in the report.

| Workload | Versus previous (bounds) | Versus original | A/A gate |
| --- | ---: | ---: | --- |
| Final Lua32 | -1.563 [-1.725, -1.299] | -11.260 | Pass |
| Final zlib64 | +0.060 [-0.123, +0.399] | -5.648 | Pass |
| Direct JSON32 | -0.801 [-1.346, -0.308] | -3.254 | Pass |
| Direct Lua32 | -0.000 [-0.145, +0.240] | -4.791 | Pass |
| Tiny / 1 thread | -0.065 [-0.486, +0.651] | +0.579 | Inconclusive |
| Above cutoff / 2 threads | +0.095 [-0.410, +0.906] | +0.429 | Inconclusive |
| Balanced / 2 threads | +0.161 [-0.420, +0.767] | -1.200 | Inconclusive |
| Single / 1 thread | +0.017 [-0.469, +0.563] | +0.763 | Inconclusive |
| Single / 2 threads | +0.092 [-0.657, +0.585] | +0.807 | Inconclusive |
| Dominant / 2 threads | -0.201 [-0.583, +0.634] | +0.586 | Inconclusive |

All four application comparisons pass against both baselines, with passing
A/A controls; the Lua final-link and JSON direct-link gains are supported.
All six synthetic candidate/previous upper bounds exceed 0.5%, and all six
synthetic A/A controls fail to establish equivalence within that budget. Five
synthetic comparisons also fail against the original baseline. This is an
inconclusive regression gate, not evidence of six proven regressions. In
particular, the screen's tiny/balanced slowdowns were not confirmed.

The sample count was not extended, no replacement confirmation was run, and
the budget was not relaxed. The production candidate is **not shipped** under
the existing acceptance rule. The [candidate patch](application-validation-reuse-candidate.patch)
applies to `01aaf0d5` and preserves its tests and implementation for future
work. The candidate executable remains in scratch as `confirmed-candidate`.
This closes the experiment, not the outstanding cumulative synthetic budget.
The restored production build matches the previous binary's SHA-256 exactly
and passes its 29 unit tests. The preserved patch passes `git apply --check`.

Routine bounded testing and confirmation runs do not require another user
approval checkpoint. Iteration still uses short screens; longer runs are
batched, fixed-count decisions, not repeated attempts to obtain a pass.

Scratch binaries, counters and traces: `/tmp/bald-final-finish.WRbn9D`.
Existing full confirmation plan:
`/tmp/bald-validation-finish.QbfdHX/acceptance-plan.json`.

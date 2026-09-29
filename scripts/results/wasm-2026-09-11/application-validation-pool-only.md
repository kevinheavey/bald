# Isolated archive-pool reuse

Follow-up to the [bundled candidate](application-validation-reuse.md), measured
2026-09-12. This candidate changes only the lifetime and handoff of an existing
two-worker archive pool. CLI parsing, body-loop forms, eligibility thresholds,
and scheduling when no reusable pool exists remain at production behavior.
Wider archive pools are not reused. This is a different binary from the bundled
candidate, not another attempt to pass its inconclusive confirmation.

Starting production sources: `0b916e57`, identical to `f42a0649` in this backend.
Previous binary SHA-256:
`e29992eee9bff826d13dbca396ea869e79d77a64a738497db8455699dfdf27b5`.
Candidate SHA-256:
`97e0655431b32a4292726a485e42e560a3c197d32ecc6c729214c11cfedf4f4c`.

## Mechanism and correctness

Direct JSON syscall traces demonstrate the intended reduction. Output bytes
match before/after at each explicit worker override.

| Requested workers | Previous thread creations | Candidate thread creations |
| --- | ---: | ---: |
| 1 | 1 | 1 |
| 2 | 4 | 2 |
| 4 | 6 | 6 |

Separate five-sample hardware counts (`instructions:u`, CPUs 24/25, including
the same taskset launcher) are essentially unchanged: JSON 297,415,958 to
297,414,756; tiny 849,833 to 849,807; single-body 5,798,710 to 5,798,605. Counter
coverage is 100%. These counts are diagnostic, not latency acceptance.

All 29 unit tests and Clippy pass. The validation oracle exercises both supplied
and absent two-worker pools, serial overrides, exact/above 128 KiB, structural
errors and first-body-error ordering in both ranges. Runtime integration passes
155 tests with nine existing LLVM-dependent skips. All 2,694 malformed-input
comparisons pass against wasm-ld-18. Injected thread-creation failures preserve
exact output on balanced and uneven fixtures with one/two requested workers.

## Screening

The seven-workload, eight-block [screen](application-validation-pool-only-screen.json.gz)
uses two arms and independent executable copies; all 784 outputs pass reference
hash checks. Point estimates versus production: direct JSON -2.588%, direct Lua
-0.506%, final Lua -0.244%, final zlib -0.041%, balanced -0.163%, single-body
+0.619%, tiny +0.552%. These are descriptive, not acceptance bounds.

## Fixed confirmation

The candidate was frozen for one 32-block confirmation using the unchanged
ten-workload, four-arm plan, including `4e6312fc`, previous-commit comparisons,
and identical-binary A/A controls. The original 95% family confidence and 0.5%
budget are unchanged. Builds, tests and profiling do not overlap timing.
The [complete report](application-validation-pool-only-confirmation.json.gz)
contains 14,080 links in 138.4 seconds. All output hashes, reference compilation
checks and fingerprints passed. No sample extension or replacement run was made.

Candidate/previous changes and adjusted bounds are percentages; negative means
faster. A/A tests the unchanged previous binary against an independent copy.

| Workload | Change (bounds) | A/A gate |
| --- | ---: | --- |
| Direct JSON32 | -0.724 [-1.455, -0.334] | Inconclusive |
| Direct Lua32 | -0.419 [-0.670, -0.304] | Pass |
| Final Lua32 | -0.147 [-0.427, +0.086] | Pass |
| Final zlib64 | +0.054 [-0.276, +0.504] | Pass |
| Tiny / 1 thread | -0.172 [-0.471, +0.460] | Inconclusive |
| Above cutoff / 2 threads | +0.125 [-0.458, +0.670] | Inconclusive |
| Balanced / 2 threads | +0.351 [-0.444, +1.147] | Inconclusive |
| Single / 1 thread | -0.043 [-0.849, +0.584] | Inconclusive |
| Single / 2 threads | +0.179 [-0.405, +0.785] | Inconclusive |
| Dominant / 2 threads | +0.033 [-0.487, +0.763] | Pass |

Pool reuse supports a modest direct-Lua gain, with a passing A/A control. JSON
also measures faster but its A/A lower bound is -0.594%, outside the allowed
equivalence band; do not present that row as a fully passing acceptance result.
Final Lua does not retain the bundled candidate's 1.56% gain. That is consistent
with the separate helper-scheduling change being responsible, but does not
constitute a direct statistical comparison of the two candidates.

The overall gate is **inconclusive**, not passing. Six A/A controls are outside
the equivalence band. Six candidate/previous upper bounds exceed 0.5%, including
zlib at 0.504%; that narrow miss is not rounded into a pass. Five synthetic
comparisons also fail the cumulative budget against `4e6312fc`. None of the
candidate/previous intervals demonstrates an over-budget regression.

## Disposition

The isolated implementation and its tests are preserved on the experimental
branch `experiment/wasm-pool-reuse`, commit `8ef1f14a`; they are not merged into
production. Main keeps the existing validator and CLI unchanged. Its rebuilt
binary matches the previous SHA-256 exactly and its 29 unit tests pass.
This result identifies the
thread-creation saving and modest direct-link benefit, but does not close the
regression budget or justify more iterations on this same candidate.

Scratch files: `/tmp/bald-pool-only.XTnyM2`.

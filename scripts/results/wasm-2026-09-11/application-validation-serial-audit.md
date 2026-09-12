# Serial validation and confidence-bound performance audit

This follow-up investigates the remaining startup/serial-path and operator-loop
costs after `6da404aa`, and adds Wasm output checks to the project's existing
confidence-bound replica gate. It does not assume the earlier sub-percent
measurements establish neutrality.

## Reused performance gate

Commit `cbf19a10` adds optional, fingerprinted `check_command` support to
`bench-replicas.py`. Native output execution remains the default. Non-native
outputs can use an external checker at the same untimed boundary. Reference
mode checks each arm once and hashes every warmup and timed output. Checker
changes, failed checks and changed output bytes invalidate the measurement.
All 11 harness tests pass, including bad checker configuration, failed checks,
changed timed bytes and checker mutation.

The statistics are unchanged: independently copied executable files, randomized
copy assignment, balanced cyclic/reverse arm orders, block-level estimates,
Bonferroni-adjusted confidence bounds and two-sided A/A equivalence checks.
This replaces the descriptive nine-copy checks used in the previous report.

The initial 32-block pre-change pilot did not establish the 0.5% budget.
For example, tiny one-thread time changed +0.35% versus `697acf36`, with bounds
from -0.22% to +0.95%; several A/A controls failed equivalence too. Increasing
repetitions on one saved executable would not resolve that uncertainty.

## Investigated changes

The `6da404aa` executable has the same two dynamic dependencies as `697acf36`
(`libgcc_s` and `libc`), but 6,517 relative relocations versus 6,441. This is a
startup-cost lead, not proof that those 76 entries explain the timing difference.
The candidate retains 6,517; it does not claim to remove that startup footprint.

- Outlining worker setup from the tiny/one-thread entry path produced no clear
  instruction benefit in screening. The extra outlining was not retained.
- A streaming body-validator prototype separated local declarations and
  allocation handling from the operator loop. It retained decoding, semantic
  and final-expression checks through wasmparser's public API. This removed
  approximately 1.6% of instructions on single/dominant-body controls, but
  measured roughly 4% slower there. Owned-reader and borrowed-reader variants
  both regressed. Flattening the nested validation result emitted the same hot
  loop. None of these streaming variants was retained in the final candidate.
- The final candidate instead routes already-serial shapes to the original
  `Validator::validate_all` path. It uses the existing checked binary reader to
  inspect at most 16 output section headers, without scanning body operators or
  allocating on valid hints. Zero/one-body modules qualify; two-body modules
  qualify only when one range is below the existing 32 KiB parallel threshold.
  More complicated shapes retain the existing path. Probe errors are ignored
  as routing hints, never substituted for validation errors. Full validation
  still occurs exactly once. Environment-selected one-thread operation also
  enters the original serial path early.

The hint is deliberately not another tuned parallel cutoff: it identifies work
that the previous eligibility checks would already run serially. Existing
scoped/pool size boundaries, features and output publication remain unchanged.

## Frozen acceptance experiment

The acceptance plan fixes 128 blocks, eight timed rounds per arm per workload,
three warmups per arm, 95% family confidence, and a 0.5% slowdown budget. It
compares the candidate with both `697acf36` and `6da404aa`, plus an independent
copy of `6da404aa` for A/A equivalence. Counts and budget are not extended or
relaxed after results. CPUs 24/25 and two environment-selected workers are fixed;
individual synthetic rows also exercise explicit one-thread overrides.

The ten workloads are final Lua32 and zlib64, direct JSON32 and Lua32, and tiny,
single-body (one/two requested threads), dominant-body, just-above-cutoff and
balanced synthetic controls. They are regression controls, not an untouched
holdout used to discover a new threshold. Inputs, binary copies and checker
files are fingerprinted. Builds, regression tests and profiling do not overlap
the acceptance measurements.

An initial attempt failed before completing any block because Node 20 rejected
the baseline table64 output. That report is invalid, not a performance result.
All ten workloads were preflighted with the installed Node 24.10.0 before
restarting the unchanged candidate/sample/budget plan with that checker.
The Node checker compiles a WebAssembly module; it validates structure, not
application runtime behavior. Exact bytes are checked for every timed link;
runtime integration checks are separate.

Baseline SHA-256 (`697acf36`):
`a49fa87eb94ee0f4591cb78004d61c93b3533510714855bceb4d14f665c6201f`.
Previous SHA-256 (`6da404aa`):
`e29992eee9bff826d13dbca396ea869e79d77a64a738497db8455699dfdf27b5`.
Candidate SHA-256:
`86dc47222c117ffbc6fe9e0b030940bb7d75ea008a22a8e30e2636ca9a8f2768`.

## Correctness coverage

The candidate passes 31 unit tests. The new hint tests cover its section-count
cap, one/two-body decisions, the exact 32 KiB boundary, invalid code lengths,
truncation and preservation of earlier structural diagnostics. An additional
521 body streams compare exact first errors with the original validator while
a large custom section forces the hint path. The existing oracle covers
serial/scoped/pool execution, feature handling and first-error ordering.

## Outcome and development cadence

The corrected run completed all 128 blocks in 545.7 seconds. All output checks
and fingerprints passed, and all ten A/A controls established equivalence
within the 0.5% budget. All candidate-versus-previous comparisons passed too.
The cumulative gate against `697acf36` did **not** pass: five synthetic upper
bounds exceeded 0.5%. This is insufficient evidence of staying within budget,
not proof that those slowdowns exceed 0.5%.

Percent changes below are candidate/baseline, with the gate's adjusted bounds;
negative means faster. The previous-commit column is the point estimate only.

| Workload | Versus `697acf36` (bounds) | Versus `6da404aa` |
| --- | ---: | ---: |
| Final Lua32 | -10.158 [-10.261, -10.092] | -0.156 |
| Final zlib64 | -5.587 [-5.828, -5.438] | +0.189 |
| Direct JSON32 | -1.799 [-2.317, -1.181] | -0.293 |
| Direct Lua32 | -4.655 [-4.758, -4.567] | +0.141 |
| Tiny / 1 thread | +0.408 [+0.180, +0.701] | -0.033 |
| Above cutoff / 2 threads | +0.361 [-0.155, +0.641] | -0.008 |
| Balanced / 2 threads | -1.063 [-1.447, -0.692] | +0.108 |
| Single / 1 thread | +0.404 [+0.079, +0.642] | -0.042 |
| Single / 2 threads | +0.380 [+0.109, +0.737] | -0.010 |
| Dominant / 2 threads | +0.330 [+0.156, +0.724] | -0.217 |

The routing candidate is **not shipped**: it did not establish that the
remaining cumulative tradeoffs were resolved, and its incremental timing
benefit does not justify the added routing complexity. Production validation
is restored to `6da404aa`. The rejected
[candidate patch](application-validation-serial-candidate.patch) and complete
[raw acceptance report](application-validation-serial-acceptance.json.gz) are
retained for reuse. The checker harness improvement in `cbf19a10` stays shipped.
The rejected candidate received unit and gate output checks, but no new full
runtime integration or malformed-corpus run; it is not a release candidate.

The nine-minute gate is not the development-loop default. Use short targeted
timing screens and hardware counters during iteration, then batch promising
changes for an agreed confirmation checkpoint. Short screens do not certify a
sub-percent budget. No follow-up long run was launched to chase a passing
result; the startup footprint and cumulative synthetic budget remain open.

Scratch plans, prototype binaries and screening reports are retained under
`/tmp/bald-validation-finish.QbfdHX`. The committed gate documentation describes
the check-command format and unchanged acceptance rules in
[bench-replicas.md](../../bench-replicas.md).

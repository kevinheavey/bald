# Timing-boundary and A/A noise audit

Measured 2026-09-12 after `4694d830`. Linker code and the 0.5% acceptance budget
are unchanged. This audit finds a real timing-boundary defect, but does **not**
establish that correcting it resolves the earlier inconclusive regression gates.

## Findings

The runner released a prepared child, polled its exit event, called `waitpid`,
and only then read the timer. Thus status reaping was charged to command runtime.
This is outside the intended exit-event boundary. Parent notification/dispatch
latency is also included, but cannot be removed merely by moving that timestamp.

An eight-block tiny A/A trace collected scheduler, exec, poll and reap events
for 112 linker launches, including warmups. The
[extracted trace measurements](benchmark-timing-boundary-diagnostics.json.gz)
show these intervals in microseconds:

| Interval | Median | 90th percentile |
| --- | ---: | ---: |
| Parent release syscall to child exec syscall | 15.34 | 16.19 |
| Exec syscall to sched_process_exec | 740.72 | 756.95 |
| sched_process_exec to sched_process_exit | 1,672.92 | 1,765.36 |
| Scheduled-off time inside those child intervals | 0.00 | 17.32 |
| sched_process_exit to parent's poll return | 25.41 | 27.84 |
| Parent's poll return to waitpid return | 8.15 | 9.29 |

These tracepoints are diagnostic landmarks, not exact application entry or
final kernel exit timestamps. `sched_process_exit` precedes final process
teardown. Scheduled-off time excludes interrupt work, and trace collection can
perturb execution. The reap interval includes traced syscall overhead. It is
not valid to subtract these aggregate numbers from historical benchmark results.

Reaping is a measurable error in the boundary, but not the dominant observed
variation. The traced tiny command ranged from roughly 1.25 to 3.04 ms from
release to reap. Most variability occurred inside the child rather than while
it was scheduled off CPU. A lighter trace, without per-write/poll/reap events,
still had a 2.46 ms median; a subsequent untraced tiny-only screen had a 2.40 ms
median and a 1.23 ms minimum. The large spread cannot be assigned entirely to
tracing or parent reaping.

Timing context matters too. Mixing direct JSON with tiny/single-body controls
gave tiny exec-phase percentiles of 377/384/748 microseconds (10th/50th/90th),
and post-exec percentiles of 851/866/1,667 microseconds. The initial trace also
showed different timing distributions on CPUs 24 and 25; the later light trace
was slow on both. This is not evidence that one CPU is permanently slower.
The host uses `schedutil`, with advertised 1.5–2.75 GHz limits. Frequency/cache
state is a lead, not a proven sole cause. No governor, affinity policy, scheduler
priority or machine-wide setting was changed. CPU cgroup counters showed no
throttling in the inspected scope.

## Narrow correction and verification

The runner now reads elapsed time immediately after observing the exit event,
before collecting status. Reaping still occurs, errors are checked, and process
group cleanup and output validation retain their existing behavior.

A test-only, thread-local delay injects 200 ms into the next reaping call. The
new regression test **fails with the old timestamp placement and passes with
the correction**, proving that status-collection delay is outside the interval.
All 20 tests, formatting and Clippy pass. The hook is absent from production
builds. An integration assertion checks the new report metadata.

Reports now identify `timing_boundary: "release-to-exit-observed"`. Old reports
without the field include the first reaping call; do not pool their samples
with new measurements. Dispatch/notification latency remains included. The
documentation no longer describes the endpoint as an exact child-exit time.

The corrected runner's [real-output A/A smoke](benchmark-timing-boundary-smoke.json.gz)
completed eight blocks and 336 links in 6.81 seconds, with all output hashes
and reference checks passing. Descriptive differences were JSON +0.185%, tiny
-0.450%, and single-body +0.178%. This is **not** a confirmation or evidence
that the 0.5% family gate now passes. No long acceptance run was launched and
no prior candidate was promoted.

Old runner SHA-256:
`50f42f001b6911b82df9d79549f3a3c65f5c7fb13accdfccd0579b04b12c8865`.
Corrected runner SHA-256:
`d4902185ebfcf82b31ffbeae420ca78c08be9ae9a926242250a1730da56820e2`.
Linker remains byte-identical to production:
`e29992eee9bff826d13dbca396ea869e79d77a64a738497db8455699dfdf27b5`.

## Reproduction and limits

Scratch: `/tmp/bald-timing-audit.3d1ZNF`, containing full/light/mixed perf data,
per-launch extracts and all diagnostic screens. The original plan is
`/tmp/bald-validation-finish.QbfdHX/acceptance-plan.json`.
All screens select `--before prev --after sham`, so both arms have identical
bytes. `perf record --clockid mono -a -C 24,25` records scheduler switch, process
exec/exit and execve-entry tracepoints; the full trace also includes scheduler
wakeups, write entry, poll entry/return and wait4 return. `perf script --ns`
provides per-PID timestamps; successful wait4 return values identify the child.
Mixed runs use direct JSON32, tiny/1 and single/1 controls from that same plan.

The audit supports correcting the boundary and preserving representative
workload context in diagnostics. It does not identify a single cause for every
historical A/A failure or justify a larger budget or repeated confirmation runs.

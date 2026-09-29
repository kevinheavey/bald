# CPU-state diagnostic: a large reproducible effect

Measured 2026-09-12 after `a520eed3`. The same tiny linker command runs roughly
twice as fast after CPU warm-up, on both tested cores, without a comparable
change in instructions or page faults. CPU state is therefore a substantial
source of timing variation. This does not explain every historical A/A failure
or establish that a 0.5% acceptance budget is now measurable.

## Controlled comparison

The fixed production binary and `tiny.o` are reused throughout. There are
12 idle/warm pairs on CPU 24 and 12 on CPU 25. Pair order alternates idle/warm
and warm/idle. Idle-start means a 250 ms pause; warm-start means a 250 ms bounded
shell busy loop on the target core. That loop does not run the linker or touch
its inputs. Files are primed before the experiment and are not flushed from
cache. Every output matches the same reference bytes.

The first 48-link pilot placed `perf` itself on the target CPU. Its setup warmed
that CPU: even nominally idle samples reached boost frequency. This pilot does
not test the intended idle/warm contrast and is not used for the conclusion.

The corrected 48-link experiment keeps the driver and `perf stat` on CPU 26;
the measured command is `taskset -c TARGET before ...`. Thus instruction,
cycle, CPU-time and fault counts include the same taskset launcher, initially
on CPU 26, followed by one migration to the target core and the linker exec.
They are not linker-only counts. All counters report 100% coverage.

Separately, three kernel tracepoints identify the linker itself: execve entry,
successful process exec and process exit. Their timestamps isolate its
exec-entry-to-exit interval, excluding taskset and profiler setup. This is not
the benchmark runner's release-to-observed-exit boundary: the exit tracepoint
precedes final kernel teardown. Tracing is present in both conditions. Perf's
reported command elapsed time was sometimes less than single-thread CPU time,
so that elapsed metric is not used; the kernel trace supplies elapsed intervals.

## Results

Medians below contain all 12 observations per condition, with no outlier removal.
The GHz column is cycles per scheduled CPU nanosecond across the counter
interval, including taskset; it is not a direct target-core frequency reading.

| Core | Condition | Link exec-to-exit (ms) | Counter CPU time (ms) | Cycles/CPU ns | Instructions | Minor faults |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 24 | Idle-start | 2.950 | 3.535 | 1.858 | 5,716,548 | 226.5 |
| 24 | Warm-start | 1.374 | 1.915 | 3.766 | 5,732,099 | 228.0 |
| 25 | Idle-start | 2.978 | 3.570 | 1.853 | 5,754,348 | 227.5 |
| 25 | Warm-start | 1.375 | 1.920 | 3.773 | 5,727,249 | 227.0 |

Median paired warm/idle elapsed changes are -52.96% on CPU 24 and -51.25% on
CPU 25. CPU-time changes are -45.10% and -46.00%. There are zero major faults
in all 48 samples and exactly one migration per sample (the explicit taskset
handoff). Instruction medians differ by less than 0.5%, far below the elapsed
effect. Warm runs use somewhat more cycles despite less CPU time, consistent
with a higher clock rate rather than less work.

Both exec setup and post-exec execution respond. Median execve-entry to
successful-exec time falls from about 474 to 194–196 microseconds. The remaining
post-exec interval falls from about 2.48–2.50 ms to 1.18 ms.

Idle-start is not a guarantee of a low clock: its observed intervals range from
1.39–3.12 ms on CPU 24 and 1.55–3.10 ms on CPU 25. Warm intervals range from
1.36–1.52 ms and 1.36–1.55 ms. Some idle samples remain fast; these are retained.
The controlled workload, frequency-related counters and stable fault/work
counts support a major CPU-state/frequency effect. They do not exclude cache,
interrupt or other startup effects, nor prove that warm samples are stable to
0.5%. Governor snapshots remain `schedutil`; no machine-wide settings changed.

## Artifacts and consequence

The [per-sample analysis](benchmark-cpu-state-analysis.json.gz) contains counters,
trace timestamps, coverage and paired summaries. The
[reproduction bundle](benchmark-cpu-state-reproduction.tar.gz) includes both
shell drivers and every pilot/corrected counter CSV. Scratch files, including
the raw perf trace, remain under `/tmp/bald-cpu-state.uquH4r`.

Binary SHA-256 remains
`e29992eee9bff826d13dbca396ea869e79d77a64a738497db8455699dfdf27b5`.
The input is `/tmp/bald-segments-perf.mfVb47/tiny.o`, with arguments
`--no-entry --no-gc-sections --threads=1`. No production or benchmark code is
changed by this diagnostic, and no linker candidate is promoted.

Fixed affinity alone does not standardize CPU state. Any proposed benchmark
warm-up change should prepare all permitted worker cores outside timing, keep
representative workload context, and be tested with A/A controls before use in
acceptance. These results do not justify adding a 250 ms delay to every normal
link, silently changing the acceptance protocol, or repeating a long gate now.

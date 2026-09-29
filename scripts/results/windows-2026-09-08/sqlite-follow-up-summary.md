# SQLite follow-up: startup variation and diagnostic overhead

The earlier +0.549 ms (+1.293%) SQLite mean penalty is a real observation from
12 pairs, but the logs and a larger rerun do not establish it as a steady cost
of GC-to-ICF definition reuse. A smaller regression remains possible.

## Where the original difference occurred

All 12 original measured pairs are retained, including the 44.263 and 47.729 ms
candidate samples. Breakdown of candidate minus baseline mean:

| Interval | Difference |
| --- | ---: |
| Startup through `pe-init` | +0.304 ms |
| Link phases after `pe-init` | -0.116 ms |
| Outside the internal phase timer | +0.361 ms |
| Complete process | +0.549 ms |

The GC and ICF phases combined improved by 0.046 ms. The two slow candidate
samples had elevated startup time; the slowest also spent 12.497 ms outside
the internal timer, compared with the baseline mean of 9.012 ms. That outer
interval includes process launch, loader work before the timer starts, and
termination/wait overhead. Existing logs cannot separate those components or
identify the specific Windows scheduling/IO cause. These observations do not
prove that the code change caused startup variation.

## Controlled rerun of the same immutable binaries

Two warmup blocks followed by 16 measured four-cell blocks, balancing binary
order and stats-on/stats-off order. Fresh outputs, captured SQLite inputs,
full PDBs, as-is OS cache, host idle checks. Runtime and live debugger checks
passed for all 72 outputs. All artifacts were independently rehashed before
reclamation, and all 32 measured before/after PDB pairs matched. No sample
was trimmed. The source, tools, and captured inputs were checked for changes.

| Statistics | Before mean | Retained mean | Retained minus before | Pair wins |
| --- | ---: | ---: | ---: | ---: |
| On | 42.295 ms | 42.380 ms | +0.085 ms (+0.201%) | 9/16 |
| Off | 35.989 ms | 36.163 ms | +0.174 ms (+0.482%) | 6/16 |

Approximate paired t 95% intervals for the mean differences are -0.479 to
+0.649 ms with stats and -0.334 to +0.681 ms without stats. These estimates
assume independent pair differences; short runs on one host cannot exclude
small steady effects. The rerun neither reproduces the original 0.55 ms
penalty nor establishes equivalence or a SQLite speedup. With stats, GC/ICF
again improved, by 0.066 ms on average.

Stats itself adds about 6.2–6.3 ms here. These private diagnostic comparisons
include `--stats`; the production application benchmark runner does not add
it. Normal link timings must be reported separately from instrumented timings.

## Redundant phase report

The reuse path reported `pe-icf-reused-definitions`, then immediately reported
`pe-icf-definitions` without intervening work. Windows timing collection calls
`GetProcessTimes` and `K32GetProcessMemoryInfo`, then prints to stderr. The
second phase measured about 0.059 ms: mostly the preceding report's overhead.
An experimental cleanup retained one canonical `pe-icf-definitions` report on
both paths, changing no GC/ICF algorithm or winner selection. This small reporting
cost cannot explain the original 0.549 ms whole-process difference by itself.

The cleanup was **rejected** after two eight-pair-per-mode batches. All 80 outputs
passed runtime/debugger validation, all 32 measured PDB pairs matched, and all
artifacts were independently rehashed before reclamation. The same immutable
cleanup binary was used in both batches.

| Cleanup versus retained binary | Stats on: mean delta | Stats off: mean delta |
| --- | ---: | ---: |
| First batch | +1.937 ms | -0.111 ms |
| Confirmation | -0.502 ms | +1.047 ms |
| All 16 pairs per mode | +0.718 ms | +0.468 ms |

The first batch includes 52.135 and 48.274 ms instrumented cleanup samples. Those
spent 14.633 and 14.182 ms outside the phase timer; the retained mean was 9.070 ms.
Both had elevated startup time, and the first also had an archive-name phase spike.
The confirmation includes a 42.608 ms cleanup sample with stats off, versus its
35.712 ms paired retained sample. Stats-off logs cannot locate that spike internally.
All of these samples remain included. Direction changes and slow tails prevent a
reliable benefit claim, so the reporting-only patch was reverted on both machines.

The candidate passed 20 Linux and 21 Windows PE integration cases, Linux formatting
and Clippy with warnings denied, plus its native build smoke test. This validates
the rejected experiment's correctness, not a performance benefit. Native source
inventory was checked against the measured candidate, then against the retained
source after reverting; all 670 files matched in each state. Local/native text
comparison accounts for CRLF line endings.

## Decision

Retain `a6eeeb2b`'s linker implementation. The earlier note's description of SQLite
as an established optimization tradeoff was too strong. The observed slowdown was
concentrated in startup and outer process timing, and a controlled rerun did not
establish a stable regression. A small steady cost and the exact Windows cause of
the timing spikes remain unresolved. This investigation makes no new RAD score or
SQLite speedup claim. Only this compact note and a link from the earlier summary
are committed; raw evidence and experimental binaries remain private.

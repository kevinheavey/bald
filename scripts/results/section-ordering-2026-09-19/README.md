# Section ordering: SQLite and Lua application measurements

**Decision: keep defaults unchanged.** Startup ordering has a small repeatable
benefit on SQLite, but not on Lua. Compression ordering fails its size objective
on both programs and adds substantial link time. The synthetic data-clustering
gain did not generalize to these executable workloads.

## Method

- Tested Bald `007b399426a436218e51c1ecc6a9d8075033e116`. Binary hash, source and
  object hashes, exact commands, samples and schedules are in the JSON files.
- SQLite 3.50.4 CLI and Lua 5.4.8 CLI from existing local sources. No source
  changes. Clang 18, `-O3 -ffunction-sections -fdata-sections
  -fno-omit-frame-pointer`, no LTO. SQLite uses thread safety and omits loadable
  extensions; Lua uses Linux platform support. These are fixed benchmark builds,
  not a survey of production configurations.
- Separate instrumented builds collect temporal traces from a small compute
  workload and a version query. All measured arms use identical **uninstrumented**
  objects. Compute measurements scale training from 1,000 to 50,000 rows/elements;
  startup commands differ from training. This is held-out execution, not an
  independently sourced workload distribution.
- Baseline uses normal Bald ordering. Startup enables
  `--bp-startup-sort=function`. Compression enables `--bp-compression-sort=both`.
  Combined enables both plus `--bp-compression-sort-startup-functions`.
  Other linker optimizations are identical.
- Fresh full links: remove output/cache before every timed sample; exclude
  compilation/training. Warm input caches, eight allowed CPUs,
  `--threads=8 --no-fork`.
- Application measurements are **warm-cache exec-to-exit**, including the loader.
  No cold-boot/storage or long-running-service claim. Every app/workload/arm is
  checked against an LLD-linked reference's stdout and exit status before timing;
  timed executions must exit successfully.
- Existing `bench_exec`, `bench_env`, and `bench_stats` supply direct-exec timing,
  environment controls, balanced schedules and paired bootstrap intervals.
  Per app per run: 8 link rounds, 160 startup rounds, 32 compute rounds. No
  samples removed. Confidence intervals are within-run; multiple comparisons and
  two small application cases limit broader inference.
- AMD EPYC 9454P. First run: runtime CPU 24, links CPUs 24–31. Replication:
  runtime CPU 32, links CPUs 32–39. It adds 8 balanced perf runs per
  app/workload/arm, without multiplexing.
- Compressed size is gzip level 9 of the **whole stripped executable**, not
  selected input bytes. Every output binary and input object is byte-identical
  across the two runs. SQLite profiles are also identical; Lua's two training
  profile hashes differ, but they produce identical linked binaries.

## Replication medians

| App | Ordering | Full link (ms) | Warm startup (ms) | Compute (ms) | Stripped bytes | gzip bytes |
|---|---|---:|---:|---:|---:|---:|
| sqlite | baseline | 17.79 | 1.241 | 51.60 | 1,519,704 | 785,023 |
| sqlite | startup | 19.96 | 1.228 | 51.21 | 1,519,704 | 794,152 |
| sqlite | compression | 497.71 | 1.246 | 52.36 | 1,519,688 | 787,787 |
| sqlite | combined | 372.37 | 1.207 | 50.97 | 1,519,688 | 789,980 |
| lua | baseline | 12.67 | 1.041 | 100.36 | 289,624 | 130,576 |
| lua | startup | 13.09 | 1.042 | 100.44 | 289,624 | 133,623 |
| lua | compression | 61.93 | 1.046 | 101.04 | 289,624 | 131,201 |
| lua | combined | 52.48 | 1.044 | 100.68 | 289,624 | 132,447 |

## Paired changes versus baseline

Negative time changes mean faster. Brackets are 95% bootstrap intervals.
Paired changes need not equal ratios of separate medians.

| App | Ordering | Startup: first / replication | Compute: first / replication | gzip size change |
|---|---|---|---|---:|
| sqlite | startup | -1.21% [-1.51, -0.90] / -1.07% [-1.40, -0.81] | -0.97% [-1.09, -0.84] / -0.86% [-0.94, -0.45] | +1.16% |
| sqlite | compression | +0.58% [+0.16, +0.84] / +0.48% [-0.00, +0.68] | +1.29% [+1.09, +1.51] / +1.52% [+1.28, +1.67] | +0.35% |
| sqlite | combined | -3.02% [-3.51, -2.53] / -2.66% [-3.00, -2.16] | -1.92% [-2.05, -1.72] / -1.24% [-1.37, -1.13] | +0.63% |
| lua | startup | -0.12% [-0.42, +0.17] / -0.03% [-0.25, +0.40] | +0.17% [-0.35, +0.42] / -0.16% [-0.51, +0.21] | +2.33% |
| lua | compression | +0.29% [+0.12, +0.50] / +0.38% [+0.19, +0.63] | +0.31% [+0.05, +0.72] / +0.41% [+0.08, +0.59] | +0.48% |
| lua | combined | +0.06% [-0.26, +0.35] / +0.25% [+0.08, +0.59] | -0.26% [-0.63, +0.28] / +0.00% [-0.29, +0.40] | +1.43% |

## Hardware-counter cross-check

Replication medians. Instructions/cycles are user-space only; faults cover the
process. Counter collection is separate from the wall-time measurements.

| App / case | Ordering | User instructions | User cycles | Minor faults |
|---|---|---:|---:|---:|
| sqlite / startup | baseline | 443,864 | 678,248 | 124 |
| sqlite / startup | startup | 443,860 | 629,738 | 121 |
| sqlite / startup | compression | 443,805 | 667,780 | 125 |
| sqlite / startup | combined | 443,842 | 653,092 | 117 |
| sqlite / compute | baseline | 557,666,533 | 181,409,506 | 1,336 |
| sqlite / compute | startup | 557,666,532 | 179,833,454 | 1,334 |
| sqlite / compute | compression | 557,666,574 | 184,294,980 | 1,337 |
| sqlite / compute | combined | 557,666,566 | 178,774,207 | 1,329 |
| lua / startup | baseline | 514,230 | 471,423 | 84 |
| lua / startup | startup | 513,594 | 464,978 | 84 |
| lua / startup | compression | 514,598 | 477,924 | 84 |
| lua / startup | combined | 513,898 | 469,584 | 84 |
| lua / compute | baseline | 1,202,426,158 | 356,899,338 | 2,622 |
| lua / compute | startup | 1,202,712,000 | 357,508,592 | 2,623 |
| lua / compute | compression | 1,202,213,430 | 357,953,044 | 2,623 |
| lua / compute | combined | 1,202,675,418 | 356,233,414 | 2,623 |

## Interpretation and next work

- Startup-only: SQLite improves about 1% on both measured paths in both runs.
  Lua confidence intervals include no change. Keep profile-driven opt-in
  behavior; this does not justify a universal default change.
- Compression-only: gzip size increases 0.35% (SQLite) and 0.48% (Lua). Compute
  regresses slightly. Full links cost about 28–31× and 5.2× baseline respectively.
  The synthetic fixture is insufficient evidence to enable it by default.
- Combined: SQLite gains roughly 1–3% runtime/startup, but links cost about
  21–22× baseline and gzip size increases 0.63%. Lua shows no repeatable compute
  benefit and gzip size increases 1.43%.
- Next implementation target: investigate why input-byte utility clustering
  fails to improve compression after relocation/output assembly, and reduce
  ordering cost. Validate changes against these real outputs, not only repeated
  byte fixtures. These measurements alone do not establish the cause.
- Broader validation needs more applications, independent production traces,
  and controlled cold-file-cache startup measurements. No defaults changed.

## Reproduce

```sh
uv run --script scripts/bench-section-ordering.py \
  --sqlite-source /path/to/sqlite-amalgamation-3500400 \
  --lua-source /path/to/lua-5.4.8/src \
  --work-dir /tmp/bald-ordering-apps \
  --output /tmp/ordering-results.json --cpu 32 --perf-rounds 8
```

Use matching source hashes for exact reproduction (Lua here is bundled with the
captured Nmap source). CPU/compiler paths can be overridden. The script builds
and trains before timing, validates reference outputs, saves all samples, and
copies the indexed profiles beside the JSON.

Artifacts: [first run](results.json), [replication and perf](replication.json),
[SQLite profile](replication-sqlite.profdata), [Lua profile](replication-lua.profdata).
The first run predates the optional perf/metadata additions to the harness;
its timing method, compiler flags, objects and output binaries are identical.

The recorded runs used Python 3.12.3. The final harness uses the
repository-standard uv launcher; interpreter startup remains outside timed regions.

# Windows GC experiments: no promoted optimization

Baseline: `c70b549c9134142af1c874b2bca4ba3dd09c109c`. PGO remains deferred.

Neither candidate established a consistent whole-link improvement. Both runtime
changes were removed. Only the expanded concurrency regression and this compact
summary are retained.

## Load-before-write candidate

Reuse the ELF GC rule: marks only transition to live, so a relaxed load that
already sees a mark can skip the atomic write. A racing unset observation still
uses atomic test-and-set; exactly one worker enqueues each newly live section.
This changes neither the graph nor the reachable set.

The existing 18,000-node cyclic-graph regression now includes a 512-node rooted
frontier, duplicate references, and shared targets within the live and dead
cycles. It verifies byte-identical output with one and four workers and keeps
the dead cycle discarded.

## Initial screen

| Application | Baseline mean | Candidate mean | Gain |
| --- | ---: | ---: | ---: |
| blender | 2.138569 s | 2.113656 s | +1.16% |
| clang | 1.219739 s | 1.210398 s | +0.77% |
| godot | 1.064423 s | 1.072642 s | -0.77% |

Fresh outputs, as-is OS caches, one warmup pair then four measured AB/BA pairs
per application. All measured values are included. Full-process elapsed includes
output completion. Build, hashing, quiet-host checks and validation occur outside
the timer. These are Bald-only development comparisons, not new RAD scores.

All 30 outputs passed fresh runtime and debugger validation, independent rehash
and audited reclamation. All 12 measured PDB pairs were byte-identical.

Phase timers overlap PDB type work and include contention. The initial Blender
GC phase rose from 78.107 to 88.572 ms despite its whole-link mean improvement;
this does not establish an isolated GC-phase speedup.

Private screen: `pairs/20260907-182744-694291/paired.json` under the Windows
iteration state directory.

## Load-before-write confirmation

| Application | Baseline mean | Candidate mean | Gain |
| --- | ---: | ---: | ---: |
| blender | 2.093325 s | 2.095960 s | -0.13% |
| clang | 1.206558 s | 1.220153 s | -1.13% |
| godot | 1.077996 s | 1.063916 s | +1.31% |
| lld | 0.738828 s | 0.729530 s | +1.26% |
| ripgrep | 0.108069 s | 0.108998 s | -0.86% |
| sqlite | 0.041898 s | 0.041891 s | +0.02% |

The same immutable binary was used in both batches. Blender and Clang failed
to repeat their initial gains; Godot changed direction. No consistent whole-link
improvement is established by the load-only candidate. All 60 outputs passed
fresh runtime/debugger validation and audited reclamation; all 24 measured PDB
pairs were byte-identical.

Private confirmation: `pairs/20260907-183534-027644/paired.json`.

A test-only rebuild produced a different tool hash. The guard stopped before
benchmarking it; the original source inventory and immutable binary were used
for confirmation. The widened regression was separately validated natively.

## Compact bitmap screen

The second candidate also packs per-object marks into `AtomicU64` words, adapting
ELF GC’s bit-packed marking approach. It retains the load-before-write check.

| Application | Baseline mean | Candidate mean | Gain |
| --- | ---: | ---: | ---: |
| blender | 2.093324 s | 2.105048 s | -0.56% |
| clang | 1.222531 s | 1.213219 s | +0.76% |
| godot | 1.070968 s | 1.075097 s | -0.39% |

Clang won all four pairs, but Blender and Godot each lost three of four. This
mixed screen did not justify promotion or further confirmation. All 30 outputs
passed fresh runtime/debugger validation and audited reclamation; all 12 measured
PDB pairs were byte-identical. These results reject these two implementations,
not the general usefulness of ELF GC techniques on PE workloads.

Private screen: `pairs/20260907-184445-764587/paired.json`.

## Validation and private evidence

Across the experiments, 120 outputs passed fresh runtime/debugger checks and
independent rehash/reclamation; all 48 measured PDB pairs were byte-identical.
The candidates passed eight section unit tests, 43 reported Linux PE integration
cases and 44 reported native Windows cases, plus Clippy and formatting.
Platform/tool-gated integration cases may return without executing their body.
After restoring production GC, the expanded regression passes on Linux and
native Windows, and formatting passes. No Chromium run was needed because the
production linker implementation is unchanged.

Baseline tool SHA-256:
`c50709ae64783213a418e05e3e6651bba0f888e47b92f3d62f0cee83e4066ef0`.
Load-before-write tool SHA-256:
`2e34e3e9d1d6c54598354c742c9a6b6e1cb157b87fda7a478970fa25cf4a2b0e`.
Compact-bitmap tool SHA-256:
`dc66916a045adae74379034b780f1ac9336ae7c17af4affbe8061ba9c23969d8`.

Private builds: `runs/20260907-182711-042031/iteration.json` (load-only) and
`runs/20260907-184358-368062/iteration.json` (compact). Raw JSON, logs, patches
and tools remain private; compiled Windows artifacts stay on Windows.

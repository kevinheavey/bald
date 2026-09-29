# Windows COMDAT and ICF experiments

Baseline: `31cf914506faacb9fe92aeb0b7bbb495a6f16a20`.

## Delayed ICF dependency graph

The 26-line runtime change is retained for the repeated Clang end-to-end gain.
Other applications have small mixed results; this is an incremental change.

Refine once before allocating reverse edges and class membership lists.
Build the graph only for classes that remain ambiguous. A stable first pass or
an all-singleton result returns without building it. Target representation,
exact comparisons, sorted worklists and earliest-input representatives retain
their existing semantics.

Tests compare the worklist result with full graph refinement under one and four
workers. A regression explicitly rejects unnecessary dependency traversal when
the first pass is stable or makes every class unique. Additional COMDAT tests
cover symbol-zero/nonadjacent keys, long names, GNU section-name fallbacks and
mixed ANY/LARGEST ordering encountered during the rejected experiments.

## Method

Same immutable native release binary throughout screening and confirmation.
Each app/batch uses one warmup pair and four measured AB/BA pairs, with all
measured values included in medians and means. Full-process elapsed includes
output completion; builds, input hashing, quiet-host checks and validation are
outside the timer. OS caches remain as-is. Sources, inputs and tool identities
are checked. Every output is freshly executed and debugger-validated, then
independently rehashed and reclaimed with a durable audit.

These are Bald-only development diagnostics, not new RAD scores. Phase timers
vary substantially and must not be substituted for full-process results. Type
merging runs concurrently with section planning in substantial PDB links; the
phase measurements therefore do not isolate the ICF algorithm from contention.

## Initial delayed-graph screen

| App | Baseline median | Candidate median | Mean gain |
| --- | ---: | ---: | ---: |
| Clang | 1.227711 s | 1.213340 s | 1.13% |
| LLD | 0.742871 s | 0.741495 s | 0.42% |

Clang won all four pairs; LLD split two wins/two losses. All 20 outputs passed
fresh native runtime/debugger checks and audited reclamation; all eight measured
PDB pairs were byte-identical. The ICF refinement phase itself was slower in
this batch (Clang 86.847 -> 105.489 ms; LLD 43.707 -> 55.355 ms), so the
whole-link screen alone does not establish an ICF-phase speedup.

## Six-application confirmation

| App | Baseline median | Candidate median | Mean gain |
| --- | ---: | ---: | ---: |
| blender | 2.127903 s | 2.120658 s | -0.54% |
| clang | 1.227415 s | 1.215644 s | +0.81% |
| lld | 0.740252 s | 0.737414 s | +0.11% |
| ripgrep | 0.109550 s | 0.109164 s | -0.41% |
| godot | 1.090974 s | 1.096252 s | -0.16% |
| sqlite | 0.043157 s | 0.043056 s | -0.25% |

All 60 outputs passed fresh native runtime and live debugger checks, and all
60 reclamation audits are complete. All 24 measured PDB pairs are byte-identical.
The confirmation repeats the Clang improvement (three of four pairs); other
apps have small mixed effects. Blender splits two wins/two losses: its lower
median and higher mean do not establish a Blender speedup.

Pooling only these two batches of this identical candidate, clang mean changes 1.226640 -> 1.214795 s (0.97% gain; 7/8 paired wins).
Pooling only these two batches of this identical candidate, lld mean changes 0.742119 -> 0.740159 s (0.26% gain; 5/8 paired wins).

No whole-suite or RAD speedup is inferred from these development checks.
Private confirmation: `pairs/20260907-161634-240575/paired.json`.

## Rejected alternatives

No runtime changes from these alternatives are retained:

| Experiment | Paired mean outcome |
| --- | --- |
| 24-byte to 8-byte COMDAT records | Blender +0.42%, Clang -0.07%; inconclusive |
| Compact records with deferred name reads | Blender -1.54%, Clang -0.31% |
| ANY/ANY selection fast return | Pooled Blender +0.70%, Clang +0.41%, LLD -0.39%; ripgrep -0.57%, Godot +0.04%, SQLite +0.58% |
| Remove global ICF worklist sort | Clang +0.37%, LLD +0.53%; inconclusive |
| Preserve worklist order with a bitmap | Clang +0.35%, LLD +0.15%; inconclusive |
| Freeze immutable ICF fields in the initial partition | Initial Clang -0.85%, LLD +1.65%; confirmation Blender -0.74%, Clang -0.45% |
| Compact targets after original first refinement | Blender -1.45%, Clang +0.23%, LLD +0.62% |

Positive numbers mean less time. The eager-freeze variant reduced combined
base/compaction/refinement phase means by 21% on Clang and 16% on LLD in its
initial screen, but did not establish an overall improvement. The later compact
variant made Blender's refinement phase slower (29.345 -> 49.133 ms), offsetting
small compiler-workload effects.

The eager-freeze confirmation stopped after an SSH disconnect broke console
output. Its persisted report contains 26 successful, validated and independently
rehashed/reclaimed samples: complete Blender and Clang batches, plus LLD's warmup
and two measured pairs. That incomplete LLD batch is not used as a complete
confirmation. Subsequent console logs are redirected to Windows files.

## Chromium correctness check

The initial two-output retention preflight stopped before any link because
available disk space was below its reserve. The completed retry retains one
output at a time: freshly validate, independently rehash and reclaim, then link
the other binary. Both links passed native runtime and live debugger checks;
all six artifacts (17,124,850,620 bytes total) were rehashed and reclaimed.

Baseline took 14.989687 s; the candidate took 14.893775 s. This single as-is-cache
pair is a correctness check, not an established Chromium speedup or RAD score.
The trace confirms the large-image serialized output path remains selected.
Private report: `perf-validation/icf-first-single-output-chromium-ab/diagnostic.json`
(relative to the Windows workload root).

## Validation and evidence

The delayed-graph source passed 17 plan/section unit tests on both hosts,
41 reported Linux PE integration cases and 42 reported native Windows cases.
Clippy with warnings denied and formatting passed on both hosts. The initial
local compact-variant integration invocation lacked `llvm-pdbutil` on PATH;
the complete suite passed after configuring `/usr/lib/llvm-18/bin`.

Baseline executable SHA-256:
`9d4f5f9e095e0a8a063f18c0a5181aca28e93f99c9ec21d55a3cbb26de741ffd`.
Delayed-graph executable SHA-256:
`013c1ae1a81ab8b5b187ff65a0b89a217284e5e230b244fedfa9d5b73364dc39`.
Private build: `runs/20260907-161154-353299/iteration.json`.
Private initial screen: `pairs/20260907-161258-800654/paired.json`.
Paths are relative to the Windows iteration state directory.

Raw logs, full JSON reports, rejected patches and immutable tools remain
private. Compiled Windows workloads and tools stay on Windows.

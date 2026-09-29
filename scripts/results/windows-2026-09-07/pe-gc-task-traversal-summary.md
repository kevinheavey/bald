# Windows GC task traversal: no promoted optimization

Baseline source: `eaa4306835e0de55f6ca8037772a2fe488bcb4b3`. Its production
linker implementation is unchanged from `c70b549c`; the same immutable
`c50709ae...` baseline tool was reused. PGO remains deferred.

## Experiments

Adapt ELF GC’s task traversal to PE: chase narrow graphs on the caller, then
let workers continue with discovered successors and spawn additional batches
instead of synchronizing every frontier. Keep the original atomic byte marks,
bindings, relocation lookups and associative edges. A scoped error collector
joins all workers and preserves the graph visitor’s fixed missing-section
diagnostic. No new unsafe code or dependency was introduced.

The first version uses 64-section tasks. The second changes only that batch
size to 256. Both runtime variants and their private unit-test helpers were
removed after screening; the existing production implementation is unchanged.

## Whole-process results

Each application/variant screen uses one warmup pair and four measured AB/BA
pairs. Fresh outputs, as-is OS caches, full PDBs; all measured values are included.
Builds, input/tool verification, quiet-host checks and runtime/debugger validation
are outside the timer. These are Bald-only diagnostics, not new RAD scores.

| Tasks | Application | Baseline mean | Candidate mean | Gain |
| --- | --- | ---: | ---: | ---: |
| 64 | blender | 2.085650 s | 2.095918 s | -0.49% |
| 64 | clang | 1.213644 s | 1.212333 s | +0.11% |
| 64 | godot | 1.069029 s | 1.065539 s | +0.33% |
| 256 | blender | 2.096999 s | 2.104503 s | -0.36% |
| 256 | clang | 1.212509 s | 1.216113 s | -0.30% |
| 256 | godot | 1.062146 s | 1.070537 s | -0.79% |

The 64-section version lost all four Blender pairs; Clang and Godot each split
two wins/two losses. The 256-section version was slower in all three means;
Godot lost all four pairs. Neither screen justified promotion or confirmation.

Both screens completed all 30 fresh runtime/debugger validations and independent
rehash/reclamation audits. All 24 measured PDB pairs across the two screens were
byte-identical.

## Phase timing and overlap probe

Measured GC phase means fell in every application in both screens:

| Tasks | Application | Baseline GC | Candidate GC |
| --- | --- | ---: | ---: |
| 64 | blender | 74.630 ms | 40.672 ms |
| 64 | clang | 9.226 ms | 6.151 ms |
| 64 | godot | 31.152 ms | 28.619 ms |
| 256 | blender | 101.585 ms | 63.226 ms |
| 256 | clang | 9.096 ms | 6.319 ms |
| 256 | godot | 39.710 ms | 24.830 ms |

These phases overlap PDB type work and include scheduling/contention effects.
Their reductions did not establish a whole-link speedup. For example, the first
Blender screen reduced total section-planning time by 21.858 ms, while archive
extraction increased by 31.176 ms. With 256-section tasks, Blender’s GC fell
38.359 ms but ICF relocation preparation grew 31.071 ms and PDB MSF output grew
23.743 ms. Changes before GC cannot be attributed to the new traversal’s task
scheduling; the evidence does not establish the cause of the offsets.

A temporary probe records completion times from the start of the existing
type/section join. Two Blender and two Godot links per implementation were
freshly validated and independently rehashed/reclaimed. This separate, sequential
diagnostic used instrumented binaries and is not a paired performance comparison.

| Implementation | Application | Type completion | Section completion |
| --- | --- | ---: | ---: |
| Production | blender | 632.291 ms | 874.558 ms |
| Production | blender | 594.037 ms | 864.149 ms |
| Production | godot | 153.604 ms | 352.760 ms |
| Production | godot | 155.482 ms | 382.345 ms |
| Tasks 256 | blender | 675.955 ms | 827.458 ms |
| Tasks 256 | blender | 602.715 ms | 874.586 ms |
| Tasks 256 | godot | 159.149 ms | 342.222 ms |
| Tasks 256 | godot | 160.953 ms | 340.773 ms |

Type merging finished before section planning in all eight probe links. This
rules out a simple final wait for PDB types in those samples; it does not rule
out contention while the operations overlap. The probe was removed afterward.

## Validation and private evidence

The first variant passed 10 section unit tests, 43 reported Linux PE integration
cases and 44 reported native Windows cases, plus Clippy and formatting. The
256-section variant passed the same unit suite on both hosts and the native
18,000-node graph regression. Platform/tool-gated cases may return without
executing their body. Private unit tests compare traversal to scalar reachability
with cycles, shared targets and an unreachable component under one/four workers,
and verify propagation of a worker error. Existing PE integration coverage checks
one/four-worker image equality, COMDAT/GC/ICF and debug output.

Across both screens and the probe: 68 outputs validated and audited/reclaimed.
All experimental source changes were exactly reversed on both checkouts.
No Chromium run was needed because no production runtime change is retained.

Immutable screened tool SHA-256 values:

- Baseline: `c50709ae64783213a418e05e3e6651bba0f888e47b92f3d62f0cee83e4066ef0`.
- Tasks 64: `a1c18dc140f32bf8c6fa01b27d7648cd25ebb5d85e703551298a150aad4d0cbb`.
- Tasks 256: `4583f0d8b6534f001eace194e68fe04b51fdddfd872f1047a5b321a5db3784d4`.

Private paths relative to `D:\bald-workloads\.bald-iteration`:

- Tasks 64 build: `runs/20260907-185848-202244/iteration.json`.
- Tasks 64 screen: `pairs/20260907-185928-900965/paired.json`.
- Tasks 256 build: `runs/20260907-190550-545683/iteration.json`.
- Tasks 256 screen: `pairs/20260907-190632-850536/paired.json`.
- Tasks 256 probe: `runs/20260907-191239-262664/iteration.json`.
- Production probe: `runs/20260907-191411-194293/iteration.json`.

Raw JSON, logs, patches, and experimental test sources remain private.
Compiled Windows tools and workloads stay on Windows.

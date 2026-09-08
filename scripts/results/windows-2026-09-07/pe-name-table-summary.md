# Windows PE name-table allocation

Baseline: `ad42330778b751135ee725363fa69e0d9c30ee98`. PGO remains deferred.

## Retained change

Unsharded tables insert directly into the final hash table, avoiding temporary
bucket vectors and parallel staging. Sharded construction reserves each batch's
average per-shard entry count before filling its existing buckets; skewed hashes
still grow normally. Names are hashed once, and input order within each shard,
merge semantics and final hash-table capacities remain unchanged.

The runtime change is confined to `names.rs`, with no added dependency or unsafe
code. It is retained for the repeated ripgrep and smaller Godot whole-link gains.

## Method

One immutable native candidate throughout both batches. Fresh outputs with as-is
OS caches; each app/batch uses one warmup pair followed by four measured AB/BA
pairs. All measured values enter means/medians. Full-process elapsed includes
output completion. Builds, hashing, quiet-host checks and validation are outside
the timer. Sources, inputs and tool identities are checked.

Every output is freshly executed and debugger-validated, then independently
rehashed and reclaimed with a durable audit. These are Bald-only development
diagnostics, not new RAD scores.

## Six-application screen

| App | Baseline median | Candidate median | Mean gain |
| --- | ---: | ---: | ---: |
| blender | 2.127231 s | 2.097657 s | +1.88% |
| clang | 1.218633 s | 1.213294 s | +0.36% |
| lld | 0.729250 s | 0.734722 s | +0.26% |
| ripgrep | 0.108477 s | 0.106797 s | +1.58% |
| godot | 1.086510 s | 1.074003 s | +0.61% |
| sqlite | 0.042298 s | 0.042238 s | +3.07% |

All 60 outputs passed fresh runtime/debugger checks and audited reclamation;
all 24 measured PDB pairs were byte-identical. All six means favored the candidate,
but LLD's median was worse and SQLite's mean was sensitive to a baseline outlier.
Neither is an established improvement.

## Unchanged-candidate confirmation

| App | Baseline median | Candidate median | Mean gain |
| --- | ---: | ---: | ---: |
| blender | 2.088058 s | 2.093830 s | -0.30% |
| ripgrep | 0.110623 s | 0.109035 s | +2.10% |
| godot | 1.074586 s | 1.071009 s | +0.41% |

All 30 outputs passed fresh runtime/debugger checks and audited reclamation;
all 12 measured PDB pairs were byte-identical. Pooling only these two batches
of the identical candidate:

- ripgrep: 0.109955 -> 0.107925 s mean, 1.85% gain; 7/8 paired wins.
- godot: 1.078655 -> 1.073150 s mean, 0.51% gain; 6/8 paired wins.
- blender: 2.114528 -> 2.097576 s mean, 0.80% gain; 6/8 paired wins.

Ripgrep improved in both batches (1.58%, then 2.10%); Godot improved by 0.61%,
then 0.41%. Blender's 1.88% initial mean gain did not repeat: confirmation was
0.30% slower. The pooled Blender number does not establish a reliable speedup.
Clang and LLD were not separately confirmed. No general whole-suite gain is claimed.

Phase timers include contention and scheduling during overlapping PDB type work.
They are not isolated name-table microbenchmarks. For example, initial Blender
COMDAT selection grew from 185.750 to 211.670 ms even while whole-link mean fell;
its whole-link confirmation then regressed slightly. Retention uses whole-process
repeat results rather than selecting favorable phase timers.

## Rejected experiments

| Experiment | Blender mean gain | Clang mean gain | Godot mean gain |
| --- | ---: | ---: | ---: |
| Same current binary, default pool vs --threads=24 | +0.16% | +1.12% | -1.16% |
| One exact prefix-scatter buffer | -0.22% | +0.53% | +0.60% |
| Exact shard buffers allocated in parallel | -1.05% | +0.51% | -0.36% |

The server exposes 16 physical cores and 32 logical CPUs. Windows topology
currently reports no SMT distinction to the shared policy; directly imposing
its 24-worker ceiling hurt Godot, so no worker-policy change is retained.

The scatter variants used cached hashes, counted offsets and the shared
`UninitVec` writer. Neither established a consistent whole-link advantage over
the simpler approach. Their runtime code and dependency changes were removed.
Each rejected screen completed 30/30 fresh validations and audited reclamations,
with 12/12 byte-identical measured PDB pairs.

## Chromium correctness check

Both links passed fresh native runtime and live debugger validation. All three
DLL/PDB/import-library pairs were byte-identical. All six artifacts
(17,124,850,620 bytes total) were independently rehashed and reclaimed,
retaining only one output at a time.

Baseline took 15.258160 s; candidate took 15.495876 s. This single
as-is-cache pair is a correctness check, not an established Chromium speedup.
The large-image serialized output path remained selected.
Private report: `perf-validation/pe-name-reserve-chromium-ab/diagnostic.json`
(relative to the Windows workload root).

## Tests and evidence

The retained source passed 17 plan/section unit tests on both hosts, 61 reported
Linux PE integration cases and 63 reported native Windows PE integration cases.
Platform/tool-gated cases may return without executing their body. Clippy with
warnings denied and formatting passed on both hosts.

The scalar-oracle test now exercises empty groups, small and sharded tables,
noncommutative merges, ordinary hashes and forced collisions, under one and four
workers. Existing PE tests cover COMDAT selection, GC, aliases, relocation order,
imports, ARM64 structure and native execution/debugging.

Baseline executable SHA-256:
`3dbc4c144fdcf18d4b5569b324a52bc5a5762102b572e9f805b5980bb3c7be45`.
Retained executable SHA-256:
`c50709ae64783213a418e05e3e6651bba0f888e47b92f3d62f0cee83e4066ef0`.

Private paths relative to the Windows iteration state directory:

- Retained build: `runs/20260907-180024-179864/iteration.json`.
- Six-app screen: `pairs/20260907-180050-465387/paired.json`.
- Confirmation: `pairs/20260907-180914-339534/paired.json`.
- Worker-count screen: `pairs/20260907-173541-784878/paired.json`.
- First scatter screen: `pairs/20260907-174416-585759/paired.json`.
- Parallel-allocation screen: `pairs/20260907-175129-894976/paired.json`.

Raw logs, full JSON, private patches and tools remain private. Compiled Windows
workloads and tools stay on Windows.

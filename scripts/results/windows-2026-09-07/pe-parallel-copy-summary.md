# Windows PE parallel output copies

Baseline: `361bcde2bba4d60622c55a2deebbfb9bb331caff`. PGO remains deferred.

## Retained change

Copy every retained raw input contribution in the existing parallel relocation
jobs, including sections without relocations. This removes the separate serial
copy pass. Copy-only jobs return before building relocation context. Both kinds
of jobs reuse `bald_output_io::copy_bytes`, already used by ELF: inline small
copies, ordinary slice copies from 256 bytes upwards.

Placement bounds are checked before execution; dropped and folded contributions
remain excluded, preserving disjoint writes. Symbol resolution, output layout,
ARM64 thunk ownership and ordered relocation errors retain their existing paths.

## Method

Same immutable native candidate throughout the initial screen, six-application
confirmation and extra Godot confirmation. Fresh outputs, as-is OS caches. Each
app/batch uses one warmup pair followed by four measured AB/BA pairs; the extra
Godot batch was fixed at eight measured pairs. All measured values are included.
Full-process elapsed includes output completion; builds, hashing, quiet-host
checks and validation are outside the timer. Sources, inputs and tools are checked.

Every output was freshly executed and debugger-validated, independently rehashed,
then reclaimed with a durable audit. These are Bald-only development diagnostics,
not new RAD scores. A phase improvement alone is insufficient to retain a variant.

## Six-application confirmation

| App | Baseline median | Candidate median | Mean gain |
| --- | ---: | ---: | ---: |
| Blender | 2.119807 s | 2.117022 s | +0.23% |
| Clang | 1.219568 s | 1.215505 s | +0.19% |
| LLD | 0.743019 s | 0.743270 s | -0.07% |
| ripgrep | 0.107812 s | 0.108375 s | -0.14% |
| Godot | 1.088956 s | 1.078851 s | +0.74% |
| SQLite | 0.042495 s | 0.042206 s | +2.10% |

All 60 outputs passed runtime/debugger validation and audited reclamation.
All 24 measured PDB pairs were byte-identical. Godot won all four pairs; other
small effects were mixed. No general whole-suite speedup is claimed.

The initial Blender/Clang/LLD screen had mean gains of +1.31%, -0.41%, -0.19%,
respectively. Its 30 outputs passed all checks and reclamation, with 12/12
byte-identical measured PDB pairs.

## Godot confirmation

The fixed eight-pair repeat also won every pair. Baseline median was
1.084314 s; candidate median was 1.069258 s. Mean gain was 1.27%.

Pooling these two identical-candidate Godot batches: 1.084018 -> 1.072200 s
mean, **1.09% faster, 12/12 paired wins**. All 18 repeat outputs passed
runtime/debugger validation and audited reclamation; all eight measured PDB
pairs were byte-identical. Across retained-candidate paired runs: 108 outputs
validated/reclaimed and 44 measured PDB pairs byte-identical.

## Phase interpretation

Copy work moves between `pe-image-copy` and `pe-image-relocate`; compare their
sum. Six-app confirmation means, including both phases:

| App | Baseline | Candidate |
| --- | ---: | ---: |
| Blender | 41.382 ms | 31.980 ms |
| Clang | 22.080 ms | 18.442 ms |
| LLD | 12.746 ms | 10.144 ms |
| ripgrep | 1.668 ms | 1.536 ms |
| Godot | 35.916 ms | 29.743 ms |
| SQLite | 0.574 ms | 0.540 ms |

The initial Blender screen had a worse combined phase mean (41.139 -> 46.533 ms);
confirmation improved it. Phase noise and other link work make whole-process
confirmation necessary. Extra Godot confirmation repeated the phase reduction
(35.956 -> 29.758 ms).

## Rejected variants

No runtime code from either experiment is retained.

| Variant | Blender mean gain | Clang mean gain | LLD mean gain |
| --- | ---: | ---: | ---: |
| Prebind referenced external relocation targets | -1.15% | -0.97% | +1.24% |
| Batch relocation-free copies by object | -1.37% | -0.67% | -1.33% |

External prebinding scanned only live relocation jobs and preserved failures at
their original sites. Its setup/table cost increased relocation time on all three
apps: Blender 27.657 -> 32.189 ms, Clang 14.557 -> 17.571 ms, LLD 8.172 -> 9.765 ms.
This rejects that extra-pass implementation, not earlier binding as a future design.

Object batching reduced copy-phase time but made all three whole links slower.
Both rejected screens completed 30/30 fresh checks and audited reclamations,
with 12/12 byte-identical measured PDB pairs apiece.

## Chromium correctness check

The bounded check retained one output at a time: fresh runtime and live debugger
validation, independent rehash, audited reclamation, then the other binary.
Both links passed. All three DLL/PDB/import-library pairs were byte-identical;
all six artifacts (17,124,850,620 bytes total) were rehashed and reclaimed.

Baseline took 14.879068 s; the candidate took 14.886234 s. This single as-is-cache
pair is a correctness check, not an established Chromium speedup or RAD score.
The trace confirms the large-image serialized output path remains selected.
Private report: `perf-validation/pe-copy-single-output-chromium-ab/diagnostic.json`
(relative to the Windows workload root).

## Validation and private evidence

Retained source passed 13 unit tests, 61 reported Linux PE integration cases and
63 reported native Windows PE integration cases. Platform/tool-gated cases may
return without executing their body. Clippy with warnings denied and formatting
passed on both hosts. New tests cover repeated external aliases and section
targets under one/four workers, discarded undefined code, and relocation error
ordering; they also guard future binding experiments.

Baseline executable SHA-256:
`013c1ae1a81ab8b5b187ff65a0b89a217284e5e230b244fedfa9d5b73364dc39`.
Retained executable SHA-256:
`3dbc4c144fdcf18d4b5569b324a52bc5a5762102b572e9f805b5980bb3c7be45`.

Private paths relative to the Windows iteration state directory:

- Build: `runs/20260907-170120-825950/iteration.json`.
- Initial copy screen: `pairs/20260907-170201-656695/paired.json`.
- Six-app confirmation: `pairs/20260907-170758-278659/paired.json`.
- Eight-pair Godot repeat: `pairs/20260907-172304-130745/paired.json`.
- Rejected binding screen: `pairs/20260907-165230-607274/paired.json`.
- Rejected object-batched screen: `pairs/20260907-171643-561835/paired.json`.

Raw JSON, logs, patches and tools remain private. Compiled Windows artifacts
stay on Windows.

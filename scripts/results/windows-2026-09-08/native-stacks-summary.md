# Native CPU profiling and PDB experiments

Native CPU/page-fault profiling and headless stack export are now available through
`scripts/windows-cpu-stacks.md`. Two scheduling prototypes were measured and
removed. An allocation-reduction candidate was prepared and passed local checks,
but its native comparison was interrupted by SSH resets. No linker implementation
change or new speedup claim is published with this note.

## Native evidence

Captured one fresh Godot link and one fresh Blender link after separate warmups,
using Windows Performance Recorder with sampled CPU stacks, all page faults,
process/thread and image events. Release executable and PDB GUID/age matched.
Both links passed the existing native runtime/debugger checks; their output
artifacts were independently rehashed before reclamation. Full-stack exports
reported zero lost events for both traces.

PerfView resolved linker and Windows kernel symbols. A small private extension
exported full sampled stack ancestry after the built-in stack XML export failed
in headless mode. The working CSV and event exporters were unaffected.

Godot had 14,227 sampled CPU milliseconds and Blender 14,533. These are aggregate
CPU samples across workers, not elapsed link time. On Blender, the old `records`
helper accounted for 772 exclusive samples (5.31%) and 1,155 inclusive samples
(7.95%). These attributed samples motivated removing its temporary table from
embedded-type parsing; they are not a prediction of elapsed-time improvement.

The traces also confirmed PDB type processing beneath section-planning waits:
32 sampled milliseconds beneath Godot COMDAT selection, and 108 beneath Blender
COMDAT selection plus 65 beneath Blender ICF. Those counts only include type work
identified near the top of each sampled stack and are not complete phase costs.

Page-fault counts were 221,228 transition faults and 12,505 hard-fault events for
Godot, and 519,458 transition faults and 17,937 hard-fault events for Blender.
Almost all hard-fault events occurred during image/PDB output. The event counts and
kernel stacks do not imply that the linker was waiting on storage for the sum
of those events; this investigation does not attribute them to SSH.

## Rejected scheduling experiments

Both alternatives were screened against the published COMDAT baseline with one
warmup pair and four balanced measured pairs per application. All 40 links passed
native validation and reclamation audits; all 16 measured PDB pairs matched.

| Experiment | Application | Before mean (ms) | Candidate mean (ms) |
| --- | --- | ---: | ---: |
| Split the existing worker budget into separate type/section pools | Godot | 1022.441 | 1025.599 |
| Same split | Blender | 2067.426 | 2155.480 |
| One finite type-parse job per source in the shared pool | Godot | 1023.850 | 1035.593 |
| Same finite jobs | Blender | 2040.769 | 2032.061 |

The fixed split reduced available parallel throughput. Finite jobs did not
establish a target-wide improvement. Both implementations were removed, with all
samples retained. Neither experiment is pooled with the streaming parser results.

## Pending streaming parser comparison

The candidate reuses the existing validated CodeView record iterator in both
embedded-type parsing paths, avoiding a temporary `Vec<&[u8]>` before building
parsed type records. It remains uncommitted pending native performance evidence.

Its release build and SQLite runtime/debugger smoke check passed. The six-application
comparison disconnected after reporting Godot warmups and the first measured pair;
subsequent connection attempts reset before authentication. The remote process and
remaining report state could not be verified. The interrupted batch is not scored,
and must be inspected before starting another run. No samples or outputs from it
were deleted locally or remotely.

 Final timings have statistics and ETW disabled, full
PDBs and fresh output paths, with as-is OS caches. Audit, quiet-host checks, native
runtime/debugger validation and output reclamation are outside measured link time.
No RAD competitive score is inferred from a Bald-versus-Bald comparison.

## Validation and retention

Local PDB tests compare parallel and scalar type stream bytes and remapping tables.
Malformed/truncated records, namespace errors, collisions, record padding and
cross-record references are covered. The uncommitted candidate passed 36 PDB unit cases,
40 reported PE integration cases, formatting and Clippy with warnings denied.
Some integration cases are gated by platform/tool availability.

Raw ETL/XML/CSV/JSON data, logs, binaries and temporary profiler helpers remain
private. Only the recorder profile, headless exporter, usage instructions and this compact
note are published. The parser candidate remains a separate working-tree change.

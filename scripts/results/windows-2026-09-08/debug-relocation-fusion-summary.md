# Debug relocation/liveness fusion: measured and removed

Two implementations combined discarded-code detection with debug relocation.
Neither established an elapsed-link improvement on Godot or Blender, so both were
removed. The linker remains at the implementation published in `29058875`.

The preceding Godot profile attributed 216 instruction samples to symbol indexing
in `gc::dead_relocations`. That function scans debug relocations before
`relocate_debug_section` scans them again. The first prototype collected dead
offsets during relocation and cached liveness alongside the already-cached target
for adjacent relocation pairs. It retained all offsets, sorting and deduplication,
including unresolved targets, and used the original liveness scan on errors to
preserve diagnostic precedence. A second version selected const-generic GC/non-GC
loops once per section to remove the runtime mode check from each relocation.

## Native screens

Each prototype used the same immutable published baseline, one warmup pair and
four balanced AB/BA measured pairs per application. Full PDBs, fresh output paths,
as-is OS caches, and statistics/ETW disabled. Validation, hashing, idle settling
and reclamation are outside measured link time. These are separate experiments;
their candidate samples are not pooled.

| Prototype | Application | Before mean (ms) | Candidate mean (ms) | Mean reduction | Faster pairs | 95% paired difference interval (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Runtime GC mode | Godot | 1018.564 | 1031.482 | -1.27% | 1/4 | -28.227 to +54.063 |
| Runtime GC mode | Blender | 2008.322 | 2003.265 | 0.25% | 2/4 | -70.732 to +60.618 |
| Specialized loops | Godot | 1015.368 | 1016.658 | -0.13% | 1/4 | -11.625 to +14.204 |
| Specialized loops | Blender | 2006.570 | 2005.117 | 0.07% | 3/4 | -56.507 to +53.601 |

Intervals are Student-t intervals on candidate-minus-baseline paired times;
negative values favor the candidate. All intervals include zero. Removing work
from a sampled hotspot did not establish a total link-time benefit here. No
samples were trimmed. A read-only progress-log inspection at the end of the first
screen found the report already complete.

The screens did not justify full-suite confirmation or a refreshed RAD score.
No competitive claim is made from these Bald-versus-Bald measurements.

## Validation and evidence

Both candidates passed six local debug unit cases, 46 reported local PE integration
cases covering debug output, GC, COMDAT and ICF, formatting and Clippy with warnings
denied. Some integration cases are gated by tool/platform availability. The new
unit case covered AMD64/ARM64 relocation pairs, unsorted and duplicate dead offsets,
and discarded symbols with and without a resolved replacement definition.

Both native release builds and SQLite runtime/debugger smoke checks passed. All
40 screened links passed fresh runtime/debugger validation and independent artifact
rehash/reclamation audits. All 16 measured PDB pairs matched byte-for-byte. Each
candidate's 670 measured source files matched its local version after line-ending
normalization before reversion. Prototype source and tests remain in private
patches and native build snapshots; neither is retained in the linker.

Detailed reports, source snapshots and binary fingerprints are retained privately
on the test host. Only this compact results, method and validation summary is
published; raw logs, reports, patches, binaries and profiler evidence remain private.

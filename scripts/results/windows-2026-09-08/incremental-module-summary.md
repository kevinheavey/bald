# Windows incremental module, unwind and type updates

This extends the automatic `/INCREMENTAL` path. It introduces no new flag and
changes no ordinary full-link/RAD benchmark settings. Snapshot version BPEPAT03
invalidates older patch snapshots safely.

## Implementation

Changed direct COFF objects reuse checked symbol identities, output placements,
GC edges and resolved relocation targets. Relative relocation sites may move;
new bindings and moved base relocations remain full-link cases. `.xdata` uses the
shared incremental growth ladder. Existing `.pdata` records are located in the
sorted output by unique begin RVA and their complete relocated predecessor.
Function and unwind sizes may change while output slots remain stable.

Changed debug modules run through the production CodeView collector and PDB
module writer with saved type indices. This repairs scopes, procedure references,
C13 records, DBI contribution sizes and module sizes. Unique, module-owned type
payloads can change if their reference graph and deduplication remain stable;
type/hash streams are rebuilt with the normal writer. Equal-size streams update
only changed PDB pages. Resized streams use the normal MSF packer, including file
truncation after shrinkage. Unchanged modules and indexes are reused.

The original fixed-range C13 path remains available. Both kinds of edits can
share one transaction. All preparation and predecessor checks happen before any
image/PDB write; the existing invalidation and recovery protocol remains in use.

## Native measurements

Same retained release binary in both arms, existing output paths,
`/INCREMENTAL /OPT:NOICF`, full-link arm `BALD_CACHE=0`, patch arm persistent cache.
Original and edited objects alternate, using the actual source and captured
compiler command. Timing excludes compilation, input hashing, runtime/debugger
validation and evidence reclamation. These compare incremental edits with Bald
full relinks; they are not RAD scores or whole-build timings.

| Application and edit | Full median | Patch median | Speedup | Measured pairs |
| --- | ---: | ---: | ---: | ---: |
| Godot: whole-file source line shift | 1.008 s | 0.296 s | 3.40x | 6 |
| Blender: change floating-point exception mask in `main_signal_setup_fpe` | 2.016 s | 0.271 s | 7.45x | 2 |

The Godot medians pool all six final-binary pairs, including the slow sample.
Godot's confirmation samples were 0.293–0.304 s. A preceding two-pair run of the
same binary measured 0.817 s and 0.294 s; the slow sample is retained in the
private evidence and is not silently discarded. Both directions were repeated
in the confirmation run. Blender's two samples were 0.2706 s and 0.2707 s.
These measurements cover these particular edits, not arbitrary function/type
changes. Blender's changed `.text` bytes were checked independently.

All 22 links across the final Godot confirmation, its preceding run and Blender
passed native runtime/debugger checks. All eight measured PDB pairs matched.
Predecessor outputs were rehashed before replacement; final outputs were rehashed
before reclamation. The retained build's 675 source files match the local source.
Initial cache-building links were 1.288 s for Godot and 2.270 s for Blender,
versus full-link warmups of 0.995 s and 1.977 s. These setup observations are not
medians; the first measured edit repaid the observed setup overhead in the Godot
confirmation and Blender runs.

An earlier implementation rewrote the entire PDB and measured 0.900 s on Godot
and 1.406 s on Blender. The shipped path avoids gathering/repacking unchanged
streams when the changed streams retain their lengths.

Private final build: `runs/20260908-184614-680498/iteration.json`.
Private pair reports: `pairs/20260908-185035-547875/paired.json` (Godot
confirmation), `pairs/20260908-184636-758419/paired.json` (preceding Godot run),
and `pairs/20260908-184725-895826/paired.json` (Blender), all under
`D:\bald-workloads\.bald-iteration` on the benchmark host.

## Correctness and limits

All 24 incremental cases pass locally and on Windows, including chained edits,
AMD64/ARM64 function growth, sorted unwind updates, moved calls, unique type
changes, shared-type fallback, growing/shrinking MSF streams, mixed direct and
rebuilt-module updates, corruption recovery and byte equality to scratch PE/PDB
links. Native AMD64 tests execute changed return values. Related PE/PDB/GC/ICF
integration tests pass, along with 61 component tests, 20 Linux incremental tests,
strict Clippy, formatting and diff checks.

This remains partial parity. Symbol/section identity or address changes, slot
overflow, new relocation bindings, moved base relocations, new unwind records,
shared type edits, changed type graphs, new source names, embedded archive edits
and ICF still require full links. Compiler type-server PDBs retain the narrower
patch path. Only compact results are checked in; raw evidence and binaries remain
private.

# Incremental PDB type-index repair

Compiler-requested `/INCREMENTAL` now handles local type additions that renumber
later PDB modules. No new option is introduced. Snapshot BPEPAT05 invalidates
older snapshots safely; ordinary full-link/RAD benchmark settings are unchanged.

## Implementation

Replay preserves every original baseline type identity. The normal DFS/interner
merges the changed object against its original prefix, checks that the baseline
records remain present, then visits the unchanged tail in baseline order.
Saved TPI/IPI permutations let subsequent edits read those records directly from
the retained PDB, including removal or changes to newly introduced types and
reversion to the original allocation order. Exact record comparisons handle
deduplication against types formerly emitted by later modules. Aliases, missing
references, changed baseline payloads and invalid maps are rejected.

Unchanged module symbols and inlinee-line IDs are remapped in parallel using the
production CodeView parser. Global records, changed-module procedure references,
TPI/IPI and hash streams are repaired together. Cached object maps follow the
same permutation. Other objects retain code/debug patching, but their type-edit
proofs are retired until a full link refreshes allocation and ownership.

Type replay reuses parsing buffers and reserves table storage. Gathered type
streams retain their allocation rather than being copied record by record.
Adjacent dirty PDB pages are batched into writes up to 1 MiB without crossing
unchanged/reserved pages. Allocation changes use the normal MSF writer and
truncation; already rebuilt streams are moved into the repack rather than copied
again. New `--stats` phases separate loading, type replay, module/global repair,
PDB page assembly and output commits. No new diagnostic flag is needed.

## Validation

All 30 incremental integration tests pass locally and on Windows. Coverage
includes new local types ahead of later modules, deduplication against a later
type, chained changes/reversions, new inlinee IDs, unchanged modules' symbols and
inlinee lines, mixed object code/debug edits, global type-stream page growth and
shrinkage, and retired-proof fallback. Each supported intermediate result is
compared byte for byte with a scratch PE/PDB link; native fixtures execute their
expected results. Related PE/PDB/GC/ICF tests pass, as do 66 component tests,
strict Clippy, formatting and diff checks. Windows also passes all 42 PDB
component tests and the SQLite runtime/debugger smoke check.

## Native comparison method

The same retained release binary serves both arms, with existing output paths,
`/INCREMENTAL /OPT:NOICF` and `/PDBALTPATH:app.exe.pdb`. The fixed basename lets
both executables and PDBs match exactly across separate output directories and
still lets the native debugger find the adjacent PDB. Full links set
`BALD_CACHE=0`; incremental links retain their cache. Original and edited objects
alternate in four AB/BA measured pairs after one warmup pair per application.
Input hashes, native runtime/debugger checks and output audits are outside the
link timer. Every predecessor is rehashed before replacement, and final outputs
are rehashed before reclamation. These are Bald incremental versus Bald full
relinks, not RAD or whole-build scores.

Blender's actual `creator_signals.cc` edit stores the floating-point exception
mask in a volatile local before the existing `_controlfp_s` call. Code grows
from 66 to 73 bytes; a 12-byte modifier type shifts later type allocations.
This edit previously required a full link. Godot's retained regression edit adds
negative-result normalization after `widechar_main` in `_main`.

## Final native results

| Application/edit | Full median | Incremental median | Speedup | Pairs |
| --- | ---: | ---: | ---: | ---: |
| Blender: new volatile local/type renumbering | 2.009 s | 1.452 s | 1.38x | 4 |
| Godot: existing function-growth regression | 1.010 s | 0.301 s | 3.35x | 4 |

Blender patch samples were 1.4467, 1.4516, 1.4652 and 1.4525 s; Godot samples
were 0.3070, 0.3002, 0.3022 and 0.2994 s. All 20 final links passed native
runtime/debugger validation. All eight measured PE pairs and all eight PDB pairs
were byte-identical, checked before output replacement and independently audited
after completion. The final build's complete 677-file source inventory matches
the local source before and after measurement.

Warmup full/cache-building links were 1.000/1.254 s for Godot and 1.923/2.275 s
for Blender. These are individual setup observations, not medians. The first
measured edit repaid the observed setup overhead in both applications.

An initial correct implementation measured 1.723 s on Blender in two pairs.
Detailed profiling of a subsequent candidate attributed about 0.197 s to
baseline reconstruction and 0.583 s to type replay. Direct replay reduced those
phases to roughly 0.001 s and 0.50 s, respectively. Page-write batching did not
materially improve this particular Blender edit; it remains covered by byte
comparison across reserved free-page-map boundaries.

A preceding confirmation with an earlier binary recorded a 1.176 s Godot patch:
its output write/flush stage took 0.904 s, versus about 0.023 s in the other
samples, while type processing stayed steady. That report is retained separately
and is not pooled with the final measurements. The final confirmation had no
such outlier; occasional output-commit latency remains a limitation.

Private final build: `runs/20260908-212218-050725/iteration.json`.
Final comparison/audit: `pairs/20260908-212241-304944/{paired,compact}.json`.
Preceding confirmation (including the slow Godot sample):
`pairs/20260908-211050-358700/paired.json`. Initial correct diagnostic:
`pairs/20260908-204932-953450/paired.json`; detailed type profile:
`pairs/20260908-210120-830964/paired.json`. Paths are relative to
`D:\bald-workloads\.bald-iteration` on the Windows host.

## Remaining limits

This remains partial parity. Removing/changing an original baseline type during
renumbering, multiple type-graph edits, shared-type changes, global symbol/name
changes and the existing PE layout/relocation restrictions still take the full
link route. Newly added types may be removed or changed because they are outside
the fixed baseline. Other modules' type edits require a new full link after a
renumbering; their code/debug edits still patch. The new phase timings expose
occasional output-commit stalls rather than hiding them in type processing.

Only compact results are checked in. Detailed reports, source inventories,
hashes, logs and binaries stay private on the Windows host.

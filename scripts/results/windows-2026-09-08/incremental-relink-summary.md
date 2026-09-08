# Windows incremental relinking: shared null proofs and compatible object patches

PE links now support `/INCREMENTAL` and `--incremental`. Ordinary PE links remain
full links. `/INCREMENTAL:NO` disables the mode; `BALD_CACHE=0` disables cache reuse
while preserving an explicitly requested incremental layout for scratch comparisons.

This is substantial progress toward Linux parity, not a claim of full parity.

## Implementation

The unchanged-output path uses the existing Linux cache ledger, timestamp/content
proof, missing-library probes, output identity check and null-link commit. The PE
argument identity also includes working directory and `LIB`; compiler type-server
PDBs, Natvis inputs, definitions, resources and selected archive/thin members are
tracked. Separate output identity checks cover PDB/import-library/definition outputs.
Input-path renames require a full link because PDB module names contain those paths.
Dependency reports are restored from the ledger on successful fast paths.

PE contribution snapshots record semantic object shape, output placements, original
relocation-window fingerprints and ordered CodeView identity components. Compatible
AMD64 and ARM64 edits preserve relocated windows and update the PE/PDB GUID together.
Changed symbols, directives, relocation targets or CodeView records reject the patch.
Data fields consumed by header generation, including the resolved load-configuration
Size field, are protected even when reached through aliases.

Text, data and read-only data use Linux's deterministic incremental slot ladder.
Growth or shrinkage within the same slot can patch when symbol and relocation facts
stay compatible and neither PDB nor unwind metadata needs repair. Slack is refilled
exactly as in a scratch link, including ARM64 instruction padding.

Patch snapshots are versioned, checksummed and decoded with bounds/count checks.
The complete plan is validated before output mutation. Cache argument proofs are
invalidated before writes, output identities are rechecked on opened handles, and
cache proof publication happens last. Missing or incompatible snapshots fall back
to a full link. The size/mtime input trust boundary is the same as Linux's existing
cache; this does not detect a deliberate same-size, same-mtime input rewrite.

## Parity status

| Behavior | Windows status |
| --- | --- |
| Unchanged link and unchanged bytes with timestamp churn | Shared null-link path |
| Missing output/PDB, changed arguments, earlier library candidate | Full-link recovery |
| Compiler PDB changes, including invalid PDBs | Rechecked; normal full-link diagnostics |
| Fixed-size code/data edits with unchanged relocation windows | Patch; PE/PDB identity updated |
| Compatible size drift inside one slot, without debug/unwind repairs | Patch |
| PDB contribution resizing and changed CodeView records | Full link; further work needed |
| Windows unwind metadata edits and moved relocations | Full link; further work needed |
| ICF edits and archive edits | Full link |
| Positional input renames | Full link; PDB module-path updates need further work |
| External resource converters | Full link; directly emitted ordinary resources can null-link |

## Native comparison

Final native Windows measurements (four measured pairs per application):

| Application | Full link mean | Unchanged relink mean | Speedup |
| --- | ---: | ---: | ---: |
| Godot | 1,088.15 ms | 24.94 ms | 43.6x |
| Blender | 2,087.23 ms | 20.43 ms | 102.2x |

Every measured incremental sample was faster than its paired full link. All 20
links, including warmups, passed runtime/debugger validation and artifact audits;
PDB contents matched in all eight measured pairs. The final native build's 673-file
source inventory matched the source being published after newline normalization.

The initial link also creates the cache and contribution snapshot. In the single
warmup pair, Godot took 1.263 s with cache recording versus 1.069 s without it;
Blender took 2.294 s versus 2.004 s. These individual setup samples are not a stable
cold-link estimate. Reserving incremental slots can also enlarge output files.

Both arms use the same immutable candidate binary and the same incremental layout. The baseline disables caching; the
candidate retains its cache and output paths. One warmup pair followed by four
balanced AB/BA pairs per application. Statistics are enabled in both arms so every
full/null verdict is asserted. This instrumentation is included in process time;
input audits, quiet-host settling, runtime/debugger validation, output hashing and
reclamation are outside it. OS caches are as-is. No samples are trimmed.

These compare unchanged incremental relinking with a full link of the same layout.
They do not replace cold full-link RAD comparisons. Large-application edited-input
patch timings have not yet been measured.

## Validation

Nine new PE integration cases cover null/touch/recovery, earlier library candidates,
PE/PDB equality after code edits, slot-preserving growth, replaced PDB identities,
corrupt snapshots, dependency reports, ARM64, relocation targets and load-configuration
fields. The native MSVC type-server test now verifies a null link followed by correct
failure after the compiler PDB is corrupted while the object/archive stays unchanged.

Local PE debug/GC/ICF/COMDAT/compatibility tests and native PE tests passed. The 20-case
Linux incremental suite passed, as did 55 focused local unit tests, formatting and
Clippy with warnings denied. Platform/tool-gated cases are reported by their suites;
ARM64 output equality is checked without claiming ARM64 execution on the AMD64 host.

Detailed logs, candidate fingerprints, source snapshots and artifact audits remain
private. Only code, tests, usage documentation and this compact summary are published.

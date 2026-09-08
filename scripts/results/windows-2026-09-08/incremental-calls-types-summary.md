# Windows incremental calls, local type graphs and PDB page reuse

Extends compiler-requested `/INCREMENTAL` automatically, with no new option.
Snapshot BPEPAT04 safely invalidates the preceding snapshot format.

## Changes

Recognized AMD64 direct/indirect calls and ARM64 BL relocations can reuse target
bindings retained elsewhere in the same object. Original per-section call edges
must remain present, preserving GC reachability. Extra copies may be added and
removed. Symbol and section identities, non-call bindings and output addresses
remain checked. Regression fixtures exercise additional relocation records on
both architectures, chained edits and removal of the last original call edge.

New local CodeView graphs use the production DFS/interner seeded with the exact
preceding type prefix. They can reuse earlier records, reshape private records,
or grow/shrink the final type range while keeping other modules' indices stable.
Updated local maps are persisted for subsequent edits. A graph edit retires other
cached modules' private-type ownership proofs: a previously private type may now
have another user. Code-only updates still work; a later change to a newly shared
type falls back instead of corrupting unchanged debug information.

Logical PDB stream growth/shrinkage no longer repacks the whole file when every
stream retains its page count and the normal writer chooses the same page size.
Changed pages, zero padding and directory size fields match the normal writer.
Allocation changes still use the existing normal MSF repack and truncation path.

## Measurement method

Actual Godot/Blender source edits compiled with their captured compiler commands;
original and edited objects alternate. Both arms use the same retained release
binary, existing outputs and `/INCREMENTAL /OPT:NOICF`. The full arm sets
`BALD_CACHE=0`; the patch arm uses a persistent cache. One warmup pair precedes
four alternating AB/BA measured pairs per application. Compilation, input
hashing, runtime/debugger validation and output reclamation are outside timing.
These are Bald incremental versus Bald full relinks, not RAD or whole-build
scores. Standard full-link/RAD benchmark settings are unchanged.

Godot adds negative-result normalization immediately after `widechar_main` in
`_main`, on the existing source line. Blender duplicates the idempotent final
`_controlfp_s` call in `main_signal_setup_fpe`; that function grows from 66 to 81
bytes. The optimized Blender compiler output retains three relocation records,
so this app edit measures function growth; the two-architecture regression test
separately proves support for additional call relocation records.

## Native results

| Application/edit | Full median | Patch median | Speedup | Pairs |
| --- | ---: | ---: | ---: | ---: |
| Godot: actual `_main` function growth | 1.010 s | 0.301 s | 3.35x | 4 |
| Blender: extra exception-mask call | 2.017 s | 0.274 s | 7.35x | 4 |

All samples are retained: Godot patch times were 0.3194, 0.3011, 0.3017 and
0.2979 s; Blender patch times were 0.2734, 0.2752, 0.2731 and 0.2888 s. All 20
links passed native runtime/debugger checks and all eight measured PDB pairs
matched. Predecessors were rehashed before replacement; final outputs were
rehashed before reclamation. Independent report audits check every pair.

Warmup full/cache-building links were 0.995/1.249 s for Godot and 2.012/2.288 s
for Blender. These are individual setup observations, not medians. The first
measured edit repaid the observed cache-building overhead in both runs.

Before the page-count optimization, the same Godot source edit measured 0.858 s
incrementally in a two-pair diagnostic: logical stream resizing still caused a
whole-PDB repack. That diagnostic used an earlier candidate and is not pooled
with the final measurements.

Private final build: `runs/20260908-194627-584106/iteration.json`. Final pair
reports: `pairs/20260908-194729-494948/paired.json` (Godot) and
`pairs/20260908-194845-758329/paired.json` (Blender), under
`D:\bald-workloads\.bald-iteration` on the Windows host. The earlier Godot
page-repack diagnostic is `pairs/20260908-191832-135000/paired.json`; the rejected
Blender local-type case is `pairs/20260908-191921-786765/paired.json`.

## Validation and remaining limits

All 28 incremental tests pass locally and on Windows, including exact scratch
PE/PDB equality after intermediate graph and call edits. Native AMD64 fixtures
execute expected results. Related GC, ICF and PE/PDB integration tests pass;
62 component tests, strict Clippy, formatting and diff checks also pass. The
retained native build passes SQLite runtime/debugger validation, and its complete
675-file source inventory matches the local source.

New types that move another module's indices still require a full link. A
separate Blender edit adds a volatile local exception mask: code grows from 66
to 73 bytes and its type stream gains a 12-byte modifier record. This shifts
later modules' type allocation and correctly takes the full-link route; it is
not a performance win. Shared-type changes, new symbol/section identities,
unavailable bindings and the other documented layout restrictions also remain
full-link cases. This is partial incremental parity.

Only this compact summary is checked in. Detailed reports, hashes, logs and
binaries remain private on the benchmark server.

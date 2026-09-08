# Fixed-size incremental CodeView patches

The existing automatic `/INCREMENTAL` path now patches directly mapped C13 line
tables and source-checksum values in existing PDB module pages. It reuses unchanged
types, symbols and indexes. Source IDs, record structure, relocation addends,
pruned sections and content-sensitive debug COMDATs remain protected. Unsupported
edits use the full linker. No new environment switch or experimental mode exists.

Patch preparation verifies the old C13 ranges and a nonaliasing MSF directory
before modifying either output. Page-crossing writes and synchronized PE/PDB GUID
updates use the existing cache invalidation/commit sequence. Only real input files
get detailed patch records; embedded archive members retain the digests required
for GUID computation. Godot's patch snapshot fell from 64.1 MB to 0.86 MB when
unused archive-member records were omitted; Blender's resulting snapshot is 2.20 MB.

## Native comparison

These are Bald-only diagnostic comparisons, **not RAD scores**. Each replaces one
existing direct object with an object recompiled from real application source:
Godot 4.4.1's `platform/windows/godot_windows.cpp` and Blender 4.5.3's
`source/creator/creator_signals.cc`. Original compiler flags are retained apart
from the private object destination. Source files are restored after preparing
variants; captured inputs remain unchanged.

The timed edit is a comment insertion that changes source checksums without
changing machine code or types. Both arms use the same binary and
`/INCREMENTAL /OPT:NOICF`; the full-link arm uses `BALD_CACHE=0`, the patch arm
retains its cache and output. Link timings exclude source compilation, output
hashing and native runtime/debugger validation. Alternating AB/BA order, existing
outputs, as-is OS cache. This does not measure general code growth or type changes.

The exact final build, including the content-sensitive COMDAT guard, used one
warmup pair and two balanced measured pairs per application:

| Application | Full link median | Patch median | Speedup |
| --- | ---: | ---: | ---: |
| Godot | 1.007 s | 0.269 s | 3.74x |
| Blender | 2.021 s | 0.242 s | 8.36x |

All 12 links passed native runtime/debugger checks. All four measured PDB pairs
were identical. Predecessor outputs were independently rehashed before replacement,
and final outputs were independently rehashed before reclamation. The native
build's 673 source files match the local source inventory.

A preceding four-pair run of the same optimization before the final COMDAT guard
measured 1.006 s -> 0.264 s for Godot and 2.003 s -> 0.252 s for Blender.
All 20 links validated and all eight measured PDB pairs matched. Its initial
cache-building links were 1.239 s and 2.242 s, versus full-link warmups of 0.998 s
and 1.947 s. These setup costs are single observations, not medians; the first
compatible edit already repaid the observed setup overhead on both applications.

## Limits and correctness

A Godot whole-file line shift changed protected debug records and correctly took
the full-link path. It is not counted as a performance win. Function/contribution
growth with PDB or unwind repairs, changed types/symbols, relocated record layouts,
embedded archive edits and ICF remain outside this patch path.

The incremental suite has 18 passing cases locally and on native Windows,
including AMD64/ARM64 code and fixed-line edits, byte equality against scratch
PE/PDB links, large line tables crossing MSF pages, corrupted predecessor recovery,
archive fallback and protected exact-match debug COMDATs. Related GC/ICF/PDB tests,
61 component tests, 20 Linux incremental tests, strict Clippy and formatting pass.
Private binaries, manifests, hashes, logs and full per-sample evidence stay off Git.

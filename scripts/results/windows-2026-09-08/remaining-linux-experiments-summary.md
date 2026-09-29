# Remaining Linux-inspired Windows experiments

Output-page preparation, physical-core scheduling and a persistent parsed-COFF
cache were prototyped and screened separately. None justified a production
change, so the prototypes were removed and the scheduling policy kept unchanged.
The linker remains at the implementation published in `29058875`. These are not
updated RAD scores.

## Output-page preparation

The prototype reused the output mapping/prepopulation machinery to fault fresh
64–256 MiB image mappings while symbol resolution and relocation ran. It used
two background workers, reserved growth for base relocations, joined preparation
before publication/fallback and retained transactional cleanup. Existing outputs
kept their normal writer. No elapsed-link improvement was established, and the
prototype was removed.

## Physical-core scheduling

Windows topology discovery reported 16 physical cores, two SMT threads per core,
and equal efficiency classes. Two policies were tested using the same immutable
baseline binary: one logical CPU per core, and all physical cores plus one SMT
sibling on alternating cores. Affinity was queried and verified after every
change, and restored after each sample. This tests real core selection rather
than merely lowering the worker count.

Both policies regressed Godot. Blender's small apparent improvements had paired
intervals crossing zero. Neither justified changing the scheduling policy. The
single-processor-group diagnostic remains a private experiment, not a production
Windows topology implementation.

## Parsed COFF cache

The opt-in prototype persisted parsed symbol metadata, section names, droppability
and linker directives. Full input contents were fingerprinted, records were
versioned and checksummed, and borrowed input spans were bounds-checked during
restoration. Raw sections, relocations and auxiliary records still referenced the
current input. Cache publication used temporary files and atomic replacement;
cache failures fell back to normal parsing. Each invocation still resolved inputs,
selected archive members and regenerated outputs and PDBs.

The cache was explicitly enabled only for the candidate arm. One unmeasured
warmup populated it per application. Cache loading, content hashing, decoding and
publication remained inside measured process time. All ordinary full links used
cache-disabled controls. These results must not be compared directly with RAD
full-link results or presented as unchanged-output fast relinking.

A separate statistics-enabled diagnostic confirmed 3,863 Godot and 7,274 Blender
cache hits with zero misses, and passed fresh output validation. Those four
diagnostic links are excluded from timing results. The slowdown was not caused
by cache misses.

The warm-cache candidate regressed every measured pair: Godot by 16.59% and
Blender by 17.41%. This prototype does not justify a retained opt-in mode or a
cache-disabled control screen, because the feature itself is being removed.
Full unchanged-output and edited-object incremental relinking remain larger
separate projects; neither was implemented or measured here.

## Native screens

Each treatment used one warmup pair and four balanced AB/BA measured pairs per
application: full PDBs, fresh output paths, as-is OS caches, statistics/ETW off.
Idle settling, runtime/debugger checks, artifact hashing and reclamation are
outside measured link time. Different treatments are not pooled; no samples are
trimmed. Positive reduction favors the candidate. Intervals are paired Student-t
95% intervals on candidate-minus-baseline times.

| Treatment | Program | Baseline mean (ms) | Candidate mean (ms) | Reduction | Faster pairs | Paired difference interval (ms) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Overlapped output preparation | Godot | 1020.663 | 1024.450 | -0.37% | 1/4 | -17.234 to +24.808 |
| Overlapped output preparation | Blender | 2001.341 | 2012.026 | -0.53% | 0/4 | -8.143 to +29.513 |
| One logical CPU per physical core | Godot | 1016.294 | 1046.157 | -2.94% | 0/4 | +4.121 to +55.606 |
| One logical CPU per physical core | Blender | 2023.797 | 1992.677 | +1.54% | 3/4 | -85.545 to +23.306 |
| All cores plus half the SMT siblings | Godot | 1025.040 | 1031.452 | -0.63% | 1/4 | -8.197 to +21.021 |
| All cores plus half the SMT siblings | Blender | 2030.776 | 2011.712 | +0.94% | 3/4 | -109.477 to +71.349 |
| Warm parsed-COFF cache | Godot | 1022.886 | 1192.605 | -16.59% | 0/4 | +155.816 to +183.622 |
| Warm parsed-COFF cache | Blender | 2021.455 | 2373.484 | -17.41% | 0/4 | +311.930 to +392.130 |

## Validation

Output preparation passed local output unit and transaction tests, 46 reported PE
integration cases, formatting and Clippy with warnings denied. Native output
transaction tests passed eight cases. The native release build and SQLite
runtime/debugger smoke check passed.

The cache passed 21 local and native unit cases, including bigobj, auxiliary
records, directives, corruption, input-content changes and concurrent writers.
Its integration test compared executable/PDB bytes across disabled, cold and warm
cache links, deleted both outputs before a hit, changed an object while preserving
size and mtime, and recovered from a corrupt cache. It passed locally and natively.
The 47-case local PE debug/GC/ICF/COMDAT run passed with LLVM tools on PATH;
platform-specific cases remain gated. Formatting, Clippy with warnings denied,
release build and SQLite runtime/debugger smoke checks also passed.

The initial native concurrent-writer test incorrectly required every competing
cache replacement to succeed. Windows can deny replacement while a competing
handle is open; cache publication is deliberately best-effort. The corrected test
requires at least one successful writer and verifies that the final snapshot is
complete and decodable. No link failure is introduced by a failed cache write.

All 80 screened links passed fresh runtime/debugger validation and independent
artifact rehash/reclamation audits. All 32 measured PDB pairs matched byte-for-byte.
The output-preparation candidate's 670 source files and the cache candidate's 672
source files matched their local snapshots after line-ending normalization before
reversion. No screen justified full-suite confirmation or a new competitive score.

Detailed reports, prototype patches, source inventories and binary identities are
retained privately. Only aggregate results, method and validation are published.

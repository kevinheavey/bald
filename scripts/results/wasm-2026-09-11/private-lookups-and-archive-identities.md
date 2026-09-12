# Private lookups and archive identities (2026-09-12)

Wasm's private maps and sets now reuse the existing `hashbrown` dependency.
Public option fields remain standard-library collections. Input and symbol
traversal still determine resolution order; the maps are lookup indexes.

An eight-sample paired warm C++ ThinLTO screen (four threads, CPUs 24–31):

| Candidate | Elapsed | Instructions |
|---|---:|---:|
| Borrowed metadata + existing allocator | 66.08 ms | 292.23 M |
| Targeted LTO lookup replacement | 64.77 ms | 284.31 M |
| All private Wasm maps/sets | 62.62 ms | 278.52 M |

Output bytes match and warm cache object hashes/mtimes remain unchanged.
These are short development screens, not statistical acceptance bounds.

An additional regression test exposed a pre-existing correctness bug: different
archive members named `same.o` were assigned the same LLVM module identifier.
LLVM rejected the valid input. The shared archive parser now offers an opt-in
offset-bearing name, used by Wasm for both module identity and input order.
Other formats keep their previous names, representation and allocation sizes.
The offset prefix is written directly into the existing retained allocation.
This changes archive module identifiers and hence invalidates old ThinLTO keys;
the final candidate was measured with freshly populated caches.

The final `unique-package` screen has Bald/SDK LLD cold medians of
671.11/788.63 ms and warm medians of 65.48/46.62 ms. Both pass the C++ runtime
oracle; warm object hashes/mtimes are stable. Warm ThinLTO still loses.

Validation: 33 Wasm and two archive unit tests, strict clippy, and 60 randomized
runtime checks plus 24 duplicate-symbol controls pass. The duplicate-basename
integration test covers wasm32/64, native/full/ThinLTO, both weak-provider
orders and unchanged warm-cache objects, against Bald and LLD.

All 169 integration tests complete successfully using Clang/LLD 18 and Node
24.10 (nine optional-tool skips). The initially attempted newer SDK run exposed
test assumptions: Node's memory64 initial size now requires BigInt, and Clang
22 enables bulk memory by default. The tests now probe the former and explicitly
disable the latter in non-bulk cases. LLVM 22's assembler also emits an invalid
bounded table import (sets maximum-present but omits the maximum); its own LLD
crashes on that object. The table-index fixture now uses an unbounded import,
retaining its bounded local-table coverage. The SDK's remaining shared-library
reference failures are not declared fixed; logs preserve the failed run.

The earlier hashed native screen is exploratory because its first row overlapped
a short unit build; it is not used as clean acceptance evidence here. The prior
[eleven-row native comparison](borrowed-metadata-and-allocator.md) remains the
last complete clean native screen pending a final-candidate rerun.

[Records and replay helpers](private-lookups-and-archive-identities-records.tar.gz)
include package hashes, the paired measurements, final cache runs, test logs and
randomized results. Builds remain plain Rust release with the opt-in PGO LLVM
backend. Embedded LLVM experiments are separate and are not part of this change.

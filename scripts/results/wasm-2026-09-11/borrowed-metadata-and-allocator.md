# Borrowed metadata and the existing allocator (2026-09-12)

Follow-up to [runtime hints](rust-pgo-and-runtime-hints.md). `f04df5e8` borrows
metadata symbol names when a callback's entire string lies inside the retained
input slice. It reconstructs the view from that original Rust slice, retaining
its provenance and lifetime; temporary/upgraded strings are copied. No new
foreign ABI is needed. The generic metadata container defaults to owned names,
preserving PE and other legacy clients' existing ownership. Tests cover borrowed,
external, partially overlapping, empty and temporary callback storage, as well
as real LLVM 22 and producer-upgrade fallback.

The standalone Wasm executable also now uses `bald-bumpalloc`, the existing
magazine allocator already used by `bald --wasm`. There is no new allocator
implementation or external dependency. LLVM's C++ allocations remain unchanged.

An eight-sample paired warm C++ ThinLTO screen, four threads/CPUs 24–31:

| Rust build | Elapsed | Instructions | Peak RSS |
|---|---:|---:|---:|
| Before both changes | 69.66 ms | 316.78 M | 61,494 KiB |
| Borrowed names only | 68.02 ms | 312.86 M | 60,938 KiB |
| Borrowed names + existing allocator | 64.80 ms | 292.20 M | 62,114 KiB |

All three arms produce identical bytes and leave their cache objects unchanged.
A preceding borrowed-only A/B was 68.03 to 67.33 ms; this is a modest change,
not a major architectural gain. Allocation reuse adds the larger instruction
reduction. RSS is not uniformly lower than the previous Bald build.

A separate diagnostic trace totals 62.34 ms, including 13.33 ms input processing,
2.51 ms LTO preparation, 36.06 ms worker execution, 4.13 ms resolution and 4.48 ms
name emission. The 386-sample profile has no lost samples. LLVM GUID/MD5 work and
Rust hashing remain visible costs. These traces/profiles are not timing samples.

## Native Wasm and contemporary LLD

Six samples per metric, two warmups and two RSS samples, two threads/CPUs 24–25;
warm files, fresh output, no LTO or persistent cache. Compiler/postlink/runtime
checks and hardware counters are outside elapsed samples. The same input and
library hashes are checked before and after. All eleven cases pass their runtime
oracles; all new Bald outputs match the preceding Bald build byte-for-byte.

| Case | Before | Bald | SDK LLD | LLVM 23 LLD |
|---|---:|---:|---:|---:|
| JSON32 | 39.89 | 36.02 | 48.01 | 65.56 |
| JSON64 | 39.14 | 35.90 | 49.34 | 66.55 |
| Lua32 | 17.77 | 16.01 | 41.14 | 52.11 |
| Lua64 | 18.26 | 16.44 | 42.67 | 53.97 |
| Zlib32 | 10.95 | 9.83 | 38.19 | 54.76 |
| Zlib64 | 11.19 | 10.12 | 40.70 | 60.06 |
| WASI Lua32 | 13.86 | 13.00 | 31.67 | 29.87 |
| WASI zlib32 | 7.00 | 6.71 | 26.44 | 27.00 |
| Partial→final Lua32 | 6.11 | 5.95 | 8.02 | 15.75 |
| Partial→final zlib64 | 3.03 | 2.99 | 5.88 | 12.42 |
| Rust pulldown-cmark | 24.97 | 24.12 | 32.51 | 42.44 |

Times are milliseconds. LLVM 23 identifies itself as Ubuntu LLD 23.1.2; this is
the previously downloaded September 10 snapshot, not a claim about a final
upstream release. Its shared LLVM library and executable are fingerprinted.
Emscripten uses explicit `--no-stack-first` on Bald/LLVM23; SDK22 has that layout
by default but does not accept the negative option. WASI retains its captured
layout. The LLVM23 library search directory is identical across measured arms.
Each LLD uses its own unchanged output; cross-linker byte identity is not assumed.

Bald is ahead of both LLD builds in all sampled native rows and uses less RSS
than either. Small before/after differences remain descriptive, not acceptance
bounds. This screen does not cover tuned allocators or unrestricted defaults.

Package relocation/strict-selection checks, 52 isolated empty-root links,
six wasm32/64 full/ThinLTO integration tests, metadata/PE/allocator unit tests and
strict clippy pass. Full and ThinLTO, archive ordering, math/memory helper
preselection, fallback, wrapping and output preservation remain covered.

[Records, package identities, profile and replay helpers](borrowed-metadata-and-allocator-records.tar.gz)
preserve these results. Rust builds are still plain release; the backend uses
the opt-in PGO LLVM build. Warm ThinLTO still loses to SDK LLD's roughly 46 ms.
Fresh Rust PGO, that remaining warm gap, current tuned LTO competitors, WASI LTO
and other hosts remain unfinished. No world-fastest claim is established here.

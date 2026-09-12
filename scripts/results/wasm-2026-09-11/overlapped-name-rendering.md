# Overlap name rendering and validation (2026-09-12)

Audit correction (2026-09-13): these binaries predate the fix for
`--export-if-defined` selecting lazy archive definitions. Some Emscripten zlib
and SQLite outputs omitted the requested optional `fflush` export, despite
passing their execution checks. These historical timings are not sufficient
evidence of equivalent work on affected cases. See
[the corrected export audit and screen](conditional-exports-and-name-buffers.md).

Large C++ name maps can render while the immutable core module is validated.
Both jobs reuse the existing archive pool; no extra pool or unbounded worker
set is started. The route needs at least four workers, 128 KiB of core output
and 64 KiB of eligible mangled names. Smaller/serial/stripped links retain their
existing schedule. Partial links retain their original complete validation.

Only custom metadata is appended after the core check. The complete final
structure is still validated, including appended metadata and build IDs. A
pending body error is reported after structural errors, as before. Fatal-warning
handling and atomic output publication retain their order. No input cache,
compiler cache, validation cache or validation bypass was added.

## Paired screens

Plain release, same LLVM backend, four workers on CPUs 24–31; eight paired
samples per metric, two warmups/RSS. All output and warm-cache bytes match.

| Warm case | Before | Overlapped rendering |
|---|---:|---:|
| C++ | 46.578 ms | 44.741 ms |
| JSON32 | 56.785 ms | 54.339 ms |
| JSON64 | 56.684 ms | 55.153 ms |

The extra final structural pass costs about 1.5–1.8 million instructions and
0.4–0.8 MiB maximum-process RSS in this screen. Elapsed time improves on all
three rows. Starting validation before name-map construction was also tested,
but did not improve consistently; that wider prototype was removed.

Fresh Rust PGO, with the original optimized LLVM backend:

| Warm case | Earlier Rust PGO | Overlap + fresh Rust PGO | SDK LLD | SDK + rpmalloc |
|---|---:|---:|---:|---:|
| C++ | 46.331 | 45.204 | 47.841 | 45.392 |
| Lua64 | 34.842 | 33.925 | 35.674 | 33.939 |
| zlib64 | 19.115 | 18.739 | 25.598 | 24.872 |
| JSON32 | 56.430 | 52.972 | 54.668 | 53.131 |
| JSON64 | 56.322 | 54.775 | 54.522 | 53.877 |
| SQLite32 | 37.316 | 36.413 | 37.940 | 38.199 |

Times are milliseconds. The reference executables, allocator preload, runtime
checks and cache snapshots are recorded. LLVM 23 also runs every row (about
141–169 ms); its precise snapshot identity is unchanged from the preceding
reports. Every old/new Bald output is identical, every runtime check passes,
and cache hashes/mtimes remain unchanged. This is **not a comprehensive win**:
JSON64 still loses, and C++/Lua/JSON32 are effectively tied with tuned LLVM.

The optimized before/after comparison includes the fresh Rust profile and the
merged native-worker support, not just scheduling. The plain comparison above
isolates the scheduling change. All eleven native-Wasm control rows still beat
both SDK LLD and LLVM 23 with exact old/new Bald bytes and passing runtimes.

## Validation and identity

- 35 Wasm unit tests, strict clippy, 172 integration tests (nine optional skips),
  60 seeded runtime checks and 24 duplicate controls pass.
- A new wasm32/memory64 integration fixture exercises large names/code at
  1/2/4/8 threads, checks build-ID/output byte identity, then replaces a valid
  opcode with an invalid empty-stack drop. Every route rejects it and preserves
  the previous output. Its four/eight-worker traces confirm overlap ran.
- The structural/body error oracle includes malformed custom tails and duplicate
  sections. Package relocation and 52 isolated links without host LLVM pass.
- The independently arriving native-worker feature merged cleanly; its native
  regression and the merged LLVM reader/worker tests also pass.

Rust source key:
`7332161050c9a75c1b8cdbb6caa74ab5ece035ae49057e439d8fc58fa67d3d3f`.
Retained profile SHA256:
`03ae7f6de1d704648cb10460dcbcaa59c3ad5db7a63f80d05710f8191a522f1a`.
Training preserves 29,748 unchanged function records and 17,540 fresh records;
the existing RELR flag is retained. The global default profile is unchanged.

## Wider checks and LLVM cache-hit training

The additional SQLite fixture, excluded from training, passes native/full/thin
and warm-thin runtime checks. With the preceding first-epoch Rust candidate:
native 21.50/45.61/57.06 ms, full 5.56/6.50/6.45 s, cold thin 6.47/7.44/7.55 s,
warm thin 37.41/37.90/156.03 ms (Bald/SDK/LLVM 23). This broadens the application
coverage but the narrow warm lead is not a decisive win.

LLVM's original profile covered fresh links only. A separate experiment adds
four cold and sixteen cache-hit links from the existing Lua32/zlib32 and regex
32/64 training programs. C++/JSON/SQLite comparison applications stay excluded.
All warm training caches retain hashes/mtimes. The rebuilt SDK uses unchanged
LLVM sources and a separately recorded profile, SHA256
`058b1f927fb615bf20185d3831bec108ac3da253f32bc0889893a57ff6688f7f`.
It removes roughly 1–2 million warm instructions, but elapsed improvements are
small/mixed. The six-arm optimized screen retains both LLVM profiles; the table
above uses the original one. No automatic profile promotion is claimed.

[Raw records and replay helpers](overlapped-name-rendering-records.tar.gz)
include tests, sample-level timings, cache/input fingerprints, package/profile
identities, SQLite results and the rejected wider pipeline. Immutable packages
are under `/tmp/bald-wasm-hostlto.CvvsHG/names-validation{,-pgo,-warm-pgo}-package`;
the fresh Rust build is `/tmp/bald-wasm-rust-names.aqu1zo`.

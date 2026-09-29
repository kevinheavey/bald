# Compact resolution flags and one-shot stub activation (2026-09-13)

This increment retains the corrected conditional archive export behavior from
`0f53e1f1`. Stub dependency lists are consumed when activated: their symbols
become permanent roots, including across LTO retirement, so later extraction
rounds need not clone/reprocess the same lists. Stub keys remain present to
authorize imports. A separate correctness fix exports the synthesized
`__wasm_call_ctors` when requested conditionally, matching SDK22 and LLVM23.

The existing versioned JSON worker protocol now optionally accepts one
base32hex digit per symbol's five resolution bits. This replaces per-symbol
JSON integer values with a single string, preserving InputFile symbol order.
There is no new pointer ABI. A `packed_symbols` backend capability gates use;
old backends still receive ordered arrays or named maps. The worker checks
the exact count and canonical digit range before publishing output. It also
reserves the known resolution count before filling its native vector.

## Isolated development screens

Eight paired samples per metric, two warmups/RSS observations, four workers
on CPUs24–31, plain release Rust and the same optimized LLVM backend.
Outputs are byte-identical and existing cache bytes/mtimes stay unchanged.

| Change and case | Before ms | After ms | Instructions before → after |
| --- | ---: | ---: | ---: |
| Consume stub lists: C++ | 45.831 | 44.403 | 264.403M → 264.271M |
| Consume stub lists: JSON32 | 56.635 | 54.741 | 349.562M → 349.382M |
| Consume stub lists: JSON64 | 54.573 | 54.426 | 352.550M → 352.373M |
| Array → string: C++ | 44.279 | 44.009 | 264.279M → 261.473M |
| Array → string: JSON32 | 55.997 | 54.640 | 349.305M → 346.250M |
| Array → string: JSON64 | 54.984 | 54.686 | 352.378M → 349.291M |

Stub-list instruction savings are small; the larger elapsed differences should
not be attributed solely to avoiding clones. The encoding comparison uses the
same executable and identical backend files, toggling only the manifest
capability. The final vector reservation and invalid-bit serialization guard
were added afterward and are not credited with the isolated encoding result.

## Optimized warm comparison

Fresh Rust PGO; same pristine SDK LLVM profile. Eight pairs per metric, two
warmups/RSS observations, four workers on CPUs24–31. All requested exports match
both references, all runtime checks pass, and old/new Bald outputs and caches
are byte-identical. LLVM23 is the previously pinned September10 snapshot.

| Case | Bald ms | SDK22 ms | SDK22 + rpmalloc ms | LLVM23 ms |
| --- | ---: | ---: | ---: | ---: |
| C++ | 44.007 | 47.883 | 48.124 | 157.577 |
| Lua64 | 33.172 | 35.642 | 34.187 | 157.821 |
| zlib64 | 18.926 | 25.728 | 25.202 | 140.326 |
| JSON32 | 53.809 | 55.028 | 53.608 | 169.007 |
| JSON64 | 55.024 | 55.787 | 53.898 | 169.843 |
| SQLite32 | 37.390 | 38.342 | 38.032 | 157.249 |

This still is not a comprehensive win: JSON32 is roughly tied with the tuned
SDK, JSON64 loses, and the smaller positive margins need broader confirmation.
Do not pool this screen with earlier runs or infer a global allocator ranking
from individual noisy observations.

## Validation and identity

175 integration tests pass with nine optional skips, plus 36 Wasm unit tests,
11 LLVM integration/unit tests and strict clippy. Package tests check named,
array and packed encodings produce identical objects, and reject invalid
counts, out-of-range/lowercase/control/non-ASCII digits without changing
previous output. Embedded and isolated compilation agree for full/ThinLTO and
wasm32/64; repeated calls and optional-capability fallback remain covered.

The final optimized package also passes 52 isolated links without host LLVM,
60 seeded runtime checks, 24 duplicate-definition negative controls and forced
two-round full/ThinLTO retirement with exact output and unchanged warm caches.
All eleven native/partial-final fixtures beat SDK22 and LLVM23 in the separate
six-pair, two-worker screen, with matching requested exports and runtime checks.

Rust training uses the existing native corpus, Lua/zlib and separate regex
fixtures, now against the packed-capable backend. It retains 29,748 unchanged
and 17,534 fresh records. C++ iostream, JSON and SQLite comparison sources are
excluded, with runtime-library overlap acknowledged. Repository-wide PGO
artifacts remain unchanged.

Source/toolchain key:
`68426a0176a34ca02e4806aff473968b8cdb2ed132144da6023eae25c34315ca`.
Rust profile SHA256:
`5b50f26e91447cb94c4bc8f4cf4b0372928b999d2552c15ea40314c7c6ab6be1`.
Immutable optimized package:
`/tmp/bald-wasm-hostlto.CvvsHG/packed-pgo-package`.
Training/build root: `/tmp/bald-wasm-rust-packed.600fYI`.
Raw samples, commands, cache/input identities and tests are retained in the
adjacent `packed-resolutions-records.tar.gz`.

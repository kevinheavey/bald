# Matching optimized WASI backend and wider sweep (2026-09-12)

Audit correction (2026-09-13): these binaries predate the fix for
`--export-if-defined` selecting lazy archive definitions. Some Emscripten zlib
and SQLite outputs omitted the requested optional `fflush` export, despite
passing their execution checks. These historical timings are not sufficient
evidence of equivalent work on affected cases. See
[the corrected export audit and screen](conditional-exports-and-name-buffers.md).

This screen uses commit `c154bff3` with a fresh Rust profile and separately
optimized Emscripten/WASI LLVM backends. It does **not** use the subsequent heap
policy or concurrent-metadata prototype. Binaries are immutable scratch packages;
the repository-wide default Rust profile is unchanged.

## WASI Lua

Four workers, CPUs 24–31, identical captured compiler inputs and SjLj options.
Three samples per metric for fresh/full and cold/ThinLTO, five for warm/ThinLTO;
two warmups and two RSS samples. Compiler and runtime checks are outside timing.

| Link | Bald | WASI SDK 33 LLD | LLVM 23 snapshot |
|---|---:|---:|---:|
| Full, fresh | 2,583 ms | 5,050 ms | 3,047 ms |
| Thin, cold | 1,479 ms | 3,016 ms | 1,919 ms |
| Thin, warm | 783 ms | 1,580 ms | 1,090 ms |

All outputs pass the Lua Node runtime fixture. Warm objects retain hashes and
mtimes; input and library hashes remain unchanged. Bald outputs are 847,964 bytes
full and 858,512 bytes thin, smaller than either reference. These are combined
results of the bounded hint closure, matching producer identity and host/Rust
optimization—not an isolated attribution to any one change. WASI's ThinLTO
sysroot includes full-LTO components, so a warm cache does not remove all compiler
work. The earlier two-round, non-PGO, incorrectly identified backend loses and is
retained in the records rather than being relabeled.

WASI LLVM is revision `4434dabb69916856b824f68a64b029c67175e532`, producer
`22.1.0-wasi-sdk`, built by Clang 18 with host ThinLTO. Its profile SHA256 is
`b9152c3a81956a6a24d54b8c40a467c5d014f46d692120389fe3f44e8224ffbe`.
Training uses the existing zlib full/thin direct/partial acceptance plus a small
SjLj fixture. Lua is excluded from this **LLVM backend** training. Rust training
does include Emscripten Lua/zlib32 plus the existing native corpus and separate
regex C++; do not call WASI Lua wholly independent of all training.

## Emscripten, fresh LTO

Four workers, CPUs 24–31; three samples per metric, two warmups/RSS. All eight
rows run their application checks and beat both references. LLVM 23 receives
`--no-stack-first` to match the older SDK's data-first default; Bald receives the
same explicit flag. The SDK does not accept that negative flag. The rejected
preflight before this normalization is retained, not timed as a successful link.

| Application | Bald | SDK LLD | LLVM 23 snapshot |
|---|---:|---:|---:|
| Lua64 full | 2,001 ms | 2,314 ms | 2,468 ms |
| Lua64 thin | 798 ms | 980 ms | 1,161 ms |
| zlib64 full | 380 ms | 640 ms | 841 ms |
| zlib64 thin | 160 ms | 269 ms | 428 ms |
| JSON32 full | 1,995 ms | 2,441 ms | 2,739 ms |
| JSON32 thin | 1,181 ms | 1,343 ms | 1,477 ms |
| JSON64 full | 2,011 ms | 2,451 ms | 2,750 ms |
| JSON64 thin | 1,201 ms | 1,366 ms | 1,493 ms |

JSON is excluded from these profiles. Lua/zlib64 are excluded width variants,
not independent application sources: their 32-bit versions train the profiles.
Runtime libraries overlap even between different applications.

## Native and cache controls

All eleven native/partial-final/Rust rows beat SDK LLD and LLVM 23, with identical
old/new Bald bytes and passing runtime checks. Examples: Rust pulldown-cmark
19.56/32.54/42.53 ms and WASI zlib 5.95/26.68/26.50 ms. The explicitly no-debug,
stack-first, unmerged-data shared Wild contract is 4.97 ms Bald, 25.42 ms SDK LLD
and 6.20 ms Wild HEAD. That limited supported contract is not general Wild
compatibility or a comparison that silently discards debug information.

The C++ cache screen is 660.6/782.9/949.8 ms cold, but 47.55/47.39/155.74 ms warm.
Warm is effectively tied with SDK LLD, not a win. Additional six-sample warm
application screens expose more work:

| Warm ThinLTO | Bald | SDK LLD | LLVM 23 snapshot |
|---|---:|---:|---:|
| Lua64 | 37.37 ms | 38.74 ms | 157.03 ms |
| zlib64 | 18.56 ms | 25.13 ms | 140.65 ms |
| JSON32 | 55.99 ms | 53.80 ms | 167.17 ms |
| JSON64 | 66.23 ms | 55.34 ms | 169.40 ms |

Warm and fresh outputs match per linker; cache objects are unchanged. JSON64
samples are variable (58–78 ms), and subsequent diagnostic traces are faster;
the losing screen must not be replaced by a favorable trace. Heap-policy and
concurrent-metadata follow-ups are separate experiments.

The fresh Rust source key is
`88c0b40fb82e57f736df967b39ec918d6a1dbeeeb143dd7c92903f4600666b09`;
retained profile SHA256 is
`c52fcdc3aadaf6599791c6fb15915711c99bdd94f67eeff054e7a6a0f617f4d7`.
Training retains 29,748 unchanged records and takes 17,470 fresh records. The
profile-use build includes the existing RELR link flag, so this is not PGO alone.

[Records, profiles, build/package identities and replay helpers](optimized-wasi-and-application-sweep-records.tar.gz)
preserve the results. LLVM 23 is the previously checksum-verified September 10
`069ef0e7cb36` apt snapshot, not a final 23.1.2 release. RSS is a maximum-process
high-water mark, not simultaneous whole-process-tree memory. These single-host
screens do not establish comprehensive or world-fastest status.

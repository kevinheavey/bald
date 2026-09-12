# Name scheduling and bounded runtime-hint closure (2026-09-12)

Large C++ name maps now demangle on the existing archive pool. The route needs
at least 64 KiB of eligible mangled names and more than one existing worker;
small maps retain the serial walk. Indexed collection preserves output order,
literal debug names and serial demangler behavior. No new pool is created.

An eight-sample paired warm C++ ThinLTO screen, four threads on CPUs 24–31,
measures 49.41 ms before and 47.47 ms after. Instructions stay approximately
279 million; output bytes and cached-object hashes/mtimes match. A second screen
measures 48.79 to 47.45 ms. These are descriptive optimization screens, not a
comprehensive win: the SDK LLD warm baseline remains around 45–46 ms.

The previously rejected validation-pool-reuse experiment was briefly screened
alongside name scheduling. Its incremental gain was small and the prior
confirmation inconclusive. That prototype was removed; it is not shipped here.

WASI Lua diagnostics exposed two full compiler rounds. Speculatively selected
atan2 bitcode contains an atan intrinsic, but the old one-pass hints did not
inspect newly selected helpers. The existing input frontier now inspects each
new module once before compilation. Candidate providers and the original whole
list's byte budget are frozen before hint filtering. Native providers are never
skipped and unrelated helpers remain lazy. Normal post-codegen extraction and
necessary later compiler rounds remain authoritative.

A cos → sin → exp regression fixture takes three rounds on the old binary and
one on the candidate, returns 42 and leaves unrelated tan bitcode lazy. It covers
wasm32/64 and full/ThinLTO. WASI Lua likewise drops from two rounds to one in a
diagnostic trace. Those trace times are not uncontended benchmark evidence.

The WASI SDK builder also preserves its exact `-wasi-sdk` producer suffix, in
addition to the compiler revision. Without that identity LLVM rebuilds embedded
IR symbol tables. Recipe 6 invalidates old SDK build stamps. Emscripten retains
its source-default suffix. An optimized matching WASI backend and a fresh Rust
profile are still being built; neither is claimed as a measured win here.

Validation: 170 integration tests pass (nine optional skips), 60 randomized
runtime checks and 24 duplicate controls pass, 34 Wasm unit tests and strict
clippy pass. Serial/parallel name bytes match with one, two and four workers.
The forced-retirement full/ThinLTO fixture still executes at least two necessary
rounds with exact output bytes and unchanged warm caches. Package relocation,
strict selection, output preservation and 52 isolated-root links pass. Six SDK
builder tests and ten LLVM tests with the matching WASI compiler/backend pass.

[Records and replay helpers](name-scheduling-and-runtime-hint-frontier-records.tar.gz)
retain the screens, diagnostic traces and test logs. No 128-block campaign was
used. Remaining LTO comparisons must pass before claiming comprehensive wins.

# First-epoch resolution and remaining warm-cache gaps (2026-09-12)

Audit correction (2026-09-13): these binaries predate the fix for
`--export-if-defined` selecting lazy archive definitions. Some Emscripten zlib
and SQLite outputs omitted the requested optional `fflush` export, despite
passing their execution checks. These historical timings are not sufficient
evidence of equivalent work on affected cases. See
[the corrected export audit and screen](conditional-exports-and-name-buffers.md).

Three small changes reuse existing mechanisms:

- Preserve the unresolved-symbol frontier before the first unwrapped LTO round,
  processing newly selected IR definitions/references incrementally. Immediately
  after code generation, return to full recomputation: generated definitions can
  retire, and speculative runtime roots must not survive merely because they
  were once needed. Wrapped links retain full recomputation throughout.
- Instantiate the existing generic archive-member index with hashbrown's hasher
  for dense integer IDs. Input/member order, not hash iteration, selects winners.
- Share `bald`'s existing Linux one-shot heap policy with `bald-wasm`. Library
  callers and LLVM subprocess entry points do not acquire this process policy.

No new scheduler, dependency, persistent cache, or production benchmark driver
is introduced. The expanded unit oracle compares incremental and reconstructed
needs over forty module additions, with native arrivals and dirty transitions.
An additional wasm32/64 full/thin test covers escaped symbol names and wrapping.

## Optimized warm screen

Before is `862a35e8` with its retained Rust profile; after uses the changes above
and a fresh retained Rust profile. Both use the same unmodified Emscripten LLVM
backend from the preceding report. Four workers on CPUs 24–31, eight paired
samples per metric, two warmups and two RSS samples. Runtime checks are untimed.

| Warm ThinLTO | Before | After | SDK LLD | SDK + rpmalloc | LLVM 23 snapshot |
|---|---:|---:|---:|---:|---:|
| C++ | 47.270 | 46.533 | 47.628 | 46.448 | 156.967 |
| Lua64 | 37.372 | 35.980 | 37.094 | 38.612 | 157.948 |
| zlib64 | 19.611 | 19.378 | 25.372 | 24.864 | 141.051 |
| JSON32 | 58.716 | 57.439 | 55.281 | 53.040 | 169.095 |
| JSON64 | 57.420 | 57.612 | 55.765 | 54.005 | 169.887 |

Times are milliseconds. Instructions decrease on all five rows: 251.86 →
247.11, 175.62 → 170.28, 63.03 → 60.76, 325.03 → 319.60 and 327.57 →
322.07 million. Elapsed improvements are modest and JSON64 is flat. Maximum
process RSS rises by about 0.6–1.7 MiB. This is **not** a comprehensive win:
warm C++ ties tuned LLVM and both JSON rows still lose.

Every old/new Bald output is byte-identical. Tuned/standard SDK output bytes
match. All application checks pass and every cache object's hash and mtime is
unchanged. The two SDK arms use the same executable and environment wrapper;
only the explicitly recorded rpmalloc preload differs. LLVM 23 is the previously
verified September 10 snapshot, not a final-release claim.

Separate plain-release screens isolate the changes. The fast-ID-hasher screen
removes roughly 5–6 million instructions from each C++/JSON row. Adding the
first-epoch frontier to that candidate gives C++ 46.692 → 45.954 ms, JSON32
57.873 → 57.448 and JSON64 58.707 → 57.572. These independent screens are not
pooled with the optimized comparison or presented as independent application
replications. Heap-only gains were small/mixed.

## Controls and rejected experiments

All eleven native-Wasm rows still beat SDK LLD and LLVM 23, with exact old/new
Bald bytes and passing runtimes. For example, Rust pulldown-cmark is
18.78/32.16/42.46 ms and WASI zlib is 5.74/26.42/25.99 ms.

The full integration suite passes 171 tests (nine optional skips); stress adds
60 runtime checks and 24 duplicate controls. Wasm's 34 unit tests and strict
clippy pass. Full/thin forced-retirement fixtures still require at least two
compiler rounds, produce identical output and preserve warm caches. Relocation,
strict selection and atomic output-preservation tests pass; 52 isolated links
pass with no host LLVM available.

A four-block native ELF control is descriptive only: mid9 −0.11%, musl +7.97%,
w10 +1.04%, w6 +0.53%, w8 +1.90%. The small musl samples vary substantially
between blocks. These results do not justify promoting the exploratory Rust
profile globally; the repository's default profile remains untouched.

Two subsequent plain-release scheduling prototypes were removed after paired
screens: four-worker large-body validation (JSON32 57.18 → 58.31 ms), and
existing-pool generated-object parsing (JSON32 improved, JSON64 58.68 →
60.64 ms). Both passed unit checks and preserved measured output/cache bytes,
but neither established a consistent latency improvement. Their patches and
results are retained separately; neither is in the candidate above.

## Identity and replay

Source key: `1c1864b316320374f235d5676cabd7b89bcd65b72a84f2835031592fd3dd7a8c`.
Retained Rust profile SHA256:
`e4cfce611858243f91e3b4b8c2b5a344cd25931a658a718c3aad025f6007388c`.
Training keeps 29,748 unchanged function records and 17,470 fresh records;
its application selection is unchanged from the preceding report. The use
build includes the existing RELR flag, not PGO alone.

[Raw records and replay helpers](first-epoch-frontier-and-warm-screen-records.tar.gz)
include per-sample measurements, commands, cache/input fingerprints, package
identity, tests, profile identity/training and rejected prototype patches.
The immutable optimized package is
`/tmp/bald-wasm-hostlto.CvvsHG/ir-epoch-pgo-package`; the fresh Rust build is
`/tmp/bald-wasm-rust-epoch.7Ls5Qc`. SQLite is being evaluated separately and is
not part of the five-row screen above.

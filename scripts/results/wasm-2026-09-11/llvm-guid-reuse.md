# Reuse LLVM ThinLTO symbol GUIDs (2026-09-13)

The opt-in Emscripten LLVM22 SDK patch reuses values the link already computes.
A module-local vector supplies the same GUIDs to both summary passes. The existing
global-resolution entry memoizes its IR-name GUID for subsequent passes; both
IR-name assignment sites invalidate it. A differing IR spelling follows the
original hash calculation. LLVM's exact hashing/mangling semantics are preserved,
including valid zero GUIDs. There is no new global map, persistent cache,
input-validation shortcut, or application optimization-level change.

`scripts/build-wasm-llvm-sdk.py --thinlto-guid-reuse` applies the pinned patch
before atomic source publication and fingerprints it in both source and SDK.
Patch failure leaves no published source. Patched/pristine or changed-patch reuse
is rejected. The default and producer-matched WASI SDK remain pristine; this
option currently supports only the pinned Emscripten revision. Git is required
only for the optional patch application.

## Attribution and hardware variability

The preceding caller-participation change helps, but another short JSON64/8
screen loses:65.000ms versus SDK63.539/tuned64.581ms. Do not erase that result.
Diagnostic phase traces and hardware counters show a substantial clock effect:
roughly243–259M total cycles, but aggregate clock rates around2.6–2.8GHz on
64–69ms runs versus3.3–3.4GHz on52–57ms runs. Input and LTO preparation/worker
phases account for much of the variation. This is correlation from diagnostic
runs, not permission to discard slow acceptance samples or proof that frequency
explains every loss. The governor remains unchanged (schedutil).

A per-module-only prototype removes9–11M user instructions and improves all nine
plain attribution rows, but its32-pair tuned comparison remains marginal:
62.803ms versus62.425ms, only13/32 paired wins. It is superseded, not declared
a comprehensive win.

Adding reuse in the existing global-resolution entries removes roughly13–16M
instructions compared with pristine LLVM, using identical optimized Rust:

| Warm case | Workers | Before ms | Global reuse ms | Before M instructions | Reuse M |
| --- | ---: | ---: | ---: | ---: | ---: |
| C++ | 8 | 44.138 | 39.963 | 231.186 | 218.452 |
| C++ | 4 | 39.685 | 37.621 | 230.185 | 217.448 |
| C++ | 2 | 42.165 | 40.311 | 229.899 | 217.148 |
| JSON32 | 8 | 50.767 | 49.798 | 300.120 | 284.450 |
| JSON32 | 4 | 48.213 | 45.059 | 299.139 | 283.498 |
| JSON32 | 2 | 52.190 | 49.319 | 298.810 | 283.188 |
| JSON64 | 8 | 53.899 | 51.361 | 302.612 | 287.019 |
| JSON64 | 4 | 48.849 | 45.839 | 301.645 | 285.988 |
| JSON64 | 2 | 51.815 | 48.970 | 301.357 | 285.680 |

Eight pairs per metric, two warmups/one RSS, CPUs24–31, exact before/after output
bytes and cache hashes/mtimes. These prototypes retained the original host
profile with changed-function counters discarded; they are attribution only.

## Fresh-profile candidate

Train LLVM again with the patch, using the same Lua32/zlib32 full/ThinLTO and
separate wasm32/64 regex corpus (12 successful runs). C++ iostream, JSON and
SQLite comparison sources are not trained; shared runtime-library overlap is
acknowledged. The final profile-use build has no stale/hash-mismatch warnings.

| Four-worker warm case | Bald ms | SDK22 ms | SDK22+rpmalloc ms |
| --- | ---: | ---: | ---: |
| C++ | 38.976 | 47.253 | 45.790 |
| Lua64 | 31.475 | 35.127 | 34.370 |
| zlib64 | 17.141 | 25.719 | 24.911 |
| JSON32 | 46.126 | 57.818 | 52.736 |
| JSON64 | 47.562 | 55.348 | 53.981 |
| SQLite32 | 31.692 | 37.692 | 36.309 |

Eight pairs per metric, two warmups/RSS. LLVM23 is also measured and slower in
all six rows. Runtime, requested exports, corrected-baseline exact Bald bytes,
SDK/tuned-SDK bytes and cache/input integrity pass.

All nine two/eight/default-worker screen rows lead too. The previously unstable
JSON64/8 row is48.769ms versus tuned55.159ms in that eight-pair screen.
Its separate32-pair confirmation is49.771ms versus SDK56.089/tuned55.094ms:
30/32 and29/32 paired wins, median paired ratios0.869 and0.897. The unchanged
caller-participation Rust binary with pristine LLVM is51.088ms in that same
confirmation. No routine128-block campaign is used.

The global-reuse prototype passes176 integration tests (nine skips), all12
LLVM adapter units, and the new regression covering escaped/ordinary IR names,
prevailing definition order, exported summaries, wrapping and per-linker
cold/warm output equality in wasm32/64 full/ThinLTO. Eight SDK builder tests pass.
Final-package regression/fresh-LTO/WASI results are recorded separately.

## Reproduction

Patch SHA256:
`bc57cb3084627d8f7b6cd9269e7b4ca2a84eeab596d1d335f9238c83bd4ad2f0`.
Clang18 profile:
`3b37152f85a26a4d45f727ad9dcaf8d790368d33e4e3de2433dbe8ed3aa2350a`.

Training SDK: `/tmp/bald-wasm-guid-training.akvH9t`.
Optimized SDK: `/tmp/bald-wasm-guid-optimized.XXK5Cd`.
Final Emscripten package: `/tmp/bald-wasm-hostlto.CvvsHG/guid-pgo-package`.
Its Rust executable is byte-identical to `caller-pgo-package`:
`90cdac94c4b350c317740ab14f5bcbc771143b66306c6f27639faad4bfe01d93`.
The retained Rust profile/source key are documented in
[caller participation](caller-participation.md). Repository-wide PGO is unchanged.

`llvm-guid-reuse-records.tar.gz` retains both weaker prototypes, the prior losing
caller thread screen, diagnostic phases/counters, all final warm/thread samples,
training/profile identity, test logs and the exact merged LLVM profile.
Use `--thinlto-guid-reuse` for both instrumentation and profile-use SDK builds,
and the recorded Clang18/host ThinLTO settings. This is scoped package evidence,
not a universal or other-object-format fastest-linker claim.


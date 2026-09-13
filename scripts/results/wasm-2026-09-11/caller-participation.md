# Let the one-shot Wasm caller participate (2026-09-13)

The explicit CLI worker budget now includes the calling thread in its existing
archive/name/validation pool, using Rayon's built-in `use_current_thread`.
This avoids install handoffs and creates N−1 helper threads for an N-worker
budget. It is not extra parallelism, a second executor, a cache, or a name-based
routing rule. Automatic sizing/placement is unchanged.

Rayon leaves the caller registry installed. The pool therefore uses the existing
`bald-process-lifetime` owner, only for this explicit one-shot route.
Ordinary reusable `run` calls retain scoped destruction; callers already inside
a Rayon executor also use a scoped pool. No new unsafe code or shared native
pool-policy changes. A unit test checks repeated scoped calls, nested executors
and exact caller/worker budgets at1/2/4/8 workers.

## Evidence

A three-arm plain release screen isolates the previous candidate, pool retention
alone, and caller participation plus retention. Eight pairs per metric, two
warmups/one RSS sample; CPUs24–31; pristine existing LLVM backend in every arm.
All outputs match exactly; warm cache hashes/mtimes remain unchanged.

| Warm case | Workers | Before ms | Retention alone ms | Caller ms |
| --- | ---: | ---: | ---: | ---: |
| C++ | 8 | 44.784 | 49.577 | 44.753 |
| C++ | 4 | 41.907 | 42.393 | 40.725 |
| C++ | 2 | 43.507 | 44.230 | 43.863 |
| JSON32 | 8 | 56.876 | 56.358 | 52.826 |
| JSON32 | 4 | 51.152 | 51.201 | 49.740 |
| JSON32 | 2 | 55.420 | 53.865 | 56.258 |
| JSON64 | 8 | 53.789 | 55.927 | 52.918 |
| JSON64 | 4 | 51.898 | 51.381 | 50.915 |
| JSON64 | 2 | 54.544 | 54.469 | 53.520 |

Retention alone is inconsistent, and two-worker elapsed results are mixed.
The final implementation retains only caller-participating pools, not ordinary
automatic/scoped pools.

Fresh Rust PGO, with unchanged native/Lua32/zlib32/regex training (not the C++,
JSON or SQLite comparison sources), gives this optimized four-worker screen:

| Warm case | Caller ms | SDK22 ms | SDK22+rpmalloc ms |
| --- | ---: | ---: | ---: |
| C++ | 40.740 | 47.184 | 45.543 |
| Lua64 | 31.910 | 35.878 | 34.450 |
| zlib64 | 17.292 | 25.447 | 24.789 |
| JSON32 | 49.019 | 56.305 | 52.059 |
| JSON64 | 49.912 | 55.467 | 53.868 |
| SQLite32 | 32.573 | 38.070 | 36.891 |

Eight pairs per metric; two warmups/RSS samples. LLVM23 is also measured and
slower throughout. Runtime/requested exports, exact corrected-baseline outputs,
SDK/tuned-SDK equality and cache integrity pass.

The previously unstable eight-worker JSON64 row gets32 paired samples:
caller51.267ms, previous optimized Bald52.608ms, SDK56.209ms,
tunedSDK55.617ms. Paired median ratios are0.914 and0.925 against SDK/tuned;
28/32 and27/32 wins respectively. This is substantially more consistent than
the earlier19/32 and21/32. Both older batches remain in
[the full prior matrix](competitive-tail-matrix.md); they are not erased.

39 Wasm units and strict clippy pass. The prototype passes all176 integration
tests (nine skips). Broader final-package checks are recorded separately.

## Reproduction

Rust source/toolchain key:
`ef0ea955923d5791f618c6ac74294fbd7c9a1f7e7c73ca12ab62cf4ac35f67b5`.
Build/training root: `/tmp/bald-wasm-rust-caller.DKuGEP`.
Retains29,748 unchanged and17,546 fresh records. The repository-wide PGO
profile is unchanged; use the archived retained profile and recorded RELR flag
with a source-key check, then package those binaries via `--binaries-dir`.
Package: `/tmp/bald-wasm-hostlto.CvvsHG/caller-pgo-package`.

`caller-participation-records.tar.gz` includes the plain attribution screen,
optimized warm screen,32-pair confirmation, lifecycle/test logs, exact build key,
training identity, retained profile and package manifest. These results support
the scoped Wasm package, not a universal fastest-linker claim or native ELF
profile promotion.


# GNU hashing and dynamic-symbol parallelism

This experiment compares changes against the previously qualified Bald V2,
not against Mold or Wild. Output and timings use ext4 at
`/tmp/bald-symbol-ideas`; caches are disabled, outputs recreated, worker
processes drained, and paired trial order balanced. Input pages are warm.
`bench.py` records commands, binary hashes, raw samples and bootstrap intervals.
A baseline/candidate ratio above 1 means the candidate is faster.

## Experiments

- `v1`: four-byte GNU hash, parallel string-offset prefix and symbol emission
  from 4,096 symbols, parallel final copies. Fresh PGO. A confirmed xplr
  regression prompted removing the parallel final copies.
- `v2`: serial final copies; development build with explicitly stale counters.
- `v3`: parallel emission/prefix only from 131,072 symbols; uninitialized
  disjoint output slots avoid the serial zero-fill pass. Development build
  with explicitly stale counters.
- `v4`: same source as v3, freshly trained, source-matched PGO. 24 pairs across
  13 cases. Single-thread scale/API cases improved 2.7%/1.6%; automatic-thread
  large cases were inconclusive. A cargo-udeps loss did not repeat in an
  independent 40-pair check (`v4-confirm.json`). API auto remained inconclusive
  with a roughly 3% slower point estimate. This does not establish a useful
  automatic-thread improvement from parallel emission.

The rejected parallel implementation is retained in `parallel-experiment.patch`
for future investigation, rather than left enabled in production. It preserves
symbol order, incremental recording, deterministic error selection, and checked
string-offset overflow. Correctness passed before rejection; performance is the
reason for rejection.

`emission-diagnostic.json` isolates instrumented old/new emission, using the
same development profile. These are diagnostic timings, not shipping-binary
qualification. Large API emission improved, but smaller tables regressed and
later output work absorbed much of the gain. `v1-profiles.json` provides coarse
phase timings. Instrumentation is absent from production source.

`hash-bench.rs` compares the production four-byte recurrence with a scalar
reference. `hash-micro.csv` contains 10 alternating trials per name length.
At 64/256 bytes the median kernel speedups were about 1.59x/1.79x. These are
kernel results, not whole-link speedups.

## Retained candidate: v5

Only the four-byte GNU hash is enabled. PGO was freshly trained against this
source, retaining matching unchanged-function counters. The seven-row
instruction-count gate's worst delta was +0.003327% (gate ceiling +1.5%).
Binary, profile and source hashes are recorded in `manifest.json`.

`v5.json` contains 24 paired trials on 13 cases:

| Case | Baseline/candidate ratio | 95% interval | Conclusion |
| --- | ---: | ---: | --- |
| API, one thread | 1.0070 | 1.0012–1.0117 | 0.7% speedup |
| API, automatic threads | 1.0237 | 0.9838–1.0596 | Inconclusive |
| 262,144 symbols, one thread | 1.0143 | 0.9988–1.0284 | Inconclusive |
| 262,144 symbols, automatic threads | 0.9489 | 0.8871–1.0005 | Inconclusive |

All nine other rows were inconclusive. There were no statistically resolved
losses, which is not proof of zero regression. The near-boundary automatic
262,144-symbol result received an independent 40-pair check in
`v5-confirm.json`: ratio 1.0198, interval 0.9870–1.0546. The one-thread repeat
was also inconclusive (0.9989, interval 0.9772–1.0090). Do not select the more
favorable trial or label these synthetic cases wins. All focused benchmark
outputs matched the baseline byte for byte.

## Scope

This is a focused optimization study. It does not replace the previous full
corpus competitor scorecard or establish full-corpus ext4 wins over Mold/Wild.
The final corpus check is a single correctness pass, not repeated timing runs.

## Final correctness checks

- 144/144 captured links passed on ext4. All 135 non-LTO outputs were
  byte-identical to the qualified baseline. Nine full-LTO outputs passed ELF
  validation; compiler-generated temporary names preclude byte comparison.
- Four application startup checks passed (xplr, sysbench, both Valkey strata).
- 115 integration tests and six unit tests passed. These include GNU-hash
  runtime lookup, TLS/COMMON/ABS symbols, 32-bit output and incremental relinking.
- The 262,144-symbol differential test matched GNU ld's exported symbol surface;
  both the executable and GNU-hash DSO ran successfully.
- Clippy with warnings denied, all 357 crate-size checks, and `git diff --check`
  passed. The PGO source key matches the final source.

See `corpus-verification.json` and `validation-*.txt` for evidence.

## Lossless profile storage follow-up

The exact 17,513,032-byte profile is now stored in a 3,744,155-byte gzip archive
(78.6% smaller). Decompression preserves SHA-256
`342906e77691ce4c3afd3c1fd1f41f834b7b5578e16407e42ed7934742534250`.
A clean release rebuild from that archive reproduced the qualified v5 binary
byte for byte. No benchmarks were repeated because the executable is unchanged.
`profile-storage.json` records the archive identity and source-key migration;
`manifest.json` continues to describe the original measurement provenance.

Relative to the profile at the original Git HEAD, function records increased
from 28,398 to 52,505 and zero-counter records from 24,518 to 46,015. About 89%
of the extra records are all-zero. Both profiles include compile-time dependency
code; the current one contains 13,759 records whose names identify selected
build dependencies (`syn`, `quote`, `proc_macro2`, `serde_derive`,
`thiserror_impl`), versus 6,470 previously. This is evidence of build-profile
contamination, not a measurement of precisely how many bytes each cause added.
The compiler/toolchain identity also changed between those profiles.

The training script previously merged profiles from compilation and linker
training in the same directory. It now isolates these phases and merges only
linker runs. A controlled test makes both phases emit profiles and verifies
that only linker counters are installed. The current measured counters remain
untouched. The retention helper iterates fresh records rather than appending
old profiles, so its implementation does not accumulate obsolete records on
every retraining. Zero-counter deletion is not used: its earlier trial changed
the optimized binary and would require separate qualification.

Ten storage/source-key/retention tests and shell syntax checks pass. The new
archive satisfies the 10 MiB file limit. The 13 pre-existing oversized result artifacts were subsequently removed at
the user's request; the repository-wide size guard now passes. Recovery identities
are recorded in `../removed-artifacts-2026-09-20.json`.

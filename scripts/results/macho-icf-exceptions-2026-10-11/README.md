# Mach-O exception-aware ICF

Mach-O code folding compared instructions and their relocations without
comparing the function's compact-unwind personality or catch table. Clang
can produce identical instructions for handlers of different exception
types. Folding those functions changes which exceptions they catch.

The fix adds exception metadata and its resolved dependencies to the
existing code-folding comparison. Matching handlers still fold, including
callers of matching handlers. Local type identities stay distinct. Borrowed
catch-table ranges, exact inline signatures for common tables, and screening
of code that cannot fold limit the added work. Exception records fit in a
64-byte cache line on this host, and the common target list reserves exactly
the capacity it uses. Full ICF keeps catch tables
intact unless weak definitions, dead stripping, ordering, or incremental
slots require data atoms. Signing also reuses the exact digest of full zero
padding pages after checking every byte.

The measured candidate is `8581a8a526490b3d414ca5c2c9271b07e8f38e00`;
the baseline is `33e8ecf6ef7def9ef09ac041f1bed65b78fac1f1`. Both use
`scripts/build-release.sh -p bald`. Main advanced to `6f3fcaf4` before this candidate commit. That main update
adds benchmark documentation and artifacts only; it changes no build input.

`validation.json` and `validation.tar.gz` retain 24 arm64/x86_64 cross-link
checks and their source, object, image, symbol, and test-log evidence. The
baseline fails the identity checks; the candidate and LLVM preserve distinct
identities. LLVM conservatively leaves matching handlers from one translation
unit separate, while Bald also folds those matches. Every code-signature
page of all 12 candidate images is independently checked with Python SHA-256.
The two new integration regressions fail against the original debug binary.

119 selected integration tests and 14 unit tests pass. Some existing
integration tests require native macOS and return early on Linux; the new
identity regressions execute cross checks for both architectures here and
include a conditional native exception-execution check. Clippy passes for
all seven affected crates with all targets and warnings denied. Crate-size,
wildcard-import, formatting, and whitespace guards pass.

`reproduce.py` compares nine full-link workloads using 3,000 balanced,
randomly ordered pairs each, warm inputs, one Rayon worker, `BALD_CACHE=0`,
and `--no-fork`. These are valid same-type handlers or ordinary code, so
both arms must produce byte-identical outputs and pass fold-address oracles.
Three Callgrind instruction measurements per arm precede all timed samples.
Callgrind software instruction counts do not measure native SHA acceleration.
The declared latency margin is 1%, with Holm correction at suite alpha 0.025.
An inconclusive comparison permits a fresh fixed 4,000-pair follow-up at
alpha 0.025, without pooling or early stopping.

`measurements.raw.json.gz` retains all final samples and artifact identities;
`measurements.json` omits individual samples for readability. `verdict.json`
records the result and limits. `experiments.raw.json.gz` and `experiments.json`
retain rejected intermediate experiments, including slower implementations;
they are not pooled into the final verdict. Some intermediate experiments
identify uncommitted drafts and are retained as diagnostic history rather
than reproducible final-build evidence.

Build the two named revisions in separate clean worktrees, then run:

```sh
python3 scripts/results/macho-icf-exceptions-2026-10-11/validate.py /path/to/baseline/bald /path/to/candidate/bald
python3 scripts/results/macho-icf-exceptions-2026-10-11/reproduce.py /path/to/baseline/bald /path/to/candidate/bald --baseline-revision 33e8ecf6ef7def9ef09ac041f1bed65b78fac1f1 --candidate-revision 8581a8a526490b3d414ca5c2c9271b07e8f38e00 --rounds 3000 --output /tmp/measurements.raw.json
```

These are Linux cross-link measurements, not native macOS runtime or
large-project performance results. Native exception execution remains
unverified in this environment.

All nine cases clear the margin in the final suite; no follow-up is used for
this build. The slowest point estimate is +0.58%, and full ICF on the combined
exception object is 1.90% faster. These are bounded costs, not zero-overhead
claims. Final latency changes and 95% paired confidence intervals:

| Workload | Change | 95% CI |
| --- | ---: | ---: |
| cold-plain-300 | +0.304% | [+0.107%, +0.503%] |
| all-plain-tiny | -0.547% | [-0.802%, -0.292%] |
| all-plain-300 | +0.067% | [-0.124%, +0.259%] |
| dedup-plain-300 | +0.011% | [-0.174%, +0.196%] |
| all-eh-clones-300 | +0.330% | [+0.149%, +0.512%] |
| dedup-eh-clones-300 | +0.584% | [+0.402%, +0.765%] |
| all-eh-unique-300 | -0.073% | [-0.260%, +0.115%] |
| all-eh-combined-300 | -1.895% | [-2.129%, -1.661%] |
| dedup-eh-combined-300 | +0.197% | [-0.046%, +0.442%] |

After timing, main advanced to `f5deba61` with ELF partial-link and script
changes. Merge `5d1bd73c` changes no Mach-O crate or regression source. The
rebuilt executable passes the 119 integration checks, clippy, and 24 cross-link
checks again. All 12 candidate images match the measured fix byte for byte
when using the same install name. `postmerge-validation.json` and its archive
identify that executable and retain these checks. The timing data remains
attributed to `8581a8a5`; the merged executable was not retimed.

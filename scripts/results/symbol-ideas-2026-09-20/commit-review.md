# Commit/push readiness review

Historical review (before the lossless-storage follow-up below).

Decision: the code is a reasonable commit candidate, but do not push the full
pending tree as-is. No new correctness defect was found in the reviewed diff.
The existing performance claims must retain their filesystem and binary scope.

## Validation

- Workspace-wide `cargo fmt --all -- --check` and
  `cargo clippy --workspace --all-targets --locked -- -D warnings` passed.
- Additional branch-chain, merge-GC and routing integration suites: 27 passed.
- Eight affected-crate test suites: 45 unit tests passed.
- Benchmark scorecard and captured-app harness checks passed; modified shell
  scripts passed `sh -n`.
- The previous final candidate validation remains applicable: 144 corpus links,
  135 byte-identical non-LTO outputs, four startup checks, 121 tests and the
  large-symbol GNU ld differential/runtime check. No Rust changes in this review.

## Push blocker

`scripts/check-git-size.py` fails. The new PGO profile is 17,513,032 bytes,
above its 10 MiB limit. It also reports 13 older tracked files above the limit.
`scripts/test-all.sh` invokes this guard before running its validation suites.
Resolve artifact storage explicitly; do not silently exempt the new profile
or remove historical evidence merely to make the check pass.

An experimental `llvm-profdata merge --sparse` reduced the profile to 2,234,328
bytes, but changed the optimized executable SHA-256 from
`1122d692934d889869f19274be89f69f17a8459ad6b973ef702b37ef0ddf44e6` to
`35f24bf061da24109415e40c40cdf5f35e9e5cf98e0be7018b32f4f3adc825fc`.
It is therefore not a transparent packaging fix and was discarded. The original
profile and validated binary were restored. A lossless storage solution should
preserve profile bytes and avoid invalidating the existing benchmark evidence.

The 161 currently untracked files total approximately 90.8 MB, primarily
benchmark evidence. Review that artifact set deliberately when staging.
The rejected parallel-emission prototype is an archived patch, not enabled code.

The scripts index had two stale links to the earlier benchmark campaign;
these now point to final qualification. No commit or push was performed.

## Subsequent resolution of the new-profile blocker

The exact profile is now stored as a 3.57 MiB gzip archive, with automatic,
validated materialization and training/selection support. A clean rebuild
reproduced the same qualified executable. See `profile-storage.json` and the
README follow-up. The new profile no longer violates the size guard; its 13
pre-existing artifact violations remain. No commit or push was performed.

## Final artifact cleanup

At the user's request, the 13 older oversized artifacts were removed from the
current tree. Their Git revision, sizes and hashes remain in
`../removed-artifacts-2026-09-20.json`; historical documentation links now target
that retained revision. Git history was not rewritten. The Git-size and
crate-size guards pass. Earlier no-commit statements above describe the review
stage, before the user's subsequent commit/push instruction.

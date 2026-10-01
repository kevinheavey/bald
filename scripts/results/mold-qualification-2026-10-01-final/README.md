# Full Mold qualification: 84 of 84 cases won

Bald at `9c6f77b1` (its sources match `7c84d2a3`, which only the benchmark
runner has since changed): the shipped PGO build (sha256 `b25eeb83...`,
profile `0da9ebdf...`), against the same PGO build of upstream Mold `a9c709b8`
(sha256 `562dff54...`) as the [earlier run today](../mold-qualification-2026-10-01/README.md),
on all 21 workloads of Mold's README benchmark, fresh and reused outputs, with
and without fork: 84 cases, same runner and reference linker. Every case's
paired 95% interval clears parity; `--require-wins` passes.

- Geometric mean Mold/Bald over the 84 cases: 1.467 (earlier today 1.475).
- Lowest interval bounds: firefox-release fresh fork 1.122 [1.029, 1.172],
  chrome-release-x86_64 fresh no-fork 1.086 [1.049, 1.146],
  chrome-release-arm64 reused no-fork 1.064 [1.052, 1.088] and
  firefox-release fresh no-fork 1.141 [1.062, 1.186]. The lowest bound is
  1.029 (earlier today 1.003; 09-30 1.056). The Chrome and Firefox release rows
  remain the narrowest.

[All 84 cases](cells.md), with the earlier run's ratio beside each. The
[report](qualification.json) keeps every sample, round order, validation
record and host control; its resolved-input listing is reduced to per-arm file
counts.

## What changed since the earlier run

`3c309b81` keeps huge-page arena blocks for pools narrower than four workers,
`7c84d2a3` retrains the profile, and `9c6f77b1` changes the runner: setup
results are cached one file per entry under a stable key, which cut the
run's setup time from about 17 minutes to 3.5 (22 minutes in all, from about
50). The new cache held only two `godot-release` entries at the start, so almost every rival and
reference check was performed, not reused. One session, with `--reference`
set to rustup's `gcc-ld/ld.lld`.

# Full Mold qualification: 84 of 84 cases won

Bald at `ee4ed048`, the shipped PGO build (sha256 `7faa2045...`, profile
`8fe19134...`), against the same PGO build of upstream Mold `a9c709b8`
(sha256 `562dff54...`) as the [09-30 run](../mold-qualification-2026-09-30/README.md),
on all 21 workloads of Mold's README benchmark, fresh and reused outputs, with
and without fork: 84 cases, same runner and reference linker. Every case's
paired 95% interval clears parity; `--require-wins` passes.

- Geometric mean Mold/Bald over the 84 cases: 1.475 (09-30 1.487).
- Lowest interval bounds: chrome-release-x86_64 reused no-fork 1.052
  [1.003, 1.073], firefox-release fresh no-fork 1.050 [1.006, 1.150],
  firefox-release fresh fork 1.102 [1.036, 1.158] and firefox-release reused
  fork 1.119 [1.053, 1.198]. The lowest bound is barely above parity (09-30:
  1.056); these Chrome and Firefox release rows are the narrowest and noisiest,
  so rerun them in a separate session before acting on them.

[All 84 cases](cells.md), with the 09-30 ratio beside each. The
[report](qualification.json) keeps every sample, round order, validation
record and host control; its resolved-input listing is reduced to per-arm file
counts.

## What changed since 09-30

Every commit on main since `4728a666` is in this build, including
`d2d02e4d` (per-section class bytes at parse), which added 9.6% instructions to
the small `musl` link, and `6f47bdee`, which removed that cost by checking
for symbol versions once per parsed object. The profile was retrained after the
fix. One session, run with `--reference` set to rustup's `gcc-ld/ld.lld`.

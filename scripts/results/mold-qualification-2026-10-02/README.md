# Mold README suite (2026-10-02): 80 of 80 completed cases won

Bald at `b7438558` (sha256 `61541108...`, Rust 1.99.0) against the PGO build
of Mold `b7d67b02` used in the
[previous run](../mold-qualification-2026-10-01-newpins/README.md) (sha256
`e70d0648...`), on the 21 workloads of Mold's README benchmark, fresh and
reused ext4 outputs, with and without fork; 12 rounds, the same runner,
corpus and `ld.lld` export reference.

**This is not a full qualification**, for the same reason as before: Mold
refuses to link `chrome-debug-arm64` (a valid input whose call to a static
function needs a thunk to a section offset), so that workload's four cases
have no result and the report is `complete: false`. Bald won all 80 cases
that ran; every paired 95% interval clears parity.

- Geometric mean Mold/Bald over the 80 cases: 1.525, against 1.491 in the
  previous run.
- Firefox release, the previous run's narrowest workload, rose in every cell
  (fresh no-fork 1.090 -> 1.328, fresh fork 1.092 -> 1.424, reused no-fork
  1.336 -> 1.592, reused fork 1.168 -> 1.486): its links use
  `-z pack-relative-relocs`, whose `.relr.dyn` sizing no longer re-bins the
  link (`9f2ea62b`).
- Lowest interval bounds: chrome-release-x86_64 reused no-fork 1.057
  [1.014, 1.105] (previously 1.071), chrome-release-x86_64 reused fork 1.079
  [1.059, 1.147], blender-release reused no-fork 1.214 [1.067, 1.290] and
  godot-release fresh no-fork 1.178 [1.067, 1.202].

[All cases](cells.md), with the previous run's ratio beside each. The
[report](qualification.json) keeps every sample, round order and host control;
its resolved-input listing is reduced to per-arm file counts.

# Full Mold qualification: 84 of 84 cases won

Bald at `f7997a83`, the shipped PGO build (sha256 `d95fd519...`, profile
`11e39fcd...`), against a PGO build of upstream Mold `a9c709b8` (sha256
`562dff54...`, built by `scripts/build-mold-pgo.sh`) on all 21 workloads of
Mold's README benchmark, fresh and reused outputs, with and without fork: 84
cases, same runner and reference linker as the
[09-27 evening run](../mold-qualification-2026-09-27-evening/README.md).
Every case's paired 95% interval clears parity; `--require-wins` passes.

- Geometric mean Mold/Bald over the 84 cases: 1.487 (09-27 evening 1.470).
- Lowest interval bounds: firefox-release fresh no-fork 1.153
  [1.056, 1.204], chrome-debug-arm64 reused no-fork 1.137 [1.069, 1.181] and
  godot-release reused no-fork 1.202 [1.071, 1.252].
- Closest by point estimate are the Chrome release cases (fresh fork on
  x86-64 1.111, reused no-fork on arm64 1.135 and x86-64 1.138).

[All 84 cases](cells.md), with the 09-27 ratio beside each. The
[report](qualification.json) keeps every sample, round order, validation
record and host control; its resolved-input listing is reduced to per-arm file
counts.

## Caveats

- The rival is a PGO build of a newer Mold than 09-27's `99d79c42`, which may
  not have been PGO; the comparison is not like for like.
- Bald changed between the two runs (every commit since `a86fd2f8`, plus a
  retrained profile), so the movement is not attributable to one change.
- One session, run with the scripted command line and `--reference` set to
  rustup's `gcc-ld/ld.lld` (the system `ld.lld` fails the CREL probe).

# Full Mold qualification: 84 of 84 cases won

Bald at commit `a86fd2f8`, the shipped PGO build (sha256 `a36ccd01...`),
against Mold 2.42.1 (`99d79c42`) on all 21 workloads of Mold's README
benchmark, fresh and reused outputs, with and without fork: 84 cases, same
host, runner and reference linker as the [morning run](../mold-qualification-2026-09-27/README.md).
Every case's paired 95% interval clears parity; `--require-wins` passes.

- Geometric mean Mold/Bald over the 84 cases: 1.470 (morning 1.446,
  09-24 1.439).
- The morning's inconclusive case, chrome-release-arm64 reused no-fork, is
  now 1.095 [1.064, 1.129] (was 1.013 [0.963, 1.034]).
- Lowest interval bounds: libmergedlo.so-release fresh no-fork 1.137
  [1.055, 1.344], chrome-release-arm64 reused fork 1.101 [1.064, 1.150] and
  no-fork 1.095 [1.064, 1.129].

[All 84 cases](cells.md), with the morning ratio beside each.
[The report](qualification.json) keeps every sample, round order, validation
record and host control; its resolved-input listing is reduced to per-arm
file counts.

## What changed since the morning run

- `254376b0` COMDAT discard masks without a serial regroup (Chrome debug
  resolve about 90 ms faster).
- `39b39df8` no per-file `MADV_RANDOM` on large links' mapped inputs (warm
  links up to 3.5% faster, cold-input links up to 5.5x).
- `06a496d9` the PGO profile trains and is scored on Chrome arm64 release;
  the AArch64 paths had been cold, and the old profile linked that case 6%
  slower than the new one.
- `48e71423` ICF folds applied to placements in parallel.

Chrome rows moved most: Chrome release x86-64 fresh no-fork 1.089 to 1.240,
reused no-fork 1.057 to 1.150; Chrome debug arm64 reused no-fork 1.046 to
1.133.

# Mold README suite (2026-10-03): 80 of 80 completed cases won

Bald at `4cea8a81` (sha256 `c3ca9248...`, Rust 1.99.0) against a PGO build of
Mold `b7d67b02` (sha256 `fc80d239...`), on the 21 workloads of Mold's README
benchmark, fresh and reused ext4 outputs, with and without fork; 12 rounds,
the same runner, corpus and `ld.lld` export reference as the
[previous run](../mold-qualification-2026-10-02/README.md). The Mold source is
unchanged, but its binary is new: the scorecard run before it retrains Mold's
profile and rebuilds it in place.

**This is not a full qualification**, for the same reason as before: Mold
refuses to link `chrome-debug-arm64` (a call to a static function that needs a
thunk to a section offset), so that workload's four cases have no result and
the report is `complete: false`. Bald won all 80 cases that ran; every paired
95% interval clears parity.

- Geometric mean Mold/Bald over the 80 cases: 1.676, against 1.525 in the
  previous run. No case's Bald median is more than 3% above 10-02's.
- Largest gains: Godot release fresh 1.16-1.18 -> 1.80-1.83 (Bald 164 -> 108
  ms; its front end is now ahead of Mold's), libmergedlo release fresh no-fork
  1.25 -> 1.59, Firefox debug arm64 reused no-fork 2.54 -> 3.39, and
  TensorFlow debug fresh no-fork 1.27 -> 1.39 (Bald 5.17 -> 4.66 s; its output
  preparation now grows past the 2 GiB reservation).
- Lowest interval bounds: chrome-release-x86_64 reused no-fork 1.119
  [1.106, 1.131] (previously 1.057), chrome-release-x86_64 reused fork 1.172
  [1.152, 1.213], chrome-release-arm64 reused no-fork 1.224 [1.207, 1.236] and
  chrome-release-arm64 reused fork 1.237 [1.171, 1.331].

## Conditions, and an earlier loaded run

This run started at load 0.42/1.78/1.04 on an otherwise idle host and took 13
minutes. An earlier run of the same binaries the night before ran at load
9-18 (other users, and the scorecard and a PGO retrain just before it): 80 of
80, geometric mean 1.650, lowest bound 1.097. In that run several reused-output
debug cases looked slower than on 10-02 (Blender debug reused fork 657 -> 771
ms, ClickHouse debug reused fork 1309 -> 1484 ms); here they are 592 and 1158
ms. Run back to back through this runner with the 10-02 Bald (rebuilt from
`b7438558` and its profile) as the rival, the current build was also as fast or
faster in all eight Blender and ClickHouse debug cases. Reused-output debug
cases swing by 10-20% between separate runs on a loaded host, so compare them
within one run.

[All cases](cells.md), with the previous run's ratio beside each. The
[report](qualification.json) keeps every sample, round order and host control;
its resolved-input listing is reduced to per-arm file counts.

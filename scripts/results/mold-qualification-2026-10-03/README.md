# Mold README suite (2026-10-03): 80 of 80 completed cases won

Bald at `796654ae` (sha256 `c3ca9248...`, Rust 1.99.0) against a PGO build of
Mold `b7d67b02` (sha256 `fc80d239...`), on the 21 workloads of Mold's README
benchmark, fresh and reused ext4 outputs, with and without fork; 12 rounds,
the same runner, corpus and `ld.lld` export reference as the
[previous run](../mold-qualification-2026-10-02/README.md). The Mold source is
unchanged, but its binary is new: the scorecard run just before this one
retrains Mold's profile and rebuilds it in place.

**This is not a full qualification**, for the same reason as before: Mold
refuses to link `chrome-debug-arm64` (a call to a static function that needs a
thunk to a section offset), so that workload's four cases have no result and
the report is `complete: false`. Bald won all 80 cases that ran; every paired
95% interval clears parity.

- Geometric mean Mold/Bald over the 80 cases: 1.650, against 1.525 in the
  previous run.
- Largest gains: Godot release fresh 1.18 -> 1.84 (Bald 164 -> 107 ms; the
  front end is now ahead of Mold's), libmergedlo release fresh no-fork
  1.25 -> 1.60, TensorFlow debug fresh no-fork 1.27 -> 1.45 (Bald 5.17 ->
  4.57 s; its output preparation now grows past the 2 GiB reservation), and
  Firefox debug arm64 reused no-fork 2.54 -> 3.25.
- Lowest interval bounds: chrome-release-x86_64 reused no-fork 1.120
  [1.097, 1.173] (previously 1.057), chrome-release-x86_64 reused fork 1.150
  [1.132, 1.184], chrome-release-arm64 reused fork 1.259 [1.150, 1.308] and
  chrome-release-arm64 reused no-fork 1.198 [1.189, 1.203].

## Reused debug outputs vary between runs

Some reused-output debug cases moved the other way between the two runs:
Blender debug reused fork took Bald 657 ms on 10-02 and 771 ms here,
ClickHouse debug reused fork 1309 and 1484 ms. Run back to back through this
runner (`--workload blender-debug --workload clickhouse-debug`, with the
10-02 Bald, rebuilt from `7d11e85f` and its profile, as the rival), the
current build was as fast or faster in all eight of those cases (old/new
1.005-1.072: four wins, four inconclusive), and Blender debug reused fork
took 658 ms. These cases swing by 10-20% between separate runs on this
shared host (load averages 9-18 during this run), so compare them within a
run, not across runs.

[All cases](cells.md), with the previous run's ratio beside each. The
[report](qualification.json) keeps every sample, round order and host control;
its resolved-input listing is reduced to per-arm file counts.

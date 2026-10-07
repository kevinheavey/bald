# Mold README suite on the i9 under the 2026-10-07 statistics: 79 of 80 won, none lost

The second host's single session under the current
[measurement contract](../../../BENCHMARKS.md#measurement-contract), beside
the [two devbox sessions](../mold-qualification-2026-10-07-devbox/README.md)
of the same day.

Host: Intel Core i9-14900K (8 performance and 16 efficiency cores, Linux
6.17), outputs on ext4. Bald is the PGO build of `858753ba5`'s source and
profile built on this host (sha256 `e7ab9113...`; the devbox build of the same
source differs in its hash). Mold is 3.0.0 (`8de38c35`, sha256 `3a55645e...`),
PGO-built here. Each timed link waits as long as the previous link ran, up to
1.5 s (`--settle 1.5`): right after a wide Mold link this host's clocks drop
for a few hundred milliseconds
([investigation](../mold-qualification-2026-10-06-i9/README.md)). Blender's
`libjack.so.0`, which the host lacks, comes through `--runtime-library-dir`.

Over the 80 cases without TensorFlow debug: 79 wins, no losses, one
inconclusive; Holm-adjusted 79 wins and no losses; Mold/Bald 1.295.

- The inconclusive case is Chrome debug arm64, fresh output, no fork: 1.052
  [0.964, 1.147]. Chrome debug arm64 is this host's narrowest workload in all
  four cases (1.05-1.16).
- TensorFlow debug is left out of the host's results from now on: its links
  with a reused output are swap-bound here (Bald 6.8-11.5 s, Mold 22-24 s,
  against about 4 and 6 s fresh), with intervals as wide as [1.00, 2.80].
  This run measured it before that rule; its four cases are 1.31-2.30, three
  wins and one inconclusive, and the report keeps them. Devbox measures it.
- The A/A control (Bald against a byte-identical copy) gave 0.982 [0.969,
  0.995] on Blender debug: the interval excludes 1, so about 2% of order or
  position effect survives on this host. The 1% margin kept it from being a
  verdict (it is inconclusive), and it is why the margin should not be
  narrowed here. The other two workloads gave 0.993 and 0.999.
- 68 of the 84 cases stopped at round 4, 12 at round 8 and 4 ran all 12.

[Cases](cells.md) (TensorFlow debug excluded). The report
(`session1.json.gz`) keeps every sample, including TensorFlow debug's, round
orders and host controls; the traced input listing is reduced to per-arm file
counts.

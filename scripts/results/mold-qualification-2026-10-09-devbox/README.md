# Mold README suite on devbox, two sessions: 84 of 84 won in both

The same protocol as the [10-07 run](../mold-qualification-2026-10-07-devbox/README.md):
the current [measurement contract](../../../BENCHMARKS.md#measurement-contract),
`scripts/bench-qualify.sh` with `SESSIONS=2`, ext4 outputs, no settle pause.

Host: the AMD EPYC 9454P devbox (48 cores, 96 threads, Linux 6.8). Bald is
the PGO build of `2c2b86da` (sha256 `089ea855...`), whose profile was
retrained that day after the lookahead prefetch walks were limited to large
links ([gate record](../gate-rebaseline-2026-10-09/README.md)). Mold is 3.0.0
(`8de38c35`, sha256 `4ca2ecd2...`), PGO-built on devbox: the same commit as
on 10-07, rebuilt by that day's scorecard. The export reference is the Rust
toolchain's `ld.lld`. The two sessions ran back to back on the same binaries.

| Session | Won | Lost | Inconclusive | Holm wins | Mold/Bald |
|---|---:|---:|---:|---:|---:|
| 1 | 84 | 0 | 0 | 84 | 1.673 |
| 2 | 84 | 0 | 0 | 84 | 1.632 |

- No case changed verdict between sessions. The narrowest are the reused
  Chrome release outputs: arm64 1.17 [1.13, 1.22] in session 1, x86-64
  1.15-1.17 and ClickHouse release 1.17 [1.07, 1.29] in session 2.
- 19 of 84 first-session estimates lie outside the second session's
  interval (16 on 10-07), median shift 1%, at most 29%.
- The A/A control (Bald against a byte-identical copy, three workloads) gave
  0.986-1.028, never a win or a loss.
- 80 and 74 of the 84 cases stopped at the first look (round 4); the rest at
  round 8.

Against 10-07 (`35949f297`, same host, Mold and statistics): 1.666 and 1.623.

[All cases](cells.md), both sessions side by side. The reports
(`session1.json.gz`, `session2.json.gz`) keep every sample, round order, host
control and the traced input listing.

# Mold README suite on devbox, two sessions under the 2026-10-07 statistics: 84 of 84 won in both

The first run under the current [measurement contract](../../../BENCHMARKS.md#measurement-contract):
Student-t intervals on paired log ratios, a 1% practical margin, early stops
only at the alpha-spending looks (99.5% at round 4, 99% at round 8, 96.5%
final), Holm-adjusted suite-wide claims, an A/A control and a quiet-host gate
before every link.

Host: the AMD EPYC 9454P devbox (48 cores, 96 threads, Linux 6.8). Bald is
the PGO build of `858753ba5` (sha256 `d695a1a9...`), whose profile was
retrained that day after the instruction regressions of the preceding work
were fixed (`327508740`, `4755a7fe8`). Mold is 3.0.0 (`8de38c35`, sha256
`9a887c4f...`), PGO-built on devbox. The export reference is the Rust
toolchain's `ld.lld`. No settle pause (the clock drop it guards against is an
i9 effect). The two sessions ran back to back on the same binaries, without a
reboot between them.

| Session | Won | Lost | Inconclusive | Holm wins | Mold/Bald |
|---|---:|---:|---:|---:|---:|
| 1 | 84 | 0 | 0 | 84 | 1.666 |
| 2 | 84 | 0 | 0 | 84 | 1.623 |

- No case changed verdict between sessions. The narrowest cases in both are
  Chrome release with a reused output (session 1: 1.14 [1.09, 1.19] arm64
  no-fork, 1.17-1.22 x86-64).
- Sessions move cases more than one session's intervals allow: 16 of 84
  first-session estimates lie outside the second session's interval (about 3
  expected without a session effect), with a median shift of 2% and at most
  24% for single cases. That is the reason for the two-session rule; read the
  per-session intervals as within-session noise only.
- The A/A control (Bald against a byte-identical copy of itself, three
  workloads) gave 1.000-1.016 in both sessions, never a win or a loss.
- 83 and 76 of the 84 cases stopped at the first look (round 4); the rest at
  round 8.

Against the [10-06 run](../mold-qualification-2026-10-06-devbox/README.md)
(same host and Mold, older Bald, the previous statistics), the geomean was
1.706.

[All cases](cells.md), both sessions side by side. The reports
(`session1.json.gz`, `session2.json.gz`) keep every sample, round order and
host control; the traced input listing is reduced to per-arm file counts.

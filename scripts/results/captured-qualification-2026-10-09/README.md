# Captured-corpus qualification of 2c2b86da (2026-10-09)

The shipped PGO build of `2c2b86da` (sha256 `089ea855...`) on all 144
captured application links (135 non-LTO, nine full-LTO), ext4 outputs,
default fork mode, against the scorecard's Mold 3.0.0 (`8de38c35`, sha256
`cf9d87ee...`) and Wild `6a992814` (`4070982f...`) PGO builds. Earlier
qualifications used the frozen 09-19 Mold and Wild builds.

Protocol: a 12-pair primary run per rival, then a 30-pair confirmation of
every project with a row whose primary 95% lower bound did not clear 1.01.
Verdicts follow the current [measurement contract](../../../BENCHMARKS.md#measurement-contract):
a row's final samples are its confirmation's when it had one, 95% t
interval, 1% practical margin, Holm across all 288 comparisons (wins and
losses as separate families). `run.py` measures; `analyze.py` derives
`verdicts.json.gz` from the archived reports.

## Timing

| Rival | Wins | Losses | Inconclusive | Unavailable | Holm wins | Non-LTO `rival/Bald` | Full-LTO |
|---|---:|---:|---:|---:|---:|---:|---:|
| Mold | 140 | 0 | 4 | 0 | 140 | 2.140 | 1.062 |
| Wild | 142 | 0 | 1 | 1 | 142 | 2.838 | 1.076 |

- Every row short of a win is a full-LTO link, whose wall time is mostly
  the compiler's LTO backend: against Mold, ccache 1.010 [1.005, 1.014],
  htop 1.012 [1.007, 1.016], iotop 1.007 [1.002, 1.012] and Redis
  1.019 [1.002, 1.037]; against Wild, ccache 1.013 [1.009, 1.016]. All
  favour Bald but do not clear the margin.
- Wild fails its own Valkey full-LTO link (a duplicate definition across
  `libvalkey.a` and an LTO input), as on 09-27.

Geomeans are equal-workload over the measured rows; intervals are paired
round noise for this fixed corpus. Against 09-27 (`4e1f2169`, the frozen
09-19 rivals, earlier statistics): 2.078 and 2.818 non-LTO, 1.060 and 1.076
full-LTO.

## Correctness

All 144 candidate links are valid ELF with no missing application exports
against the GNU ld audit, and the xplr, sysbench and Valkey outputs pass
their `--version` smoke runs. Verification is structural apart from those
three. No output is byte-identical to the 09-27 candidate's: the 10-08 GNU ld
compatibility work changes layout.

The replay script (`../captured-fixes-2026-09-19/verify-corpus.py`) read
its invocations from a 09-19 report pruned from history; it now takes
`--invocations`, and this run replays its own Mold primary report. It runs
after the timing phases.

## Files

`*-primary.json.gz` and `*-confirmation.json.gz` keep every sample, pair
order and error, but not the invocations or input traces, which made them
6.8 MB each; the full reports stay on the measuring host under
`/tmp/bald-captured-20261009`. `verification.json.gz` keeps export counts
instead of the export lists. `*-command.json` are the exact commands.
`status.json` holds the exit codes: `wild-primary` exits 1 for the Valkey
link.

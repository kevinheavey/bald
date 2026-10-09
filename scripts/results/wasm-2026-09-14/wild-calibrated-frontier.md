# Frontier/string PGO and timing calibration

Source `e7c09135`, optimized SHA-256
`2d125cd9c5d7d5a85dc26792db0c12c6b6f63fbe911cf9ab2db1bf4cf14da554`,
passes 86 Wasm unit tests, 185 integration tests (nine skips), 46 GC32,
46 GC64, 2,694 malformed-input comparisons and the 4 MiB private-publication
check. PGO uses 29,743 retained and 18,143 fresh fixed-corpus records; acceptance
inputs remain held out. No global profile is promoted.

The historical four-arm primary yields 51/54 Wild wins, 56/56 LLD wins and
19/56 before improvements, with maximum instruction ratio 1.00448317. All
before/after output identities, runtime checks and counters pass. However,
independent paired 16-sample ripgrep confirmations both fail: Bald/Wild
27.562/26.167 ms (eight workers) and 27.449/26.537 ms (automatic).

## A/A calibration changes future timing comparisons

Byte-identical copies of that Bald binary at distinct inodes were measured
using the unchanged runner and the same fixtures. In the four-arm schedule,
“after” is 5–11% slower than “before” on dense, pulldown and archive-tail at one
worker. Swapping the two files preserves the role bias. The alternating/reversed
four-arm schedule gives the roles different predecessor/repetition patterns.
These observations identify a measurement effect; old apparent serial elapsed
regressions cannot reliably be attributed to source changes.

With only before/after, all six comparisons across both file assignments differ
by less than 0.6%. Future candidate decisions therefore use paired before/after
for changes and the instruction guard, and paired after/Wild for competition.
This calibrates role balance; it does not eliminate all noise or cross-program
cache effects. Workloads, correctness, runner and 3% instruction guard are
unchanged. Historical records remain intact. Independent 16-sample confirmation
is still required for new wins.

The resulting eight-sample paired after/Wild sweep wins **50/54** comparable
rows. The four losses are:

| Case | Workers | Bald ms | Wild ms |
|---|---:|---:|---:|
| Archive-tail | 8 | 31.298 | 29.356 |
| Archive-tail | automatic | 30.779 | 30.164 |
| Pulldown | 8 | 11.459 | 11.340 |
| Ripgrep | 8 | 27.919 | 25.886 |

Ripgrep automatic wins this shorter sweep, but its failed 16-sample confirmation
remains unresolved. Thus **five rows still need improvement/confirmation** and
the across-the-board goal is not achieved. Wild's two unsupported large archive
rows are excluded from the 54; their Bald preflight still passes. Paired
Wild-only records cannot establish a before/after instruction guard.

Fresh diagnostic profiles cover ripgrep, pulldown and archive-tail, with eight
traces and eight cycle recordings per arm/case. Archive-tail resolution takes
6.374 ms, layout 4.656 ms, and combined names/validation 3.068 ms. These guide the
next experiments; phase labels are not assumed comparable across linkers.

`wild-calibrated-frontier-records.tar.gz` includes all primary and confirmation
records, paired matrix, four A/A records, manifests, raw samples, profile text,
source identity, build/correctness logs and audit. It contains 13 benchmark
records / 126 rows, is 4,137,805 bytes, SHA-256
`b08065c8be91df56e9278d66354f1bdf2a97e1ae7dc1cabdaeb3fe562c271b6a`.
Readback checks all sample counts, medians, hashes, counters and available
guards with no failures. Raw perf binaries and build trees are excluded.
Timing, profiles, correctness and archive work ran separately.

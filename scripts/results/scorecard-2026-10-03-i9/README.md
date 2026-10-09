# Canonical ELF scorecard on a second host (2026-10-03)

`scripts/bench-scorecard.py` (no options) on an Intel Core i9-14900K (8
performance and 16 efficiency cores, 32 threads) running Linux 6.17.0, with
the shipped PGO build of `4cea8a81` (built here: sha256 `089250e0...`,
profile `bd9b2e72...`) against Wild `6a992814`, Reld `f9ca82ac` and Mold
`b7d67b02`, the same rival commits as the
[devbox run](../scorecard-2026-10-03/README.md). Rival PGO profiles are
retrained on each host; here Mold is built with Rust 1.99.0 and Wild with
1.98.0. The script's source fingerprints for the rivals differ from devbox's
although the commits match (the devbox checkouts are shallow clones), so the
trees are not proven byte-identical. The script was run with the system
Python 3.12, since this host's uv-managed CPython 3.13 lacks `os.pidfd_open`.

## Four-thread headline

Bald wins all 14 rows against all three rivals on this host as well.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.406 [1.379, 1.446] | 1.483 [1.456, 1.533] | 1.465 [1.430, 1.503] |
| Held out | 8 | 1.396 [1.349, 1.445] | 1.449 [1.395, 1.507] | 1.437 [1.388, 1.523] |

Margins are smaller than on devbox against Wild and Reld (devbox:
1.547/1.787/1.450 trained, 1.542/1.778/1.476 held out). The narrowest rows
are w8-gc against Reld (1.111, lower bound 1.044), rust-release against Reld
(1.161, 1.054) and cxx-release against Wild (1.209, 1.057).

## Conditions

Outputs were on tmpfs; the load average was 1.96/6.90/12.25 at the start
(the 1-minute figure within the script's 2.0 threshold; the longer averages
still carried the Mold README run and a rival rebuild). Timings on this
hybrid CPU spread more than on devbox (for example Wild's archive-01 median is
11.7 ms against a minimum of 5.1 ms), so the intervals are wider.

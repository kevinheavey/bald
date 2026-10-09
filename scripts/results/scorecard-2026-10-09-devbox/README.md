# Canonical ELF scorecard on devbox: 42 of 42 won

`scripts/bench-scorecard.py` (no options) on the AMD EPYC 9454P devbox (96
threads, Linux 6.8), run by `bench-qualify.sh` after the
[suite sessions of the day](../mold-qualification-2026-10-09-devbox/README.md).
Bald is the PGO build of `2c2b86da` (sha256 `089ea855...`, profile
`98a218da...`), against Wild `6a992814`, Reld `f9ca82ac` and Mold 3.0.0
`8de38c35`, all PGO-built on this host: the pins of
[10-07](../scorecard-2026-10-07-devbox/README.md). Outputs on ext4 under the
checkout's `target/`.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.543 [1.511, 1.577] | 1.711 [1.680, 1.745] | 1.464 [1.437, 1.494] |
| Held out | 8 | 1.565 [1.524, 1.607] | 1.695 [1.642, 1.747] | 1.532 [1.492, 1.574] |

All 42 headline comparisons are wins individually and after Holm adjustment.
The closest are cxx-release against Mold (lower bound 1.171), w8-gc against
Reld (1.188) and w7-fsections against Wild (1.192). One session, as the
scorecard runs once per host.

Bald's peak memory is above Wild's and Reld's on 12 of 14 rows and below
Mold's on all 14.

Against 10-07 (`35949f297`): 1.541/1.693/1.440 trained and
1.538/1.711/1.516 held out.

`scorecard.log.gz` is the full console output and `scorecard.json.gz` the
report.

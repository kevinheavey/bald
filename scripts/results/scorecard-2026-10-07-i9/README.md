# Canonical ELF scorecard on the i9, first on ext4: 42 of 42 won

`scripts/bench-scorecard.py` (no options) on the Intel Core i9-14900K (8
performance and 16 efficiency cores, 32 threads, Linux 6.17), run from a
checkout of `35949f297` with that day's benchmark scripts. Bald is the PGO
build of `35949f297`'s source and profile (sha256 `5d45e9cc...`; built in
another directory than the [suite's](../mold-qualification-2026-10-07-i9/README.md)
`e7ab9113...`, whose embedded paths differ). Rivals: Wild `6a992814`, Reld
`f9ca82ac` and Mold 3.0.0 `8de38c35`, PGO-built here. Because the rivals'
training key then included the checkout's path, running from a second
checkout retrained their profiles; the tmpfs run below used the earlier
training. The key no longer depends on the checkout (`703f263c1`).

Outputs are on ext4 under the checkout's `target/` (the first scorecard to do
so; see the [devbox record](../scorecard-2026-10-07-devbox/README.md) for the
change and the statistics). 12 rows stopped at round 8 and 2 ran all 16: this
host's timings spread more than devbox's.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.334 [1.292, 1.372] | 1.468 [1.426, 1.513] | 1.345 [1.302, 1.388] |
| Held out | 8 | 1.396 [1.359, 1.430] | 1.417 [1.373, 1.459] | 1.464 [1.423, 1.505] |

All 42 headline comparisons are wins individually and after Holm adjustment.
The closest are w8-gc against Wild (lower bound 1.064), archive-100 against
Reld (1.077) and w5 against Mold (1.085).

The tmpfs run of the same day (`tmpfs-scorecard.*`) gave 1.311/1.396/1.303
trained and 1.367/1.357/1.431 held out against Wild/Reld/Mold, with w5 against
Mold its closest row (lower bound 1.014). On ext4 Bald's medians rose 0.5% and
the rivals' 3.5-4.4%.

`scorecard.log.gz` is the full console output and `scorecard.json.gz` the
report; `tmpfs-scorecard.*` are the tmpfs run's.

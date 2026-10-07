# Canonical ELF scorecard on devbox, first on ext4: 42 of 42 won

`scripts/bench-scorecard.py` (no options) on the AMD EPYC 9454P devbox (96
threads, Linux 6.8). Bald is the PGO build of `858753ba5`'s source and profile
(sha256 `d695a1a9...`, the binary of the
[suite run of the day](../mold-qualification-2026-10-07-devbox/README.md)),
against Wild `6a992814`, Reld `f9ca82ac` and Mold 3.0.0 `8de38c35` (Mold was
`b7d67b02` in earlier scorecards), all PGO-built on this host.

Two changes from earlier scorecards:

- Outputs are on ext4, under the checkout's `target/`, where a build writes;
  every earlier scorecard wrote to tmpfs, which hides the filesystem work
  linkers differ on. The harness now refuses tmpfs, and a disk with less than
  10% or 20 GiB free.
- The current statistics: Student-t intervals, rows in blocks of four rounds
  (every linker in every position once) that stop once each comparison is a
  win or loss at that look's level (99.5% at round 4, 99% at 8, 96.5% final,
  up to 16 rounds), and Holm adjustment across the 42 headline comparisons.
  9 rows stopped at round 4 and 5 at round 8.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.541 [1.505, 1.574] | 1.693 [1.652, 1.729] | 1.440 [1.407, 1.472] |
| Held out | 8 | 1.538 [1.510, 1.565] | 1.711 [1.692, 1.732] | 1.516 [1.488, 1.545] |

All 42 headline comparisons are wins individually and after Holm adjustment.
The closest are w8-gc against Reld (lower bound 1.119) and cxx-release and
w10-rust-dbg against Mold (1.185, 1.188). One session, as the scorecard runs
once per host.

The same command on tmpfs earlier that day (`tmpfs-scorecard.*`, same
binaries): 1.520/1.724/1.484 trained and 1.488/1.663/1.519 held out against
Wild/Reld/Mold. On ext4 every linker's medians rose, Bald's by 3.6% and the
rivals' by 2.5-6.2% (geometric mean over the 14 rows), so the margins moved
by at most 3% either way.

`scorecard.log.gz` is the full console output and `scorecard.json.gz` the
report; `tmpfs-scorecard.*` are the tmpfs run's. That tmpfs run first failed
in its setup (devbox's non-login `PATH` finds a broken system `rustc`) and
ran from a login shell; `bench-qualify.sh` now refuses such a `rustc`.

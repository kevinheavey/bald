# Plain-build ELF scorecard on a Claude cloud VM: 26 of 28 won, none lost

`scripts/bench-scorecard.py` (no options) on the same 4-vCPU Claude Code
cloud VM as the [PGO run earlier that day](../scorecard-2026-10-09-cloud/README.md):
"Intel(R) Xeon(R) Processor @ 2.10GHz", 4 CPUs, 15 GiB RAM, no swap, Linux
6.18.44. Bald is a plain release build of `cd3ea2d` (main `97bf277` plus
this branch's setup and cgroup fixes, which reached main as `38f66cb`; no
linker code differs), sha256 `8833cd5d...`. Wild `6a992814` and Mold
`9fcf4a97` are plain release builds made by the scorecard. Outputs on ext4
under the worktree's `target/`.

| Population | Workloads | Wild/Bald | Mold/Bald |
|---|---:|---:|---:|
| Trained label | 6 | 1.380 [1.314, 1.446] | 2.453 [2.220, 2.726] |
| Held out | 8 | 1.418 [1.367, 1.478] | 2.504 [2.270, 2.762] |

26 of 28 headline comparisons are wins after Holm adjustment and none are
losses. The two that are not established, both against Wild after 16 rounds:

| Workload | Wild/Bald | 96.5% CI |
|---|---:|---|
| w10-rust-dbg | 1.116 | [0.984, 1.266] |
| rust-release | 1.055 | [0.802, 1.387] |

rust-release's interval is the widest in the table; the PGO run's
point estimate there leaned to Wild (0.921). Mold's medians again sit far
above its minima, so its intervals are wide.

Against the PGO run on this VM (different session, so only indicative):
Bald's 4-thread medians on the large rows rose 7-11% (w6-nogc 70.7 to 78.7
ms, w8-gc 85.9 to 94.5, w10-rust-dbg 96.7 to 107.0), and the Wild/Bald
geomeans moved from 1.410/1.418 to 1.380/1.418.

## Deviations from the measurement contract

As in the [PGO run](../scorecard-2026-10-09-cloud/README.md): the free-space
fraction judged against the session's allowance (used + available) rather than
the 251 GiB disk, with the 20 GiB floor kept (23.3 GiB free at start), which
is the `+dirty` in `bald_git`; memory is sampled aggregate RSS because the
hybrid cgroup host has no v2 memory controller; rust-release replays the
ripgrep 15.1.0 capture made on this VM. The start load average was 3.3, from
the scorecard's own builds; the harness waits for idle CPUs before each
sample.

`scorecard.log.gz` is the full console output.

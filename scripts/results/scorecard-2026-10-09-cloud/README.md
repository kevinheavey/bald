# Canonical ELF scorecard on a Claude cloud VM: 37 of 42 won, none lost

`scripts/bench-scorecard.py` (no options) on the 4-vCPU VM a Claude Code
cloud session provides: "Intel(R) Xeon(R) Processor @ 2.10GHz", 4 CPUs, one
thread per core, 15 GiB RAM, no swap, Linux 6.18.44, Ubuntu 24.04. Bald is
the PGO build of `2c2b86da`, the source and profile (`98a218da...`) of the
[10-09 devbox scorecard](../scorecard-2026-10-09-devbox/README.md); HEAD's
source no longer matches the committed profile, so `2c2b86da` is the newest
profile-exact build. Rivals: Wild `6a992814`, Reld `f9ca82ac` and Mold
`9fcf4a97` (level with the devbox's `8de38c35`, see
[mold-update-2026-10-09](../mold-update-2026-10-09/README.md)), all PGO-built
on this VM. Outputs on ext4 under the worktree's `target/`.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.410 [1.350, 1.474] | 1.428 [1.383, 1.475] | 2.529 [2.314, 2.774] |
| Held out | 8 | 1.418 [1.369, 1.467] | 1.386 [1.345, 1.427] | 2.605 [2.397, 2.840] |

37 of 42 headline comparisons are wins after Holm adjustment and none are
losses. The five that are not established:

| Workload | Rival | Rival/Bald | 96.5% CI | Verdict |
|---|---|---:|---|---|
| rust-release | Wild | 0.921 | [0.842, 1.008] | inconclusive |
| rust-release | Reld | 0.933 | [0.878, 0.993] | inconclusive |
| w8-gc | Reld | 1.042 | [0.971, 1.119] | inconclusive |
| w10-rust-dbg | Reld | 1.092 | [0.991, 1.203] | inconclusive |
| w10-rust-dbg | Wild | 1.096 | [1.013, 1.187] | win, not after Holm |

rust-release is the one row that leans the other way: Bald's 4-thread median
is 61.8 ms against Wild's 55.5 and Reld's 56.7, while at one thread Bald leads
both (1.530x and 1.357x). Bald gains 1.44x from 1 to 4 threads there; Wild
gains 2.60x. On the EPYC the same row was a 1.75x win. The capture differs
from the devbox's (below), so whether this is the host or the input is open.

Against bare metal, Wild and Reld margins narrowed (EPYC 1.54-1.71x, i9
1.33-1.47x) and Mold's widened to about 2.5x. Mold's medians sit far above
its minima here (w8-gc 233.9/121.8 ms), so its intervals are the widest in
the table; its 4-thread links suffer most from this VM's noise.

## Deviations from the measurement contract

- **Free-space guard.** The session's writable allowance is about 40 GiB of a
  251 GiB disk, so the 10% test (25 GiB) can never pass. The worktree's
  `bench_host.py` judged the fraction against used + available space instead;
  the 20 GiB floor stayed. 20.3 GiB was free at the start (the disk itself
  was about 8% used). This is the `+dirty` in `bald_git`.
- **cgroups.** The VM is a hybrid host with cgroup v2 at
  `/sys/fs/cgroup/unified` and no v2 memory controller. CPU accounting used
  that hierarchy (the change committed with this record); memory is the
  labelled sampled aggregate RSS fallback, not `memory.peak`.
- **rust-release input.** No script produced `$BENCH/rg/run-with`, so it was
  captured here as `bench-real.sh` describes: ripgrep 15.1.0 `--release`,
  built with stable Rust 1.99.0 and linked through Wild's `WILD_SAVE_BASE`.
  The devbox capture's revision and toolchain are not recorded, so the row is
  not the same input; output sizes agree (28.9 against 28.3 MiB). W10 was
  captured from the same ripgrep checkout.
- **Load.** The scorecard's rival PGO builds ran just before timing; the
  start load average was 3.6 (1.0 at the end). The harness waits for idle
  CPUs before each sample.
- **Scaling.** With 4 CPUs, the all-CPU endpoint is the headline's 4
  threads, so scaling has two points (1, 4).

`scorecard.log.gz` is the full console output.

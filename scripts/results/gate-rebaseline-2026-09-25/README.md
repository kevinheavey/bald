# Instruction-gate control moved to 37cec853 (2026-09-25)

`scripts/perf-gate.sh` compares the current PGO build with a control
binary. The last qualified profile, and so the de facto control, was
`491eab2a` (09-21). Nobody gated or retrained PGO between then and
`cd0b6629`, and the gate had drifted to a worst row of +21.9%. This record
covers the pass that removed the avoidable part of that drift and why the
rest was accepted. The new control is the PGO build of
`37cec853f6c91456fe576821426382b6bd14a293`.

## Rebuild the control

```sh
git worktree add /path/to/ctl 37cec853
cd /path/to/ctl && scripts/build-pgo.sh     # committed profile matches this source
sha256sum target/release/bald                # 735f14958a41e44a3162dfc6854fb9555e0fb1641735ca3248a84a958f0072c0
```

An A/A gate of that binary against itself on this host: every row within
0.01%.

## Gate against the old control, before and after this pass

PGO builds, `RAYON_NUM_THREADS=1`, callgrind instructions.

| Row | cd0b6629 | 37cec853 |
|---|---|---|
| w1 | +9.47% | +5.99% |
| w5 | +7.09% | +6.70% |
| w6 | +5.85% | +5.56% |
| w8 | +6.55% | +6.38% |
| w10 | +6.70% | +6.75% |
| musl | +19.07% | +6.08% |
| w6null | +22.04% | +0.81% |

Fixed in this pass (ab07c9d8, ae33257c; outputs byte-identical): Chrome-scale
parallel work that small links paid in full, meaning up-front input pricing,
eager archive-symbol resolution, the parallel extraction-seed merge and the
parallel `.eh_frame` fragment build. Each now runs only above a workload-size
threshold in `bald-performance-policy`, with tests that pin the serial and
parallel routes to identical results. Input paths also skip the option checks.

## What was accepted

Per-commit attribution comes from non-PGO builds with packed relocations,
one build per first-parent commit from 491eab2a to cd0b6629 (w1, w6, musl,
null relink). The largest remaining contributors:

| Commit | Cost | Kind |
|---|---|---|
| e02f86b5 Fix linker failures exposed by the full Mold benchmark corpus | w6 +4.4%, w1 +2.2% | correctness: default-version (`@@`) aliasing scans defined names; CREL support |
| 30bfe241 Decode debug sections' CREL relocations on use | w6 +1.4%, w1 +2.1% | CREL support |
| ad1924b9 Use sixteen merge dedup shards on small links | w1 +2.1% | wall-time trade (Godot/PyTorch 3-4% faster) |
| bbc2f90f Skip the table probe for repeated one-byte merge fragments | w5 +1.0% | wall-time trade on empty-string-heavy links |
| 737cc74d, 291fa455, 82f5a9ba, ... | 0.2-1% each | new targets and relocation forms |
| parallelization commits of 09-22/23 | 0.4-1% each | wall-time trades on large links |

Beyond code, about five points of every large row is lower PGO effect:
without PGO, w6 is +0.4% and w8 +1.6% against the old control, but +5.6%
and +6.4% with it. A fully fresh profile (`pgo-train.sh` alone) scored
somewhat better on w1 and musl (+3.7%, +2.8%) than `pgo-select`'s retained
candidates but did not close the large rows. The cause is not yet known.

Undoing the remaining costs would remove correctness fixes or measured
wall-time wins on large links. The next gate compares against 37cec853,
so it again catches regressions in deterministic single-thread work.

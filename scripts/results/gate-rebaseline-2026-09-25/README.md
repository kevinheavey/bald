# Instruction-gate control moved to 1d67ab0f (2026-09-25)

`scripts/perf-gate.sh` compares the current PGO build with a control
binary. The last qualified profile, and so the de facto control, was
`84a8abd0` (09-21). Nobody gated or retrained PGO between then and
`49f3a88d`, and the gate had drifted to a worst row of +21.9%. This record
covers the pass that removed the avoidable part of that drift and why the
rest was accepted. The new control is the PGO build of
`1d67ab0fe7135afce3ce8f0b8378d2f3eb306906`.

## Rebuild the control

```sh
git worktree add /path/to/ctl 1d67ab0f
cd /path/to/ctl && scripts/build-pgo.sh     # committed profile matches this source
sha256sum target/release/bald                # 735f14958a41e44a3162dfc6854fb9555e0fb1641735ca3248a84a958f0072c0
```

An A/A gate of that binary against itself on this host: every row within
0.01%.

## Gate against the old control, before and after this pass

PGO builds, `RAYON_NUM_THREADS=1`, callgrind instructions.

| Row | 49f3a88d | 1d67ab0f |
|---|---|---|
| w1 | +9.47% | +5.99% |
| w5 | +7.09% | +6.70% |
| w6 | +5.85% | +5.56% |
| w8 | +6.55% | +6.38% |
| w10 | +6.70% | +6.75% |
| musl | +19.07% | +6.08% |
| w6null | +22.04% | +0.81% |

Fixed in this pass (26a33d46, 6150d8be; outputs byte-identical): Chrome-scale
parallel work that small links paid in full, meaning up-front input pricing,
eager archive-symbol resolution, the parallel extraction-seed merge and the
parallel `.eh_frame` fragment build. Each now runs only above a workload-size
threshold in `bald-performance-policy`, with tests that pin the serial and
parallel routes to identical results. Input paths also skip the option checks.

## What was accepted

Per-commit attribution comes from non-PGO builds with packed relocations,
one build per first-parent commit from 84a8abd0 to 49f3a88d (w1, w6, musl,
null relink). The largest remaining contributors:

| Commit | Cost | Kind |
|---|---|---|
| 2b63b5a8 Fix linker failures exposed by the full Mold benchmark corpus | w6 +4.4%, w1 +2.2% | correctness: default-version (`@@`) aliasing scans defined names; CREL support |
| ccb5578b Decode debug sections' CREL relocations on use | w6 +1.4%, w1 +2.1% | CREL support |
| 0fd716ae Use sixteen merge dedup shards on small links | w1 +2.1% | wall-time trade (Godot/PyTorch 3-4% faster) |
| de124f80 Skip the table probe for repeated one-byte merge fragments | w5 +1.0% | wall-time trade on empty-string-heavy links |
| 4c17a968, 7212f6a4, 37cd4473, ... | 0.2-1% each | new targets and relocation forms |
| parallelization commits of 09-22/23 | 0.4-1% each | wall-time trades on large links |

Beyond code, about five points of every large row is lower PGO effect:
without PGO, w6 is +0.4% and w8 +1.6% against the old control, but +5.6%
and +6.4% with it. A fully fresh profile (`pgo-train.sh` alone) scored
somewhat better on w1 and musl (+3.7%, +2.8%) than `pgo-select`'s retained
candidates but did not close the large rows. The cause is not yet known.

Undoing the remaining costs would remove correctness fixes or measured
wall-time wins on large links. The next gate compares against 1d67ab0f,
so it again catches regressions in deterministic single-thread work.

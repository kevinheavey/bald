# Instruction-gate control moved to the 2026-10-09 profile

`scripts/perf-gate.sh` compares the current PGO build with a saved control.
The control was the PGO build of `f70b06c6`. On 2026-10-09 no `pgo-select`
candidate came within the 1.5% ceiling: the worst rows were 13.5-14.3%.
The control is now the PGO build of the commit that records this file, whose
profile was trained on `599b824f`.

## Where the instructions went

Between the last qualified profile (`35949f29`, 10-07) and `bc5a5d4c`,
plain release builds of every gate row grew: w1 +15.0%, w5 +10.7%, w6
+12.6%, w8 +12.6%, w10 +5.8%, musl +7.2%, w6null +2.7% (callgrind,
`RAYON_NUM_THREADS=1`). A per-commit sweep of w1 and w6 over all 159
commits found two sources:

- The 10-08 stall-ranked prefetch campaign (`docs/performance-notes.md`):
  about 8 points on w6 and 10 on w1. Its lookahead walks run a second pass
  ahead of the real one; the resolution-shard cursors (`2e20b92f`) alone
  cost 7.1% on w1. The campaign measured its gains on ClickHouse and Chrome
  release.
- GNU ld compatibility and correctness work: about 4.8 points on w6,
  chiefly the `.debug_ranges` tombstone (`19bd22e6`, +1.7%), the
  deferred-undefined marker (`a8b416ac`, +1.3%), `-z noreloc-overflow`
  (`8a98abeb`, +0.6%) and script patterns claiming linker sections
  (`0fc24b31`, +0.4%). The cold-input readahead (`474052a8`) adds 0.8% on
  w1, which has more than 1,024 inputs.

## What was fixed

- `d0da7441` runs the lookahead walks only when expansion measures at
  least 256 MiB of objects. Every large-C++ workload measures 459 MB or
  more and keeps them; the gate rows measure 16-175 MB. Object parsing
  runs before the total is known and keeps its prefetch.
- `b2a10bff`, `d1489aef`, `0d3ab68e` and `599b824f` take the avoidable
  cost out of the compatibility work: a section-name comparison per
  relocation job, a three-flag test per classified relocation (now in the
  class tables), error formatting inlined into global resolution, and
  lld-link option parsing of input paths.

Outputs are byte-identical to `bc5a5d4c` on w1, w6, w8, w10, Chrome
release x86-64, ClickHouse release and Godot debug.

Plain `599b824f` against plain `35949f29`, what remains:

| Row | 35949f29 | 599b824f | Delta |
|---|---:|---:|---:|
| w1 | 45,907,432 | 47,921,617 | +4.38% |
| w5 | 51,814,186 | 54,452,142 | +5.09% |
| w6 | 442,076,165 | 458,321,051 | +3.67% |
| w8 | 543,342,553 | 572,024,695 | +5.27% |
| w10 | 640,955,640 | 658,727,019 | +2.77% |
| musl | 4,838,660 | 5,112,809 | +5.66% |
| w6null | 2,407,035 | 2,471,908 | +2.69% |

The remainder is the compatibility work above, the parse prefetch and the
readahead. The 2026-09-25 policy accepts correctness work as a cost, so the
control moves rather than the fixes being undone.

## Wall time

Plain builds, 4 threads, `--no-fork`, 100-200 interleaved pairs with the
order flipped each pair; geometric mean of the paired ratios with a 95% t
interval:

| Row | Prefetch on / gated |
|---|---:|
| w1 | 1.002 [0.996, 1.008] |
| w5 | 1.002 [0.995, 1.010] |
| musl | 1.001 [0.991, 1.011] |
| w6 | 0.992 [0.984, 1.000] |
| w8 | 0.988 [0.979, 0.996] |
| w10 | 1.000 [0.991, 1.010] |

No row clears the 1% practical margin, so the gate rows are not worth the
6-9% more instructions. On the large links (`bench-article.py`, 96
threads, fork mode, ext4, 8 rounds), `599b824f` against `bc5a5d4c` was
inconclusive in all eight cells of Chrome release x86-64 and arm64,
ClickHouse release and TensorFlow release, point estimates 0.998-1.041
in its favour.

## The new control against the old

PGO builds, same protocol:

| Row | f70b06c6 | 2026-10-09 | Delta |
|---|---:|---:|---:|
| w1 | 42,857,284 | 44,806,379 | +4.54% |
| w5 | 51,315,399 | 52,369,716 | +2.05% |
| w6 | 418,083,551 | 434,761,720 | +3.98% |
| w8 | 514,913,559 | 538,511,651 | +4.58% |
| w10 | 628,812,310 | 643,457,680 | +2.32% |
| musl | 4,672,723 | 4,955,397 | +6.04% |
| w6null | 2,160,555 | 2,288,983 | +5.94% |

The profile is an interim draw (`pgo-train.sh` with the large-C++ corpus)
that `pgo-select` then kept against four fresh candidates: their worst gate
rows were -0.11% to +2.43%, and none was 2% faster on the large-link wall
score (0.9999-1.0249x).

## Rebuild the control

```sh
git checkout <this record's commit>
scripts/build-pgo.sh
sha256sum target/release/bald   # 089ea8556043b683d558bfceb7ad7982a5e7d9837d758b5ed121d5c09c5a143d
```

Saved on the maintainer's host as
`/root/reference-archive/bald-gate-control/bald-2026-10-09`.

## A/A check

The control against a copy of itself, `RAYON_NUM_THREADS=1`, callgrind
instructions:

| Row | Control | Copy | Delta |
|---|---:|---:|---:|
| w1 | 44,774,963 | 44,775,447 | +0.00% |
| w5 | 52,368,268 | 52,369,100 | +0.00% |
| w6 | 434,762,163 | 434,762,259 | +0.00% |
| w8 | 538,514,894 | 538,514,717 | -0.00% |
| w10 | 643,429,361 | 643,453,494 | +0.00% |
| musl | 4,955,164 | 4,955,452 | +0.00% |
| w6null | 2,288,983 | 2,288,983 | +0.00% |

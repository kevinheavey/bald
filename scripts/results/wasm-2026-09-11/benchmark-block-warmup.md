# Per-block CPU warm-up: not adopted

Measured 2026-09-12 after `51d7bd04`. Warming both worker cores once per block
did not usefully improve A/A precision. The experimental option is preserved
in `experiment/bench-block-warmup` (`1aa24bf2`), not merged into production.
Neither the linker nor the production benchmark protocol changes.

## Fixed comparison

Following the [CPU-state diagnostic](benchmark-cpu-state.md), the experiment
adds a concurrent 250 ms busy loop on each permitted CPU (24 and 25), once
per block after executable copies are prepared and before workload warmups.
Each Rust worker pins itself; the controller's affinity is unchanged. This
preparation is outside link timing. The existing three workload warmup rounds
and eight timed rounds per arm are unchanged. There is no per-link CPU heater.

Both conditions use the same experimental runner. All four arm names point to
the same frozen production linker, so this is method calibration, not a
candidate performance test or a replacement campaign baseline. The original
ten-workload mix, output checking, thread settings and comparisons are retained.

The protocol was frozen before collection: 32 blocks per condition in four
paired batches of eight, ordered control1, warm1, warm2, control2, control3,
warm3, warm4, control4. Within each pair, plan, random seed, workload order,
copy-slot assignments, timed order and warmup order match. Seeds differ across
pairs. Every report completed, all output checks passed, and common input,
checker, binary and runner fingerprints matched. No builds, tests or profiling
overlapped measurement. The 64 blocks contain 28,160 linker launches in total.

All 32 block log ratios per condition are aggregated without filtering. The
existing 40-tail family, alpha 0.00125 and 0.5% budget are unchanged: bounds
use sorted log-ratio indices 7 and 24 (zero-based), then transform to percentage
changes. Native eight-block batch gates cannot establish these bounds and are
not used for decisions. The 95% family confidence applies separately to each
condition; comparing interval widths is descriptive, not a confidence test of
their difference. The aggregate is a calibration analysis, not a native runner
acceptance report.

## Outcome

| Metric | Existing behaviour | Per-block warm-up |
| --- | ---: | ---: |
| Median two-sided A/A bound width (percentage points) | 0.930036 | 0.938222 |
| A/A equivalence controls passing | 5/10 | 3/10 |
| Full unchanged gate passes | No | No |
| Sum of batch elapsed time (seconds) | 136.672 | 142.947 |
| Recorded CPU warm-up time (seconds) | 0 | 8.007 |

The full comparison took 279.619 seconds. The warm-up added eight seconds of
explicit work without a useful precision gain. Pass-count differences do not
prove a slowdown: the linker is identical in every arm. The warmed zlib A/A
lower bound is -0.500010124%, just outside the budget; rounding must not turn
that into a pass. The overall conclusion does not rely on that one boundary.

The earlier isolated idle/warm effect is real, but this intervention does not
establish reliable 0.5% acceptance in the representative benchmark. No extra
blocks, replacement runs, longer warm-up, per-link warm-up or relaxed budget
were tried. Production remains unchanged; 128 blocks are not a development
default. The remaining measurement trade-off is not solved by this experiment.

## Evidence and verification

The [reproduction bundle](benchmark-block-warmup-reproduction.tar.gz) contains
the frozen protocol, batch driver, four plans, all eight raw reports and the
aggregate with every sorted block log ratio, bound and pass flag. Paths refer
to the original scratch inputs; rebuild the experimental branch to use its
`--warm-cpus` option. The bundle intentionally excludes the executable.
Original files remain in `/tmp/bald-block-warm.RfwEFj`.

The experimental implementation passed 23 tests, formatting and Clippy.
After switching back to main, the production runner was rebuilt and its
existing 20 tests, formatting and Clippy were checked again.

SHA-256 identities:

- Frozen production linker: `e29992eee9bff826d13dbca396ea869e79d77a64a738497db8455699dfdf27b5`.
- Experimental runner (both conditions): `03860b1324fe70f982ff2eeb59927d5972e4f1175bd90e8c315262a645de0dd1`.
- Restored production runner: `d4902185ebfcf82b31ffbeae420ca78c08be9ae9a926242250a1730da56820e2`.
- Frozen protocol: `fa35510fd1bf209b03dbbed2e849f54317d4164ed6bb2a94500498c9a8e49cfb`.
- Batch driver: `148b656fd29585f6c8bfbbfa797d2e234b37e2c944273a8c2f640cccecf34fb7`.

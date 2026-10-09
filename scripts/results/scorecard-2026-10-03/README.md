# Canonical ELF scorecard (2026-10-03)

`scripts/bench-scorecard.py` (no options) at `4cea8a81`: the shipped Bald PGO
build (sha256 `c3ca9248...`, profile `bd9b2e72...`, Rust 1.99.0) against the
same rival sources as the [previous run](../scorecard-2026-10-02/README.md):
Wild `6a992814`, Reld `f9ca82ac` and Mold `b7d67b02`, all PGO (the script
retrains the rivals' profiles each run, so their binary hashes differ). Bald
changes since that run are the 2026-10-02/03 front-end, layout and output
work: merge-string dedup beside packing, wide expansion on the fresh-output
route, inlined local-symbol assignment, giant links' front end on every
physical core, growable and held output preparation, `.gdb_index` page
preparation and batch grouping, and parallel `SHF_LINK_ORDER` ordering. The
[report](scorecard.json.gz) keeps every sample, order, provenance hash and
host control; the [log](scorecard.log.gz) has every table (compiler output
removed).

## Four-thread headline

Bald wins all 14 rows against all three rivals; no row is a loss or
inconclusive.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.547 [1.524, 1.568] | 1.787 [1.766, 1.800] | 1.450 [1.433, 1.468] |
| Held out | 8 | 1.542 [1.526, 1.565] | 1.778 [1.751, 1.795] | 1.476 [1.463, 1.496] |

Against the previous run (trained 1.536/1.765/1.459, held out
1.564/1.770/1.468) the figures moved by under 2% either way, within the two
runs' intervals. The narrowest rows are cxx-release against Mold (1.265,
lower bound 1.215), w8-gc against Reld (1.284, lower bound 1.227) and
shared-dso against Mold (1.277, lower bound 1.252). At each linker's native
default thread count Bald leads the large workloads by 1.59-4.31x
(diagnostic, not aggregated).

## Memory and CPU

As before, Bald's peak memory is above Wild's on 10 of 14 rows (for example
w10 269 against 229 MiB, w8-gc 230 against 202 MiB) and below Mold's on every
row. Bald uses less CPU time than every rival on every row.

## Conditions

Outputs were on tmpfs; load averages were 1.4/0.5/0.2 at the start, within
the script's 2.0 threshold. An earlier run of the same binary that night
started under load (6.7/18.8/24.5, right after a PGO retrain) and gave
1.541/1.784/1.468 trained and 1.568/1.745/1.483 held out, also 14 of 14; this
rerun on the idle host replaces it.

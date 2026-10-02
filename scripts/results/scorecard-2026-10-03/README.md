# Canonical ELF scorecard (2026-10-03)

`scripts/bench-scorecard.py` (no options) at `796654ae`: the shipped Bald PGO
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
| PGO-trained | 6 | 1.541 [1.519, 1.575] | 1.784 [1.765, 1.803] | 1.468 [1.445, 1.498] |
| Held out | 8 | 1.568 [1.535, 1.588] | 1.745 [1.725, 1.771] | 1.483 [1.468, 1.503] |

Against the previous run: trained 1.536/1.765/1.459, held out
1.564/1.770/1.468. Every figure rose except held-out Reld. The narrowest rows
are cxx-release against Mold (1.264, lower bound 1.237) and shared-dso against
Mold (1.282, lower bound 1.264). At each linker's native default thread count
Bald leads the large workloads by 1.8-2.2x (diagnostic, not aggregated).

## Memory and CPU

As before, Bald's peak memory is above Wild's on 10 of 14 rows (for example
w10 268 against 229 MiB, w8-gc 230 against 201 MiB) and below Mold's on every
row. Bald uses less CPU time than every rival on every row.

## Conditions

Outputs were on tmpfs. The run started 15 minutes after a PGO retrain, with
load averages 6.7/18.8/24.5 against the script's 2.0 threshold; other users
were active on the host. Balanced arm order keeps the ratios usable, but
absolute times are less comparable across runs than the ratios.

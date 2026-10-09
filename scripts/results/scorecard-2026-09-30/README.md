# Canonical ELF scorecard (2026-09-30)

`scripts/bench-scorecard.py` (no options) at `4728a666`: the shipped Bald PGO
build (sha256 `d95fd519...`, profile `11e39fcd...`) against PGO builds of
Wild `c9fafac5`, Reld `1b21f824` (v0.2.3) and Mold `a9c709b8` (2.42.1 plus
338 commits). The [report](scorecard.json.gz) keeps every sample, order,
provenance hash and host control; the [log](scorecard.log.gz) has every table
(compiler output removed).

## Four-thread headline

Bald wins all 14 rows against all three rivals; every interval's lower bound
exceeds 1.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.498 [1.468, 1.527] | 1.740 [1.704, 1.772] | 1.445 [1.416, 1.469] |
| Held out | 8 | 1.544 [1.523, 1.558] | 1.761 [1.738, 1.785] | 1.469 [1.450, 1.493] |

Fastest rival per row (lowest rival/Bald): Mold on 9 rows, Reld on 3 and Wild
on 2. The closest row is the PGO-trained GC mold self-link (`w8-gc`):
Reld/Bald 1.249, Wild/Bald 1.335, Mold/Bald 1.443.

| Workload | Set | Wild/Bald | Reld/Bald | Mold/Bald | Fastest rival |
|---|---|---:|---:|---:|---|
| musl | trained | 1.408 | 1.453 | 1.515 | Wild |
| w1 | trained | 1.958 | 3.727 | 1.469 | Mold |
| w5 | trained | 1.413 | 1.802 | 1.378 | Mold |
| w6-nogc | trained | 1.413 | 1.441 | 1.322 | Mold |
| w8-gc | trained | 1.335 | 1.249 | 1.443 | Reld |
| w10-rust-dbg | trained | 1.538 | 1.580 | 1.559 | Wild |
| w7-fsections | held-out | 1.360 | 1.747 | 1.334 | Mold |
| cxx-release | held-out | 1.494 | 2.047 | 1.314 | Mold |
| rust-release | held-out | 1.499 | 1.483 | 1.683 | Reld |
| shared-dso | held-out | 1.378 | 2.304 | 1.254 | Mold |
| custom-sections | held-out | 2.326 | 2.420 | 1.825 | Mold |
| archive-01 | held-out | 1.486 | 1.467 | 1.442 | Mold |
| archive-25 | held-out | 1.552 | 1.537 | 1.456 | Mold |
| archive-100 | held-out | 1.434 | 1.389 | 1.530 | Reld |

## Against 09-28

Wild (trained 1.431, held-out 1.533) and Mold (1.420, 1.457) moved by a few
percent despite Wild's new debug-relocation and relocation-application
perf commits. Reld moved far more (trained 1.429, held-out 1.498), with
`w1` at 3.727 (was 1.948), `cxx-release` 2.047 (was 1.412) and `shared-dso`
2.304 (was 1.302). The cause is not investigated: it may be a Reld v0.2.3
regression or an artifact of this PGO rebuild, so treat the Reld columns as
unexplained.

The run ended with a load average of 24.7 (started at 10.2), so host noise
cannot be ruled out. Wild needed Rust 1.98.0 (`rust-version` in its
`Cargo.toml`), installed for this run.

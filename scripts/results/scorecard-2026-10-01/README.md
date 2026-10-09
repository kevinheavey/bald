# Canonical ELF scorecard (2026-10-01)

`scripts/bench-scorecard.py` (no options) at `ee4ed048`: the shipped Bald PGO
build (sha256 `7faa2045...`, profile `8fe19134...`) against the same PGO
builds as the [09-30 run](../scorecard-2026-09-30/README.md): Wild `c9fafac5`,
Reld `1b21f824` (v0.2.3) and Mold `a9c709b8`. The [report](scorecard.json.gz)
keeps every sample, order, provenance hash and host control; the
[log](scorecard.log.gz) has every table (compiler output removed).

## Four-thread headline

Bald wins all 14 rows against all three rivals.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.523 [1.497, 1.540] | 1.741 [1.709, 1.772] | 1.434 [1.407, 1.451] |
| Held out | 8 | 1.560 [1.533, 1.574] | 1.769 [1.751, 1.787] | 1.459 [1.447, 1.475] |

Fastest rival per row (lowest rival/Bald): Mold on 10 rows, Reld on 3 and Wild
on 1. The closest row is the PGO-trained GC mold self-link (`w8-gc`):
Reld/Bald 1.272, Wild/Bald 1.365, Mold/Bald 1.430.

| Workload | Set | Wild/Bald | Reld/Bald | Mold/Bald | Fastest rival |
|---|---|---:|---:|---:|---|
| musl | trained | 1.637 | 1.605 | 1.590 | Mold |
| w1 | trained | 1.935 | 3.580 | 1.392 | Mold |
| w5 | trained | 1.411 | 1.808 | 1.353 | Mold |
| w6-nogc | trained | 1.449 | 1.479 | 1.363 | Mold |
| w8-gc | trained | 1.365 | 1.272 | 1.430 | Reld |
| w10-rust-dbg | trained | 1.415 | 1.426 | 1.492 | Wild |
| w7-fsections | held-out | 1.350 | 1.739 | 1.349 | Mold |
| cxx-release | held-out | 1.390 | 1.925 | 1.224 | Mold |
| rust-release | held-out | 1.433 | 1.393 | 1.554 | Reld |
| shared-dso | held-out | 1.357 | 2.223 | 1.258 | Mold |
| custom-sections | held-out | 2.354 | 2.430 | 1.751 | Mold |
| archive-01 | held-out | 1.631 | 1.566 | 1.495 | Mold |
| archive-25 | held-out | 1.685 | 1.671 | 1.532 | Mold |
| archive-100 | held-out | 1.487 | 1.454 | 1.587 | Reld |

## Thread scaling

Endpoints are 1, 4 and 96 threads (all CPUs). Bald's median wall time on three
links, in ms:

| Workload | 1 thread | 4 threads | 96 threads |
|---|---:|---:|---:|
| w8-gc | 136.91 | 75.39 | 54.52 |
| cxx-release | 21.74 | 13.25 | 14.10 |
| archive-100 | 11.93 | 9.57 | 19.35 |

`w8-gc` keeps improving with threads (09-30: 64.10 ms at 96). The two small
links get slower from 4 to 96 threads, as on 09-30, though Wild, Reld and Mold
get slower by more. Three single-thread rows are at or below parity:
`archive-100` against Wild 0.980 [0.938, 1.038] and Reld 0.978 [0.949, 0.985]
(the whole interval below 1), and `cxx-release` against Mold 0.961
[0.912, 1.031].

## Against 09-30

Wild (trained 1.498, held-out 1.544), Reld (1.740, 1.761) and Mold (1.445,
1.469) are within a few percent. Bald's single-thread times on `cxx-release`
(16.53 ms on 09-30) and `archive-100` (10.04 ms) are still slower here than on
09-30, at 21.74 and 11.93 ms, after the `musl` instruction regression was
fixed. The cause is not investigated: another commit in the range may be
responsible, which the instruction gate's rows would not catch. The Reld
outliers from 09-30 (`w1` 3.580, `shared-dso` 2.223) persist and remain
unexplained.

Load average was 2.4 at the start and 15.0 at the end; outputs were on tmpfs.

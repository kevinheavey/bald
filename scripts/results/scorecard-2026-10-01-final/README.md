# Canonical ELF scorecard (2026-10-01, final build)

`scripts/bench-scorecard.py` (no options) at `9c6f77b1` (its sources match
`7c84d2a3`): the shipped Bald PGO build (sha256 `b25eeb83...`, profile
`0da9ebdf...`) against the same PGO builds as the
[earlier run today](../scorecard-2026-10-01/README.md): Wild `c9fafac5`, Reld
`1b21f824` (v0.2.3) and Mold `a9c709b8`. The [report](scorecard.json.gz) keeps
every sample, order, provenance hash and host control; the
[log](scorecard.log.gz) has every table (compiler output removed).

## Four-thread headline

Bald wins all 14 rows against all three rivals.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.523 [1.508, 1.547] | 1.779 [1.760, 1.804] | 1.444 [1.424, 1.469] |
| Held out | 8 | 1.564 [1.550, 1.585] | 1.764 [1.747, 1.787] | 1.473 [1.456, 1.491] |

Fastest rival per row (lowest rival/Bald): Mold on 10 rows, Reld on 3 and Wild
on 1. The closest row is the PGO-trained GC mold self-link (`w8-gc`):
Reld/Bald 1.278, Wild/Bald 1.366, Mold/Bald 1.435.

| Workload | Set | Wild/Bald | Reld/Bald | Mold/Bald | Fastest rival |
|---|---|---:|---:|---:|---|
| musl | trained | 1.645 | 1.664 | 1.644 | Mold |
| w1 | trained | 1.886 | 3.843 | 1.394 | Mold |
| w5 | trained | 1.439 | 1.813 | 1.353 | Mold |
| w6-nogc | trained | 1.432 | 1.445 | 1.381 | Mold |
| w8-gc | trained | 1.366 | 1.278 | 1.435 | Reld |
| w10-rust-dbg | trained | 1.429 | 1.479 | 1.476 | Wild |
| w7-fsections | held-out | 1.343 | 1.711 | 1.325 | Mold |
| cxx-release | held-out | 1.380 | 1.885 | 1.235 | Mold |
| rust-release | held-out | 1.416 | 1.366 | 1.576 | Reld |
| shared-dso | held-out | 1.409 | 2.322 | 1.298 | Mold |
| custom-sections | held-out | 2.387 | 2.427 | 1.782 | Mold |
| archive-01 | held-out | 1.599 | 1.563 | 1.522 | Mold |
| archive-25 | held-out | 1.683 | 1.634 | 1.525 | Mold |
| archive-100 | held-out | 1.508 | 1.478 | 1.599 | Reld |

## Thread scaling

Endpoints are 1, 4 and 96 threads (all CPUs). Bald's median wall time on three
links, in ms:

| Workload | 1 thread | 4 threads | 96 threads |
|---|---:|---:|---:|
| w8-gc | 132.82 | 75.22 | 57.63 |
| cxx-release | 15.87 | 13.06 | 14.14 |
| archive-100 | 9.87 | 9.53 | 20.90 |

The single-thread rows that were at or below parity earlier today are back
above it: `cxx-release` against Wild 1.394 [1.176, 1.513] and Mold 1.349
[1.215, 1.544], `archive-100` against Wild 1.148 [1.070, 1.169], Reld 1.188
[1.114, 1.287] and Mold 1.266 [1.204, 1.301]. Bald's single-thread times match
09-30's (16.53 and 10.04 ms). The cause of the earlier slowdown was
`64f7e7c9`, which moved arena blocks under 16 MiB to small pages for every
pool width; `3c309b81` restores huge-page blocks for pools narrower than four
workers. `archive-100` still gets slower from 4 to 96 threads, as on 09-30, and
Wild, Reld and Mold get slower by more.

## Caveats

Load average was 3.3 at the start (above the 2.0 threshold) and 6.2 at the
end; outputs were on tmpfs. The Reld outliers from 09-30 (`w1` 3.843,
`shared-dso` 2.322) persist and remain unexplained.

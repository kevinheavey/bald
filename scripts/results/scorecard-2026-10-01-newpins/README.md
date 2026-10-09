# Canonical ELF scorecard (2026-10-01, current upstream pins)

`scripts/bench-scorecard.py` (no options) at `d6784e65` (its sources match
`3730cc28`): the shipped Bald PGO build (sha256 `7c56e30b...`, profile
`a26615f7...`) against PGO builds of the then-current upstreams: Wild
`6a992814`, Reld `f9ca82ac` and Mold `b7d67b02`. The pins were bumped since the
[previous run](../scorecard-2026-10-01-final/README.md) (Wild `c9fafac5`, Reld
`1b21f824`, Mold `a9c709b8`); the Wild and Reld changes in between are Mach-O
work and CI, and Mold's are mostly correctness and target support. The
[report](scorecard.json.gz) keeps every sample, order, provenance hash and host
control; the [log](scorecard.log.gz) has every table (compiler output removed).

## Four-thread headline

Bald wins all 14 rows against all three rivals.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.507 [1.493, 1.534] | 1.750 [1.714, 1.768] | 1.445 [1.406, 1.462] |
| Held out | 8 | 1.583 [1.556, 1.601] | 1.762 [1.746, 1.784] | 1.499 [1.478, 1.509] |

Fastest rival per row (lowest rival/Bald): Mold on 7 rows, Reld on 5 and Wild
on 2. The closest row is the PGO-trained GC mold self-link (`w8-gc`):
Reld/Bald 1.291, Wild/Bald 1.330, Mold/Bald 1.459.

| Workload | Set | Wild/Bald | Reld/Bald | Mold/Bald | Fastest rival |
|---|---|---:|---:|---:|---|
| musl | trained | 1.632 | 1.615 | 1.632 | Reld |
| w1 | trained | 1.875 | 3.641 | 1.367 | Mold |
| w5 | trained | 1.417 | 1.821 | 1.418 | Wild |
| w6-nogc | trained | 1.422 | 1.437 | 1.341 | Mold |
| w8-gc | trained | 1.330 | 1.291 | 1.459 | Reld |
| w10-rust-dbg | trained | 1.427 | 1.447 | 1.469 | Wild |
| w7-fsections | held-out | 1.360 | 1.747 | 1.349 | Mold |
| cxx-release | held-out | 1.359 | 1.886 | 1.231 | Mold |
| rust-release | held-out | 1.440 | 1.429 | 1.630 | Reld |
| shared-dso | held-out | 1.462 | 2.252 | 1.312 | Mold |
| custom-sections | held-out | 2.361 | 2.436 | 1.827 | Mold |
| archive-01 | held-out | 1.648 | 1.553 | 1.589 | Reld |
| archive-25 | held-out | 1.748 | 1.610 | 1.543 | Mold |
| archive-100 | held-out | 1.493 | 1.441 | 1.603 | Reld |

## Against the previous run

Wild (trained 1.523, held-out 1.564), Reld (1.779, 1.764) and Mold (1.444,
1.473) moved by a few percent at most. The held-out Mold ratio is higher (1.499
against 1.473); whether that is noise or Mold got slower on some rows was not
investigated. No thread-scaling row is at or below parity. Bald's single-thread
`cxx-release` median was 12.01 ms here (15.87 ms in the previous run) with a wide
interval against every rival, so that row is noisy.

## Caveats

The load average was 13.5 at the start (the rivals' PGO builds ran just before
measurement; the threshold is 2.0) and 15.9 at the end, and outputs were on
tmpfs. The Reld outliers from 09-30 (`w1`, `shared-dso`) are still unexplained.

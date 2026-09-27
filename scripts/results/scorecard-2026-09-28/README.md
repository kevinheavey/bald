# Canonical ELF scorecard (2026-09-28)

`scripts/bench-scorecard.py` (no options) at `35d33bcd`: the shipped Bald PGO
build (sha256 `a36ccd01...`, profile `37b234bb...`) against PGO builds of
Wild `dc695e66`, Reld `92436c0a` and Mold 2.42.1 `99d79c42`. The
[report](scorecard.json.gz) keeps every sample, order, provenance hash and
host control; the [log](scorecard.log.gz) has every table.

## Four-thread headline

Bald wins all 14 rows against all three rivals; every interval's lower bound
exceeds 1.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.431 [1.396, 1.448] | 1.429 [1.397, 1.446] | 1.420 [1.404, 1.455] |
| Held out | 8 | 1.533 [1.510, 1.547] | 1.498 [1.471, 1.513] | 1.457 [1.439, 1.476] |

Fastest rival per row (lowest rival/Bald): Mold on 7 rows, Reld on 5 and
Wild on 2. The closest row is the PGO-trained GC mold self-link (`w8-gc`):
Reld/Bald 1.149 [1.129, 1.164], Wild/Bald 1.161 [1.091, 1.189], Mold/Bald
1.393. On this matrix Wild and Reld are the closer competitors on seven rows;
on the captured-application corpus Wild trails Mold instead.

| Workload | Set | Wild/Bald | Reld/Bald | Mold/Bald | Fastest rival |
|---|---|---:|---:|---:|---|
| musl | trained | 1.468 | 1.441 | 1.417 | Mold |
| w1 | trained | 1.905 | 1.948 | 1.457 | Mold |
| w5 | trained | 1.413 | 1.404 | 1.371 | Mold |
| w6-nogc | trained | 1.255 | 1.248 | 1.326 | Reld |
| w8-gc | trained | 1.161 | 1.149 | 1.393 | Reld |
| w10-rust-dbg | trained | 1.489 | 1.508 | 1.569 | Wild |
| w7-fsections | held-out | 1.323 | 1.336 | 1.331 | Wild |
| cxx-release | held-out | 1.462 | 1.412 | 1.314 | Mold |
| rust-release | held-out | 1.482 | 1.476 | 1.663 | Reld |
| shared-dso | held-out | 1.350 | 1.302 | 1.189 | Mold |
| custom-sections | held-out | 2.446 | 2.340 | 1.772 | Mold |
| archive-01 | held-out | 1.469 | 1.443 | 1.455 | Reld |
| archive-25 | held-out | 1.533 | 1.477 | 1.429 | Mold |
| archive-100 | held-out | 1.433 | 1.404 | 1.589 | Reld |

## Against 09-02

Wild and Reld hold their positions (trained 1.437 and 1.423 then). Mold
closed in, from trained 1.562 and held-out 1.807, because this run builds
Mold 2.42.1 (`99d79c42`) where 09-02 built upstream `32626eba`.

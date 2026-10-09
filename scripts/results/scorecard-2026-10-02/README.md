# Canonical ELF scorecard (2026-10-02)

`scripts/bench-scorecard.py` (no options) at `b7438558`: the shipped Bald PGO
build (sha256 `61541108...`, profile `b6bd1d29...`, Rust 1.99.0) against the
same rival pins as the [previous run](../scorecard-2026-10-01-newpins/README.md):
Wild `6a992814`, Reld `f9ca82ac` and Mold `b7d67b02`, all PGO. Bald changes
since that run include Rust 1.99.0, single-preparation `.relr.dyn` sizing,
ICF-folded symbols left out of `.symtab`, and held output preparation for
small reservations. The [report](scorecard.json.gz) keeps every sample,
order, provenance hash and host control; the [log](scorecard.log.gz) has
every table (compiler output removed).

## Four-thread headline

Bald wins all 14 rows against all three rivals; no row is a loss or
inconclusive.

| Population | Workloads | Wild/Bald | Reld/Bald | Mold/Bald |
|---|---:|---:|---:|---:|
| PGO-trained | 6 | 1.536 [1.513, 1.559] | 1.765 [1.747, 1.789] | 1.459 [1.435, 1.483] |
| Held out | 8 | 1.564 [1.544, 1.578] | 1.770 [1.735, 1.785] | 1.468 [1.449, 1.485] |

Against the previous run: trained 1.507/1.750/1.445, held out
1.583/1.762/1.499. The trained rows gained against every rival; the held-out
Mold figure is about 2% lower. The narrowest rows are shared-dso against Mold
(1.193 lower bound) and cxx-release against Mold (1.219).

## Memory

Bald's sampled peak RSS is above Wild's on 10 of 14 rows at four threads
(for example w10 268 against 229 MiB, w8-gc 230 against 202 MiB,
rust-release 145 against 130 MiB) and below Mold's on every row. This host's
w10 capture reserves 64 MiB for its 54 MB image, so the held-preparation
change, which halves w10's time and cuts its RSS by a third where it reserved
256 MiB, does not show here.

## Conditions

As in the previous run, outputs were on tmpfs and the load average at the
start was 11.3 (the Mold README run had just finished), against the
script's 2.0 threshold; it was 9.4 at the end.

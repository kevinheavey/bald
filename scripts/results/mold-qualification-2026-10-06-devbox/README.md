# Mold README suite on devbox against Mold 3.0.0 (2026-10-06): 84 of 84 won

The same runner and corpus as the [10-03 devbox run](../mold-qualification-2026-10-03/README.md),
on the AMD EPYC 9454P devbox (48 cores, 96 threads, Linux 6.8). Bald is the PGO
build of `34e06395` (sha256 `fe6c44be...`), the same source as the
[i9 run of the same day](../mold-qualification-2026-10-06-i9/README.md). Mold is
3.0.0 (`8de38c35`, sha256 `9a887c4f...`), built on devbox with
`scripts/build-mold-pgo.sh`. The export reference is the Rust toolchain's
`ld.lld`, as before; the system one predates CREL.

Bald won all 84 cases; this is the first complete 84-case run on devbox, as
Mold 3.0.0 links Chrome debug arm64. Geometric-mean Mold/Bald is 1.706. Over
the 80 cases the 10-03 run completed it is 1.722, against 1.676 then (older
Bald, Mold 2.42.1). The narrowest cases are Chrome release reused
(1.156-1.176).

The same Bald source and Mold version give 1.341 on the i9. On devbox Bald
spreads over many more cores than Mold uses; on the i9's 24 hybrid cores both
saturate the same cores and the comparison comes down to work per core.

Another session's cargo builds ran on devbox during the run. The runner
discards workloads that see a compiler, so the run was repeated with
`--resume` after quiet periods until every workload completed (six
attempts).

[All cases](cells.md), with the 10-03 devbox and 10-06 i9 ratios beside each.
The [report](qualification.json) keeps every sample, round order and host
control; its resolved-input listing is reduced to per-arm file counts.

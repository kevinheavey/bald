# Mold README suite on a second host (2026-10-03): 37 wins, 31 losses

The same runner, corpus and settings as the
[devbox run of the same day](../mold-qualification-2026-10-03/README.md), on a
different machine: an Intel Core i9-14900K (8 performance and 16 efficiency
cores, 32 threads, 125 GiB) running Linux 6.17.0 (the devbox run used a
48-core AMD EPYC 9454P on Linux 6.8). Bald is the shipped PGO build of the
same source (`4cea8a81`, built here: sha256 `089250e0...`, profile
`bd9b2e72...`); Mold is `b7d67b02` with its PGO profile retrained here and
built with Rust 1.98.0, as on devbox (sha256 `5b21b384...`). The `ld.lld`
export reference is Rust 1.98.0's. The run started at load 1.39.

**Bald does not win this suite on this host.** Of 72 completed cases it won
37, lost 31 and 4 were inconclusive; the geometric mean Mold/Bald is 1.043
(1.676 on devbox). Three workloads have no result: Mold refuses
`chrome-debug-arm64` as everywhere, and both Blender workloads fail the
runtime smoke test for both linkers because this host lacks `libjack.so.0`.

## Where Bald loses

The losses are on large links, mostly writing a fresh output:

| Output | Large links: median Mold/Bald (min) | Small links |
|---|---:|---:|
| fresh, fork | 0.92 (0.74) | 1.25 |
| fresh, no-fork | 0.93 (0.73) | 1.39 |
| reuse, fork | 1.01 (0.51) | 1.50 |
| reuse, no-fork | 1.07 (0.71) | 1.49 |

"Large" is every debug workload plus ClickHouse, TensorFlow and libmergedlo
release. Every debug workload loses some cases (Clang debug 0.78-0.91,
ClickHouse debug 0.71-0.95, Chrome debug x86-64 0.85-0.89, Godot debug
0.87-0.96). The clearest single example is libmergedlo release: with a
reused output Bald takes 164-173 ms (Mold/Bald 1.44-1.47), with a fresh
output 311-330 ms (0.73-0.74), while Mold takes 234-254 ms either way. On
this host a fresh large output costs Bald far more than on devbox, which
points at its fresh-output preparation (up-front reservation and background
page faulting), tuned against Linux 6.8's ext4. TensorFlow debug reused with
fork (0.51: Bald 10.95 s against 8.66 s without fork) is a separate outlier.

Bald still wins the smaller release links here: Clang, Firefox, Godot and
PyTorch release at 1.25-1.73.

[All cases](cells.md), with the devbox ratio beside each. The
[report](qualification.json) keeps every sample, round order and host
control; its resolved-input listing is reduced to per-arm file counts.

# WebAssembly and RISC-V many-core benchmarks

The maintained many-core runner covers every workload in the maintained corpora at 1, 4, 8, 16, 32 and 48 requested workers on a fixed physical-core CPU mask, then 96 workers with SMT and unrestricted automatic policy. Both backends reuse the existing measurement, runtime and statistics code. No linker implementation changed in this campaign.

| Backend | Workloads | Configurations | Cells per pass |
|---|---:|---:|---:|
| wasm | 53 | 8 | 424 |
| riscv | 19 | 8 | 152 |

Confirmed workload/configuration counts (not a latency average across widths):

| Backend | Comparator | Wins | Losses | Inconclusive | Unavailable |
|---|---|---:|---:|---:|---:|
| wasm | wild | 309 | 0 | 3 | 112 |
| wasm | wild-pgo | 309 | 0 | 3 | 112 |
| wasm | reld | 0 | 0 | 0 | 424 |
| wasm | lld | 422 | 2 | 0 | 0 |
| riscv | wild | 138 | 1 | 5 | 8 |
| riscv | wild-pgo | 136 | 1 | 7 | 8 |
| riscv | reld | 134 | 1 | 9 | 8 |
| riscv | mold | 136 | 2 | 6 | 8 |
| riscv | lld | 150 | 0 | 2 | 0 |

Confirmed losses remain part of the result:

| Backend | Configuration | Workload | Comparator | Confirmation Bald/competitor [95% CI] |
|---|---|---|---|---:|
| wasm | t96-smt | core-thin-archive-100pct | lld | 1.368 [1.269, 2.833] |
| wasm | t96-smt | core-thin-archive-1pct | lld | 1.574 [1.344, 3.156] |
| riscv | t96-smt | archive-256-1pct | mold | 1.362 [1.308, 1.474] |
| riscv | t96-smt | gp-pairs-16384 | mold | 1.149 [1.127, 1.221] |
| riscv | t96-smt | archive-256-100pct | wild | 1.162 [1.125, 1.214] |
| riscv | t96-smt | archive-256-100pct | reld | 1.145 [1.101, 1.176] |
| riscv | t96-smt | archive-256-100pct | wild-pgo | 1.148 [1.098, 1.185] |

Each cell has 12 primary and 24 independent confirmation samples, three RSS samples per arm per pass, and 4,000 paired bootstrap resamples. All observations are retained. A confirmed win requires the upper 95% Bald/competitor time-ratio bound below one in both passes. Losses and inconclusive comparisons remain visible. Unsupported comparators are unavailable, never wins.

The host is an AMD EPYC 9454P with 48 physical cores / 96 logical CPUs. The two backend campaigns ran sequentially, after compilation and preflight finished. Every allowed CPU used the performance governor during timing; the recorded original governors were restored. Every successful comparator passed the backend runtime contract. Bald output bytes match across all widths and both passes; tool/input identities and sample integrity were audited before publication.

Automatic results compare default worker policies, not equal pool sizes. Bald/Wild/Reld retain --no-fork throughout; this is not forked caller latency. The 96-worker row includes SMT. RISC-V linkers run on this x86-64 host and QEMU validates outputs outside timing; this is not a native RISC-V-host measurement. Full LTO, ThinLTO and non-LTO averages are separate. There is no average across thread widths.

## Validation

All 38 harness tests passed. The CI workflow parses, the test runner passes its shell syntax check, and the qualified Bald source key still matches. [Validation record](validation.json) and [complete preflight audit](preflight-audit.json).

## Versions and build policy

- Bald: `6b0ba72285cf18afc35923662184b89e8d6de4a9`; the previously qualified private PGO binaries are reused with their source key verified.
- Wild: `6c896d31c10cf440a1db4a58a1540ed54918a531`, refreshed from upstream before the campaign. `wild` is the ordinary release build; `wild-pgo` is the separately measured source-matched build from the existing native ELF PGO recipe. Both arms are retained for every configuration.
- Reld: `41edaf8d8f8e07101c20bb99378fd1be4ff2631b`, refreshed from upstream and built using the existing native ELF PGO recipe. `--engine=reld` forces its native engine; unsupported Wasm requests cannot fall back to LLD.
- Mold: retained native PGO build (not refreshed here); recorded checkout `32626eba5d4d578d2a23f633e811d4d865d813a6`. LLD and compiler/runtime versions and hashes are retained in the manifests and resolved-input records.
- No acceptance workload was added to PGO training for this campaign. These figures characterize these recorded build configurations; the PGO comparison is not target-specific retraining of every linker.

## Results

- [Wasm per-width results](wasm-summary.md), [every comparison](wasm-comparisons.csv), and [machine-readable report](wasm-summary.json).
- [RISC-V per-width results](riscv-summary.md), [every comparison](riscv-comparisons.csv), and [machine-readable report](riscv-summary.json).
- [Runner protocol](../../bench-many-core.md).

The initial Wasm setup preflight exposed missing comparator arguments in the imported manifest. It was stopped before timing, the explicit commands were completed for every comparator/workload, and preflight was restarted. Both attempts are retained. No timed samples were dropped or extended.

## Scaling charts

Representative confirmation medians; every workload remains in the linked CSV files.

![Wasm scaling](wasm-scaling.svg)

![RISC-V scaling](riscv-scaling.svg)

## Retained evidence

The archive contains all campaign and preflight records, resolved-input traces, raw samples, build logs, manifests, CPU/governor records, source snapshots, private profiles and recipes. Toolchains, linker binaries, source checkouts and external corpus trees are identified by hashes/revisions rather than duplicated; rebuilding requires those inputs.

[records.tar.gz.part001](records.tar.gz.part001), [records.tar.gz.part002](records.tar.gz.part002), [records.tar.gz.part003](records.tar.gz.part003) readback verified 6,887 files by size and SHA-256. [Audit](archive-audit.json); archive SHA-256 `e8bc947098e64242771a469417481bfb8d3fd5abbb07d4136a7ee06afcf84660`.

Reassemble with `cat records.tar.gz.part* > /tmp/bald-many-core-records.tar.gz` before extracting. Every tracked part is below the repository’s 10 MiB file limit.

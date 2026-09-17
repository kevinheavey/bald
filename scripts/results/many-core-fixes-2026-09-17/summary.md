# Many-core Wasm and RISC-V performance work

Candidate 30 wins every supported Wasm comparison against the frozen Wild builds and LLD. Candidate 29, the last fully qualified RISC-V build, wins every supported comparison against Wild and Reld. Candidate 30 passes the full RISC-V diagnostic screen and the focused checks below; its full RISC-V qualification was stopped to avoid spending another long iteration on benchmarking. These are deliberately separate claims.

## Completed qualification

| Build/backend | Comparator | Wins | Losses | Inconclusive | Unavailable |
|---|---|---:|---:|---:|---:|
| wasm30 | wild | 312 | 0 | 0 | 112 |
| wasm30 | wild-pgo | 312 | 0 | 0 | 112 |
| wasm30 | reld | 0 | 0 | 0 | 424 |
| wasm30 | lld | 424 | 0 | 0 | 0 |
| wasm30 | before | 22 | 4 | 398 | 0 |
| riscv29 | wild | 144 | 0 | 0 | 8 |
| riscv29 | wild-pgo | 144 | 0 | 0 | 8 |
| riscv29 | reld | 144 | 0 | 0 | 8 |
| riscv29 | mold | 143 | 0 | 1 | 8 |
| riscv29 | lld | 152 | 0 | 0 | 0 |
| riscv29 | before | 107 | 2 | 43 | 0 |

Wasm has 53 workloads and RISC-V 19, each at 1, 4, 8, 16, 32, 48, 96 and automatic threads. The host is an EPYC 9454P with 48 physical cores and 96 logical CPUs. Widths through 48 use CPUs 0–47; 96 and automatic use 0–95. RISC-V linking runs on this x86-64 host and QEMU checks outputs. Unavailable means unsupported, never a win. Reld is forced to use its own engine.

Each completed backend campaign has 24 primary and 48 independent confirmation samples, three RSS samples per arm/pass, and 4,000 paired bootstrap resamples. A confirmed win requires both upper 95% time-ratio bounds below one. Full LTO, ThinLTO and non-LTO remain separate. Caching is disabled. Timed runs are isolated from builds/profiling, with fixed affinity and performance governors; original governors are restored. All completed backend instruction/output guards pass.

Candidate 30 also passes the 48-cell native ELF regression gate (12/24 samples), with no instruction/output guard failures and no two-pass confirmed wall-time losses. This is a regression gate, not a new claim of native ELF superiority over every rival.

## Remaining regressions and limits

Four Wasm comparisons remain confirmed losses against older Bald. Faster diagnostic reruns do not erase these observations.

| Workload | Threads | Primary slowdown | Confirmation slowdown |
|---|---:|---:|---:|
| core-data-16mib | 1 | 1.40% | 1.02% |
| rust-collections | 1 | 3.06% | 1.33% |
| large-code-below | 32 | 5.59% | 3.40% |
| mostly-dead | 48 | 7.95% | 5.06% |

The material cases are mostly-dead at 48 and large-code-below at 32. Profiles found lower total sampled cycles in the former and similar cycles with dominant page clearing in the latter. They do not establish a removable copy/parser regression. A topology-aware startup spin experiment worsened the targeted diagnostic and was reverted. Both discarded-field decoder experiments were also reverted after instruction regressions. No fix for these remaining wall-time losses is claimed.

RISC-V candidate 29 retains one inconclusive comparison against Mold (GP16K at 96 threads) and two confirmed older-Bald losses (C release/debug at 32). Candidate 30’s interrupted formal RISC-V run contains 19 primary and 13 confirmation cells at one thread; no full-grid conclusion is drawn from it.

## Focused candidate 30 RISC-V checks

One predeclared five-case diagnostic used 12 interleaved samples per arm and one RSS sample, with runtime and Bald output-identity checks. All correctness and instruction/output guards passed. These medians are diagnostic evidence, not two-pass qualified wins.

| Workload | Threads | Bald 30 ms | Older Bald ms | Wild ms | Wild PGO ms | Reld ms | Mold ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| gp-pairs-16384 | 96 | 12.785 | 16.446 | 18.141 | 18.588 | 18.378 | 13.847 |
| cpp-static | 8 | 14.284 | 14.762 | 28.495 | 28.249 | 27.721 | 23.409 |
| cpp-static | 32 | 16.810 | 18.658 | 28.679 | 28.239 | 27.872 | 24.742 |
| c-64-release | 32 | 8.650 | 8.460 | 9.918 | 9.660 | 9.832 | 12.215 |
| c-64-debug | 32 | 9.036 | 9.059 | 10.703 | 10.497 | 10.383 | 15.840 |

## Retained implementation and validation

- Shared bounded dense-range storage serves Wasm and RISC-V; sparse and full-width keys keep their existing fallback.
- RISC-V reuses immutable relocation-pair indexes and checked GP-only deletion plans, parallelizes suitably sized planning work, and avoids redundant local-symbol and relocation-remapping work.
- Worker pools retain requested widths, reuse caller participation and compact arenas, and avoid empty-victim epoch work in eligible paths. Native narrow-pool behavior is preserved. Wide startup workers wait on a shared OnceLock released by the existing RAII guard.
- Wasm reuses the shared small-direct-input search policy, defers tiny thin-archive pools until selected bytes justify them, and reuses the existing validator hash backend.

Candidate 30 passed 23 RISC-V integration tests, 84 ELF resolution tests, eight cross-ELF semantic cases, 186 Wasm tests (nine skips), both 46-case GC suites, and 2,694 malformed-input cases. Full RISC-V diagnostic coverage (152 cells) and the remaining targeted screens passed. The source fingerprint and timed executable hashes were checked again after the rejected startup experiment was reverted. No production source changed afterward. The repository-wide PGO profile is unchanged; private profiles use held-out training and retain old counters only for unchanged function/CFG identities.

## Reproducibility and evidence

Wild and Wild PGO use revision `6c896d31c10cf440a1db4a58a1540ed54918a531`; Reld uses `41edaf8d8f8e07101c20bb99378fd1be4ff2631b`. These were refreshed at campaign start, not rechecked as upstream HEAD on publication day. Tool identities, command lines, input identities and affinities are recorded in the evidence.

Candidate 30 source key: `f484a4f6878f9118f94073ec9d8d4ee2d1866e0bb7da6e9d72470478542e68bc`.

- [Wasm 30 complete report](wasm30-summary.md), [comparisons](wasm30-comparisons.csv), [JSON](wasm30-summary.json).
- [RISC-V 29 complete report](riscv29-summary.md), [comparisons](riscv29-comparisons.csv), [JSON](riscv29-summary.json).
- [Native 30 gate](native30-gate.json), [Wasm remaining losses](wasm30-losses.json), [RISC-V 30 focused raw results](riscv30-focused.json).
- [Chronological trial record](TRIALS.md), [implementation notes](optimization-notes.md), [benchmark protocol](../../bench-many-core.md).

The archive contains raw completed-campaign records for Wasm 30, RISC-V 29 and native 30; interrupted RISC-V 30 records; focused checks; rejected startup-probe records; source patches, build/validation recipes, and logs. It omits executables, corpus copies, build caches, raw perf recordings and private profile blobs. Earlier trials remain described in the trial record; their complete raw artifacts remain in the original local experiment directory and are not all duplicated here.

Work remaining: resolve the two material Wasm older-Bald regressions with an evidence-backed source change; then validate affected cells. A full RISC-V candidate-30 qualification is still outstanding if a single-build all-grid claim is required. Do not treat the abandoned stricter accept30.py experiment as the acceptance policy.


[records.tar.gz.part001](records.tar.gz.part001), [records.tar.gz.part002](records.tar.gz.part002). [Verified archive identities](archive-audit.json). Reassemble with `cat records.tar.gz.part* > /tmp/bald-many-core-records.tar.gz`.

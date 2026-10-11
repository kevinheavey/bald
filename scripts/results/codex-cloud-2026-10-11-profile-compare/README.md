# Matched Bald/Wild profiles, 2026-10-11

This follow-up profiles the frozen retained Cargo-installed Bald against pinned Wild, on the same captured ripgrep debug/release inputs and the 2,000-object synthetic chain at requested thread widths one and four. Each profile executes 24 fresh links and verifies every output: **288 verified links**. Both arms use the first four permitted CPUs, identical command construction, warm input pages, fresh outputs and BALD_CACHE=0. No builds or wall-time campaigns ran alongside the profiles.

Software cpu-clock user-mode sampling ran at 997 Hz with 4,096-byte DWARF stacks. Reports show self time with relative percentages after filtering to comm=bald or comm=wild; separately named Bald drain threads are excluded and account for less than 0.4% of all samples on these four-thread ripgrep profiles. Harness and verification processes are excluded. CPU time is approximate sampled user time, not elapsed time, kernel time, or an independently confirmed speed ratio. The small chain has relatively few samples and is diagnostic only. No samples were trimmed.

On ripgrep, Bald's relocation-writing loop accounts for approximately 17–19% of these samples; merge scanning accounts for 6–7%, and libc copy/compare routines account for substantial additional time. Wild also spends heavily on debug-relocation application and string merging. See demangled readable reports and the structured top-function summaries in profiles.json. The compressed raw DWARF recordings stay outside Git; their paths and hashes are recorded.

## First targeted candidate: merge-offset memo capacity

Bald already uses a 32-entry per-job direct-mapped cache for repeated references through prepared merge-fragment maps. An offline replay of captured nonallocated-section merge-symbol relocations compared cache capacities and index functions. It includes all ELF archive members, including potentially inactive members, and does not reproduce section liveness, relaxation or actual output placement. It is mechanism evidence, not a speedup model.

| Captured input | Merge lookups | 32-entry hit rate | 128-entry hit rate |
|---|---:|---:|---:|
| ripgrep debug | 1,046,143 | 45.04% | 52.83% |
| ripgrep release | 278,141 | 22.38% | 27.67% |

XOR or multiplicative indexing barely changed the 32-entry hit rate. The first candidate therefore enlarges the existing memo to 128 entries, preserving index arithmetic, map invalidation, range/error handling and the existing specialization for merge-heavy inputs. Small ordinary links keep their value-first loop. This increases per-job memo storage from 512 to 2,048 bytes and clearing work on a map switch; real timing must decide whether the extra locality pays for that cost. Candidate acceptance and regression results will be recorded after the release rebuild.

## Scope correction to the earlier lead summary

The previous 7–17% lead summary described three tiny workloads only. The archived original-cadence full diagnostic has much larger point ratios versus Wild on substantial inputs: approximately 1.9–3.1 on the 2,000-object chain and 1.4–2.8 on ripgrep, depending on thread width. These retain the qualifications of the [earlier report](../codex-cloud-2026-10-11-followup/README.md): nominal diagnostic intervals and a host/corpus-specific measurement, not a universal or independently confirmed scorecard. This investigation seeks further gains in actual linker work without giving up existing wins.

## Memo-capacity pilot outcome

The 128-entry candidate passed merge/radix tests, Clippy, formatting, crate-size and wildcard checks, all 84 corpus checks, and actual GCC/LLVMgold/full/ThinLTO runtime checks. Across all 14 workloads and both thread widths, 28 before/after pairs (56 verified links) produced byte-identical outputs using the same output path. Source patch, binaries' identities and logs are retained; compressed experiment binaries remain outside Git.

The fixed pilot planned 16 blocks of 16 paired rounds per cell on ripgrep debug/release at one and four threads. The one-thread cells completed cleanly: baseline/candidate ratios were 1.02261 [0.98916, 1.05719] for debug and 1.00005 [0.98097, 1.01950] for release. Both were inconclusive. The subsequent four-thread portion aborted on the unchanged host/quota guard. This incomplete campaign is not acceptance evidence, and no observations are pooled with subsequent campaigns. The memo-size change was reverted.

## Second candidate: estimate moderate exact-comparison tables

The profiles also attribute several percent of user CPU to `rehash_dedup_entry`: growing a table rehashes the stored string bytes. The next candidate uses existing distinct-key sketches to size moderate, short-fragment exact-comparison tables from hashes already recorded by scanning. Populations below 65,536 representative fragments retain their original reservations; long-name and giant-table shapes retain their tuned paths. Estimation never determines fragment identity: comparisons still inspect exact bytes and tables still grow on demand. Estimation adds a pass over scan records and can change allocation size; measurement must establish whether eliminating rehash work pays for it.

Because the four-core timing guard rejected the earlier pilot, the next diagnostic reserves one allowed core of the four-core quota for measurement/runtime overhead, with both arms sharing three-core affinity and identical requested thread widths. A fresh A/A calibration is required before candidate claims. These results cannot be presented as a confirmed optimization under the previous four-core affinity or on another host.

## Table-sizing results and retained baseline

Both sizing variants passed the corpus checks, actual plugin checks and all 28 byte-identical before/after output comparisons. The original sizing variant also passed two cardinality tests, merge-core/dedup tests, root Clippy and a final targeted Clippy pass; the reservation-floor variant passed targeted Clippy and formatting. Neither was accepted.

The three-core A/A control completed **16,384 verified links**, ratio 0.99880 [0.99283, 1.00480], within the 1% parity gate. Its ensuing sizing pilot completed clean one-thread debug/release and four-thread debug cells, but aborted at four-thread release block 14 on one additional cgroup throttling event (20 ms recorded throttling time; quiet-host readback zero busy cores). The completed debug cells were nominal regressions: baseline/candidate 0.93526 [0.91323, 0.95783] at one thread and 0.96571 [0.95031, 0.98136] at four; release at one thread was inconclusive. The entire campaign is marked invalid-interference in its raw JSON and is not pooled or treated as acceptance evidence.

An explicit observation run checked `/proc/<pid>/task/*/status` during a verified four-thread ripgrep debug link for frozen Bald, candidate Bald and Wild. Every observed thread mask was `0-2`, matching the inherited three-core affinity. This is observation of those runs, not an exhaustive audit; it establishes no cause for the global container's quota event. The cgroup counter includes other processes. Its guard was retained unchanged.

The first estimator could reserve less storage than the former heuristic, increasing occupancy in previously sparse tables. A refinement preserves each original reservation as a minimum. This removes that particular sizing risk but still pays the estimation pass. Its independent two-core A/A control completed another **16,384 verified links**, ratio 0.99776 [0.99174, 1.00382], also inside the 1% gate. This qualifies the two-core method on that calibration case, not the earlier affinity or every workload.

The refinement's fixed two-core pilot completed all **2,048 verified fresh links**: 16 blocks of 16 paired rounds for four cells, unchanged ready/go boundary and guards, no builds/profilers, no removed observations. Its nominal results were:

| Case | Requested threads | Baseline / candidate | Nominal 95% interval | Verdict with 1% practical margin |
|---|---:|---:|---:|---|
| ripgrep debug | 1 | 0.98723 | [0.96536, 1.00960] | Inconclusive |
| ripgrep release | 1 | 1.01567 | [0.98053, 1.05207] | Inconclusive |
| ripgrep debug | 4 | 0.96384 | [0.95033, 0.97754] | Loss |
| ripgrep release | 4 | 1.00942 | [0.97285, 1.04737] | Inconclusive |

The clean debug regression is roughly 3.8% more time. Therefore the refinement was reverted too. No independent win confirmation or wider performance acceptance campaign was warranted for a rejected candidate. Neither reservation variant nor the memo-size variant is in the retained source. Raw timings, source patches, exact binary hashes, calibration results, test/build logs and reproduction scripts are archived; compressed experiment binaries stay outside Git. No universal equivalence or cross-host claim is made.

## User and kernel CPU accounting

User-only profiles omit kernel work. A separate diagnostic accounts for child user and system CPU with `getrusage(RUSAGE_CHILDREN)` immediately around each direct, no-fork link, before output verification. Alternating arm order, eight fresh links per arm/cell, both thread widths and three inputs produced **96 verified links**. Both arms used the usual four-core affinity. It is CPU accounting, not an elapsed-time campaign: no quota/quiet-host qualification or confidence claim is attached. Raw per-link CPU, faults, switches and output sizes are preserved.

| Input | Threads | Bald user CPU, ms | Bald kernel CPU, ms | Wild user CPU, ms | Wild kernel CPU, ms |
|---|---:|---:|---:|---:|---:|
| ripgrep debug | 1 | 165.8 | 47.5 | 238.5 | 260.6 |
| ripgrep debug | 4 | 192.1 | 81.3 | 294.1 | 341.2 |
| ripgrep release | 1 | 64.6 | 36.0 | 97.4 | 126.8 |
| ripgrep release | 4 | 83.4 | 139.8 | 120.0 | 179.4 |
| chain-2000 | 1 | 7.4 | 15.2 | 13.0 | 23.7 |
| chain-2000 | 4 | 8.7 | 25.3 | 33.5 | 106.3 |

Values are medians, not wall times. Ripgrep debug outputs were 52,528,720 bytes for Bald and 52,871,072 for Wild; release outputs were 30,309,616 and 30,368,960 respectively. The large kernel-CPU difference is not explained by the less-than-1% output-size difference alone. Minor-fault counts also differ substantially. This supports investigating mapping, fault and output-write behavior alongside algorithmic CPU; it does not attribute the difference to a specific syscall without kernel profiling. The four-thread release accounting also shows why optimizing a few percent of user CPU cannot promise a similar whole-link speedup.

## Outcome

The three performance candidates were rejected and reverted. The unchanged retained GNU-fix baseline binaries were restored byte-for-byte from the frozen, independently stored Cargo installation; no source compilation is claimed for that restoration. The first-party source is unchanged from that baseline. Final corpus and actual-plugin readiness checks are repeated on the restored selected binaries, with exact identities recorded. Normal Cargo dependency/fingerprint checking will rebuild from the restored source on subsequent source builds.

The practical result is a clearer, evidence-backed scale of the existing lead and a narrowed bottleneck map, not a newly proven optimization. The existing larger-case original-cadence diagnostics have point ratios around 1.4–3.1 versus Wild on ripgrep and chain-2000; the earlier 7–17% summary was confined to tiny cases. Kernel costs are a substantial part of that larger lead. These results retain their diagnostic scope and are not a public scorecard or universal claim. No package publication, main-branch merge or environment publication occurred.

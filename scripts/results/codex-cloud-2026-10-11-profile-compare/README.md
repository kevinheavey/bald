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

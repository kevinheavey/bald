# Shared-code reuse for WebAssembly and RISC-V

All three proposed reuse changes were implemented and measured. Keep the shared NUL scanner and allocation-free unsigned Wasm compression encodings. Also reuse the existing compact input-arena initializer on the Wasm calling thread. The final RISC-V production paths are unchanged. Reject the small-copy substitution after its focused screen showed a captured-application slowdown. No new allocator, scanner implementation or integer encoder was introduced.

## Decisions

- NUL scanning: expose the existing bounded scanner in bald-input-name. Wasm supplies it to the existing NulStrings iterator through a scanner callback, preserving bald-binary-read as no_std with no runtime-dispatch dependency. The initial RISC-V attribute-parser substitution preserved record-boundary errors but showed no clear timing gain. It was removed after the combined candidate failed the smallest GP/16 instruction guard (+3.342%) in the full primary pass. The final RISC-V parser is unchanged. Its 24-cell Wasm screen has 12 clear time gains and 12 inconclusive comparisons versus the current-main baseline, with no output or instruction failures. The six focused RISC-V comparisons pass guards and remain time-inconclusive.
- Small copies: try bald-output-io::copy_bytes at the two checked Wasm function-body copy sites. The screen finds two gains, 21 inconclusive results and a 5.257% slowdown on captured JSON at 16 threads versus the NUL-only candidate (95% ratio interval [1.008003, 1.074710]). Reject this substitution; the final source keeps its original slice copies. This diagnostic result is not a full two-pass qualification.
- Compression: keep unsigned ULEB32 values inline in the existing edit list and use the existing uint_bytes stack encoder during emission. Signed, memory64 and caller-supplied growth edits retain their existing buffers. The compressed-relocation screen uses about 7.6% fewer instructions at each width versus NUL-only; its short-screen time comparisons remain inconclusive. Across the 24-cell focused screen, encoding-pgo has six clear time gains and 18 inconclusive results versus NUL-only, with no losses or guard failures. This diagnostic predates the RISC-V parser rollback; the full qualification below measures the narrower final build.

- Compact input arena: the first Wasm-only candidate preserved all 54 RISC-V Wild wins, but its shared-memory/1 Wasm primary interval crossed parity. A syscall trace showed that reading its 390-byte input touched a separate 2 MiB arena allocation. Reuse CompactArenaSeed to seed the calling thread with the existing 256 KiB first block. The existing storage owner retains the mapping and normal arena refill handles larger links. The 27-cell screen has 23 gains and four inconclusive results versus that candidate, with no losses; shared-memory/1 clearly wins against Wild (ratio 0.841402, interval [0.829034, 0.866070]). The incomplete prior campaign is retained as stopped.

- Further RISC-V trials: local-symbol cursor caching and its identity-case refinement failed full-matrix instruction guards despite passing focused screens. A trial of the existing short idle-search policy reduced instructions but slowed sparse archives and C++ PIE. Reject all three; the final source returns exactly to compact-pgo. Full records and the failed cases remain in the archive.

## Full qualification

Both complete matrices pass the unchanged per-cell two-pass 95% paired-bootstrap Wild-win criterion. Unsupported comparator commands remain unavailable, never wins.

| Backend | Workload/thread cells per pass | Comparable Wild wins | Wild unavailable | Confirmation geometric time reduction versus Wild |
|---|---:|---:|---:|---:|
| riscv | 57 | 54 | 3 | 23.19% |
| wasm | 212 | 156 | 56 | 31.28% |

All measured candidate outputs match their before builds byte-for-byte. Maximum instruction ratios are 1.023320 for RISC-V and 0.998232 for Wasm, below the unchanged 1.03 limit. Raw resource changes and baseline time comparisons remain in the records.

RISC-V uses the frozen 19-workload matrix at 1/8/16 threads, with a fixed 48 primary and 96 confirmation samples per cell. The initial 12-sample primary collection was inconclusive on C-release/1. Its 40 completed cells had no guard failures. The precision campaign includes every original sample: add 36 samples for those cells, collect 48 for the other 17, and collect 96 confirmation samples for all 57. No source revisions are mixed, and no samples are discarded. Every retained, additional and combined cell must pass the instruction and output guards. The sample budget was fixed before additional collection and not extended again. Wasm uses the full 53-workload standard matrix at 1/8/16/automatic widths, with 24 primary and 48 confirmation samples. Wasm uses three RSS samples; RISC-V adds three per cell and retains the original three where present (six primary RSS observations for the original 40 cells). Both use 4,000 bootstrap resamples, fresh outputs, disabled caches, controlled environments, resolved-input traces and the maintained direct-exec measurement boundary. Each successful arm first passes its workload runtime contract.

The EPYC 9454P host reserves physical CPUs 24–39 under the performance governor. No build, test, profiler or compression job overlaps timed campaigns. Progress analysis runs on CPU 40; harness summaries finish before the next timed campaign. Governor restoration is recorded. RISC-V outputs run under QEMU outside timing; this does not measure linker execution on native RISC-V hardware. The fixed corpora and pinned comparator revisions bound these results.

## Changes relative to the previous Bald build

The comparisons below measure the final optimized binaries against the current-main Bald baseline. The final RISC-V attribute parser is unchanged. All trial results, including the stopped candidate’s gp-pairs-512/8 slowdown, remain in the records.

| Matrix versus previous Bald | Confirmed faster | Confirmed slower | Inconclusive |
|---|---:|---:|---:|
| RISC-V | 0 | 7 | 50 |
| Wasm | 144 | 0 | 68 |

Confirmed RISC-V slowdowns against the previous Bald build (confirmation samples):

| Workload | Threads | More link time | 95% time-ratio interval |
|---|---:|---:|---:|
| cpp-pie | 16 | 1.98% | [1.003897, 1.029680] |
| cpp-static | 16 | 1.72% | [1.005744, 1.039277] |
| gp-pairs-512 | 16 | 3.14% | [1.017171, 1.045252] |
| c-64-release | 8 | 1.66% | [1.005066, 1.040599] |
| glibc-pie | 8 | 2.60% | [1.011378, 1.037482] |
| gp-pairs-512 | 1 | 2.96% | [1.013704, 1.044672] |
| glibc-pie | 1 | 2.59% | [1.014615, 1.031874] |

The six-cell native ELF diagnostic screen has 0 faster, 0 slower and 6 inconclusive comparisons. It is a single-pass regression screen, not a full native performance qualification.

## Validation and build

Validation passes 129 unit tests, 36 RISC-V integration tests, eight optimized cross-ELF differential cases, 186 Wasm integration tests with nine existing skips, 46 GC tests at each memory width, all 2,694 malformed-input cases, and four publication checks. Six canonical native ELF regression cases also pass runtime, byte and instruction checks.

The baseline source is commit 8468389c244c2da82de28b30c9d94520c900f776. RISC-V uses its previously qualified executable directly. The standalone Wasm baseline is rebuilt from that exact source and retained profile to match the maintained scorecard entry point; it is not the older historical Wasm executable. Exact identities and the rebuild recipe are retained.

The candidate uses private source-matched PGO, retaining 48,066 source-matched unchanged records from the previous qualified profile and supplying 40 fresh records for changed functions. Existing native training, RISC-V semantic fixtures and the separate existing Wasm training corpus cover the changed paths, including compressed dense/debug variants. Acceptance objects were not added to training. Global pgo/bald.profdata stays unchanged. These results characterize the recorded optimized binaries; ordinary release builds are different measurement arms.

Final release source key: `e32109c917af9fdb3be61a24dcf84504f89a11f2bd268e90dc447f4976e8c7c5`.

- [Decision and per-width averages](decision.json)
- [Wasm full scorecard](wasm-scorecard.md) and [machine-readable comparisons](wasm-scorecard.json)
- [RISC-V comparisons and both intervals](riscv-comparisons.csv)
- [Validation audit](validation-audit.json) and [native ELF regression samples](native-regression.json)
- [NUL screen](nul-screen.json), [rejected copy screen](rejected-copy-screen.json), and [encoding screen](encoding-screen.json)
- [Compact-arena screen](compact-screen.json) and [fixed precision plan](precision-plan.json)
- [All trials](trials.md) and [before-build identities](before-identities.json)

[Retained records](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/reuse-2026-09-15/records.tar.gz) include all trials, raw measurements, profiles, patches, build recipes and validation logs. [Readback audit](archive-audit.json): 8,650 files verified by size and SHA-256; complete archive SHA-256 `c4157585fec6e5d69ed968d2e76ed61c725a98e4559469b828f0b50b41a1da33`.

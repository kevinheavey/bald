# GNU CPU-cache reuse and the smallest ELF link

Bald wins the nine-object case against the pinned reference linkers in the final preparation-aware experiment on this host: **16.2% less elapsed time than Wild** and **33.0% less than Mold**. The simultaneous Wild interval corresponds to 14.6–17.8% less time. Applying an additional conservative correction for the independently copied same-code control still leaves a **12.0% lower-bound elapsed-time advantage** over Wild.

The optimization itself has a smaller effect. A calibrated, source-only crossover finds **2.54% less elapsed time than prior Bald**, with a nominal 95% interval of **1.97–3.11%**. Prior Bald also beats Wild in the final reference experiment (14.0% less time). The complete reference lead must not be attributed to this patch. The ordinary-copy experiment's incremental point estimate is also 2.52%, but does not qualify as a win under its simultaneous intervals and extra control correction.

Selected source: `9c3014b2d7bee46d91ba77b5b136e4d385e11cc8`. Baseline: `b4d5c46d135f6ebc3dfc426e9e58d8e1729c89d0`, retaining the previous caller-thread optimization. Branch: `perf/cloud-bench-runtime`. Prototype: `a58f8655a32d0ff2d8ab567302e0c3ac359b53f3`. Work started October 11 and completed October 12, 2026 UTC.

## Change and correctness

On GNU x86-64 Linux, six ELF-related crates reuse libc's bounded `memchr` for version-marker searches. This reuses the runtime's existing SIMD dispatch. Other targets retain Rust `memchr`. The wrapper checks empty slices and returns an index only for a pointer returned inside the supplied range; alignment, lengths, all byte values, first matches and guard pages are tested.

A small optional C shim uses the public `<sys/platform/x86.h>` API available since glibc 2.33. It reads the CPU flags already initialized by libc in each fresh process. AES, POPCNT and SHA's SHA/SSE4.1/SSSE3 prerequisites use `CPU_FEATURE_PRESENT`; AVX2 uses `CPU_FEATURE_ACTIVE`, including operating-system extended-register-state checks. The values are cached in a Rust `OnceLock` and used by the digest, GC, SHA and bounded-name scanner. No private libc structure is duplicated or mutated. Older GNU SDKs retain the narrow AES/POPCNT probe and the established SHA/AVX2 detector; other platforms retain their established detection. SHA on 32-bit x86 and ARM remains supported.

The SDK capability probe is optional. Normal Cargo builds automatically include the shim when supported; no extra installation command, runtime shared library or host/workload-name check is introduced. The existing single-command installation of `bald` and `bald-dynamic` is preserved. PIE, ASLR, unwinding, SIMD algorithms, native formats, plugin handoff and existing worker-width policy remain supported.

Validation passed: 24 targeted tests (one additional test intentionally ignored), a forced missing-compiler/SDK fallback test, feature/name tests with AVX2 disabled through GNU runtime policy, all-target Clippy with warnings denied, formatting, wildcard and 611-crate size checks. The ordinary locked release build completed in 8m56s. Fifty-six native links produced 28 byte-identical before/after pairs; 40 alias/response-file links, 24 cache-enabled links, real GCC/LLVMgold/full/thin LTO, fork completion, static PIE, missing-companion checks, and all 84 environment checks with 4,002 traced inputs passed. `receipts.json` records the selected binaries. The debugger observes one Rust general-detector entry before and zero after on a verified nine-object link, with ASLR retained.

## Why initial timing claims were withheld

CPUID costs about 10 microseconds per query here. The pre-change tiny-link profile attributed 54.1% of sampled Bald user CPU to three glibc Intel cache-query functions, 11.6% to Rust's general feature initializer, and 10.0% to static PIE relocation. These sampled shares are diagnostic, not elapsed-time saving estimates. Glibc's initial cache discovery remains unchanged.

The prototype's single-preparation comparisons appeared to beat Wild by 8–12%, but an independent-copy A/A test then measured a 7.6% difference between byte-identical Bald files. The speed difference followed the backing inode when paths were swapped, and a hard link behaved like its original. Counts of faults matched. A post-exit executable-access fence did not remove the effect. The precise kernel/page-cache mechanism is not isolated. Those prototype comparative wins are **withheld**; identical preparation procedures alone did not eliminate backing-file variance.

A common-inode experiment with long before/after phases had a calibration interval too wide for the 1% gate. Its nominal improvement is also unqualified. The final source-only method interleaves links and reverses source assignments across two fixed backing inodes. Each confidence unit averages both assignments. Rewrites, integrity hashes, matching companion selection and bounded text-busy waits occur outside timing. The source bytes and file sizes remain exact; no padding, stripping or modified ELF headers are used. This is a controlled source comparison, not an ordinary-installation or reference-linker benchmark.

## Final measurements

The unchanged ready/go helper times from release immediately before `execve` to parent exit, then drains the process group. Every measured link is a fresh process with a fresh output, disabled link-output cache, warmed inputs and verified behavior. Compiler, quiet-host, 20-GiB output-space and cgroup throttling guards remain unchanged. No observations are trimmed or pooled across protocols. All completed final campaigns recorded zero increases in `nr_throttled` per guarded unit/block.

| Experiment | Verified links | Result |
| --- | ---: | --- |
| Two-assignment, same-code crossover calibration | 8,192 | Ratio 0.99744; 95% CI [0.99008, 1.00485], inside the fixed 1% parity gate |
| Nine-object source crossover, one CPU, one thread | 16,384 | Before/after 1.02607; 95% CI [1.02005, 1.03212], clears the 1% practical margin |
| 16-case crossover pilot, one/four threads, two CPUs | 8,192 | 29 inconclusive, two nominal wins, one nominal loss; not a suite-wide win claim |
| Independent ripgrep-release, one-thread repeat | 1,024 | Before/after 0.99425; 95% CI [0.97519, 1.01367], inconclusive |
| Ordinary-copy, five-arm, 20-preparation confirmation | 32,000 | Qualified Wild and Mold wins after simultaneous intervals and control correction |

The larger pilot flagged a nominal 7% slowdown for ripgrep release at one thread. The independent, fixed 32-unit repeat did not reproduce it, and its interval excludes a consistent slowdown of that size. It **does not establish parity within 1%** and permits roughly a 2.5% slowdown. No repeated large-link loss is confirmed; absence of a confirmed loss is not equivalence. Pilot nominal wins are not promoted to independently confirmed broad wins.

For the reference confirmation, every timed image is an ordinary independent copy on common tmpfs, with equal-length arm directories and original executable names. Twenty preparation orders balance positions for prior Bald, selected Bald, byte-identical prior-Bald control, Wild and Mold. Each preparation supplies eight blocks of 40 balanced five-arm rounds. Matching untimed companions are hard links to their frozen source pair. Complete samples and receipts are persisted before deleting only generated batch copies. Original snapshots, corpus and reference builds remain available.

Inference averages paired log ratios within each preparation and uses Student-t intervals across **20 preparation clusters**, rather than treating 32,000 links as independent. Six simultaneous Bonferroni intervals use family alpha 0.05. The same-code control ratio is 1.00932, interval [0.98934, 1.02970]. Each positive lower bound is additionally divided by `max(control upper bound, 1/control lower bound, 1)` = 1.02970 before applying the unchanged 1% practical margin. No fast copy is selected.

| Comparison (numerator/denominator) | Ratio | Simultaneous interval | Control-adjusted lower bound | Qualified win |
| --- | ---: | --- | ---: | --- |
| Prior Bald / selected Bald | 1.02587 | [1.00866, 1.04337] | 0.97957 | No |
| Wild / selected Bald | 1.19332 | [1.17058, 1.21651] | 1.13682 | Yes |
| Mold / selected Bald | 1.49284 | [1.46736, 1.51876] | 1.42504 | Yes |
| Wild / prior Bald | 1.16323 | [1.13965, 1.18731] | 1.10678 | Yes |
| Mold / prior Bald | 1.45519 | [1.44117, 1.46936] | 1.39960 | Yes |

## Failed attempts and reproduction

`prototype/` retains the initial profile, CPU-query diagnostic, copied-image comparisons, failed controls, inode/resource checks and their raw data. The prototype precision harness failed JSON serialization at its first eight-block checkpoint after 1,024 verified timed links; those individual samples were not persisted and are excluded from every inference. Its exact failed script/log and `replication-status.json` record this limitation. The prototype common-corpus attempt failed with text-busy before collecting samples.

The final crossover initially hit a hard-link rename no-op edge case; all 128 partial samples and the failed script remain archived. The fix removes the leftover temporary link. The first final artifact attempt had a reference-arm key mismatch and failed during preparation with zero timed samples; its script/log/empty report are preserved. Corrected runs use separate labels/data. Neither timing thresholds nor margins were loosened to fix these implementation errors.

Source `/workspace/tooling/bald-env.sh`, prepare ordinary snapshots with `snapshot.py`, and run `metadata-check.py`, `verify.sh`, `check-detector.py`, `crossover-campaign.sh`, `artifact-matrix.py` and `artifact-inference.py` in that order. Existing snapshot destinations are intentionally not overwritten; use fresh directories or remove only owned generated copies after saving evidence. Adapt workspace/tmp paths consistently. `TASK-NOTES.md` is internal orchestration state and is not required for reproduction.

These results cover this Intel managed host's warmed-input, grouped fresh-process nine-object ELF case at explicit one-thread width. They do not establish cross-host, idle-cadence, default-width, cache-enabled or other-format performance. Functional checks cover additional formats and cache modes. The reusable environment remains unpublished; no registry release or merge was performed.

# Mold improvement attribution, 2026-09-19

The production-oriented benchmark baseline is the filesystem used by an ordinary
build directory: ext4 on this host. Tmpfs remains separate diagnostic coverage.
Both are filesystems; the relevant distinction is disk backing and its allocation,
page-fault, and writeback behavior. Warm input caches and normal linker completion
remain the protocol; adding an external fsync would measure a different workload.

## Controlled comparisons

`replay.py` tests four previous problem applications, seven binary variants, and
two filesystems. Each cell has one warm-up and eight measured links. Random arm
orders are paired with their reverses, balancing before/after order. Outputs are
fresh, inputs warm, Bald's link cache disabled, and thread settings native defaults.
No builds or other benchmarks ran concurrently. These are focused diagnostics,
not a new full-corpus qualification. Validation checks successful ELF output and
process-tree completion; it does not execute applications or repeat export audits.

The controls are:

- Preserved August C++ Mold `3eca4396`, GCC 13.3 Release, no PGO, system allocator.
- Rebuilt September C++ Mold `8794986`, the last C++ mainline before the Rust
  merge, with the same GCC version, Release settings, system allocator, no PGO,
  no LTO, all architecture targets, and bundled TBB. The bundled dependencies
  other than disabled mimalloc are unchanged between these source revisions.
- Current Rust Mold `0e9fa3df`, built with Rust 1.98.0 for all targets, with each
  combination of PGO on/off and mimalloc/system allocator. The PGO+mimalloc arm
  is the frozen competitor used by the final qualification. The PGO system arm
  uses the same profile rather than retraining it for a different allocator.
- Frozen final Bald V2, unchanged throughout this investigation.

`builds.json`, the CMake caches, and `replay.json` retain build settings, binary
hashes, full commands, output sizes, ordering, and samples. `summary.json` contains
paired time ratios and bootstrap intervals; `summarize.py` reproduces it. Ratios
greater than one mean the denominator is faster. Aggregate intervals concern
these four fixed workloads and run noise, not the entire corpus or all software.

The retained August C++ executable was not the historical PGO executable from
the earlier canonical scorecard. That executable was overwritten. These controls
explain the measured retained-old-build versus current-build difference; they do
not reconstruct every historical scorecard transition.

## Measured results

Equal-workload geometric aggregates of paired ratios on **onefetch, cargo-audit,
rainfrog, and ruff**. Percentages are reductions in wall time, not throughput
increases. All 504 warm-up/measured links produced successful ELF output.

| Controlled change | ext4 less time | tmpfs less time | Interpretation |
|---|---:|---:|---|
| August → September C++ source, same build settings | **11.3%** | **19.6%** | Real upstream improvement, independent of the Rust rewrite, PGO and switching allocators. |
| System allocator → mimalloc, current Rust with PGO | **7.9%** | **12.2%** | A meaningful allocator contribution to the stronger replacement binary. Without PGO the reductions are 7.8% and 14.3%. |
| No PGO → PGO, current Rust with mimalloc | 2.1% | −0.6% | Neither aggregate establishes a gain: both 95% ratio intervals include 1. |
| Retained old binary → frozen current competitor | **11.2%** | **15.9%** | Net observed replacement gain for these cases and conditions. |

The source-improvement old/new ratio is 1.127 [1.113, 1.156] on ext4 and
1.244 [1.217, 1.270] on tmpfs. The PGO-allocator comparison is 1.086
[1.038, 1.113] and 1.139 [1.104, 1.171], respectively. The PGO-only comparison
is 1.022 [0.999, 1.042] and 0.994 [0.958, 1.030].

With PGO disabled and the system allocator in both builds, current Rust takes
**12.5% more time on ext4 and 20.6% more on tmpfs** than the updated September
C++ source. That contrast includes the language/compiler/implementation change;
it does not establish a general Rust-versus-C++ performance result. It does show
that the observed replacement gain cannot be credited to the rewrite alone.

These effects must not be added: they are different conditional comparisons,
and source, allocator, compiler and PGO can interact. The historical canonical
Mold already used PGO and mimalloc, so the allocator gain against the retained
system-allocator binary is not a new feature that every prior benchmark lacked.

| Application | Old C++ ext4 ms | New C++ ext4 ms | Current Mold ext4 ms | Final Bald ext4 ms |
|---|---:|---:|---:|---:|
| onefetch | 327.5 | 276.1 | 283.3 | 244.8 |
| cargo-audit | 364.6 | 314.2 | 320.2 | 251.4 |
| rainfrog | 1175.7 | 1136.7 | 1111.1 | 956.5 |
| ruff | 551.1 | 480.1 | 485.9 | 351.0 |

These times are medians; ratio statistics use paired log ratios. Bald's aggregate
advantage over current Mold is 1.234x [1.199, 1.291] on ext4 in this focused set.
This does not extend the previous full-corpus tmpfs qualification to ext4 or
establish a ranking against Wild, which was not part of this investigation.

## Where the source gain shows up

Three separate `--perf --no-fork` diagnostics per Mold arm, with fresh ext4 output,
localize much of the gain before output copying. These instrumented links are
excluded from the timing comparisons above. `profiles.json` retains their full
stdout/stderr; `profile-summary.json` reports median phase times in milliseconds.
The script also retains three Bald `--stats` diagnostics per application.

| C++ phase | onefetch August → September ms | rainfrog August → September ms |
|---|---:|---:|
| Entire `before_copy` phase | 92 → 54 | 181 → 128 |
| `resolve_symbols` | 18 → 8 | 24 → 10 |
| `compute_section_sizes` | 22 → 1 | 88 → 1 |
| Output opening/allocation | 34 → 41 | 242 → 242 |
| Output copy and build ID | 161 → 149 | 708 → 717 |

This is consistent with cheaper symbol work and moving merged-string work off
the serial section-sizing path. Background work is overlapped or moved, not
eliminated: do not sum nested/overlapping phase deltas or assign the whole gain
to one commit. For rainfrog, output allocation/copy remains roughly 950 ms on
ext4, explaining why its CPU-side improvement is less visible end to end there.

The best new borrowing candidates concern export-heavy inputs. Their small
dynamic tables are not established bottlenecks in these four Rust applications;
the phase evidence does not justify promising a large gain from those changes.

## Relevant source changes

These changes are present between the retained August C++ source and September
C++ source. The source comparison isolates their combined effect; it is not an
individual commit bisection.

| Change | Mechanism | Bald status |
|---|---|---|
| [Thread-local arena blocks](https://github.com/rui314/mold/commit/5ef9acad1faa0d95c9684e075e8c7b7061ba16e4), later larger blocks and on-demand commitment | Fewer allocator calls and less contention/page work | Bald already uses worker-local arenas and huge-page-aware allocation (`bald-input-storage`, `bald-arena-core`, `bald-bumpalloc`). Switching wholesale to mimalloc is not an established improvement. |
| [Cheaper symbol registration](https://github.com/rui314/mold/commit/8d9cdfef3ddf53bcd22fed4a72d2ffefbe7a2537) | Skip unused wrap lookups; obtain thread-local bins once per file | Bald already has an empty-wrap fast path, prehashed metadata, and file-local scatter into independent symbol shards. |
| [Consecutive debug relocations](https://github.com/rui314/mold/commit/2c402f707fdee9130d7949479cbf8485a2cab89d) | Reuse symbol/section lookup state, try nearby fragments before binary search | Bald already caches the last symbol and merge map, uses bucketed fragment lookup and prepared offset caching (`bald-output-apply/src/merge.rs`, `bald-layout-merge-types`). |
| [Background debug-string merging](https://github.com/rui314/mold/commit/f585fee6cafd0bfdd366473a425d982174d876a5) | Overlap nonallocated merge work with symbol processing and GC | Bald already overlaps merge scanning **and deduplication** with resolution/GC, and can pipeline scans with archive loading (`bald-elf-finish-resolution`, `bald-layout-bin-merge-dedup`). Further layout overlap needs a profile, not a duplicate implementation. |
| [Parallel dynamic symbol/string emission](https://github.com/rui314/mold/commit/60606576225477e8875aa13e39f2bafd6b441ffa) | Parallel offsets and independent output ranges reduce the serial tail | **Partly borrowable.** Bald builds large dynamic strings/hashes in parallel, but its prefix-offset loop and final `write_symbols` loop are serial. Target large export tables; preserve order, TLS/COPY/PLT semantics and incremental recording. Ordinary small tables need a serial threshold. |
| [Four-byte GNU hashing](https://github.com/rui314/mold/commit/046a644906c35eac9fd01c09fd88ead1d2bbf1f0) | Evaluate the same polynomial four bytes at a time, shortening the dependency chain | **Directly borrowable candidate.** `bald-elf::gnu_hash` still processes one byte per iteration. The potential benefit is chiefly long names/large dynamic symbol tables. End-to-end benefit is not measured here. |

Mold's avoidance of `fallocate` on tmpfs predates this comparison (March 2026),
as does its lock-free sharded symbol interning (July). They are useful designs,
but do not explain an August-to-September Mold gain. Bald's recently fixed tmpfs
allocation issue was on Bald's side.

Mold also restores inherited transparent-huge-page policy at startup. This
runner already reports `PR_GET_THP_DISABLE = 0`, so that is not an explanation
for the observed difference here. Bald already advises large arena allocations.

## Borrowing priorities

1. Measure block-at-a-time GNU hashing on long names and export-heavy links.
2. Profile, then parallelize the remaining large dynamic-symbol emission and
   prefix-sum work if it is material. Keep small-table and recording paths correct.
3. Reuse existing Bald merge caches, arena allocation and background deduplication;
   do not duplicate them because they appear in Mold's recent commit list.

No Bald implementation or PGO profile changed in this investigation. Candidate
ideas above are source-backed opportunities, not claimed speedups or shipped fixes.

## Upstream cross-check

The archived `upstream-sync.md`, `upstream-sync-performance.md`, and raw CSV are
Mold's own September 9 report, recovered from `a7e9aac^` before their removal.
They describe a different host and corpus: a batch of source improvements reduced
Rust time by 6.1% geometrically, while Rust still took 2.9% more time than the
then-current C++ build. That independently cautions against attributing the gain
to the language rewrite itself. These upstream numbers are not mixed into our
local aggregates. See `upstream-LICENSE` for the copied upstream material.

# LTO metadata and sparse value storage

Baseline: `0765d596` (`106dae80` production code). Both binaries use the same
Clang-built LLVM 22 backend from `bald-wasm-clean-sdk`; backend rebuilding and
compiler changes are excluded from the comparison. Links are pinned to CPUs
0–1 with two linker/worker threads. Counters, time and peak RSS are measured in
separate runs, alternating binary order. Builds and regression tests finish
before measurements begin. Output hashes must match within and between binaries.

## Changes

The shared LLVM metadata reader now calls
`lto_module_create_in_local_context`. LLVM uses lazy bitcode loading for that
API: symbol extraction does not materialize function bodies. Its context is
owned by the temporary module and released after the metadata has been copied.
The existing C-API code-generation path still creates its modules in the shared
context, as required by `lto_codegen_add_module`. This also benefits PE's use of
the shared metadata reader. It does not change backend discovery or distribution.

Wasm final links size optional symbol-value rows through each object's last live
symbol. Empty and retired rows allocate no entries; stable object/symbol
coordinates, missing values, and the full `u64` value domain are preserved.
The already-sorted live-symbol list lets row boundaries be found by binary
search rather than another complete symbol traversal. Lookup still uses the
existing shared `RaggedTable`, with no hash lookup or representation dispatch.
This trims dead tails; it does not compress holes inside retained rows.

The initial linear sizing prototype is retained as measurement evidence in
[sparse-live-rows-linear.json](sparse-live-rows-linear.json). It saved 648 KiB on
the mostly-dead case but added about 0.12% instructions on dense inputs, motivating
the boundary-search revision. [lto-sparse-thin-linear.json](lto-sparse-thin-linear.json)
records the intermediate combined candidate, not the final implementation.

## Isolated metadata measurement

Five samples per metric, before changing value-table sizing:

| Case | Instructions before → after | Elapsed before → after | Peak RSS before → after |
|---|---:|---:|---:|
| Captured C++ full LTO | 11,427,970,542 → 8,192,907,933 | 1.8534 → 1.3684 s | 125,156 → 125,136 KiB |
| Mostly-unused bitcode archive | 1,141,559,434 → 846,627,040 | 0.10518 → 0.07925 s | 41,748 → 41,740 KiB |

The full-LTO instruction reduction is 28.3%, with 26.2% lower elapsed time.
Unused archive instructions fall 25.8%. Peak RSS is effectively unchanged;
this is a CPU improvement, not evidence of lower whole-link LTO memory.

Raw records: [full](lto-local-context-full.json),
[unused archive](lto-local-context-unused.json).

## Final C++ and native measurements

Five samples per metric for LTO:

| Case | Instructions | Elapsed | Peak RSS |
|---|---:|---:|---:|
| C++ full LTO | 11,418,450,383 → 8,196,027,105 (-28.22%) | 1.8524 → 1.3690 s | 125,160 → 125,160 KiB |
| C++ thin LTO | 13,986,260,617 → 10,744,690,408 (-23.18%) | 1.5146 → 1.0271 s | 107,536 → 106,832 KiB |

Raw records: [full](lto-sparse-final-full.json), [ThinLTO](lto-sparse-final-thin.json).

The 12-case native corpus isolates value-row sizing by comparing against the
metadata-only candidate. Seven samples per metric show instruction changes
between -0.031% and +0.027%, with matching output hashes and runtime checks.
The mostly-dead and signature-mismatch cases save 764 and 760 KiB respectively.
[Native record](sparse-live-rows-final.json).

The initial seven-sample shared-library RSS median rose by 768 KiB, but both
binaries had overlapping, bimodal samples. A separate 31-RSS-sample check gives
26,884 → 26,888 KiB for shared output, and 40,624 → 39,860 KiB for mostly-dead
input. Thus the shared case is effectively flat while the sparse saving repeats;
the noisier seven-sample result is preserved rather than hidden.
[Expanded RSS record](sparse-live-rows-rss.json).

## Repeated LTO and persistent caches

The existing retirement fixture forces a late native archive extraction and two
worker rounds. Both binaries' phase traces confirm two rounds in full and ThinLTO.
Full and ThinLTO outputs match the baseline and execute `result() == 42` in Node.
Five samples per metric:

| Case | Instructions before → after | Elapsed before → after | Peak RSS before → after |
|---|---:|---:|---:|
| full | 4,165,489,040 → 4,127,700,966 (-0.91%) | 0.59993 → 0.59415 s | 72,192 → 72,192 KiB |
| thin-cold | 2,450,843,043 → 2,414,059,763 (-1.50%) | 0.20451 → 0.20103 s | 56,832 → 56,832 KiB |
| thin-warm | 275,162,008 → 238,336,592 (-13.38%) | 0.04333 → 0.03971 s | 35,052 → 33,516 KiB |

Each binary has its own cache. Cold measurements delete that cache before each
individual run. Warm measurements prepopulate it and verify that cached object
hashes and modification times do not change across any measured run. Worker
processes are fresh in both cases; full LTO has no persistent object cache.
The warm retirement case saves 13.38% instructions and 1,536 KiB peak RSS.

Raw records: [full](lto-sparse-retirement-full.json),
[ThinLTO cold](lto-sparse-retirement-thin-cold.json),
[ThinLTO warm](lto-sparse-retirement-thin-warm.json).

`bench-wasm-captured.py` now supports `--thin-cache cold|warm` and
`--min-worker-phases 2` to reproduce these checks on captured inputs. Retirement
inputs are generated by `wasm-backlog-lto.py --retirement`; native fixtures by
`wasm-backlog-corpus.py --prepare`, and the unused archive by
`wasm-lto-archive-corpus.py`. The JSON records contain input and binary hashes,
exact link arguments, affinity, phase validation, individual samples and cache
snapshots. All final instruction counters ran at 100% coverage.

## Validation and bounds

- Both standalone and unified entry points: 151 Wasm regressions each, no skips.
- Matching LLVM 22 backend: 44 Emscripten full/ThinLTO application checks across
  both entry points, including wasm64, exceptions, archives and pthread TLS.
- Shared-reader coverage: all five PE LTO integration tests pass with LLVM 18,
  including mixed archives, exports and ThinLTO cache reuse.
- Thirteen Wasm and three shared LLVM unit tests, clippy with warnings denied,
  formatting, Python syntax and diff checks pass.
- No GitHub Actions were dispatched or workflow triggers changed.

This pass reduces metadata scanning and unused value storage. Backend optimization
still dominates substantial uncached LTO work. Sparse holes within a retained row,
resolution-cache storage and partial-link value tables remain unchanged. The
measurements support these specific improvements, not a universal memory or
speed guarantee across arbitrary inputs.

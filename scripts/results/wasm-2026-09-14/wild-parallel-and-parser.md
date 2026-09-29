# Wasm parallelism and parser checkpoint

Bald at `102cdc16` wins **49 of 54 comparable Wild rows** and all **56 LLD rows** in the primary matrix. This is **not an accepted performance checkpoint**: many-small at eight workers exceeds the 3% instruction guard (ratio **1.0319425565**), and the new close wins lack independent confirmation. Work continues on the five primary losses and the guard regression.

The optimized binary SHA-256 is `ce324538cfa2015346115ca44801a1f636c673652d6eccb2a082d4dcd2dadf5c`. Its before binary is `96d58024`, SHA-256 `0e1a1b905f7d2731343755e0028f4d2dfc992ae9669125b590294aab6f28a9a1`. The before checkpoint passes the guard with maximum ratio 1.0050587953 against `82bb1a4f`; its primary result is 43/54 Wild, also the count achieved by its before arm in that same run. Counts across different runs should not be interpreted as source regressions without the paired evidence.

## Remaining primary losses

| Case | Workers | Bald ms | Wild ms |
|---|---:|---:|---:|
| large-code-archive-tail | 8 | 34.309 | 30.627 |
| rust-ripgrep | 8 | 31.328 | 27.112 |
| large-code-archive-tail | 2 | 44.346 | 43.678 |
| large-code-archive-tail | Auto | 34.799 | 30.855 |
| rust-ripgrep | Auto | 30.984 | 25.902 |

The preceding `82bb1a4f` optimized checkpoint wins 46/54 primary Wild rows and passes its guard, but 16-sample comparisons fail to confirm debug-stripped and pulldown at eight workers. Large-code-above and archive-sparse at eight workers confirm. This distinction is preserved in the archive.

## Changes and follow-up trials

`96d58024` reuses validated function context while retaining full body validation and size-limit checks. The selected `102cdc16` changes lower medium-size parallel definition and GC thresholds, refine automatic pools for eligible Wasm inputs, coalesce ordered data segments, emit large uncompressed CODE directly, prove lazy archive body framing, reuse cheap core payload iteration, and specialize stripped-debug proof reading. Fallbacks preserve malformed-input diagnostics and full-width semantics. The automatic pool refinement applies only up to 128 command inputs; a unit test covers larger input counts.

Independent ordinary trials preserve source patches, frozen binary hashes and before/after measurements. Plain name encoding and two wider structured-validation proofs provided insufficient benefit and were reverted. The first compact function-location trial was mixed. A fresh optimized profile showed CODE layout cost increasing while emission fell, motivating a second trial against `102cdc16`.

That second location trial passes all 50 ordinary rows and improves archive-tail at 1/2/8/automatic workers from 53.093/49.530/36.945/39.179 ms to 52.533/48.991/36.646/38.523 ms. The maximum instruction ratio is 1.0036198248. It is selected for the next optimized experiment, not yet accepted based on PGO results.

The many-small guard profile identifies extra per-object parallel hash bucket allocations. Grouping adjacent objects into shared bucket batches preserves symbol and conflict order. This trial passes 50 ordinary rows with maximum instruction ratio 1.0054927249 and reduces many-small eight-worker instructions by 1.44%; elapsed time there increases from 8.667 to 9.003 ms. Its optimized tradeoff remains pending. Future guard checks retain the last passing `96d58024` binary as the before arm so this failed checkpoint cannot hide cumulative instruction growth.

## Validation and measurement scope

The combined `102cdc16` source passes 81 unit tests; its optimized binary passes the 185-test integration suite (9 skips), 46 GC tests at each memory width, and 2,694 malformed-input comparisons. The batching trial passes 81 expanded unit tests and the location trial passes 82; both pass those full correctness suites. All measured Bald before/after output hashes match. Every archived timed row passes runtime preflight, sample/median, RSS and counter checks. The sole guard failure is explicitly retained above.

Wild remains pinned to `bfc64fd6da2812351e9b4047613cb2dbadcfa936`, using `-flavor wasm --no-fork` with experimental platforms enabled. LLD is version 22. Wild does not support the two large-code-archive rows. Reld at `92436c0a983b0828de445ddc86945cf35c90831f` rejects the Wasm flavor and supplies no comparable timing.

The runner and fixed PGO training corpus are unchanged; exact acceptance workloads remain held out. Ordinary and primary rows use eight elapsed and instruction samples, confirmations sixteen, and two RSS samples. Timing is isolated from builds, correctness, profiling and archive compression, pinned to CPUs 24–31 with the performance governor. Cross-linker comparisons retain the established runtime/section contract rather than requiring matching layouts.

## Evidence

[Audit](wild-parallel-and-parser-audit.json) and [records archive](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-14/wild-parallel-and-parser-records.tar.gz) contain **60 benchmark records and 825 measured rows**, including rejected trials and prior confirmation failures. Diagnostic cycles/instruction profiles and selected-input traces are included. The guard profile preserves an initial failed command with an incorrect binary path, followed by the corrected successful profile; the failed command is not a timing result. Trace-selected counts are diagnostic because tracing changes archive batching.

This supplements the [previous checkpoint](wild-debug-and-reachability.md) and retains the same [coverage inputs](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and [routing inputs](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz). The compact sort-key trial and next combined PGO run are excluded because they are not yet complete.

Reading the archive back verified all 60 records and 825 rows, with the one documented guard failure. Archive size: **15,211,469 bytes**; SHA-256: `884cd365843e85176a76dfa320d88ab138c2de0b6eeea1bbe70d27fbc07909c2`.

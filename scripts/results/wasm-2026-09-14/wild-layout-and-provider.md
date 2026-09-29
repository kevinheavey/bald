# Wasm layout and provider checkpoint

Bald at `6c53aeea` wins **49/54 comparable Wild rows** and **56/56 LLD rows** in the established primary matrix, with the instruction guard passing. Five primary Wild losses remain, and archive-dense fails an independent confirmation. This checkpoint does not meet the goal of winning across the matrix.

The optimized binary SHA-256 is `875694a3d4b259aa9800586862f58f0ab5534115cf58b45a88134b57d8639840`. The before arm is the last passing `96d58024` binary (`0e1a1b905f7d2731343755e0028f4d2dfc992ae9669125b590294aab6f28a9a1`), so the failed guard at `102cdc16` cannot hide cumulative instruction growth. The maximum ratio is **1.0232113817**. Many-small at eight workers falls to ratio **1.0014152250**, with elapsed time improving from 8.916 to 7.754 ms. Thirty of 56 rows improve over the before arm.

## Outstanding rows

| Case | Workers | Bald ms | Wild ms | Evidence |
|---|---:|---:|---:|---|
| large-code-archive-tail | 8 | 32.613 | 30.063 | Primary loss |
| rust-pulldown-cmark | 8 | 12.059 | 10.889 | Primary loss |
| rust-ripgrep | 8 | 30.703 | 27.823 | Primary loss |
| large-code-archive-tail | Auto | 33.596 | 30.525 | Primary loss |
| rust-ripgrep | Auto | 30.781 | 27.302 | Primary loss |
| archive-dense | 8 | 10.366 | 9.646 | Confirmation loss |

Independent 16-sample comparisons confirm dense at eight workers (8.779 versus 11.284 ms), debug-stripped at eight (9.375 versus 10.189), archive-tail at two (43.557 versus 44.631), and ripgrep at two (38.254 versus 38.889). Archive-dense's primary win (9.562 versus 11.005) does not survive confirmation and remains outstanding.

## Changes and subsequent trials

`6c53aeea` groups adjacent small objects into shared parallel definition bucket batches, preserving canonical names and duplicate/error order. It also stores unchanged CODE locations in four bytes per function, promoting to complete adjustment records when needed. The source passes 82 unit tests and full optimized correctness.

Three later changes are selected in source commit `e75a45c0`; their combined optimized result is pending and is not part of the 49/54 claim:

- Fixed canonical CODE headers avoid temporary vector work. Its ordinary trial passes all 50 rows and reduces archive-tail instructions by about 0.35%, with a small eight-worker elapsed gain.
- Combined storage-class/name ordering uses one cached-prefix sort. Full names and coordinates settle ties after a 126-bit prefix; full-width coordinates remain intact. Archive-tail at eight workers improves from 37.752 to 36.365 ms, and automatic workers from 37.723 to 36.429 ms, with roughly 1.2% fewer instructions. Ripgrep eight-worker time regresses by about 1.8%, requiring combined optimized assessment.
- Reserving provider names at 4K entries reduces ordinary pulldown instructions about 0.7%, archive-dense about 1.5%, and archive-sparse about 11%. Both pulldown and both archive-dense elapsed rows improve. Provider-count diagnostics find 5,927 entries for pulldown, 9,300 for ripgrep and 16,320 for archive-dense, below the prior 32K reservation threshold.

The following trials are rejected and preserved:

- Compact 24-byte sort keys add instructions and slow several relevant rows.
- Lowering definition/prefill/GC thresholds to 8K provides no useful targeted eight-worker gain.
- Parallel provider names at 4K with adaptive hash batches fail the instruction guard on archive-sparse eight workers: **1.0985142515**.
- A five-byte debug-reader window fails the guard on both collections and both ripgrep rows, with maximum **1.0621966688**, and worsens ripgrep time.
- A bounded core-section proof for lazy metadata passes differential parser/error tests and the guard but provides insufficient elapsed benefit. Long custom names, duplicate linking sections and unproven framing retain the full parser path. This trial is not retained.

Each of these eight subsequent ordinary trials has 50 measured rows. All passed full correctness; the two explicitly rejected trials above account for all five archived instruction-guard failures.

## Validation and measurement

Every candidate in this archive passes the 185-test integration suite (9 skips), 46 GC tests at each memory width, and 2,694 malformed-input comparisons. Unit totals are 82 or 83 for the ordinary candidates; the newly combined `e75a45c0` source passes 84. The optimized `6c53aeea` binary passes the full suites. All archived Bald before/after output hashes match, runtime preflight passes, samples/medians and RSS match, and counters run at least 99%.

Wild remains pinned to `bfc64fd6da2812351e9b4047613cb2dbadcfa936`, with `-flavor wasm --no-fork` and experimental platforms enabled. LLD is version 22. Two large-code-archive rows remain unsupported by Wild. The previously checked Reld fork (`92436c0a983b0828de445ddc86945cf35c90831f`) rejects the Wasm flavor.

Primary and ordinary comparisons use eight elapsed/instruction samples and two RSS samples; confirmations use sixteen. Timings are pinned to CPUs 24–31 with the performance governor and isolated from builds, correctness, profiling and compression. The runner and fixed PGO corpus remain unchanged; exact acceptance workloads stay held out. Cross-linker output comparisons retain the established runtime/section contract rather than requiring identical layouts.

## Evidence

[Audit](wild-layout-and-provider-audit.json) and [records archive](wild-layout-and-provider-records.tar.gz) contain **31 benchmark records and 461 rows**. Readback verifies all integrity checks and identifies the five explicit rejected guard failures. The archive includes patches, manifests, commands, correctness logs, selected profile data, eight-worker Bald/Wild phase traces and provider counts. Raw perf data, binaries and build trees are excluded. Profile diagnostics use eight replays per arm at 7,997-Hz cycle sampling; these are not acceptance timing.

Archive size: **6,325,793 bytes**. SHA-256: `c0d3c079ae463300bd28e87c75af810febe1914c336a2463f262582498e51010`.

This supplements the [parallel/parser checkpoint](wild-parallel-and-parser.md), using the unchanged [coverage inputs](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and [routing inputs](https://github.com/kevinheavey/bald/blob/a785bf7d3112000fecccceb79a2ab2ba9b111aa9/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz). The `e75a45c0` PGO build and matrix are excluded because that work is not complete.

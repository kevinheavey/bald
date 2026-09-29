# Wasm debug-relocation and reachability checkpoint

Bald at `64af16dc` wins **42 of 54 comparable Wild rows**, and all 56 LLD rows, in the established primary matrix. One-worker ripgrep is now a confirmed win. Twelve primary Wild losses remain; this checkpoint does **not** meet the goal of beating Wild across the matrix.

The optimized Bald binary has SHA-256 `7e5764aca826b6a9f37751f26748bc972e27cff55f0410cb2a2188c5b631b32e`. Its before binary is the `988c2ddb` checkpoint, SHA-256 `2328277aae3f9e108bf18a5d4239bdbea580ef54367c7b2f0e3a47d874fb3615`. The before checkpoint won 41/54 Wild rows. The largest after/before instruction ratio in the new 56-row primary is **1.0056831722**, below the 1.03 guard.

## Ripgrep result

| Workers | Before ms | After ms | Wild ms | Status |
|---|---:|---:|---:|---|
| 1 | 50.735 | 46.171 | 48.317 | Primary win |
| 8 | 35.466 | 32.355 | 24.883 | Still behind |
| 2 | 43.763 | 39.185 | 38.596 | Still behind |
| Auto | 34.849 | 32.939 | 26.775 | Still behind |

An independent 16-sample comparison confirms the one-worker win: **45.855 ms Bald versus 47.978 ms Wild**, about 4.4% faster. The optimized change reduces ripgrep instructions by approximately 14% across these worker settings. One-worker median RSS falls from 78.25 to 69.11 MiB.

## Changes and trials

- `988c2ddb` consumes completed GC bitmaps and materializes fully live words in bulk. The initial per-set-bit materialization trial was slower and is retained as rejected evidence. The bulk variant passed 72 unit tests, full correctness, and 30 ordinary comparisons.
- `64af16dc` extends the stripped-DWARF proof to `GLOBAL_INDEX_I32` relocations. It checks the absent addend, accepted symbol kinds, bounds and overlap, and preserves the decoder's chunk flags. Unsupported or malformed lists retain the complete decoder and its first-error order. The captured ripgrep inputs contain 385 lists with roughly 576,000 records previously excluded by this kind; that diagnostic count includes unselected archive members. The ordinary trial improves ripgrep from 61.628 to 55.520 ms at one worker and 39.053 to 36.560 ms at eight.
- `85996425` marks literal data leaves on discovery, avoiding unnecessary frontier entries. Its separate ordinary trial improves large eager and archive-tail eight-worker rows by about 4.4% and 3.4%.
- `d7f771a5` packs cached resolution coordinates into 64 bits when the entire input shape fits, retaining wide storage otherwise. Its ordinary trial improves several large two-worker rows and the eight-worker partial row.
- `121f0753` keeps the interner's flat provider-ID allocation and lends slices to archive members. Its ordinary trial improves archive-tail, archive-dense and pulldown at eight workers, but regresses ripgrep eight-worker time by about 1.2%. The combined optimized build must assess that tradeoff.
- A 256-byte structured-integer validation proof passed correctness but provided no useful ripgrep timing improvement and was reverted. Diagnostic coverage and its differential tests are preserved.

The last three accepted changes were measured independently, then combined. Their optimized matrix is pending and is not part of the 42/54 claim.

## Remaining primary Wild losses

These are primary measurements; close differences are not confirmed regressions or wins.

| Case | Workers | Bald ms | Wild ms |
|---|---:|---:|---:|
| large-code-above | 8 | 31.163 | 30.430 |
| large-code-archive-tail | 8 | 39.356 | 29.442 |
| debug-stripped | 8 | 11.346 | 11.162 |
| rust-pulldown-cmark | 8 | 12.058 | 11.674 |
| archive-sparse | 8 | 5.151 | 5.144 |
| archive-dense | 8 | 10.518 | 10.506 |
| rust-ripgrep | 8 | 32.355 | 24.883 |
| large-code-above | Auto | 32.246 | 30.879 |
| large-code-archive-tail | 2 | 48.815 | 44.138 |
| large-code-archive-tail | Auto | 39.571 | 30.041 |
| rust-ripgrep | 2 | 39.185 | 38.596 |
| rust-ripgrep | Auto | 32.939 | 26.775 |

## Validation and measurement scope

Each accepted ordinary trial passed the 185-test integration suite (9 skips), 46 GC tests at each memory width, and 2,694 malformed-input comparisons with zero failures. The optimized `988c2ddb` and `64af16dc` checkpoints passed those same suites. The later combined source passed 75 unit tests. Bald before/after output hashes match in every measured row; cross-linker comparisons use the established runtime and section contracts, not byte-identical output layouts.

Wild remains pinned to `bfc64fd6da2812351e9b4047613cb2dbadcfa936`, with `-flavor wasm --no-fork` and experimental platforms enabled; LLD is version 22. The two `large-code-archive` rows remain unsupported by Wild. The previously checked Reld fork at `92436c0a983b0828de445ddc86945cf35c90831f` rejects the Wasm flavor and supplies no comparable timing.

The runner and fixed PGO training corpus are unchanged. Exact acceptance workloads remain held out from training. Primary/ordinary rows use eight elapsed and instruction samples and two RSS samples; the ripgrep confirmation uses sixteen. Timings are isolated from builds, correctness tests, profiling and archive compression, pinned to CPUs 24–31 with the performance governor. Counter running percentages are at least 99%.

## Evidence

[Audit](wild-debug-and-reachability-audit.json) and [records archive](wild-debug-and-reachability-records.tar.gz) preserve **30 measurement records and 323 measured rows**, including repeated and rejected trials. All archived rows pass integrity, hash, sample and instruction-guard checks. Profiles, source patches, commands, manifests and logs are included; binaries, build trees, raw profiles and duplicate input payloads are excluded. Reading the archive back confirmed those counts and checks.

Archive size: **9,318,552 bytes**. SHA-256: `1df5563c593b8e9f28ab07d3e762e8ee778977f234693b9894b462d013e863f0`.

This supplements the [previous checkpoint](wild-validation-and-memory-checkpoint.md), using the unchanged [coverage inputs](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and [routing inputs](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz). The combined optimized build and subsequent validator-context experiment are excluded because their timing work is not complete.

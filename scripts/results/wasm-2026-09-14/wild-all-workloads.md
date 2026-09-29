# Progress across the native WebAssembly matrix

Bald has lower medians than the pinned Wild build in **33/54 completed comparisons** in this screen. The previous Bald build leads in 32/54 under the same run. **The across-the-board target is not reached:** 21 comparable rows still favor Wild. Two export-only archive rows fail on Wild and are not counted as speed wins.

The accepted build improves 30/56 medians over the previous Bald build and is faster than LLD in 56/56. Every Bald output hash matches its previous-build counterpart. The maximum instruction ratio is 1.002021, within the 1.03 guard.

## Changes

- Cache checked relocation chunk bounds, specialize short signed addends, and isolate relocation decoding from the large object parser.
- Cache data-name prefixes while preserving the complete name/object/item order, including Unicode, embedded NULs, and aliases.
- Collect plain function names while validating the immutable core on the existing pool. Reuse additional validation lanes when each has at least 32 KiB of work.
- Prove ordered relocation ranges disjoint during decoding. Repeated target sections and unordered lists retain the general overlap checks and error precedence.
- Stream large literal data into a private temporary output. Append metadata, validate the complete mapped file, then publish atomically. Code-heavy links and contiguous-buffer consumers retain their existing path.
- Batch metadata scans across consecutive native archives in ordered groups sized by input bytes. Flush earlier metadata before later input, archive, stub, shared-library, or bitcode errors.
- Reuse recorded provider IDs after full parsing validates a selected native member without COMDAT groups or wrapping. Other members retain ordinary definition processing; transient IDs are released after closure.

Source commits: `e9d46c2b`, `75087079`, `83d4fd00`, `e0afc4a8`, and `545f072c503843c096b94e0acee053212a9455f0`.

## Measurement contract

The unchanged `scripts/bench-wasm-linkers.py` pins CPUs 24–31, rotates arms, creates fresh outputs, and measures whole processes with warm inputs. The primary screen uses eight elapsed/instruction samples and two RSS samples per row; confirmations use 16 samples and two RSS samples. Builds, training, correctness tests, profiling, and compression run outside acceptance timing. Scripts restore the CPU governor on exit.

The 56 rows comprise five large cases and 19 normal cases at one/eight workers, plus the above-threshold eager case, partial object, archive tail, and ripgrep at two/automatic workers. The same runtime/section contract is checked for all linkers. Wild uses its supported unmerged data layout; Bald/LLD use their normal merged-data defaults. Cross-linker bytes, layout, and optional metadata are not identical. Exact output hashes are required only between Bald versions.

PGO uses the established training corpus and retains unchanged native records. The exact large fixtures, ripgrep, and pulldown-cmark remain held out. No profile is promoted to the repository-wide PGO input. Small median differences can change between screens; direct comparisons below provide the confirmation samples.

The separate 16-sample before/after checks reduce the apparent screen regressions: the largest remaining confirmed increase is 1.6% (0.142 ms) on eight-worker mostly-dead. Against the immediately preceding optimized stage, the archive changes improve archive-tail by about 3%, eight-worker pulldown by 3.5%, and eight-worker ripgrep by 2.6%. Eight-worker archive-sparse is mixed: 5.5% slower in that stage comparison, but 4.3% faster than the original baseline in its separate confirmation. These results are all retained.

## Complete optimized screen

| Workload | Workers | Previous Bald ms | Bald ms | Wild ms | LLD ms | Instruction ratio | Bald RSS MiB | Wild RSS MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| large-code-below | 1 | 42.544 | 41.616 | 44.229 | 80.212 | 0.9080 | 41.99 | 40.51 |
| large-code-below | 8 | 31.676 | 29.968 | 23.763 | 85.152 | 0.9102 | 48.73 | 35.26 |
| large-code-above | 1 | 58.478 | 57.002 | 60.969 | 110.585 | 0.9049 | 56.23 | 54.57 |
| large-code-above | 8 | 40.613 | 38.070 | 29.511 | 114.036 | 0.9016 | 66.73 | 47.99 |
| large-code-archive | 1 | 72.108 | 65.423 | link failed | 117.089 | 0.8802 | 68.97 | — |
| large-code-archive | 8 | 55.152 | 48.134 | link failed | 122.520 | 0.8779 | 78.72 | — |
| large-code-partial | 1 | 61.049 | 59.485 | 55.894 | 143.310 | 0.9092 | 59.60 | 50.77 |
| large-code-partial | 8 | 53.078 | 50.622 | 57.100 | 145.482 | 0.9055 | 71.97 | 45.29 |
| large-code-archive-tail | 1 | 71.776 | 66.600 | 59.963 | 117.363 | 0.8811 | 68.22 | 54.83 |
| large-code-archive-tail | 8 | 54.126 | 48.231 | 30.112 | 121.141 | 0.8793 | 78.35 | 47.09 |
| dense | 1 | 14.513 | 14.749 | 16.090 | 29.997 | 0.9169 | 17.98 | 17.25 |
| dense | 8 | 13.646 | 13.061 | 10.066 | 32.313 | 0.9250 | 17.98 | 14.13 |
| mostly-dead | 1 | 11.938 | 12.868 | 20.732 | 48.024 | 0.9446 | 23.23 | 22.54 |
| mostly-dead | 8 | 8.821 | 8.889 | 9.364 | 50.101 | 0.9481 | 23.23 | 17.23 |
| many-small | 1 | 10.259 | 10.554 | 15.760 | 21.277 | 0.9338 | 12.80 | 12.75 |
| many-small | 8 | 10.291 | 9.902 | 13.448 | 23.083 | 0.9363 | 10.55 | 10.12 |
| debug-stripped | 1 | 17.606 | 17.932 | 16.334 | 37.139 | 0.9037 | 23.23 | 18.75 |
| debug-stripped | 8 | 14.896 | 13.534 | 11.318 | 37.386 | 0.9101 | 22.48 | 14.99 |
| rust-collections | 1 | 5.122 | 5.359 | 6.140 | 16.166 | 0.8355 | 14.23 | 13.50 |
| rust-collections | 8 | 6.566 | 5.772 | 5.733 | 18.038 | 0.8404 | 24.38 | 11.62 |
| data-segments | 1 | 1.297 | 1.346 | 1.821 | 4.675 | 0.9741 | 5.97 | 6.00 |
| data-segments | 8 | 1.289 | 1.322 | 2.352 | 5.527 | 0.9738 | 5.97 | 5.25 |
| comdat-final | 1 | 3.000 | 3.053 | 4.410 | 10.600 | 0.9468 | 8.97 | 7.88 |
| comdat-final | 8 | 3.190 | 3.212 | 4.531 | 11.445 | 0.9470 | 7.85 | 6.75 |
| wasi-zlib | 1 | 4.065 | 4.411 | 8.892 | 16.993 | 0.9757 | 11.23 | 12.38 |
| wasi-zlib | 8 | 6.314 | 5.880 | 7.027 | 18.598 | 0.9686 | 24.84 | 9.75 |
| rust-pulldown-cmark | 1 | 13.702 | 14.667 | 17.442 | 32.602 | 0.9362 | 23.99 | 22.12 |
| rust-pulldown-cmark | 8 | 15.155 | 13.809 | 11.491 | 35.510 | 0.9390 | 35.53 | 21.00 |
| tiny | 1 | 1.072 | 1.119 | 1.587 | 4.313 | 0.9999 | 5.97 | 5.62 |
| tiny | 8 | 1.090 | 1.104 | 2.095 | 4.999 | 1.0002 | 5.97 | 5.62 |
| data-1mib | 1 | 2.290 | 2.309 | 2.645 | 5.559 | 1.0003 | 7.47 | 7.88 |
| data-1mib | 8 | 2.462 | 2.430 | 3.274 | 6.693 | 1.0002 | 7.47 | 7.50 |
| data-16mib | 1 | 22.096 | 13.647 | 19.288 | 23.535 | 0.3841 | 21.72 | 37.88 |
| data-16mib | 8 | 21.903 | 13.662 | 20.213 | 24.474 | 0.3842 | 21.72 | 37.50 |
| archive-sparse | 1 | 3.141 | 3.185 | 5.216 | 14.180 | 1.0019 | 8.97 | 8.25 |
| archive-sparse | 8 | 4.372 | 4.551 | 5.330 | 15.716 | 1.0020 | 21.14 | 7.88 |
| archive-dense | 1 | 11.107 | 11.398 | 12.227 | 19.943 | 0.9253 | 15.72 | 12.75 |
| archive-dense | 8 | 13.894 | 12.672 | 9.999 | 21.860 | 0.9256 | 27.14 | 9.75 |
| function-table | 1 | 3.607 | 3.835 | 3.713 | 8.418 | 0.9923 | 7.47 | 7.50 |
| function-table | 8 | 3.647 | 3.790 | 4.651 | 9.596 | 0.9923 | 7.47 | 6.00 |
| constructors | 1 | 1.230 | 1.249 | 1.750 | 4.714 | 0.9950 | 5.97 | 5.25 |
| constructors | 8 | 1.233 | 1.280 | 2.307 | 5.280 | 0.9953 | 5.97 | 5.62 |
| tls-single-thread | 1 | 1.622 | 1.685 | 2.119 | 5.162 | 0.9842 | 5.97 | 5.62 |
| tls-single-thread | 8 | 1.628 | 1.682 | 2.762 | 6.242 | 0.9845 | 5.60 | 5.25 |
| shared-memory | 1 | 1.156 | 1.174 | 1.594 | 4.389 | 1.0006 | 5.97 | 5.62 |
| shared-memory | 8 | 1.147 | 1.199 | 2.110 | 5.176 | 1.0003 | 5.97 | 5.62 |
| rust-ripgrep | 1 | 68.561 | 67.739 | 48.590 | 101.989 | 0.8701 | 90.38 | 64.88 |
| rust-ripgrep | 8 | 45.580 | 43.969 | 27.535 | 99.586 | 0.8676 | 103.28 | 64.12 |
| large-code-above | 2 | 52.716 | 51.265 | 43.651 | 115.393 | 0.8987 | 59.23 | 50.29 |
| large-code-above | auto | 43.882 | 42.648 | 28.662 | 114.275 | 0.8999 | 68.98 | 47.44 |
| large-code-partial | 2 | 63.989 | 62.895 | 57.198 | 149.948 | 0.9033 | 62.97 | 49.18 |
| large-code-partial | auto | 54.504 | 53.845 | 55.474 | 141.860 | 0.9044 | 71.97 | 44.92 |
| large-code-archive-tail | 2 | 65.773 | 58.120 | 44.343 | 120.685 | 0.8763 | 71.22 | 50.10 |
| large-code-archive-tail | auto | 57.393 | 52.161 | 30.733 | 118.793 | 0.8775 | 83.01 | 46.99 |
| rust-ripgrep | 2 | 57.213 | 56.052 | 39.252 | 101.730 | 0.8716 | 92.29 | 66.38 |
| rust-ripgrep | auto | 47.575 | 44.878 | 26.937 | 100.135 | 0.8689 | 105.32 | 63.38 |

## Direct 16-sample comparisons

| Workload | Workers | Bald ms | Wild ms | Bald/Wild |
|---|---:|---:|---:|---:|
| large-code-below | 1 | 40.558 | 44.402 | 0.9134 |
| large-code-below | 8 | 29.836 | 23.630 | 1.2626 |
| large-code-above | 1 | 57.654 | 60.997 | 0.9452 |
| large-code-above | 8 | 38.720 | 31.134 | 1.2437 |
| large-code-partial | 1 | 59.926 | 57.468 | 1.0428 |
| large-code-partial | 8 | 51.218 | 56.913 | 0.8999 |
| rust-collections | 1 | 5.221 | 5.962 | 0.8758 |
| rust-collections | 8 | 5.916 | 5.112 | 1.1572 |
| rust-pulldown-cmark | 1 | 15.271 | 16.536 | 0.9235 |
| rust-pulldown-cmark | 8 | 14.168 | 11.434 | 1.2391 |
| data-16mib | 1 | 13.942 | 19.188 | 0.7266 |
| data-16mib | 8 | 13.804 | 20.231 | 0.6823 |
| function-table | 1 | 3.859 | 3.607 | 1.0700 |
| function-table | 8 | 3.850 | 4.301 | 0.8951 |
| large-code-partial | auto | 54.353 | 57.593 | 0.9437 |

## Previous-build confirmations

| Workload | Workers | Before ms | After ms | After/before |
|---|---:|---:|---:|---:|
| large-code-above | 1 | 58.576 | 54.767 | 0.9350 |
| large-code-above | 8 | 40.440 | 38.884 | 0.9615 |
| large-code-partial | 1 | 61.388 | 57.487 | 0.9365 |
| large-code-partial | 8 | 53.904 | 50.586 | 0.9384 |
| large-code-archive-tail | 1 | 72.077 | 64.588 | 0.8961 |
| large-code-archive-tail | 8 | 54.879 | 49.053 | 0.8938 |
| dense | 1 | 14.409 | 13.608 | 0.9444 |
| dense | 8 | 13.349 | 12.891 | 0.9657 |
| mostly-dead | 1 | 11.705 | 11.598 | 0.9909 |
| mostly-dead | 8 | 8.879 | 9.020 | 1.0159 |
| many-small | 1 | 10.227 | 9.825 | 0.9607 |
| many-small | 8 | 10.190 | 9.870 | 0.9685 |
| debug-stripped | 1 | 17.722 | 16.814 | 0.9488 |
| debug-stripped | 8 | 14.919 | 13.753 | 0.9219 |
| wasi-zlib | 1 | 3.939 | 3.954 | 1.0037 |
| wasi-zlib | 8 | 5.764 | 5.472 | 0.9494 |
| rust-pulldown-cmark | 1 | 13.766 | 13.474 | 0.9788 |
| rust-pulldown-cmark | 8 | 15.015 | 13.860 | 0.9230 |
| tiny | 1 | 1.046 | 1.050 | 1.0040 |
| tiny | 8 | 1.042 | 1.054 | 1.0114 |
| data-16mib | 1 | 21.813 | 13.425 | 0.6154 |
| data-16mib | 8 | 21.630 | 13.250 | 0.6126 |
| archive-sparse | 1 | 3.054 | 3.085 | 1.0100 |
| archive-sparse | 8 | 4.605 | 4.406 | 0.9569 |
| archive-dense | 1 | 11.012 | 10.576 | 0.9603 |
| archive-dense | 8 | 13.528 | 12.945 | 0.9569 |
| function-table | 1 | 3.583 | 3.615 | 1.0091 |
| function-table | 8 | 3.575 | 3.587 | 1.0034 |
| tls-single-thread | 1 | 1.556 | 1.570 | 1.0090 |
| tls-single-thread | 8 | 1.579 | 1.576 | 0.9982 |
| shared-memory | 1 | 1.109 | 1.111 | 1.0016 |
| shared-memory | 8 | 1.104 | 1.119 | 1.0133 |
| rust-ripgrep | 1 | 68.334 | 66.206 | 0.9689 |
| rust-ripgrep | 8 | 46.587 | 44.234 | 0.9495 |

## Archive changes against the preceding optimized stage

Here the before arm is source `e0afc4a8`, with binary SHA-256 `4a63178acda6b14422fd831dded89461b8fced4e886761b9043da8c36a25e93d`. This isolates the final archive changes from the earlier parser, staging, and validation work.

| Workload | Workers | Before ms | After ms | After/before |
|---|---:|---:|---:|---:|
| large-code-archive-tail | 1 | 66.800 | 64.752 | 0.9693 |
| large-code-archive-tail | 8 | 50.966 | 49.343 | 0.9682 |
| rust-pulldown-cmark | 1 | 13.661 | 13.679 | 1.0013 |
| rust-pulldown-cmark | 8 | 14.139 | 13.639 | 0.9646 |
| archive-sparse | 1 | 3.085 | 3.104 | 1.0062 |
| archive-sparse | 8 | 4.510 | 4.757 | 1.0548 |
| archive-dense | 1 | 10.648 | 10.529 | 0.9888 |
| archive-dense | 8 | 13.148 | 12.635 | 0.9610 |
| rust-ripgrep | 1 | 66.017 | 66.231 | 1.0032 |
| rust-ripgrep | 8 | 45.410 | 44.217 | 0.9737 |

## Ordinary-build attribution

Each row compares the named stage with its frozen immediate baseline; these are not all the same starting binary. Accepted stages preserve every screened Bald hash and pass the instruction guard.

| Stage | Workload | Workers | Before ms | After ms | Instruction ratio |
|---|---|---:|---:|---:|---:|
| range | rust-ripgrep | 1 | 86.715 | 83.216 | 0.9179 |
| outline | rust-ripgrep | 1 | 83.126 | 80.254 | 0.9371 |
| pipeline | large-code-above | 8 | 48.255 | 46.371 | 0.9967 |
| prefix | large-code-partial | 1 | 71.958 | 67.847 | 0.9294 |
| prefix | large-code-archive-tail | 1 | 82.574 | 78.901 | 0.9338 |
| overlap | rust-ripgrep | 8 | 50.285 | 49.456 | 0.9905 |
| staged | data-16mib | 1 | 21.694 | 13.313 | 0.4016 |
| staged | data-16mib | 8 | 21.614 | 13.286 | 0.4018 |
| budget | rust-pulldown-cmark | 8 | 16.260 | 15.444 | 1.0023 |
| metadata-bytes | rust-pulldown-cmark | 8 | 15.571 | 15.189 | 0.9929 |
| preinterned | large-code-archive-tail | 1 | 78.851 | 76.938 | 0.9789 |
| preinterned | large-code-archive-tail | 8 | 58.447 | 55.795 | 0.9791 |

## Rejected experiments

- Parallel relocation staging added about 11.6% instructions in the first version. Forced inlining recovered the instruction cost, but large eight-worker cases still slowed down.
- Both parallel provider-table constructors failed the large-archive instruction guard (about 3.0–3.2%) and slowed the target case. The retained interner remains serial.
- Direct CODE emission produced small large-case gains but slowed several medium workloads. The staged CODE buffer remains.
- Metadata batches grouped by member count slowed pulldown-cmark. The retained version groups by input bytes.
- Doubling the selected-member frontier limit produced only small two-worker gains and slowed eight-worker ripgrep. The original limit remains.

All rejected patches and completed measurement records are included in the artifact. They are not present in the accepted source.

## Remaining bottlenecks

Eight-worker diagnostic traces still spend about 17.4 ms in ripgrep input handling and archive resolution, followed by 5.1 ms in layout and 5.0 ms in emission. The archive-tail trace spends 14.6 ms in input handling and resolution, then 7.9 ms generating names and validating output. The partial-object trace spends 14.5 ms parsing inputs and 8.3 ms generating names and validating output. These single diagnostic replays identify further work; they are not acceptance timings or additive comparisons with Wild.

## Correctness and Reld

The combined ordinary build passes 60 unit tests, 185 integration tests (nine dependency skips), both 46-test memory32/memory64 GC suites, and 2,694 malformed-input checks with zero failures. The optimized build receives the same integration, GC, and malformed-input checks. New regressions exercise data staging versus buffered bytes, preservation of an existing output on failure, worker-width equivalence, archive ordering, and error precedence.

The [Reld capability check](../wasm-2026-09-13/reld-wasm-coverage.md) remains applicable to pinned commit `92436c0a983b0828de445ddc86945cf35c90831f`: all five large inputs and ripgrep reject `-flavor wasm`. Reld has no comparable Wasm throughput result; this says nothing about its native-linking speed.

## Frozen identities and records

- Previous Bald source: `0a2736ea`; binary SHA-256: `d16da59a7f43f9b8ceaa81f7f7c2d57f01191222d8f6e3002ed7bcd712b82a11`.
- Accepted source: `545f072c503843c096b94e0acee053212a9455f0`; binary SHA-256: `b074670e08c38b9d87fff8399456cf07b0a7198ade3bed6ecf18817fbbade0f7`.
- Source/toolchain key: `6cbbf23df8a2c582d4bd6b9d3efb32103cb88bce675740414d030f98ea5e6c77`.
- Retained profile SHA-256: `e550c72653116fbc945d862567c4f9e440608b17e91f124baeb00067bb82b9fb`.
- retained 29747 unchanged function records; kept 17916 fresh records.
- Wild source: `bfc64fd6da2812351e9b4047613cb2dbadcfa936`; LLD 22. The experiment keeps these existing comparator binaries pinned.

The [measurement records](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-14/wild-all-workloads-records.tar.gz) include manifests, raw samples, audits, build/training identities, validation logs, diagnostic profiles as text, scripts, rejected patches, and retained profiles. Executables, raw perf stacks, and raw training counters are excluded. Inputs remain in the existing [normal](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and [large](https://github.com/kevinheavey/bald/blob/f01900a060dbe18e276ce9aeecb3c88bb66ac09e/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz) corpus bundles.

Record archive SHA-256: `4e7007e72cae3e3ea46e5158af02387fbc09d508b743b70baa33eb9c15a5bbbf`.

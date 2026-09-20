# Validation and layout follow-up against Wild

Bald has lower medians in **36/54 comparable Wild rows** in the complete optimized screen, versus 35/54 for the previous Bald binary in the same run. **The across-the-board target remains unmet:** 18 rows favor Wild. Two export-only archive failures on Wild are excluded from the speed count. The [previous campaign](wild-all-workloads.md) recorded 33/54; comparing within this run attributes one additional lead to the source changes, while the other count changes reflect close comparisons between runs.

All 56 rows complete on Bald and LLD, with Bald ahead in 56/56. Bald improves 32/56 screen medians over its previous build. Every before/after output SHA-256 matches, and the maximum instruction ratio is 1.006040, below the 1.03 guard.

## Changes

- Borrow function-validation job slices from their original allocation, instead of moving every descriptor into a new vector. Reserve descriptors using counts bounded by both declared section size and actual input bytes.
- Compact section-relative chunk positions to their encoded u32 domain and validated alignment exponents to a byte. Preserve memory64 address widths.
- Record whether a chunk can affect a function table or GOT while validating relocations. Discover both in one ordered walk, skip irrelevant chunks, and omit global/tag symbol passes when none are live.
- Sort and deduplicate function-table entries in a vector. Use a bounded direct index for dense function IDs and a hash table for sparse or wide IDs.
- Store symbol values in one word per slot. A lazily allocated presence table preserves legitimate u64::MAX values and replacement semantics.
- Store code-offset adjustment lists as boxed slices, retaining signed growth/shrink accounting while reducing each per-function location descriptor.

Accepted source: `f8648692` and `37a7bae416dff22a03c0091d09cd0c9f089332fe`. Four rejected trials and the final padded-field trial are recorded below.

## Measurement contract

The unchanged `scripts/bench-wasm-linkers.py` uses CPUs 24–31, performance governor, rotating arms, fresh outputs, and whole-process timings with warm inputs. Primary and ordinary screens use eight elapsed/instruction samples and two RSS samples; confirmations use 16 and two. Builds, training, correctness tests, profiling, and record compression run outside acceptance timing. Scripts restore the governor on exit.

The full 56-row matrix contains five large and 19 normal cases at one/eight workers, plus large eager, partial, archive-tail and ripgrep at two/automatic workers. Exact large fixtures, ripgrep, and pulldown remain held out from the fixed PGO training corpus. Unchanged native profile records are retained; no profile is promoted to repository-wide PGO inputs.

All comparators satisfy the same runtime/section contract on completed rows. Wild uses its supported unmerged data layout; Bald and LLD retain their ordinary merged-data defaults. Cross-linker layout, bytes, and optional metadata differ. Exact output hashes are required between Bald versions. Tiny differences are not robust leadership claims.

## Complete optimized screen

| Workload | Workers | Previous Bald ms | Bald ms | Wild ms | LLD ms | Instructions after/before | Bald RSS MiB | Previous RSS MiB | Wild RSS MiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| large-code-below | 1 | 39.678 | 39.157 | 44.618 | 79.841 | 0.9721 | 38.98 | 41.98 | 40.62 |
| large-code-below | 8 | 29.874 | 25.883 | 22.822 | 83.995 | 0.9695 | 42.36 | 47.98 | 34.59 |
| large-code-above | 1 | 54.644 | 53.574 | 61.112 | 110.306 | 0.9722 | 51.73 | 56.23 | 54.86 |
| large-code-above | 8 | 38.777 | 33.565 | 29.428 | 113.946 | 0.9700 | 57.36 | 66.36 | 47.78 |
| large-code-archive | 1 | 64.904 | 62.022 | link failed | 117.239 | 0.9762 | 64.47 | 68.97 | — |
| large-code-archive | 8 | 47.612 | 41.821 | link failed | 123.998 | 0.9749 | 70.85 | 78.72 | — |
| large-code-partial | 1 | 56.990 | 56.074 | 56.122 | 143.317 | 0.9729 | 55.10 | 59.22 | 50.77 |
| large-code-partial | 8 | 53.085 | 46.905 | 57.571 | 145.221 | 0.9709 | 64.47 | 71.97 | 45.27 |
| large-code-archive-tail | 1 | 64.564 | 63.601 | 60.397 | 117.120 | 0.9761 | 63.72 | 68.22 | 54.63 |
| large-code-archive-tail | 8 | 48.253 | 43.676 | 30.619 | 121.392 | 0.9745 | 70.47 | 77.60 | 48.34 |
| dense | 1 | 13.742 | 14.078 | 16.077 | 30.226 | 0.9719 | 16.48 | 18.35 | 17.25 |
| dense | 8 | 13.319 | 11.760 | 11.536 | 32.073 | 0.9686 | 15.35 | 17.60 | 13.85 |
| mostly-dead | 1 | 11.730 | 12.421 | 20.150 | 48.267 | 1.0033 | 22.48 | 23.23 | 22.38 |
| mostly-dead | 8 | 8.806 | 8.672 | 10.396 | 51.375 | 1.0029 | 23.23 | 23.23 | 17.90 |
| many-small | 1 | 9.873 | 10.109 | 15.934 | 21.235 | 0.9736 | 12.05 | 12.80 | 12.75 |
| many-small | 8 | 9.970 | 9.608 | 13.119 | 22.829 | 0.9717 | 9.80 | 10.92 | 10.12 |
| debug-stripped | 1 | 16.562 | 17.098 | 16.470 | 36.171 | 0.9801 | 22.48 | 23.23 | 19.12 |
| debug-stripped | 8 | 13.318 | 12.356 | 11.589 | 37.898 | 0.9766 | 20.60 | 23.60 | 15.74 |
| rust-collections | 1 | 4.824 | 5.063 | 6.177 | 15.867 | 1.0060 | 14.23 | 14.23 | 12.75 |
| rust-collections | 8 | 6.072 | 5.880 | 6.077 | 17.930 | 1.0055 | 26.40 | 28.23 | 12.00 |
| data-segments | 1 | 1.309 | 1.322 | 1.837 | 4.737 | 0.9880 | 5.97 | 5.97 | 5.62 |
| data-segments | 8 | 1.356 | 1.378 | 2.627 | 5.779 | 0.9875 | 5.97 | 5.97 | 5.25 |
| comdat-final | 1 | 2.989 | 2.989 | 4.366 | 10.606 | 0.9980 | 8.22 | 8.97 | 7.88 |
| comdat-final | 8 | 3.144 | 3.241 | 4.543 | 11.860 | 0.9981 | 8.22 | 8.22 | 7.12 |
| wasi-zlib | 1 | 4.142 | 4.390 | 8.758 | 16.814 | 0.9992 | 10.48 | 11.23 | 12.00 |
| wasi-zlib | 8 | 6.264 | 5.632 | 6.517 | 17.697 | 0.9982 | 24.65 | 24.65 | 9.00 |
| rust-pulldown-cmark | 1 | 13.470 | 14.603 | 17.166 | 32.836 | 0.9941 | 23.99 | 23.99 | 22.12 |
| rust-pulldown-cmark | 8 | 14.141 | 14.073 | 12.054 | 34.354 | 0.9961 | 36.51 | 36.65 | 20.62 |
| tiny | 1 | 1.100 | 1.101 | 1.575 | 4.351 | 1.0002 | 5.22 | 5.60 | 5.25 |
| tiny | 8 | 1.099 | 1.141 | 2.281 | 5.420 | 0.9998 | 5.60 | 5.97 | 5.62 |
| data-1mib | 1 | 2.403 | 2.376 | 2.644 | 5.645 | 1.0007 | 7.47 | 7.47 | 7.50 |
| data-1mib | 8 | 2.421 | 2.557 | 3.251 | 6.589 | 1.0007 | 7.47 | 7.47 | 7.50 |
| data-16mib | 1 | 14.035 | 13.693 | 19.320 | 23.853 | 1.0006 | 21.72 | 21.72 | 37.50 |
| data-16mib | 8 | 13.507 | 13.697 | 20.076 | 24.156 | 1.0003 | 21.72 | 21.72 | 37.50 |
| archive-sparse | 1 | 3.163 | 3.335 | 5.353 | 14.170 | 1.0041 | 8.97 | 8.97 | 8.25 |
| archive-sparse | 8 | 4.362 | 4.682 | 5.310 | 15.766 | 1.0032 | 22.14 | 21.19 | 7.50 |
| archive-dense | 1 | 10.628 | 10.888 | 12.252 | 19.927 | 0.9777 | 14.97 | 15.72 | 12.75 |
| archive-dense | 8 | 13.086 | 12.505 | 10.904 | 21.741 | 0.9787 | 26.13 | 25.19 | 11.25 |
| function-table | 1 | 3.605 | 3.461 | 3.673 | 8.433 | 0.8912 | 7.47 | 7.47 | 7.50 |
| function-table | 8 | 3.649 | 3.398 | 4.343 | 9.587 | 0.8912 | 7.47 | 7.47 | 6.38 |
| constructors | 1 | 1.239 | 1.269 | 1.757 | 4.713 | 1.0018 | 5.22 | 5.97 | 5.25 |
| constructors | 8 | 1.243 | 1.247 | 2.266 | 5.512 | 1.0021 | 5.60 | 5.97 | 5.62 |
| tls-single-thread | 1 | 1.606 | 1.648 | 2.048 | 5.112 | 0.9824 | 5.60 | 5.60 | 6.00 |
| tls-single-thread | 8 | 1.631 | 1.696 | 2.767 | 6.422 | 0.9826 | 5.97 | 5.97 | 5.62 |
| shared-memory | 1 | 1.139 | 1.172 | 1.602 | 4.397 | 0.9998 | 5.97 | 5.97 | 5.25 |
| shared-memory | 8 | 1.141 | 1.152 | 2.138 | 5.048 | 1.0005 | 5.97 | 5.97 | 5.25 |
| rust-ripgrep | 1 | 66.471 | 67.727 | 48.643 | 101.970 | 0.9932 | 88.88 | 90.01 | 65.62 |
| rust-ripgrep | 8 | 44.038 | 42.757 | 25.321 | 98.868 | 0.9922 | 100.67 | 103.39 | 62.62 |
| large-code-above | 2 | 50.497 | 48.572 | 43.770 | 113.843 | 0.9727 | 54.73 | 59.23 | 49.36 |
| large-code-above | auto | 42.716 | 37.854 | 30.397 | 115.446 | 0.9702 | 60.36 | 68.61 | 48.40 |
| large-code-partial | 2 | 61.709 | 59.027 | 57.148 | 150.242 | 0.9735 | 58.47 | 62.60 | 48.93 |
| large-code-partial | auto | 54.814 | 49.015 | 56.844 | 145.518 | 0.9711 | 64.85 | 72.35 | 45.02 |
| large-code-archive-tail | 2 | 57.936 | 55.041 | 44.510 | 121.804 | 0.9767 | 67.47 | 71.22 | 49.43 |
| large-code-archive-tail | auto | 51.669 | 46.377 | 30.776 | 120.570 | 0.9743 | 74.00 | 84.51 | 47.26 |
| rust-ripgrep | 2 | 55.113 | 54.935 | 39.451 | 100.784 | 0.9934 | 91.77 | 92.66 | 66.75 |
| rust-ripgrep | auto | 45.204 | 43.787 | 24.805 | 97.970 | 0.9933 | 102.82 | 104.53 | 64.50 |

## Before/after 16-sample confirmations

| Workload | Workers | before ms | Bald ms | Ratio |
|---|---:|---:|---:|---:|
| large-code-above | 1 | 54.941 | 51.549 | 0.9383 |
| large-code-above | 8 | 39.806 | 33.051 | 0.8303 |
| large-code-partial | 1 | 57.521 | 54.049 | 0.9396 |
| large-code-partial | 8 | 52.174 | 46.068 | 0.8830 |
| large-code-archive-tail | 1 | 65.195 | 61.698 | 0.9464 |
| large-code-archive-tail | 8 | 49.183 | 43.363 | 0.8817 |
| dense | 1 | 13.955 | 13.011 | 0.9324 |
| dense | 8 | 12.746 | 11.582 | 0.9087 |
| mostly-dead | 1 | 11.467 | 11.058 | 0.9643 |
| mostly-dead | 8 | 8.829 | 8.338 | 0.9444 |
| many-small | 1 | 9.720 | 9.304 | 0.9572 |
| many-small | 8 | 9.750 | 9.458 | 0.9700 |
| debug-stripped | 1 | 16.387 | 15.666 | 0.9560 |
| debug-stripped | 8 | 14.161 | 12.558 | 0.8868 |
| wasi-zlib | 1 | 4.014 | 4.022 | 1.0020 |
| wasi-zlib | 8 | 5.284 | 5.689 | 1.0767 |
| rust-pulldown-cmark | 1 | 13.385 | 13.258 | 0.9905 |
| rust-pulldown-cmark | 8 | 13.938 | 13.674 | 0.9810 |
| tiny | 1 | 1.042 | 1.034 | 0.9919 |
| tiny | 8 | 1.046 | 1.047 | 1.0007 |
| data-16mib | 1 | 13.401 | 13.388 | 0.9990 |
| data-16mib | 8 | 13.442 | 13.429 | 0.9990 |
| archive-sparse | 1 | 3.095 | 3.075 | 0.9937 |
| archive-sparse | 8 | 4.432 | 4.485 | 1.0121 |
| archive-dense | 1 | 10.749 | 10.227 | 0.9515 |
| archive-dense | 8 | 12.599 | 12.430 | 0.9865 |
| function-table | 1 | 3.595 | 3.247 | 0.9032 |
| function-table | 8 | 3.604 | 3.237 | 0.8981 |
| tls-single-thread | 1 | 1.580 | 1.568 | 0.9924 |
| tls-single-thread | 8 | 1.578 | 1.553 | 0.9844 |
| shared-memory | 1 | 1.112 | 1.099 | 0.9881 |
| shared-memory | 8 | 1.103 | 1.101 | 0.9985 |
| rust-ripgrep | 1 | 66.120 | 65.039 | 0.9837 |
| rust-ripgrep | 8 | 44.473 | 43.219 | 0.9718 |

## Direct Wild 16-sample confirmations

| Workload | Workers | wild-head ms | Bald ms | Ratio |
|---|---:|---:|---:|---:|
| large-code-below | 1 | 44.431 | 38.548 | 0.8676 |
| large-code-below | 8 | 23.948 | 25.994 | 1.0854 |
| large-code-above | 1 | 61.447 | 53.933 | 0.8777 |
| large-code-above | 8 | 30.710 | 33.046 | 1.0761 |
| large-code-partial | 1 | 57.444 | 56.730 | 0.9876 |
| large-code-partial | 8 | 56.003 | 45.895 | 0.8195 |
| rust-collections | 1 | 5.904 | 5.190 | 0.8791 |
| rust-collections | 8 | 5.712 | 5.700 | 0.9979 |
| rust-pulldown-cmark | 1 | 16.567 | 13.505 | 0.8151 |
| rust-pulldown-cmark | 8 | 11.498 | 13.491 | 1.1733 |
| data-16mib | 1 | 19.052 | 14.062 | 0.7381 |
| data-16mib | 8 | 20.295 | 13.689 | 0.6745 |
| function-table | 1 | 3.598 | 3.442 | 0.9566 |
| function-table | 8 | 4.474 | 3.348 | 0.7482 |
| large-code-partial | auto | 57.006 | 48.845 | 0.8568 |

## Variable-case follow-up

| Workload | Workers | before ms | Bald ms | Ratio |
|---|---:|---:|---:|---:|
| wasi-zlib | 1 | 4.012 | 4.021 | 1.0021 |
| wasi-zlib | 8 | 5.560 | 5.832 | 1.0488 |
| archive-sparse | 1 | 3.147 | 3.097 | 0.9841 |
| archive-sparse | 8 | 4.511 | 4.438 | 0.9838 |

The large confirmation shows 5–6% gains at one worker and 12–17% at eight workers. Function-table improves about 10% in its before/after confirmation. Direct Wild checks retain a one-worker partial-link lead of only 1.2%, versus 18% at eight workers and 14% with automatic workers. Eight-worker collections is effectively tied (0.2%); pulldown still trails Wild by 17%.

The initial normal confirmation has a 7.7% increase on eight-worker zlib and 1.2% on eight-worker sparse archives. The primary zlib screen instead shows a 10% improvement and substantial within-arm variation. The variable-case follow-up measures eight-worker zlib 4.9% slower (5.560 to 5.832 ms), while sparse archives improve 1.6%. The zlib regression remains a tradeoff of the combined build; no earlier run is discarded.

## Ordinary attribution and rejected trials

Each trial uses a fresh frozen binary and manifest. The before arm is the immediately preceding accepted ordinary stage, not a PGO binary. All sampled stages pass exact output hashes and the 3% instruction guard. Rejected stages are not included in the final source.

| Trial | Retained | Rows | Maximum instruction ratio |
|---|---|---:|---:|
| Borrow validation ranges | yes | 46 | 1.002536 |
| Data-name radix sort | no | 46 | 1.004730 |
| Compact chunks | yes | 46 | 1.007030 |
| Streaming validation pipeline | no | 46 | 1.002359 |
| Dense symbol-kind cache | no | 46 | 1.007239 |
| Shared relocation layout walk | yes | 46 | 1.019496 |
| Prehashed archive definitions | no | 12 | 1.000516 |
| Function-table storage | yes | 46 | 1.005681 |
| Compact symbol values | yes | 14 | 1.004623 |
| Compact code locations | yes | 14 | 1.000838 |
| Fixed-width padded relocation masks | no | 14 | 0.999231 |

- Radix data-name ordering reduced some instructions without consistent elapsed gains, and slightly slowed several large/Rust cases.
- Streaming validation overlapped structural parsing with body validation, but slowed eight-worker partial and archive-tail cases by about 3%. It retained error ordering and output identity; the queueing design was rejected on timing.
- A separate dense symbol-kind cache traded an extra symbol pass/allocation for smaller relocation lookups. Results were mixed, including an eager eight-worker regression.
- Prehashing lazy archive definitions added storage and work without a consistent reduction in elapsed time; archive-tail regressed.
- Fixed-width padded-relocation masks passed exhaustive continuation-bit unit coverage and output/instruction checks, but produced no consistent elapsed gain. Eight-worker archive-tail slowed about 2%; the original check is retained.

The intermediate optimized `f8648692` build is retained in `bald-wasm-ranges-pgo.g4qvy85n`. It showed useful eight-worker gains but several apparent one-worker regressions. The complete combined build and its larger confirmations above are the acceptance comparison.

## Correctness and remaining work

The accepted combined source passes 62 unit tests, the 185-test integration suite (nine skips), 46 GC tests in wasm32 and 46 in memory64, and 2,694 malformed-input cases with zero failures. Its optimized binary passes the same integration, GC, and malformed-input suites. New unit coverage checks value replacement through u64::MAX, sparse/dense function IDs, holes, and wide table bases.

Wild still leads eager eight-worker large code, archive-tail, ripgrep, pulldown at eight workers, and several medium rows. Ripgrep remains the largest measured gap (about 43 ms versus 25 ms at eight workers). In diagnostic eight-worker traces, archive-tail layout falls from 4.86 to 4.03 ms and names/validation from 8.39 to 5.77 ms; input handling plus resolution still takes 14.59 ms. Ripgrep layout falls from 5.04 to 4.35 ms, but input handling/resolution takes 17.05 ms. Sampled ripgrep CPU time still concentrates in relocation parsing (17%) and function validation (16%). These diagnostic phase times exclude startup/publishing costs and are not substitutes for whole-process acceptance timing.

## Reproduction and identities

- Previous Bald source: `70cd3a6d`; binary SHA-256 `b074670e08c38b9d87fff8399456cf07b0a7198ade3bed6ecf18817fbbade0f7`.
- Accepted binary SHA-256: `97de3ad2972b092eb31c24933eabd9fe4ad169d77de417203511d3e0a9abc3b5`.
- Source/toolchain key: `98b9cbe536c25d7301b69285bcb684f7e1c2b868cee7344473818b8a90a7523f`.
- Retained profile SHA-256: `8079488fac4d4ba51a10cc3388a31a6b4d729b3dbe2e774c7256a09b55033123`; retained 29747 unchanged function records; kept 17919 fresh records.
- Wild source: `bfc64fd6da2812351e9b4047613cb2dbadcfa936`; LLD 22. Comparator binary identities, argv, environments and output hashes are in the manifests/results.
- Inputs: [large fixtures](https://github.com/kevinheavey/bald/blob/715e18aaa8ceda45b9c44fb422f972f864b3ed17/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz) and [routing/Rust fixtures](https://github.com/kevinheavey/bald/blob/715e18aaa8ceda45b9c44fb422f972f864b3ed17/scripts/results/wasm-2026-09-13/wild-routing-inputs.tar.gz). These are reused without regeneration.
- Records: [campaign archive](wild-layout-and-validation-records.tar.gz), including raw sample arrays, preflights, scripts, manifests, ordinary source patches, PGO identity/profile, correctness logs, and diagnostic summaries.
- [Pinned Reld capability check](../wasm-2026-09-13/reld-wasm-coverage.md): source `92436c0a983b0828de445ddc86945cf35c90831f` rejects all tested large/ripgrep Wasm invocations with `Unknown flavor wasm`. No comparable Wasm timing is available; this says nothing about native Reld performance.

Record archive SHA-256: `2f1f48d29029c88805ce077bc26447221cd60f655417440f27e533f051c58068`.

# Continue archive resolution across fallback aliases

The PE driver now continues a completed archive graph when an unresolved fallback alias adds another root against the same archive index. It retains full restarts when default-library discovery adds an input or changes the entry point. Remembered weak-symbol claims enter the continued state as they did in the old restart; unhandled malformed claims still force a full restart.

Instrumented native runs confirmed seven continued alias passes on Blender and fourteen on Clang. The measured release binary contains no added instrumentation. The first implementation's overly conservative claim handling was rejected before the final comparison.

## Native performance diagnostic

One warmup pair followed by four AB/BA pairs per application compared the candidate with the preserved Bald baseline. Two pairs followed RAD then LLD; two followed RAD with large pages. Full PDB generation remained enabled. Every output passed native runtime/debugger checks and hashing outside complete-process link time. No measured sample was omitted.

| Application | Baseline median | Candidate median | Median reduction | Baseline mean | Candidate mean |
| --- | ---: | ---: | ---: | ---: | ---: |
| Blender | 2.190044 s | 2.129306 s | 2.77% | 2.227872 s | 2.133752 s |
| Clang | 1.272864 s | 1.244758 s | 2.21% | 1.274511 s | 1.255104 s |

The candidate won every measured pair on both applications. Mean archive-extraction time fell by 28.718 ms on Blender and 21.795 ms on Clang. These are optimisation diagnostics, not new scored RAD comparisons or a tail-latency guarantee.

## Correctness and other workloads

The code passes 85 Linux PE integration tests, 87 native Windows PE integration tests, 14 archive/driver unit tests on each host, and Clippy on each host. New tests compare exact extraction order, triggering names and final state across 64 generated graphs and four successive root additions; other tests cover malformed and explicitly handled archive claims.

The same release binary passed native runtime and live-debugger validation on all seven public workloads. Baseline/candidate PDB hashes matched within every comparison. Short regression screens found small overall differences on ripgrep, Godot and LLD. SQLite's eight-pair follow-up had medians of 43.845 ms and 44.176 ms: a 0.331 ms difference, with one slower candidate outlier retained. That small overall difference remains inconclusive.

Chromium passed headless DOM execution and live source-breakpoint, typed-local and stack checks. Its two-link screen had unbalanced as-is caches, so it supports no new performance claim. The existing seven-workload RAD scores remain separate evidence.

All raw reports, timings, source/tool identities, detailed logs and the rejected first revision are retained locally and on the Windows test server. Scored artifacts are preserved. Temporary diagnostic outputs were reclaimed only after validation and independent rehashing, with complete retention audits kept. This published summary excludes the detailed evidence archive.

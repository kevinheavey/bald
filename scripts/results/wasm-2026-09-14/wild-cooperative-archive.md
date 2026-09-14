# Scoped archive parsing with ordered consumption

Source `1e5af215` replaces the eligible archive frontier's whole-batch parse barrier with bounded scoped jobs. Resolution consumes each result only when selecting that member, while other parses may continue. Results retain member IDs and error order; speculative errors remain deferred. Live jobs are capped at twice the existing pool width. Each worker owns its sole result sender, so a panic disconnects a waiting consumer; the enclosing scope joins all work on every return path. No new pool or lifetime extension is introduced.

The first candidate blocked the caller while waiting. The refinement lets a caller in a two-worker pool execute queued jobs during the wait, preserving useful work on that worker. The original candidate passes 95 units; the refinement passes 96, including deterministic live-job bounds, selected result/error retrieval, discarded speculative errors, worker-panic cleanup and progress when only the calling worker exists. Both pass all 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests and 2,694 malformed cases.

Each ordinary candidate was compared against frozen ordinary source `344f17b9`. All 50 rows preserve hashes/runtime checks and pass sample/counter integrity and the 3% instruction guard. Maximum ratios are 1.0039468758 for the blocking candidate and 1.0036604975 for the cooperative refinement. Timing remains mixed:

| Case / workers | Blocking before → after ms | Cooperative before → after ms |
| --- | --- | --- |
| Archive-tail / 8 | 33.698 → 31.918 | 32.382 → 34.564 |
| Archive-tail / automatic | 33.266 → 32.043 | 34.026 → 32.314 |
| Archive-tail / 2 | 45.253 → 47.284 | 44.470 → 43.500 |
| Ripgrep / 8 | 28.553 → 28.489 | 29.792 → 29.055 |

The refinement recovers the intended two-worker behavior and improves automatic archive-tail and eight-worker ripgrep, but its eight-worker archive-tail regression remains recorded. The earlier eight-worker gain is not treated as independently confirmed.

A separate alternating diagnostic run retains 48 phase traces, eight per arm/case/width, against the same ordinary baseline. Its comparable archive-resolution medians are:

| Case / workers | Before ms | Cooperative ms |
| --- | --- | --- |
| Archive-tail / 8 | 7.1135 | 6.1755 |
| Archive-tail / 2 | 11.0955 | 9.9900 |
| Ripgrep / 8 | 4.8985 | 3.9580 |

These phase gains support fresh optimized evaluation; they do not override end-to-end acceptance results. Fresh PGO is now evaluating the cooperative source against the stronger earlier optimized binary `764403fa…` and pinned Wild across the complete matrix. All 96 Wasm and 18 archive unit tests passed before that build. There is no new optimized Wild-win claim in this record.

The archive preserves both frozen patches and identities, every sample, runtime check, correctness log and diagnostic trace. Timing and diagnostics were run separately. Readback verifies six completed benchmark records / 100 rows with no instruction guard failures. Binaries remain local.

- Archive: `wild-cooperative-archive-records.tar.gz`
- Bytes: 682,057
- SHA-256: `612bad0c9b9b862b38aae87882fe0e42878550fa91114fa42c165a0120249bf6`
- Audit: `wild-cooperative-archive-audit.json`

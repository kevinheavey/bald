# Optimized large-parse scheduling and unique-provider checkpoint

Source `c50a5794` combines largest-first bounded parse scheduling with a checked single-pass index for globally unique native provider IDs. Fresh PGO retains 29,501 unchanged records and adds 18,456 fresh records from the established training corpus. Acceptance fixtures remain held out. The optimized Wasm binary SHA-256 is `8e77e6e06e3730e812a78d9cb07cc9cd2cc5691f06df5f3ee350c6809109864b`.

All 18 archive and 89 Wasm unit tests pass, along with 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests, 2,694 malformed-input cases, and the 4 MiB prepared-output publication check. All 56 paired before/after rows preserve output bytes and pass runtime checks, sample/counter integrity, and the 3% instruction-growth guard. The maximum instruction ratio is 1.0071586106 (wasi-zlib, eight workers).

The direct paired primary matrix wins 50/54 supported Wild comparisons. Wild still rejects the two large-code-archive rows. Archive-tail leads in both parallel modes in the primary run, but its eight-worker independent confirmation fails. Automatic archive-tail passes. Five comparisons remain unresolved: archive-tail eight workers, ripgrep eight/automatic, pulldown-cmark eight workers, and archive-dense eight workers. These results do not establish the requested across-the-board win.

| Case / workers | Primary Bald ms | Primary Wild ms | Independent 16-sample Bald / Wild ms |
| --- | --- | --- | --- |
| Archive-tail / 8 | 29.742 | 30.185 | 30.517 / 30.359 — fail |
| Archive-tail / automatic | 29.380 | 30.362 | 30.958 / 31.554 — pass |
| Ripgrep / 8 | 27.968 | 25.463 | Not rerun |
| Ripgrep / automatic | 27.016 | 26.710 | Not rerun |
| Pulldown-cmark / 8 | 11.363 | 10.261 | Not rerun |
| Archive-dense / 8 | 10.058 | 9.713 | Not rerun |

The preceding optimized `3150163d…` binary is the paired before arm. Ripgrep eight workers improves 29.485 → 28.501 ms; automatic ripgrep changes 27.716 → 27.892 ms. Archive-tail eight workers changes 31.453 → 31.497 ms, automatic 30.179 → 30.450 ms, and two workers 41.075 → 40.745 ms. Elapsed gains are mixed; the failed confirmation remains binding.

Records retain all primary measurements and both confirmations, including failures, raw samples, runtime checks, manifests, source/build identities, training records, retained profile, and logs. Readback verified 9 completed records / 114 rows, with no instruction guard failures. Timing was isolated from builds, correctness checks, and archive creation.

- Archive: `wild-largest-unique-pgo-records.tar.gz`
- Bytes: 3,786,694
- SHA-256: `347bc283ad68713756dddf7ea8d25fe20204154fb0ea0e5528573eda08963853`
- Audit: `wild-largest-unique-pgo-audit.json`

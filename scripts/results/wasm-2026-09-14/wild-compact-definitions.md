# Compact retained-definition table experiment

The candidate moves the first selected spelling into the existing name interner and stores only `Option<Ref>` in each retained definition slot. It preserves key-address identity, owned-to-borrowed spelling transitions, duplicate winner fallback, sparse holes, cloning and later entry mutation, and the full reference-coordinate domain. Its 96 Wasm units, 185 integration tests (9 skipped), both 46-case GC suites and all 2,694 malformed cases pass.

All 50 ordinary before/after rows preserve output hashes/runtime contracts and pass sample/counter integrity and the instruction guard (maximum ratio 1.0135492941). The frozen comparator is ordinary source `c4775dbb`. Timing remains mixed:

| Case / workers | Before ms | After ms |
| --- | --- | --- |
| Archive-tail / 8 | 33.189 | 32.460 |
| Archive-tail / automatic | 32.298 | 34.212 |
| Archive-tail / 2 | 44.375 | 42.819 |
| Ripgrep / 8 | 28.194 | 28.132 |
| Archive-dense / 8 | 10.931 | 10.345 |

The automatic archive-tail regression outweighs the intended target improvement. The candidate is rejected and source restored.

After timing, separate diagnostics replayed the current optimized `f3efe65e…` binary on archive-tail and ripgrep at eight workers. Sixteen phase traces and two cycle profiles (eight replays each, no lost samples) are retained. Median resolution is 6.072 ms for archive-tail and 3.594 ms for ripgrep; layout is 4.478 and 3.761 ms respectively. Flat reported cycle shares include 7.51% `link_impl` for archive-tail and 9.56% operator validation / 4.98% discarded-debug proof filtering for ripgrep. These diagnostics guide further changes and add no acceptance claim. Three Wild cells remain unresolved.

- Archive: `wild-compact-definitions-records.tar.gz`
- Bytes: 400,183
- SHA-256: `ba52de215b2b988ed400ea4fdb7d8d600e0029bac4aaeaa0f88be58d233c9e66`
- Readback: three completed records / 50 rows, no guard failures (`wild-compact-definitions-audit.json`).

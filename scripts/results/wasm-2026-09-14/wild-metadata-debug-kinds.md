# Metadata scheduling and discarded-relocation kind cache

Both experiments use the frozen ordinary source-`344f17b9` baseline and the established 50-row paired before/after screen. Neither is selected. Their source patches are retained with all results and have been removed from the worktree. No new Wild win is claimed.

The metadata scheduling candidate gives each existing byte-balanced group a separate stealable task, starts larger groups first and writes results to original-order slots. All 93 units, 185 integration tests (9 skipped), both 46-case GC suites and 2,694 malformed cases pass. All 50 benchmark rows preserve output hashes/runtime checks and pass the instruction guard; the maximum ratio is 1.0017527979. Timing is mixed:

| Case / workers | Before ms | After ms |
| --- | --- | --- |
| Ripgrep / 8 | 28.917 | 28.529 |
| Pulldown-cmark / 8 | 11.650 | 11.821 |
| Archive-dense / 8 | 9.958 | 10.347 |
| Archive-tail / 8 | 34.049 | 34.046 |
| Archive-tail / automatic | 33.024 | 33.744 |

The discarded-relocation candidate builds a compact symbol-kind column only for symbol tables with at least 512 entries and at least four declared debug relocations per symbol. Its scope differs from the earlier rejected cache in the general relocation decoder: only stripped DWARF proofs use this column. The intended reduction in lookup working set does not materialize as an instruction improvement. All 94 units, full integration/GC/malformed suites, benchmark output identities and runtime checks pass, but eight rows fail the instruction guard:

| Case | One-worker instruction ratio | Eight-worker instruction ratio |
| --- | --- | --- |
| Debug-stripped | 1.03595087 | 1.03719164 |
| Rust collections | 1.10333766 | 1.09947392 |
| Pulldown-cmark | 1.03157349 | 1.03030146 |
| Ripgrep | 1.07232216 | 1.07219682 |

Ripgrep timings are 45.924 → 47.643 ms at one worker and 29.003 → 28.853 ms at eight workers. The shorter parallel time cannot override the substantial instruction regression. The cache is rejected.

The archive retains frozen patches, binary/source identities, manifests, all raw samples, correctness logs and audits. Readback verifies six completed records / 100 rows and explicitly reports all eight instruction-guard failures. Binaries and build trees remain local.

- Archive: `wild-metadata-debug-kinds-records.tar.gz`
- Bytes: 606,325
- SHA-256: `f2a5e13195e559efe417a7aa4bf27473d73a34426702e56ea4802d642e4ef1c9`
- Audit: `wild-metadata-debug-kinds-audit.json`

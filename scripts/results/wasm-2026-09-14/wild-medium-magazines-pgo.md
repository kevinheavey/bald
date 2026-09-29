# Medium magazines close the archive-tail gaps

Source `e2416fd3` extends Linux's explicitly enabled huge-page magazine routing to allocations below 512 KiB. The optimized binary is `b289ace9d12148d0968c6c9b47d0d4ac1802fcb9aec2a3365a5158829dea09ce`. Fixed-corpus training retains 29,501 unchanged function records plus 18,553 fresh records; acceptance workloads remain held out.

All four allocator, 101 Wasm and 18 archive unit tests pass, together with 185 integration tests (9 skipped), both 46-case GC suites, 2,694 malformed cases and prepared-publication checks. All 56 paired before/after rows preserve hashes/runtime checks and pass sample/counter integrity and the 3% instruction guard; the maximum instruction ratio is 1.0052195985. The before arm is the previous best optimized binary, `f3efe65e…`.

The primary matrix wins 53/54 supported Wild rows. Wild still rejects both large-code-archive invocations, which remain untimed. Independent 16-sample runs confirm tail at eight/automatic workers and pulldown-cmark at eight. Ripgrep's automatic-worker primary lead fails confirmation. Two cells remain unresolved: ripgrep at eight and automatic workers. This is the strongest verified checkpoint so far, but the across-the-board goal is not complete.

| Case / workers | Primary Bald ms | Primary Wild ms | Independent 16 samples |
| --- | --- | --- | --- |
| Archive-tail / 8 | 27.942 | 31.123 | Pass: 28.394 / 30.582 ms |
| Archive-tail / automatic | 28.421 | 30.577 | Pass: 28.037 / 30.755 ms |
| Pulldown-cmark / 8 | 10.232 | 10.619 | Pass: 10.026 / 11.415 ms |
| Ripgrep / 8 | 26.081 | 25.521 | Primary loss; not rerun |
| Ripgrep / automatic | 25.365 | 26.670 | Fail: 25.318 / 25.059 ms |

Paired before/after tail changes 42.134 → 38.771 ms at one worker and 30.951 → 28.779 ms at eight. Ripgrep changes 40.797 → 40.854 ms at one and 27.272 → 25.464 ms at eight. The separate ordinary focused trial increased peak RSS by approximately 2–7 MiB; full RSS samples remain in the archived records.

The ordinary build was frozen before compatibility checks. Timing was isolated from builds, tests and archival work. Readback verifies eleven completed records / 116 rows with no instruction-guard failures. Source/build identities, profile, training identity, commands, manifests, full samples, runtime checks and correctness logs are retained.

- Archive: `wild-medium-magazines-pgo-records.tar.gz`
- Bytes: 3,847,025
- SHA-256: `8a343ae11a040f4d6e706648ee312acfdebbf0e21a4537ed124c3333427b6aab`
- Audit: `wild-medium-magazines-pgo-audit.json`

# Optimized scoped archive checkpoint: three unresolved comparisons

Source `1e5af215` combines the previously recorded literal-name/compact-sort changes with scoped archive parsing and cooperative waits for small pools. Fresh PGO retains 29,501 unchanged function records and adds 18,530 fresh records from the established corpus; acceptance inputs remain held out. Optimized binary SHA-256: `f3efe65e2206f2c153c658aa144cb63e0307f08553b41a0584af3f3b8c8dea0d`.

All 96 Wasm and 18 archive unit tests pass, as do 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests, 2,694 malformed-input cases and the 4 MiB prepared-publication check. All 56 paired before/after rows preserve hashes and runtime contracts, pass sample/counter integrity and pass the 3% instruction-growth guard. The maximum ratio is 1.0127820054, function-table at one worker. The before arm is the stronger earlier optimized `764403fa…` from source `2e84b7a6`, rather than the intervening names/sort candidate.

The primary matrix wins 52/54 supported Wild rows; Wild still rejects two large-code-archive invocations, which remain untimed. Independent 16-sample runs confirm pulldown-cmark with eight workers and automatic ripgrep, but reject automatic archive-tail's small primary lead. Three comparisons therefore remain unresolved: archive-tail with eight and automatic workers, and ripgrep with eight workers. The across-the-board goal is not achieved.

| Case / workers | Primary Bald ms | Primary Wild ms | Independent 16-sample Bald / Wild ms |
| --- | --- | --- | --- |
| Archive-tail / 8 | 31.215 | 29.861 | Not rerun |
| Archive-tail / automatic | 30.353 | 30.544 | 30.248 / 29.832 — fail |
| Pulldown-cmark / 8 | 10.796 | 11.521 | 10.851 / 11.335 — pass |
| Ripgrep / 8 | 26.043 | 25.553 | Not rerun |
| Ripgrep / automatic | 26.495 | 26.689 | 26.095 / 26.593 — pass |
| Archive-dense / 8 | 9.510 | 10.870 | No new confirmation |

Paired before/after ripgrep improves 42.255 → 40.768 ms at one worker and 26.691 → 26.063 ms at eight workers. Archive-tail improves 30.962 → 30.524 ms at eight workers and 40.452 → 40.150 ms at two workers. These improvements do not override the direct Wild losses or failed confirmation. A final successful candidate still requires independent confirmation across every supported row.

The matching ordinary baseline was built and frozen before correctness and acceptance timing. The archive retains source/build/training identities, retained profile, all manifests and raw samples, runtime checks, correctness logs and every confirmation including the failure. Timing was isolated from compilation, correctness work, diagnostics and archive creation. Readback verifies 11 completed records / 115 rows with no instruction guard failures. Binaries and build trees remain local.

- Archive: `wild-cooperative-archive-pgo-records.tar.gz`
- Bytes: 3,840,436
- SHA-256: `da3db03887b7e5fa4ce0951f0705d82c5347bda1e2b91b14cbd40d9572b56354`
- Audit: `wild-cooperative-archive-pgo-audit.json`

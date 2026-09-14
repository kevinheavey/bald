# Optimized partition/cache/header result: four remaining comparisons

Source `462104dc` combines exact-key partitioned data sorting, the four-entry validated debug-index cache, and direct one-byte function headers. The frozen optimized binary is `5b1138b3a56bc8652974519d75b779312d0c1cf88777efec89ff5e8429ecc3dd`. Fixed-corpus PGO retains 29,501 unchanged records and 18,538 fresh records; acceptance inputs remain outside training.

All 99 Wasm and 18 archive units pass, along with 185 integration tests (9 skipped), both 46-case GC suites, all 2,694 malformed cases and the 4 MiB prepared-publication checks. The 56 paired before/after rows preserve hashes/runtime contracts and pass counter/sample integrity and the instruction guard. Maximum instruction ratio is 1.0067843554. The comparator is the strongest preceding optimized binary, `f3efe65e…`.

The primary Wild matrix wins 51/54 supported rows. Wild rejects two large-code-archive invocations, retained as untimed failures. Independent 16-sample tests confirm automatic ripgrep but reject automatic archive-tail's primary lead. Four cells remain unresolved: archive-tail at eight/automatic workers, ripgrep at eight workers, and pulldown-cmark at eight workers. This does not achieve the across-the-board goal, and does not supersede the previous candidate's three-gap result.

| Case / workers | Primary Bald ms | Primary Wild ms | Independent 16 samples |
| --- | --- | --- | --- |
| Archive-tail / 8 | 30.562 | 29.010 | Primary loss |
| Archive-tail / automatic | 30.216 | 30.476 | Fails: 30.367 / 30.041 ms |
| Ripgrep / 8 | 26.684 | 25.563 | Primary loss |
| Ripgrep / automatic | 25.948 | 25.967 | Passes: 25.728 / 26.439 ms |
| Pulldown-cmark / 8 | 11.118 | 10.644 | Primary loss |
| Archive-dense / 8 | 9.665 | 10.042 | No new confirmation |

Paired against the previous optimized build, tail changes 41.467 → 40.196 ms at one worker, 30.040 → 30.561 ms at eight and 30.263 → 30.168 ms automatically. Ripgrep changes 40.795 → 41.058 ms at one worker and 26.477 → 26.383 ms at eight. These mixed results remain recorded alongside the direct Wild losses and failed confirmation.

The matching ordinary baseline was frozen before correctness and timing. Every timed run was isolated from compilation, tests and archive creation. The archive includes identities, source patch, training records/profile, full manifests/samples, runtime contracts, correctness logs and both confirmations. Readback verifies ten completed records / 114 rows without guard failures.

- Archive: `wild-keys-cache-header-pgo-records.tar.gz`
- Bytes: 3,820,221
- SHA-256: `66017c515d9aa9b13a0022e14234bfa550ccead9f30052487ea9ecb5a1ed312c`
- Audit: `wild-keys-cache-header-pgo-audit.json`

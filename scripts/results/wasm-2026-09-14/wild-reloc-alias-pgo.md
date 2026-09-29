# Optimized relocation/alias result: five remaining comparisons

Source `224d9d28` adds direct five-byte relocation encoding and ordered resolution-alias reuse. Its optimized binary is `af046cf05b02e5b7240fe74b5e05bd2dc042832606a6aaf20f07e3e390037da6`. Fixed-corpus training retains 29,501 unchanged records plus 18,553 fresh records, with acceptance inputs held out.

All 101 Wasm and 18 archive unit tests pass, as do 185 integration tests (9 skipped), both 46-case GC suites, 2,694 malformed cases and the prepared-publication checks. All 56 paired before/after rows preserve hashes/runtime checks and pass sample/counter integrity and the instruction guard (maximum 1.0018535756). The before arm is the strongest preceding optimized binary, `f3efe65e…`.

The primary matrix wins 51/54 supported Wild rows. The two large-code-archive invocations rejected by Wild remain untimed. Both apparent ripgrep leads fail independent 16-sample confirmation. Five cells remain unresolved: tail and ripgrep at eight/automatic workers, and pulldown-cmark at eight workers. The previous `f3efe65e…` build remains the best verified checkpoint with three gaps; this build does not supersede it or achieve the goal.

| Case / workers | Primary Bald ms | Primary Wild ms | Independent 16 samples |
| --- | --- | --- | --- |
| Archive-tail / 8 | 30.795 | 29.448 | Primary loss |
| Archive-tail / automatic | 30.491 | 30.174 | Primary loss |
| Ripgrep / 8 | 25.181 | 26.901 | Fails: 26.676 / 25.880 ms |
| Ripgrep / automatic | 25.912 | 26.110 | Fails: 26.124 / 25.112 ms |
| Pulldown-cmark / 8 | 10.992 | 10.726 | Primary loss |
| Archive-dense / 8 | 9.954 | 10.273 | No new confirmation |

Paired before/after tail changes 41.172 → 40.778 ms at one worker and 30.375 → 30.322 ms at eight. Ripgrep changes 40.813 → 40.963 ms at one worker and 26.678 → 26.979 ms at eight. All mixed results and failed confirmations remain archived.

The matching ordinary baseline was frozen before checks and timing. Timing was isolated from builds, tests, diagnostics and archive creation. Readback verifies ten completed records / 114 rows with no instruction guard failures, retaining full source/build/training identities, profile, manifests, samples, runtime results and correctness logs.

- Archive: `wild-reloc-alias-pgo-records.tar.gz`
- Bytes: 3,820,582
- SHA-256: `89d3da494b3f742c35b35bd82c3bce5a71e1596ae1ed9285238391038ddc7bc2`
- Audit: `wild-reloc-alias-pgo-audit.json`

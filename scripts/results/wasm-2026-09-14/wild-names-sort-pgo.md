# Optimized literal names and compact sort checkpoint

Source `344f17b9` combines direct literal name-map encoding with 16-byte records for data names whose class-specific shared prefix leaves at most seven suffix bytes. General names and wide references retain the existing sort. Fresh PGO retains 29,501 unchanged function records and adds 18,521 fresh records from the established corpus; acceptance inputs remain held out. Optimized binary SHA-256: `37e884e299b220f8a832550ab3e6f79f8160f12331483bdd1a2010a68485dd13`.

All 93 Wasm and 18 archive unit tests pass, as do 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests, 2,694 malformed-input cases, and the 4 MiB prepared-publication check. All 56 paired before/after rows preserve output hashes and pass runtime checks, sample/counter integrity, and the 3% instruction-growth guard. Maximum instruction ratio: 1.0147309781. The before arm is optimized `764403fa…` from source `2da45150`.

The primary direct matrix wins 49/54 supported Wild rows; Wild still rejects two large-code-archive invocations, which remain untimed. An independent 16-sample run rejects automatic ripgrep's primary lead. Six comparisons therefore remain unresolved for this candidate. This is not an across-the-board win, and the checkpoint does not supersede the prior candidate's stronger parallel results.

| Case / workers | Primary Bald ms | Primary Wild ms | Independent 16-sample Bald / Wild ms |
| --- | --- | --- | --- |
| Archive-tail / 8 | 31.244 | 30.136 | Not rerun |
| Archive-tail / automatic | 30.842 | 30.705 | Not rerun |
| Pulldown-cmark / 8 | 11.462 | 10.413 | Not rerun |
| Ripgrep / 8 | 26.862 | 26.579 | Not rerun |
| Ripgrep / automatic | 26.296 | 27.255 | 27.072 / 26.735 — fail |
| Archive-dense / 8 | 10.232 | 9.732 | Not rerun |

Paired before/after ripgrep improves 41.761 → 40.653 ms at one worker, while eight workers are effectively flat at 27.786 → 27.776 ms. Archive-tail improves 42.843 → 42.198 ms at one worker but regresses 30.684 → 31.530 ms at eight workers. These mixed results motivate testing overlap of CODE validation with DATA/custom/name construction against a frozen ordinary build of this source. The earlier four-gap optimized candidate remains available as a comparison.

Records preserve every primary measurement and failed confirmation, raw samples, runtime checks, manifests, source/build/training identities, retained profile and correctness logs. Timing was isolated from builds, tests and archive creation. Readback verifies nine completed benchmark records / 113 rows, with no instruction guard failures.

- Archive: `wild-names-sort-pgo-records.tar.gz`
- Bytes: 3,790,776
- SHA-256: `80186dfbeb801d317b18c0c6a0f4143774e5119bb9a23a6c4317c001f6ba147d`
- Audit: `wild-names-sort-pgo-audit.json`

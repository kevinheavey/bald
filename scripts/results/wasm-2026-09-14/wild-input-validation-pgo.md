# Optimized input overlap and validation checkpoint

Source `d83df41c` combines substantial eager/archive-metadata overlap, direct common load/store validation, and direct empty block/loop/if validation. The full decoder still handles `else`, other block signatures, padded memory flags, and explicit memory indices. Fresh PGO retains 29,501 unchanged function records and adds 18,484 fresh records from the established training corpus; acceptance inputs remain held out. Optimized binary SHA-256: `764403fa06b68380680182b0acb4fc7045ec5e1b0697368674803cba7bcc2ae1`.

All 90 Wasm and 18 archive unit tests pass, as do 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests, 2,694 malformed-input cases, and the 4 MiB prepared-publication check. All 56 paired before/after rows preserve output hashes and pass runtime checks, raw sample/counter integrity, and the 3% instruction-growth guard. Maximum instruction ratio: 1.0082839040, archive-sparse with eight workers. The before arm is optimized `8e77e6e0…` from source `c50a5794`.

The primary direct matrix wins 51/54 supported Wild rows; the two large-code-archive invocations still fail on Wild and remain untimed. An independent 16-sample run confirms archive-dense's eight-worker lead but rejects the shorter primary lead for automatic ripgrep. Four comparisons remain unresolved: archive-tail eight workers, pulldown-cmark eight workers, and ripgrep eight/automatic. The requested across-the-board result is not yet achieved.

| Case / workers | Primary Bald ms | Primary Wild ms | Independent 16-sample Bald / Wild ms |
| --- | --- | --- | --- |
| Archive-tail / 8 | 30.910 | 29.930 | Not rerun |
| Archive-tail / automatic | 30.253 | 31.036 | Prior checkpoint passed; full final confirmation still required |
| Pulldown-cmark / 8 | 11.331 | 10.522 | Not rerun |
| Ripgrep / 8 | 26.913 | 26.436 | Not rerun |
| Ripgrep / automatic | 27.716 | 27.928 | 27.032 / 26.506 — fail |
| Archive-dense / 8 | 9.369 | 10.970 | 9.453 / 11.031 — pass |

Paired before/after ripgrep improves 42.420 → 41.750 ms at one worker and 28.202 → 27.603 ms at eight workers. Archive-tail eight workers improves 31.017 → 30.036 ms. These gains do not replace the direct Wild results or failed confirmation.

A fresh diagnostic run retains 32 phase traces and four cycle profiles, with eight replays per profile and zero reported lost samples. Bald's eight-worker median phases are:

| Phase | Ripgrep ms | Archive-tail ms |
| --- | --- | --- |
| Inputs | 5.656 | 4.634 |
| Resolution | 4.533 | 6.552 |
| GC | 0.831 | 0.877 |
| Layout | 3.703 | 4.768 |
| Emission | 3.436 | 1.579 |
| Names and validation | 2.598 | 2.853 |

These are diagnostic phase measurements, excluding startup/publishing costs, and are not controlled before/after acceptance comparisons. The profiles still identify validation, discarded-DWARF relocation proofs, object parsing, reachability and data sorting as useful targets. Archive-tail's layout profile motivates the subsequent bounded short-suffix sort experiment.

Records retain every primary measurement and confirmation, including failures, raw samples, runtime checks, manifests, source/build/training identities, the retained profile, all correctness logs, diagnostic traces and flat profile reports. Raw perf data and build trees remain local. Timing was isolated from builds, correctness work and archive creation; the paired screen explicitly waited for ordinary-baseline preparation to finish. Archive readback verifies 10 completed benchmark records / 114 rows, with no instruction guard failures.

- Archive: `wild-input-validation-pgo-records.tar.gz`
- Bytes: 3,937,212
- SHA-256: `fcdae1f6cbfcc995072c72a63d727e2f3723086e31bd2b6350a68a302defcc78`
- Audit: `wild-input-validation-pgo-audit.json`

# All primary Wild timings lead, but two instruction guards fail

Source `353bacc6` raises opted-in Linux magazine routing to the existing 2 MiB chunk size. Its optimized binary is `971313994913d2ce22e53506b64c297a808a40d6ae2e9e02976e827ca6b17fa4`. Fixed-corpus training retains 29,501 unchanged records plus 18,553 fresh records; acceptance inputs remain held out.

Four allocator, 101 Wasm and 18 archive unit tests pass, together with 185 integration tests (9 skipped), both 46-case GC suites, 2,694 malformed cases and prepared-publication checks. All 56 before/after rows preserve output hashes/runtime checks and sample/counter integrity. The before arm is the strongest qualified candidate, `b289ace9…`.

All 54 supported primary Wild comparisons favor this candidate. Wild rejects the two large-code-archive invocations, which remain untimed. Ripgrep measures 24.167 / 26.378 ms at eight workers and 24.229 / 25.997 ms at automatic workers (Bald / Wild). No independent confirmation was run: the before/after instruction guard fails on both data-1mib rows. The candidate is not qualified, and the across-the-board goal remains incomplete.

| Failed instruction guard | Before instructions | After instructions | Ratio | Before ms | After ms |
| --- | --- | --- | --- | --- | --- |
| Data-1mib / 1 | 543,666 | 592,298.5 | 1.0894528994 | 2.297 | 2.461 |
| Data-1mib / 8 | 543,782.5 | 592,354.5 | 1.0893224773 | 2.467 | 2.566 |

The larger cutoff sends a formerly system-allocated zeroed buffer through the magazine allocator's unconditional clear. Fresh anonymous Linux pages are already zeroed; preserving that distinction from recycled dirty blocks is the next experiment. This is a proposed explanation and repair, not validation of an untested change.

Large workloads improve substantially: paired tail at eight workers changes 28.377 → 25.241 ms, partial at eight 35.648 → 29.690 ms, and ripgrep at eight 26.273 → 25.802 ms. Mixed results and both instruction failures remain recorded. Timing was isolated from builds, tests and archive creation.

Readback verifies eight completed records / 112 rows and explicitly retains both instruction-guard failures. The archive includes source/build/training identities, the retained profile, commands, manifests, full samples, runtime checks and correctness logs. The best fully qualified checkpoint remains `b289ace9…`, with two unresolved ripgrep comparisons.

- Archive: `wild-large-magazines-pgo-records.tar.gz`
- Bytes: 3,771,114
- SHA-256: `349b174c29415b22e3ef774e824d462f9f13ad41b9836f6666c73392dcaa18f4`
- Audit: `wild-large-magazines-pgo-audit.json`

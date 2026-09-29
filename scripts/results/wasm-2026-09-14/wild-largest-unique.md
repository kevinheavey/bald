# Large parse scheduling, idle window, and unique provider index

Three ordinary release trials use source `cc29d056` as the paired baseline. These screens select changes for fresh PGO evaluation; they do not establish additional Wild wins. The previous optimized checkpoint still has four unresolved comparisons: archive-tail and ripgrep at eight workers and automatic width.

Each trial passed 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests, and 2,694 malformed-input cases. Each screen contains 50 paired rows with eight elapsed/instruction samples and two RSS samples per arm. Output hashes agree between Bald versions; runtime preflight, raw sample counts, positive counters, counter running percentages, and recomputed medians pass. Every row stays within the 3% instruction-growth guard.

| Trial | Units | Maximum instruction ratio | Decision |
| --- | --- | --- | --- |
| Largest parses first | 89 Wasm | 1.0032098579 | Select for PGO |
| Sixteen short-idle rounds | 105 Rayon + 89 Wasm | 1.0215562939 | Reject |
| Unique provider index | 18 archive + 89 Wasm | 1.0070081893 | Select for PGO |

Largest-first scheduling keeps result slots and error selection in input order. It sorts only bounded eager batches and the already selected archive parse frontier. Ripgrep at eight workers measured 29.891 → 28.918 ms; archive-tail automatic measured 33.742 → 32.967 ms. Instruction counts are nearly unchanged. These small elapsed effects remain subject to the previously observed parallel A/A spread.

The sixteen-round idle window retains the partial-wakeup repair but increases the corrected short policy from four to sixteen rounds. Ripgrep at eight workers worsened from 30.186 → 31.091 ms; archive-tail automatic worsened from 32.984 → 33.803 ms. The experiment is removed; the corrected four-round policy remains.

The checked unique-provider constructor avoids a counting pass and a second member traversal when native interning proves all provider IDs distinct. Archive-tail instructions fall by 0.28–0.32%. Elapsed results are mixed: eight workers 32.882 → 34.046 ms, automatic 34.612 → 34.063 ms, two workers 45.248 → 46.133 ms. Ripgrep instructions are effectively unchanged. Select for optimized evaluation on the reduced work, without claiming an elapsed win. Constructor tests compare selection, reasons and state against the general index and reject duplicates/out-of-domain IDs. The selected source expands the needed-subset test from 32 to 128 masks, including absent-provider IDs; all 18 archive and 89 Wasm units pass on the combined source `c50a5794`.

The records archive retains all successes, slower results, logs, source patches, manifests, binary identities, raw benchmark samples, and runtime checks. Readback verified 9 completed records / 150 rows with no instruction guard failures.

- Archive: `wild-largest-unique-records.tar.gz`
- Bytes: 908,884
- SHA-256: `aa24d4f2ad75c1f2782eb7639f3b3676aeeea9c327535ba565e30d4ac4516b9a`
- Audit: `wild-largest-unique-audit.json`

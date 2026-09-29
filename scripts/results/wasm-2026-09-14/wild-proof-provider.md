# Discarded addend proof and bulk provider-slot experiments

Both ordinary candidates use frozen source `db642a10` as their before comparator. Each passes 96 Wasm unit tests, 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests and 2,694 malformed cases. All 50 rows per candidate preserve output hashes/runtime contracts and pass sample/counter integrity and the 3% instruction guard. Neither candidate is retained: target gains are insufficient and mixed.

The signed-addend candidate validates up to four continuation bytes with one bounded word load, retaining the short-tail reader and exact fifth-byte sign-extension checks. Maximum instruction ratio is 1.0210626875. The provider candidate reuses the proven contiguous member ID range when all native providers are unique, resizing the retained table once and scanning strong undefined references separately. It preserves ordinary winner selection and fallback on exceptional conflicts; maximum instruction ratio is 1.0030235717.

| Case / workers | Signed proof before → after ms | Bulk providers before → after ms |
| --- | --- | --- |
| Archive-tail / 8 | 32.168 → 32.758 | 34.019 → 33.849 |
| Archive-tail / automatic | 33.483 → 34.154 | 32.541 → 32.061 |
| Archive-tail / 2 | 43.766 → 44.024 | 42.584 → 43.342 |
| Ripgrep / 8 | 27.795 → 27.836 | 27.897 → 27.812 |
| Pulldown / 8 | 10.999 → 11.627 | 11.508 → 11.527 |

Correctness work finished before sequential isolated timing. Frozen patches, identities, complete samples and correctness logs remain in the archive. These ordinary comparisons add no Wild-win claim; the last optimized candidate still has three unresolved cells: archive-tail at eight/automatic workers and ripgrep at eight workers.

- Archive: `wild-proof-provider-records.tar.gz`
- Bytes: 605,596
- SHA-256: `20ad124c7efb204a9f9abec607bed4f359ee6ca0fe22f2b65ef69402f6355d86`
- Readback: six completed records, 100 rows, no instruction guard failures (`wild-proof-provider-audit.json`).

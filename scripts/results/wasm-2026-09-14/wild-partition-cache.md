# Partitioned data sorting and validated debug-index reuse

Two ordinary candidates were tested separately against frozen source `ca44cd45`. The debug-index candidate passes 97 Wasm units; partitioned sorting passes 98. Both pass 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests, 2,694 malformed cases and all 50 paired hash/runtime and sample/counter checks. Maximum instruction ratios are 1.0008057189 and 1.0004805399, with no guard failures.

The debug proof keeps four previously validated indices, one for each accepted relocation kind. It reuses a check only against the same immutable symbol table and still checks field decoding, layout, overlap, bounds and trailing bytes. A u64 sentinel preserves every ULEB32 index on both host widths. Differential object tests and new focused tests cover kind changes, invalid indices, truncation, overlap, overflow and trailing data. A diagnostic over all captured native archive members (including unselected members) found 733,305 of 821,746 ripgrep debug relocations repeat the previous index for their kind. That count motivates the cache; it is not acceptance timing.

The sort candidate starts from the exact suffix key: length bits distinguish trailing NUL aliases and packed coordinates settle equal names. It partitions by the highest varying key byte, then sorts disjoint ranges in the existing pool. Higher key bits are equal throughout the input, so concatenating the sorted ranges preserves the full order. Empty inputs, identical keys, skewed buckets, extreme values and duplicate coordinates are tested against ordinary tuple/string sorting. The serial path remains the exact-key comparison sort.

| Case / workers | Debug cache before → after ms | Partitioned sort before → after ms |
| --- | --- | --- |
| Archive-tail / 1 | 49.194 → 49.359 | 48.774 → 48.074 |
| Archive-tail / 8 | 32.367 → 32.987 | 32.555 → 32.839 |
| Ripgrep / 1 | 46.232 → 45.934 | 46.584 → 47.078 |
| Ripgrep / 8 | 26.700 → 27.889 | 26.984 → 27.082 |

Partitioned sorting changes automatic archive-tail from 32.611 to 32.481 ms and two-worker tail from 43.033 to 44.214 ms. It reduces parallel tail instructions about 0.78%; the debug cache reduces ripgrep instructions about 1%. The elapsed regressions remain binding observations. These reductions in work, with one-worker and some parallel gains, justify testing a combined optimized build; they do not establish a Wild win.

Source `462104dc` combines the two candidates with the previously measured one-byte function-header path. All 99 combined Wasm units and 18 archive units pass. Fresh fixed-corpus PGO is evaluating the complete matrix against optimized `f3efe65e…` and pinned Wild, including full correctness/publication checks and instruction guards. Three Wild comparisons remain unresolved until that evaluation completes.

- Archive: `wild-partition-cache-records.tar.gz`
- Bytes: 608,713
- SHA-256: `9058d20b8c506e64566496f76060e6cdc6b462f23413e7166fc4eadd92196a04`
- Readback: six completed records / 100 rows, no guard failures (`wild-partition-cache-audit.json`).

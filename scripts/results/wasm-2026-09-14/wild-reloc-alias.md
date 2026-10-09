# Fixed relocation encoding and resolution-scan reuse

Source `9b4f3ecb` adds direct five-byte relocation encoding and reuses the parallel resolution pass's ordered list of nonidentity resolutions for signature recovery. It retains the separate global/table/tag checks, the original serial/partial scan, and diagnostic order. The compact/wide resolution representations, seeded cache entries and later stub updates remain supported. Combined source passes 101 Wasm and 18 archive units; fresh PGO/full qualification is in progress against optimized `f3efe65e…` and pinned Wild.

The fixed encoder passes 100 Wasm units, the full 185-case integration suite (9 skipped), both 46-case GC suites and 2,694 malformed cases. Its six focused plus 50 wider ordinary comparisons preserve hashes/runtime contracts and pass instruction guards (maximum ratio 1.0000865730). Focused tail improves 49.182 → 47.670 ms at one worker, 33.103 → 32.532 ms at eight and 33.686 → 33.357 ms automatically. Tail instructions fall about 1.4%; ripgrep instructions fall about 0.8%. The wider matrix retains a tail-eight regression (31.512 → 32.579 ms), alongside a ripgrep-eight gain (28.373 → 27.789 ms). Its focused automatic ripgrep regression remains recorded.

Both resolution-scan variants pass 100 Wasm units and twelve independent baseline/candidate checks using inputs with 17,000 padding definitions. Those exercise one/eight-worker paths, ordered mismatched declarations, correct callers, trapping stubs, kind conflicts, incompatible imports, identical output bytes and preservation of failed output. Each also passes six focused hash/runtime and instruction-guard comparisons. They have not separately run the full integration/matrix suite; combined optimized qualification will do so.

The first variant used a chained optional iterator, adding serial instruction overhead. The refinement keeps separate direct scans. Its focused timings are:

| Case / workers | Before ms | Refined ms |
| --- | --- | --- |
| Archive-tail / 1 | 49.076 | 48.376 |
| Archive-tail / 8 | 32.753 | 32.042 |
| Archive-tail / automatic | 32.626 | 31.855 |
| Ripgrep / 1 | 46.717 | 45.758 |
| Ripgrep / 8 | 27.296 | 27.322 |
| Ripgrep / automatic | 27.830 | 26.490 |

These are ordinary comparisons against source `462104dc`, not Wild wins. All failed or mixed cells remain in the record.

Two other focused candidates were rejected before broader qualification. Bounded provider-vector reservation passes 99 units and six guard rows but regresses tail at all widths. A bounded two-byte unsigned proof window preserves the one-byte path and passes 99 units and six integrity rows, but increases ripgrep instructions by roughly 7.7% at all three widths. All three guard failures are retained; neither candidate ran the full integration suite.

Builds, generated diagnostic checks and timing were isolated. Frozen patches, identities, diagnostic generators/results and every sample remain archived. Readback verifies thirteen completed records / 80 rows, including the three rejected proof-window guard failures.

- Archive: `wild-reloc-alias-records.tar.gz`
- Bytes: 809,394
- SHA-256: `e36edbf5321b6cfc70c83bf194c407310510955524c3310344026cbed2bf9c53`
- Audit: `wild-reloc-alias-audit.json`

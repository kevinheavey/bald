# Cooperative waiting, small headers and exact suffix keys

Three ordinary candidates were measured separately against frozen source `ca44cd45`. All pass the full 185-case integration suite (9 skipped), both 46-case GC suites, all 2,694 malformed cases, and all 50 paired output/hash/runtime and sample/counter checks. The wider waiting and header candidates pass 96 Wasm units; the exact suffix key passes 97. All instruction guards pass.

The wider waiting candidate lets the process caller execute queued archive parses at every pool width. Its expanded capacity-16 test initially retained an expected-capacity-2 assertion; jobs completed, and the assertion was corrected without an implementation change. The original red log remains archived. The header candidate returns the canonical one-byte form directly for function sizes below 128. The exact suffix key stores suffix length in unused bits, resolving trailing-NUL aliases numerically and enabling ordinary tuple sorting without full string comparisons.

| Case / workers | Wider wait before → after ms | Small header before → after ms | Exact key before → after ms |
| --- | --- | --- | --- |
| Archive-tail / 8 | 32.182 → 32.764 | 34.100 → 33.602 | 33.529 → 32.672 |
| Archive-tail / automatic | 32.854 → 32.168 | 32.619 → 33.024 | 32.686 → 33.801 |
| Archive-tail / 2 | 44.110 → 44.131 | 43.352 → 45.470 | 43.489 → 44.446 |
| Ripgrep / 8 | 27.276 → 28.396 | 27.861 → 28.029 | 28.034 → 28.135 |

Maximum instruction ratios are 1.0013895909, 1.0029603639 and 1.0043321465 respectively. Small headers reduce archive-tail instructions about 0.43%; exact keys reduce its one-worker instructions about 0.53%, with eight-worker instructions essentially flat. Neither result overrides the elapsed-time regressions. None is retained alone; the exact key's correctness proof supports a separate experiment with key-based partitioning before parallel sorting. The three outstanding Wild comparisons remain unchanged.

Builds/checks ended before isolated, sequential timing. Frozen identities, source patches, all samples, correctness logs and the corrected-test history are retained.

- Archive: `wild-waiting-header-key-records.tar.gz`
- Bytes: 907,487
- SHA-256: `e9da1833d806691cf607d8d2e197fcc2a7a5dc6c920300dd7aafbc7e95fd8eca`
- Readback: nine completed records / 150 rows, no guard failures (`wild-waiting-header-key-audit.json`).

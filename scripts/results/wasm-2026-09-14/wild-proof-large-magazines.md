# Packed proof tags and larger magazines: focused results

Both ordinary candidates compare against source `6284c3b4`, using eight elapsed/instruction and two RSS samples per arm. All twelve rows preserve output hashes/runtime checks and pass sample/counter integrity and the 3% instruction guard. These frozen ordinary candidates have focused screening qualification only.

Packing the bounded integer proof's local and stack tags into bit fields preserves all 103 Wasm unit tests, including differential full-validator checks. It nevertheless slows all four parallel focused comparisons and is rejected.

Extending opted-in Linux magazines from 512 KiB to the existing 2 MiB chunk size passes four allocator and 101 Wasm unit tests. All six focused comparisons improve, so it proceeds to fixed-corpus PGO and full correctness/matrix qualification. The existing address-range ownership, recycling and system-allocation fallback remain in use.

| Trial | Case / workers | Before ms | After ms |
| --- | --- | --- | --- |
| Packed proof tags | Tail / 1 | 46.262 | 46.493 |
| Packed proof tags | Tail / 8 | 30.993 | 31.372 |
| Packed proof tags | Tail / automatic | 30.818 | 31.828 |
| Packed proof tags | Ripgrep / 1 | 45.030 | 44.809 |
| Packed proof tags | Ripgrep / 8 | 26.462 | 26.744 |
| Packed proof tags | Ripgrep / automatic | 26.440 | 27.549 |
| Larger magazines | Tail / 1 | 46.442 | 41.266 |
| Larger magazines | Tail / 8 | 30.709 | 27.576 |
| Larger magazines | Tail / automatic | 30.972 | 28.616 |
| Larger magazines | Ripgrep / 1 | 45.298 | 44.621 |
| Larger magazines | Ripgrep / 8 | 26.566 | 26.181 |
| Larger magazines | Ripgrep / automatic | 26.879 | 26.095 |

Maximum instruction ratios are 1.0000174720 for packed tags and 0.9999923013 for larger magazines. Timing was isolated from builds, tests and archive work. The best verified optimized checkpoint remains `b289ace9…`, with two unresolved ripgrep/Wild cells; these focused results do not establish an across-the-board win.

Readback verifies four completed records / twelve rows, retaining source patches, binary/source identities, commands, manifests, full samples and checks.

- Archive: `wild-proof-large-magazines-records.tar.gz`
- Bytes: 225,155
- SHA-256: `b47ab28a14319097fbc814e6ea8546c678339483e7320b8e0748ce23d45b23a1`
- Audit: `wild-proof-large-magazines-audit.json`

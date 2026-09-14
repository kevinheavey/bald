# Literal name encoding and short-suffix sort trials

Four ordinary release trials compare against source `2e84b7a6`. Direct name encoding and the final 16-byte sort-record version are selected for fresh PGO evaluation in source `344f17b9`. No additional Wild wins are established here; four comparisons remain unresolved on the preceding optimized checkpoint.

Every final trial binary passes 185 integration tests (9 skipped), 46 wasm32 GC tests, 46 memory64 GC tests, and 2,694 malformed-input cases. Each paired screen contains 50 rows, with eight elapsed/instruction samples and two RSS samples per arm. Output hashes, runtime preflight, raw sample/counter integrity, and the 3% instruction-growth guard pass throughout.

| Trial | Wasm units | Maximum instruction ratio | Decision |
| --- | --- | --- | --- |
| Direct literal name maps | 91 | 1.0049050586 | Select for PGO |
| Short suffix, 16-byte prefix proof, 24-byte records | 91 | 1.0058886722 | Reject |
| Short suffix, 8-byte prefix proof, 24-byte records | 91 | 1.0005613536 | Reject |
| Short suffix, 8-byte prefix proof, 16-byte records | 92 | 1.0014879451 | Select for PGO |

Direct literal name maps calculate a subsection's encoded size and write entries into its body, avoiding the growing intermediate entry buffer and its copy. Demangled maps keep the existing path; oversized literal maps fall back before any output mutation. Tests compare the buffered implementation against the new path across index/name-length LEB boundaries, long Unicode names, embedded NULs, empty names and holes. Archive-tail eight workers measures 33.880 → 32.624 ms with instruction ratio 1.0024427; automatic width measures 34.184 → 34.232 ms. Ripgrep one worker improves 48.112 → 46.780 ms, while eight workers changes 29.266 → 29.214 ms. Instruction counts rise slightly, including about 0.3% on archive-tail; those costs remain in the records.

The short-suffix trials prove a shared byte prefix independently for each storage class. When every remaining suffix fits seven bytes, a native 64-bit spelling key preserves order; full names and coordinates still settle NUL-padding aliases. Other domains retain the original wide-prefix sort. This differs from the older rejected compact-key trial, which kept a full 128-bit prefix and only packed coordinates.

The first new version scans 16-byte prefixes and uses 24-byte `(key, Ref)` records. Parallel archive-tail instructions fall about 0.8%, but all measured tail modes slow: eight workers 33.501 → 34.192 ms, automatic 33.585 → 34.725 ms, one worker 49.041 → 50.340 ms. It is rejected.

The second version reads only the first eight bytes for the proof and rejects names longer than 15 bytes. Parallel archive-tail instructions fall about 1.27%, and one worker improves 49.692 → 48.600 ms. Eight workers worsens 33.781 → 35.206 ms and automatic changes 33.010 → 33.200 ms. It is also rejected.

The final version checks both coordinates fit u32, then stores a reversible packed coordinate beside the 64-bit spelling key. Records occupy 16 bytes, versus the original 32 bytes. Wide coordinates retain the original path. Differential tests cover shared prefixes ending inside UTF-8 encodings, NUL aliases, class ordering, long-name fallback, large coordinates and serial/parallel thresholds. Archive-tail instructions fall 1.5–1.8%, and archive-dense about 1%.

| Final packed trial | Before ms | After ms |
| --- | --- | --- |
| Archive-tail / 1 | 49.930 | 49.735 |
| Archive-tail / 8 | 32.957 | 32.797 |
| Archive-tail / 2 | 45.549 | 46.518 |
| Archive-tail / automatic | 33.356 | 33.685 |
| Ripgrep / 8 | 28.677 | 28.487 |
| Pulldown-cmark / 8 | 12.102 | 11.747 |
| Archive-dense / 8 | 10.682 | 10.599 |

Elapsed effects remain mixed and small parallel differences remain subject to the previously measured A/A spread. Selection for PGO does not discard the slower two-worker/automatic tail results. The combined source passes 93 Wasm and 18 archive unit tests.

The archive retains all four completed screens, slower/rejected results, correctness logs, source patches, manifests, binary identities, and raw sample arrays. Readback verifies 12 completed records / 200 rows, with no instruction guard failures.

- Archive: `wild-names-sort-records.tar.gz`
- Bytes: 1,212,241
- SHA-256: `4e5215358d346b8da497aa09832d203652dc7cbf2fd20af5d58f2e903da8d065`
- Audit: `wild-names-sort-audit.json`

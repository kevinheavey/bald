# Focused archive ordering and medium allocation trials

Both ordinary-build trials compare against source `9b4f3ecb`, with eight elapsed/instruction samples and two RSS samples per arm. All twelve rows preserve hashes/runtime checks and pass sample/counter integrity and the 3% instruction guard. Each candidate passes 101 Wasm unit tests. These are focused screening results; neither frozen ordinary candidate has full integration or matrix qualification.

Preserving the earliest archive providers for the first worker wave, then scheduling the remaining speculative parses by descending size, regresses both parallel tail comparisons. This scheduling change is rejected.

Routing opted-in Linux allocations below 512 KiB through the existing huge-page-advised magazines improves all six comparisons. Default allocation routing remains 128 KiB unless the process enables the existing huge-page policy. Four allocator tests pass, including zeroing, alignment, resizing across region/system boundaries, and cross-thread freeing. This candidate proceeds to full correctness checks and fixed-corpus PGO qualification.

| Trial | Case / workers | Before ms | After ms |
| --- | --- | --- | --- |
| Urgent archive providers | Tail / 1 | 48.722 | 48.240 |
| Urgent archive providers | Tail / 8 | 32.136 | 32.579 |
| Urgent archive providers | Tail / automatic | 32.172 | 32.505 |
| Urgent archive providers | Ripgrep / 1 | 45.662 | 45.936 |
| Urgent archive providers | Ripgrep / 8 | 27.317 | 27.637 |
| Urgent archive providers | Ripgrep / automatic | 28.222 | 27.173 |
| Medium magazines | Tail / 1 | 48.834 | 45.857 |
| Medium magazines | Tail / 8 | 32.791 | 31.047 |
| Medium magazines | Tail / automatic | 31.764 | 31.509 |
| Medium magazines | Ripgrep / 1 | 46.280 | 45.083 |
| Medium magazines | Ripgrep / 8 | 27.541 | 26.726 |
| Medium magazines | Ripgrep / automatic | 27.177 | 26.693 |

Maximum instruction ratios are 1.0003232703 for urgent ordering and 1.0003528053 for medium magazines. Builds/tests and timing ran separately. The best verified optimized checkpoint remains `f3efe65e…`, with three unresolved Wild cells; these focused results do not change that status.

Archive readback verifies four completed records / twelve rows. The archive retains source patches, binary/source identities, commands, manifests, full samples and checks.

- Archive: `wild-urgent-medium-records.tar.gz`
- Bytes: 224,758
- SHA-256: `f5e94552f129bece633de7f61cdefc819d84e3d424b07a228855f029fcf8b187`
- Audit: `wild-urgent-medium-audit.json`

# Native ARM C++ subset: 10 wins, 2 inconclusive, no losses

One session on 2026-10-11 on the Scaleway Amsterdam VM with 32 Neoverse-N1
vCPUs and 128 GB advertised RAM. This covers the three native ARM workloads
in the pinned 21-workload Mold README corpus: Chromium debug, Chromium release
and Firefox debug. It is a 12-case subset, not a full 84-case suite result.

Bald and Mold are the same plain, non-PGO release binaries as
[the ARM scorecard](../scorecard-2026-10-11-scaleway-arm/README.md), including
its terminal RELRO mapping fix. Native automatic worker policies apply here;
the headline scorecard separately fixes all linkers at four threads.

All 12 cases completed: 10 wins against Mold and two not established after
Holm adjustment at 5%, with no losses. Both inconclusive cases are Chromium
debug with fresh outputs. The A/A checks on all three workloads produced no
false win or loss; their intervals were inconclusive rather than tight enough
to establish parity within the 1% practical margin.

| Workload | Output | Fork | Bald median ms | Mold median ms | Mold/Bald [CI] | Family verdict |
|---|---|---|---:|---:|---:|---|
| chrome-debug-arm64 | fresh | no-fork | 4230.1 | 4350.4 | 1.039 [1.001, 1.079] | not established |
| chrome-debug-arm64 | fresh | fork | 3398.2 | 3535.3 | 1.035 [1.007, 1.064] | not established |
| chrome-debug-arm64 | reuse | no-fork | 3568.4 | 3893.8 | 1.093 [1.051, 1.137] | win |
| chrome-debug-arm64 | reuse | fork | 2864.6 | 3082.5 | 1.093 [1.054, 1.134] | win |
| chrome-release-arm64 | fresh | no-fork | 1165.9 | 1395.3 | 1.218 [1.144, 1.297] | win |
| chrome-release-arm64 | fresh | fork | 1103.9 | 1232.4 | 1.108 [1.073, 1.144] | win |
| chrome-release-arm64 | reuse | no-fork | 1022.3 | 1306.8 | 1.276 [1.192, 1.365] | win |
| chrome-release-arm64 | reuse | fork | 980.1 | 1143.6 | 1.169 [1.150, 1.188] | win |
| firefox-debug-arm64 | fresh | no-fork | 1602.9 | 1875.7 | 1.188 [1.130, 1.248] | win |
| firefox-debug-arm64 | fresh | fork | 1521.2 | 1766.0 | 1.147 [1.109, 1.186] | win |
| firefox-debug-arm64 | reuse | no-fork | 1275.9 | 2134.8 | 1.644 [1.505, 1.797] | win |
| firefox-debug-arm64 | reuse | fork | 1185.3 | 1704.8 | 1.413 [1.270, 1.572] | win |

Each ratio is the geometric mean of paired wall-time ratios, so it need not
equal the ratio of the displayed medians. Intervals use Student-t on paired
log ratios and the runner's sequential-look error budget. Inputs were warm,
outputs were on ext4, Bald's reuse cache was off, arm order was balanced, and
descendants drained before the next link. The settle cap was 1.5 seconds.
Periodic apt and firmware maintenance timers were stopped before this run.

Output qualification checked ELF identity, dynamic exports against LLD 23.1.1,
output stability and stale-output clearing. All export checks passed.
Chromium and Firefox outputs were not launched: the runner records
`runtime.status = "not-run"` with reason `requires application runtime`.
These are qualified linking and structural results, not browser runtime tests.

Wild was also attempted with the same pinned inputs and failed all three:
Chromium's `-mllvm` option is parsed as unsupported emulation `llvm`, and
Firefox encounters an out-of-range `R_AARCH64_CALL26` relocation. Its failed
run is preserved; no Wild timing from these workloads is treated as valid.
Wild's complete 14-workload scorecard remains valid.

Run command:

```sh
uv run --script scripts/bench-large-cpp.py \
  --inputs /home/user/reference/large-cpp/bench \
  --bald /home/user/bald/target/release/bald \
  --rival mold=/home/user/reference/mold/target/release/mold \
  --workload chrome-debug-arm64 \
  --workload chrome-release-arm64 \
  --workload firefox-debug-arm64 \
  --reference /root/.rustup/toolchains/1.99.0-aarch64-unknown-linux-gnu/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld/ld.lld \
  --output-root /home/user/reference/large-cpp-output \
  --json /root/bald-arm-large-cpp.json --settle 1.5
```

The entire downloaded corpus was verified against the pinned archive MD5
`b0f80c0367464bc93df37dee8582ef9c` and the inventory of 211,934 files before
measurement. The native subset used that unchanged full inventory.

Inventory SHA-256: `6cc6c50aee37f44d6d21d0745cb477e57cf0242f2debd26419c1041a7e72769d`.

Small raw reports and logs are kept here:

- [Completed Mold comparison](bald-arm-large-cpp.json.gz)
- [Console log](bald-arm-large-cpp.log.gz)
- [Unsupported Wild report](bald-arm-large-cpp-with-wild.json.gz)
- [Wild diagnostics](bald-arm-large-cpp-with-wild.log.gz)
- [External artifact paths and checksums](external-artifacts.json)

The large resolved-input listings are stored durably outside Git at
`/Users/kevinheavey/Projects/bald-benchmark-artifacts/2026-10-11-scaleway-arm/`.
Their transferred SHA-256 hashes match the remote originals. Restore a listing
beside its decompressed JSON with the original `.json.inputs.gz` filename when
reconstructing the complete raw report. Source patch, binary hashes and
regression/build evidence are in the linked scorecard record. The exact
scorecard source fingerprint was independently reconstructed from its patch
and archived Cargo metadata and matched.

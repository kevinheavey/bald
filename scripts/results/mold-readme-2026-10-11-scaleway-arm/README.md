# Full Mold README suite on Scaleway ARM

One session on 2026-10-11: **84 cases, 55 wins, 3 losses, 26 not established**
against Mold after Holm adjustment across all 84 comparisons at 5%. The
geometric mean of the paired Mold/Bald ratios is **1.203**. All 21
workloads completed, with no excluded workloads or link/validation failures.

The host is the Scaleway Amsterdam STANDARD2-A32C-128G VM used for the earlier
[native ARM subset](../large-cpp-2026-10-11-scaleway-arm/README.md): 32
Neoverse-N1 vCPUs, 128 GB advertised RAM, Ubuntu 24.04 and a 4 KiB kernel page.
The linkers run natively on ARM. Eighteen workloads emit x86 ELF outputs and
three emit ARM ELF outputs. This is linker performance on an ARM host, with
cross-target outputs included, rather than 21 native ARM applications.

Bald is a plain release build of `5da147e9f6da003ca180902233e3d68a7a111be6`,
including both terminal and linker-script RELRO fixes. Mold is the same plain
3.0.0 build (`9fcf4a97d957a44e41f9881dd182dc1c59904ea9`) as the earlier subset.
Neither uses PGO. The published EPYC/i9 results use PGO Bald builds, so these
numbers alone do not isolate the effect of CPU architecture.

The three established losses are fresh Clang debug without fork and fresh
Godot debug with and without fork. Their Mold/Bald paired ratios are
0.834, 0.820 and 0.794, respectively. The other Clang fresh case and PyTorch
debug fresh/fork are individual-case losses that do not survive the suite
adjustment. All losses and inconclusive cases remain in the raw report.

All three A/A controls were inconclusive, with no false win/loss: Blender
debug 1.038, LibreOffice debug 0.999 and ARM Firefox debug 0.972. Their wide
intervals do not establish parity within the 1% practical margin.

Inputs were verified against the pinned full corpus before and after the run:
archive MD5 `b0f80c0367464bc93df37dee8582ef9c`, inventory SHA-256
`6cc6c50aee37f44d6d21d0745cb477e57cf0242f2debd26419c1041a7e72769d`. Inputs were warm, outputs on ext4,
Bald reuse cache disabled, arm order balanced, descendants drained between
links, and settling capped at 1.5 s. Each linker used its normal automatic
worker policy. The report retains host controls and input identities.

Every measured output passed ELF identity and reference-export checks.
All 42 workload/linker poisoned-reuse checks passed. Output stability was
checked outside timing. Runtime status is explicitly `not-run`: x86 outputs
are cross-target; the native ARM browser outputs require their application
runtime. This suite does not claim browser execution coverage.

The native 12-case portion has 7 wins and 5 not established under the full
84-case adjustment. All four ARM Chromium debug cases are not established.
This uses a larger comparison family than the earlier standalone subset.

## Per-workload results

| Workload | Wins | Losses | Not established | Mold/Bald geomean |
|---|---:|---:|---:|---:|
| blender-debug | 2 | 0 | 2 | 1.084 |
| blender-release | 4 | 0 | 0 | 1.275 |
| clang-debug | 0 | 1 | 3 | 0.976 |
| clang-release | 4 | 0 | 0 | 1.573 |
| clickhouse-debug | 2 | 0 | 2 | 1.057 |
| clickhouse-release | 4 | 0 | 0 | 1.160 |
| firefox-debug | 2 | 0 | 2 | 1.293 |
| firefox-release | 4 | 0 | 0 | 1.245 |
| godot-debug | 1 | 2 | 1 | 0.948 |
| godot-release | 4 | 0 | 0 | 1.411 |
| libmergedlo.so-debug | 2 | 0 | 2 | 1.176 |
| libmergedlo.so-release | 2 | 0 | 2 | 1.107 |
| pytorch-debug | 2 | 0 | 2 | 1.274 |
| pytorch-release | 4 | 0 | 0 | 1.589 |
| tensorflow-debug | 2 | 0 | 2 | 1.201 |
| tensorflow-release | 3 | 0 | 1 | 1.327 |
| chrome-debug-x86_64 | 2 | 0 | 2 | 1.075 |
| chrome-debug-arm64 | 0 | 0 | 4 | 1.052 |
| chrome-release-x86_64 | 4 | 0 | 0 | 1.181 |
| chrome-release-arm64 | 4 | 0 | 0 | 1.192 |
| firefox-debug-arm64 | 3 | 0 | 1 | 1.297 |

## Reproduce and inspect

```sh
cd /home/user/bald-mold-readme-current
uv run --managed-python --python 3.13 --script scripts/bench-large-cpp.py \
  --inputs /home/user/reference/large-cpp/bench \
  --bald /home/user/bald-mold-readme-run/bald \
  --rival mold=/home/user/reference/mold/target/release/mold \
  --reference /root/.rustup/toolchains/1.99.0-aarch64-unknown-linux-gnu/lib/rustlib/aarch64-unknown-linux-gnu/bin/gcc-ld/ld.lld \
  --output-root /home/user/bald-mold-readme-run/out \
  --json /home/user/bald-mold-readme-run/suite.json --settle 1.5
```

- [Per-case table](cells.md): medians, paired intervals, individual and family verdicts.
- [Raw report](suite.json.gz) and [console log](suite.log.gz).
- [Build log](build.log.gz), [host](host.txt), [binary hashes](binaries.sha256), and [validation/provenance](validation.json).
- [External resolved-input artifact](external-artifacts.json), stored durably outside Git.

The uploaded source archive was independently checked against all 2,220
selected Git files, including executable modes and symlink targets. Its
hash and source commit are recorded here. The 24 MB resolved-input listing
was transferred with its remote SHA-256 verified. Restore it beside the
decompressed raw report as `suite.json.inputs.gz` to reconstruct all traced
input identities.

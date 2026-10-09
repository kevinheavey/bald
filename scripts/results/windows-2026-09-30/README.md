# Windows application comparison — 6320add1

Bald `6320add174b53c96487ca63c2304a35129f6922b` (`main`), measured with
`scripts/bench-windows-apps.py --rounds 8` from a clean checkout. The harness
built Bald from the locked dependencies in a fresh directory, then linked six
public applications against RAD 0.9.28-alpha (ordinary and large pages) and
LLVM LLD 22.1.8.

Bald is the fastest linker on every workload by median and mean, and every
paired 95% interval favors it. It won 47 of the 48 rounds against the faster
RAD configuration, and all 48 against LLD.

## Results

Times are complete linker-process wall time. "Fastest RAD" is the RAD
configuration with the lower median for that workload.

| Program | Bald median | Fastest RAD median | RAD setting | Time saved | Speedup | LLD median |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| SQLite 3.50.4 | 32.4 ms | 53.9 ms | Ordinary | 40.0% | 1.67× | 71.1 ms |
| ripgrep 15.1.0 | 88.8 ms | 127.7 ms | Ordinary | 30.4% | 1.44× | 181.7 ms |
| Godot 4.4.1 | 0.822 s | 1.224 s | Large pages | 32.9% | 1.49× | 2.324 s |
| Clang 22.1.8 | 0.958 s | 1.386 s | Large pages | 30.8% | 1.45× | 2.057 s |
| LLD 22.1.8 | 0.578 s | 0.842 s | Large pages | 31.3% | 1.46× | 1.227 s |
| Blender 4.5.3 | 1.878 s | 2.399 s | Ordinary | 21.7% | 1.28× | 3.340 s |

Paired median competitor/Bald ratios with bootstrap 95% intervals over
whole-round pairs. Ratios above 1 favor Bald.

| Program | RAD/Bald | RAD large pages/Bald | LLD/Bald | Round wins vs fastest RAD |
| --- | --- | --- | --- | ---: |
| SQLite | 1.662 [1.652, 1.710] | 2.693 [2.275, 2.842] | 2.216 [2.173, 2.273] | 8/8 |
| ripgrep | 1.438 [1.421, 1.455] | 1.719 [1.543, 1.804] | 2.047 [2.037, 2.055] | 8/8 |
| Godot | 1.580 [1.570, 1.590] | 1.493 [1.482, 1.515] | 2.834 [2.815, 2.867] | 8/8 |
| Clang | 1.533 [1.502, 1.565] | 1.444 [1.411, 1.471] | 2.148 [2.091, 2.183] | 8/8 |
| LLD | 1.495 [1.475, 1.508] | 1.450 [1.443, 1.472] | 2.123 [2.090, 2.134] | 8/8 |
| Blender | 1.275 [1.243, 1.458] | 1.825 [1.522, 2.315] | 1.781 [1.743, 2.040] | 7/8 |

## Large-page variability

Blender, the last and largest workload, needs about 10 GiB of large pages per
link. Bald's Blender samples ranged from 1.572 s to 2.594 s, and RAD with
large pages from 2.372 s to 4.586 s, while ordinary RAD (2.348–2.414 s) and
LLD stayed tight. Only the two large-page linkers varied, which points to
the cost of obtaining large pages as the file cache fills physical memory over
a long run; this run does not isolate the cause. Bald's one lost round is one
of these slow samples. The medians above include every sample.

An earlier run of the same commit on the same host, after many hours of
uptime and thousands of links, showed the same effect on more workloads.
Bald still led on every median and interval there, but lost one round each on
Clang and Blender, and RAD with large pages was erratic on five workloads. The
host was rebooted before the run above. That run is kept unedited in
[app-comparison-before-reboot-summary.json](app-comparison-before-reboot-summary.json).

## Method and limits

- Fresh **full links** with `BALD_CACHE=0`, no incremental state, full PDBs,
  and each workload's captured GC/ICF settings. No LTO.
- Filesystem caches are warm. Each linker gets one excluded warmup, then
  eight measured rounds in the harness's position-and-predecessor-balanced
  order. Nothing here describes cold-disk or first-link-after-boot times.
- Every output passed the harness's native runtime and LLDB debugger checks.
  Inputs, tools and scripts were verified unchanged during the run.
- No worker-count or large-page override was applied to any linker. Bald uses
  large pages when the account holds `SeLockMemoryPrivilege`, which the
  large-page preflight verified.
- Host: AMD Ryzen 9 9900X (12 cores, 24 logical processors), 94 GB RAM,
  Windows Server 2025, High performance power plan. This is not the host of
  the [2026-09-09 comparison](../windows-2026-09-09/final-full-link-summary.md)
  (Ryzen 9 7950X), so the two runs' absolute times are not comparable.
- Chromium was not re-measured. Its most recent result is in the 2026-09-09
  comparison.

## Evidence

Run from `2026-09-30T13:03:36Z` to `2026-09-30T13:26:35Z`.
[app-comparison-summary.json](app-comparison-summary.json) holds every
measured and warmup sample, the execution order, the per-arm summaries, and
tool identities. The full report (SHA-256
`e98f1a617ff5747887566caeef4b6ce07463711eb06b7bb59b74d6b1d9531e2e`) and all
linked outputs stay on the benchmark host.

| Tool | SHA-256 |
| --- | --- |
| `bald.exe` (built by the harness) | `0a8859e652103e2f9d336aa51ea68dfc8ef319400a2115376bf447fd621756b7` |
| `radlink.exe` 0.9.28-alpha | `fe24c82e56961847f7acccc6d1d037b2ddc272c92d8d54c9ba468700dc48685f` |
| `lld-link.exe` 22.1.8 | `72de1900946337aba56616b14713a2efa293ecdf54b945a9d7d0f6676c3b9ecd` |

# Windows consistency investigation — a090674d

Candidate `a090674d2cd88fca65a32eec5f6c1899ecda0275`, on `codex/windows-perf`.

Clang and LLD now have lower medians than ordinary RAD, with paired 95% intervals favoring Bald. Blender also retains its median lead, but repeatable spikes leave its arithmetic mean slower than RAD. This run does **not** establish that the consistency issue is fixed.

| Application | Linker | Median | Mean | Maximum | Paired linker/Bald ratio | 95% interval |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Blender | Bald | 2.287964 s | 2.485532 s | 4.122408 s | 1.0000 | — |
| Blender | RAD | 2.461041 s | 2.457574 s | 2.504556 s | 1.0601 | [1.0271, 1.1286] |
| Blender | RAD, large pages | 3.637435 s | 3.638869 s | 4.610720 s | 1.5866 | [1.1709, 1.9057] |
| Blender | LLD | 3.376909 s | 3.371005 s | 3.404468 s | 1.4579 | [1.4053, 1.5349] |
| Clang | Bald | 1.302493 s | 1.456552 s | 2.552872 s | 1.0000 | — |
| Clang | RAD | 1.462343 s | 1.467393 s | 1.497255 s | 1.1125 | [1.0879, 1.1344] |
| Clang | RAD, large pages | 2.827672 s | 2.651582 s | 3.778312 s | 1.9336 | [1.1795, 2.4301] |
| Clang | LLD | 2.195318 s | 2.193502 s | 2.216661 s | 1.6766 | [1.5967, 1.6977] |
| Lld | Bald | 0.804231 s | 0.826853 s | 1.010641 s | 1.0000 | — |
| Lld | RAD | 0.854908 s | 0.856227 s | 0.868533 s | 1.0618 | [1.0407, 1.0715] |
| Lld | RAD, large pages | 1.845150 s | 1.672829 s | 2.373825 s | 2.2521 | [1.7635, 2.4109] |
| Lld | LLD | 1.287286 s | 1.292419 s | 1.340374 s | 1.5974 | [1.5631, 1.6120] |

Paired ratios above 1 favor Bald. [All samples and audited identities](windows-consistency-a090674d-summary.json) include means, ranges and sample standard deviations; no slow samples were discarded.

The [final cumulative-budget comparison](windows-consistency-87b9e1df.md) supersedes this candidate.

## Consistency findings

Blender took 3.827668 s and 4.122408 s in measured rounds 3 and 11. Clang took 2.552872 s and 2.277414 s in those same rounds. In each eight-round block this position follows ordinary RAD and LLD; the sequence is reproduced in the result metadata. LLD had smaller slowdowns, with a maximum of 1.010641 s.

A preceding instrumented Blender diagnostic at `f6514330` validated and then deleted each output. Its eight measured Bald links ranged from 2.186164 to 2.230611 s. VirtualAlloc calls had no failures and a maximum measured duration of 3.2456 ms. A 180-second Defender recording had a maximum scan duration of 116.2711 ms. Those diagnostics did not reproduce or explain the retained-output spike. [Diagnostic metadata](windows-consistency-diagnostics.json) records their different retention policy and excludes them from scored claims.

A read-only memory snapshot during this investigation found about 7.96 GB on the free/zero page list, 118.84 GB in the normal-priority standby cache, and 2.42 GB of modified pages. A subsequent retained-output diagnostic reproduced a 4.557 s Blender link: successful large-page allocations consumed 23.74 s summed across workers, while PDB writing stayed at 240 ms and process-exit overhead remained small. The same allocation totals were under 49 ms in the preceding normal sample. This localizes the stall to large-page allocation under the retained-output workload; it does not identify the internal Windows kernel mechanism. No security configuration was changed.

Serializing large-page requests made the diagnostic worse (11.424 s), and nonpaged 64 KiB pages also stalled (over 9 s). Both experiments were discarded. The adaptive-backoff diagnostic reduced the affected sample to 2.735 s: only 31.26 ms of aggregate large-page allocation remained, followed by ordinary-page allocations. Some ordinary-page and release overhead remained. [All retained diagnostic timings](windows-consistency-retained-diagnostics.json) include the rejected experiments. Diagnostic timing includes instrumentation and is excluded from scored performance claims.

## Candidate changes and checks

- Refine identical-code-folding classes only when a relocation or associated child points to a node whose class changed. Schedule entire classes, preserve earliest-input representatives and retain exact equality checks.
- Extend opportunistic large pages to 2–8 MiB independent buffers, closing the gap above the magazine allocator. Unavailable privileges or allocation failures still fall back. Rounding can use extra physical memory.
- Include mean, minimum, maximum and sample standard deviation in application benchmark summaries.

Windows checks passed: Clippy with warnings denied, 12 allocator/section unit tests, another five allocator tests with large pages disabled, 56 PE integration tests, 18 Python harness tests, and native execution/live-debugger probes for SQLite, ripgrep, Godot, Clang and LLD. Linux Clippy, nine allocator/section unit tests, 55 PE integration tests, 18 harness tests, formatting and diff checks passed.

## Method and retention

Each of Blender, Clang and LLD ran 16 measured rounds plus one warmup per linker, balancing position and predecessor in two eight-round blocks. All **204 outputs** passed native functional and source/typed-value/stack debugger checks. Full PDB generation, GC/ICF, pinned inputs and tool versions were retained. The timer covers the complete linker process; compilation, hashing and validation remain outside it.

This run uses the D: volume for all output arms because retaining another full comparison would not fit on C:. Earlier scored application runs used C:. Comparisons within this run share the same destination; historical timing differences must not be attributed solely to code changes.

The run started at `2026-09-06T20:01:27.161990+00:00` and finished at `2026-09-06T20:33:18.559576+00:00`. All **510 artifacts**, totaling **179,837,712,312 bytes**, were independently rehashed after completion and matched. Runtime support covered 34,748 paths backed by 511 distinct files, also verified. Native binaries remain on Windows; only metadata is exported.

```powershell
uv run --python 3.13 scripts/bench-windows-apps.py --only blender clang lld --rounds 16 --output D:\bald-workloads\comparisons\<fresh-run>
```

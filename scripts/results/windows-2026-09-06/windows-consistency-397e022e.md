# Windows allocation backoff and application comparison

Candidate `37c50bb4ab9b89262b2d0be9513cf12134984f94` on `codex/windows-perf`.

The single-call cutoff improves Blender, but regresses Clang and LLD. It is an intermediate result, not the final solution. The follow-up replaces the single-call cutoff with an accumulated allocation-cost budget.

The [final cumulative-budget comparison](windows-consistency-dceaad23.md) supersedes this candidate.

## Results

| Application | Linker | Median | Mean | Minimum | Maximum | Paired linker/Bald ratio | 95% interval |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| Blender | Bald | 2.202647 s | 2.319232 s | 2.166591 s | 2.873898 s | 1.0000 | — |
| Blender | RAD | 2.442256 s | 2.437795 s | 2.393238 s | 2.483779 s | 1.0898 | [1.0221, 1.1257] |
| Blender | RAD, large pages | 4.216611 s | 4.001075 s | 2.473416 s | 5.273561 s | 1.6375 | [1.1719, 2.3448] |
| Blender | LLD | 3.371094 s | 3.367888 s | 3.339798 s | 3.387612 s | 1.5278 | [1.3964, 1.5462] |
| Clang | Bald | 1.515893 s | 1.517289 s | 1.423347 s | 1.671562 s | 1.0000 | — |
| Clang | RAD | 1.468312 s | 1.466864 s | 1.453356 s | 1.479563 s | 0.9676 | [0.9508, 1.0029] |
| Clang | RAD, large pages | 3.102989 s | 2.781957 s | 1.462981 s | 3.720144 s | 2.0791 | [0.9682, 2.2255] |
| Clang | LLD | 2.194014 s | 2.198445 s | 2.182823 s | 2.217893 s | 1.4508 | [1.4323, 1.5141] |
| LLD application | Bald | 0.895496 s | 0.918779 s | 0.842341 s | 1.078185 s | 1.0000 | — |
| LLD application | RAD | 0.855758 s | 0.856994 s | 0.852511 s | 0.862374 s | 0.9575 | [0.9125, 0.9660] |
| LLD application | RAD, large pages | 1.916251 s | 1.764185 s | 0.896459 s | 2.669844 s | 1.9875 | [1.0642, 2.3599] |
| LLD application | LLD | 1.308815 s | 1.312372 s | 1.299975 s | 1.340277 s | 1.4568 | [1.3942, 1.4893] |

Ratios above 1 favor Bald. [Every sample and audited artifact identity](windows-consistency-37c50bb4-summary.json) is retained, including warmups and slow samples. The percentage comparisons below use within-run medians and arithmetic means; paired confidence intervals are reported separately.

- Blender: Bald median time is 9.81% below ordinary RAD; mean time is 4.86% below RAD. Bald's measured range is 2.166591–2.873898 s.
- Clang: Bald median time is 3.24% above ordinary RAD; mean time is 3.44% above RAD. Bald's measured range is 1.423347–1.671562 s.
- LLD application: Bald median time is 4.64% above ordinary RAD; mean time is 7.21% above RAD. Bald's measured range is 0.842341–1.078185 s.

## What changed

The preceding [a090674d comparison](windows-consistency-a090674d.md) established Clang and LLD median wins after identical-code-folding worklist refinement and wider use of large pages. However, Blender still lost on mean time because of repeated allocation stalls, and Clang had similar spikes.

Instrumented diagnostics retaining every output localized the delay to successful large-page allocations. A 4.557 s Blender link accumulated 23.74 s of allocation latency across workers while PDB writing remained about 240 ms. This identifies the expensive API calls, not the internal kernel mechanism. Serializing requests made the affected link take 11.424 s; requesting smaller nonpaged pages also stalled. Both approaches were discarded. [All diagnostic samples](windows-consistency-retained-diagnostics.json) remain separate from scored results.

This candidate times its large-page requests and stops making them after a call exceeds 2 ms plus 0.25 ms per MiB. Both magazine and independent-buffer allocation share this backoff. Successfully acquired allocations remain valid; subsequent requests use ordinary pages. Existing fallback for missing privileges and resource failures remains. There is no allocator lock around the OS call and no machine-wide setting change.

The threshold is a heuristic with scheduling slack, not a hard latency bound: requests already in flight still complete, and ordinary pages incur page faults and release overhead. The retained diagnostic reduced the affected link to 2.735 s. The table above is the subsequent clean, uninstrumented scored run; it must be used for performance claims.

## Validation and method

Windows Clippy with warnings denied, 13 allocator/section unit tests, six allocator tests with large pages disabled, and 56 PE integration tests passed. A new isolated child-process test forces backoff with live allocations and checks resizing, zeroing, cross-thread recycling and sparse-address collision protection. Native execution and live-debugger probes passed for SQLite, ripgrep, Godot, Clang and LLD. Linux Clippy, nine allocator/section unit tests, 55 PE integration tests, formatting and diff checks passed. The harness tests had already passed for the preceding harness change.

Each application ran eight measured rounds plus one warmup per linker. Four arms were compared: Bald, ordinary RAD 0.9.28-alpha, RAD with large pages, and LLVM LLD 22.1.8. The schedule balances position and predecessor. All 108 outputs passed native functional and source/typed-value/stack debugger checks. Full PDB generation, GC/ICF, pinned inputs and tool versions were retained. The timer covers the entire linker process; builds, hashing and validation are outside it.

All arms wrote fresh outputs to D:, matching the preceding a090674d run. Earlier historical reports used C: and are not controlled before/after code comparisons. No extra native profiling or OS diagnostics ran during this scored comparison. All scored outputs remain on Windows. Completed temporary diagnostic/test binaries were rehashed and reclaimed afterward; their source overlays, logs, metadata, artifact identities and every timing remain. No scored output was removed, and no workload binaries were exported.

The comparison started at `2026-09-06T21:13:09.219192+00:00` and finished at `2026-09-06T21:30:35.820268+00:00`. An independent post-run audit rehashed all **270 artifacts**, totaling **95,208,203,768 bytes**, and verified 18,396 runtime-support paths backed by 511 distinct files. All matched recorded identities.

Native run: `D:\bald-workloads\comparisons\consistency-backoff-37c50bb4`.

```powershell
uv run --python 3.13 scripts/bench-windows-apps.py --only blender clang lld --rounds 8 --output D:\bald-workloads\comparisons\<fresh-run>
```

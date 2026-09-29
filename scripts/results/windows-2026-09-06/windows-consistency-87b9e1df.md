# Windows consistency and application wins — 9e9b739f

Candidate `9e9b739f8230be9985d2062dd6d8783f30188f06` on `codex/windows-perf`.

Bald leads ordinary RAD on both median and arithmetic mean for all three applications. All paired 95% intervals favor Bald. Blender and Clang still have occasional slower individual links.

## Scored results

| Application | Linker | Median | Mean | Maximum | Paired linker/Bald ratio | 95% interval |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Blender | Bald | 2.258375 s | 2.355246 s | 2.982556 s | 1.0000 | — |
| Blender | RAD | 2.449753 s | 2.451022 s | 2.486070 s | 1.0823 | [1.0126, 1.1202] |
| Blender | RAD, large pages | 4.251508 s | 3.949021 s | 5.037527 s | 1.5932 | [1.1842, 2.1423] |
| Blender | LLD | 3.388463 s | 3.388919 s | 3.476771 s | 1.4937 | [1.3640, 1.5666] |
| Clang | Bald | 1.315372 s | 1.366047 s | 1.728720 s | 1.0000 | — |
| Clang | RAD | 1.462453 s | 1.472723 s | 1.508943 s | 1.1083 | [1.0750, 1.1478] |
| Clang | RAD, large pages | 3.024281 s | 2.867453 s | 4.036633 s | 2.1856 | [1.1523, 2.9498] |
| Clang | LLD | 2.156804 s | 2.160706 s | 2.201760 s | 1.6360 | [1.6009, 1.6787] |
| LLD application | Bald | 0.796314 s | 0.799039 s | 0.814397 s | 1.0000 | — |
| LLD application | RAD | 0.860450 s | 0.863798 s | 0.877303 s | 1.0841 | [1.0711, 1.0956] |
| LLD application | RAD, large pages | 1.876814 s | 1.728397 s | 2.359684 s | 2.3202 | [1.1422, 2.8760] |
| LLD application | LLD | 1.304595 s | 1.305173 s | 1.324945 s | 1.6318 | [1.6191, 1.6469] |

Ratios above 1 favor Bald. [Blender and Clang metadata](windows-consistency-9e9b739f-blender-clang-summary.json) and [LLD metadata](windows-consistency-9e9b739f-lld-summary.json) retain every warmup and measured sample, standard deviations, tool/input hashes and audited artifact identities. No slow samples were dropped.

- Blender: median 7.81% below ordinary RAD; arithmetic mean 3.91% below RAD. Bald range: 2.168759–2.982556 s.
- Clang: median 10.06% below ordinary RAD; arithmetic mean 7.24% below RAD. Bald range: 1.275455–1.728720 s.
- LLD application: median 7.45% below ordinary RAD; arithmetic mean 7.50% below RAD. Bald range: 0.792700–0.814397 s.

These are within-run comparisons on the pinned Windows configurations. They are not a guarantee that every individual link beats RAD.

## Consistency investigation and changes

The [a090674d run](windows-consistency-a090674d.md) established Clang and LLD median wins after optimizing identical-code folding, but Blender still lost on mean time. Blender had 3.83–4.12 s samples, and Clang had 2.28–2.55 s samples, at the same schedule position.

Retained-output instrumentation localized the stall to successful large-page allocations: a 4.557 s Blender link accumulated 23.74 s of allocation latency across workers, while PDB writing stayed near 240 ms. The exact internal Windows kernel mechanism was not established. Serializing large-page requests worsened the affected link to 11.424 s; smaller nonpaged pages also stalled. Both experiments were discarded.

The [7ce642f0 single-call cutoff](windows-consistency-7ce642f0.md) reduced Blender variability and won on both median and mean, but it regressed Clang and LLD. Their otherwise fast links can contain isolated multi-millisecond allocation calls. That scored regression and every artifact remain retained.

The final allocator uses a shared cumulative budget: it sums large-page allocation time across workers and backs off when that cost exceeds 64 ms plus 0.15 ms per acquired MiB. Successfully acquired memory remains valid; later requests use ordinary pages. This tolerates isolated delayed calls without repeatedly paying for sustained expensive allocations. The existing missing-privilege and resource-failure fallbacks remain. Timing preserves Windows address-collision errors, and the sparse arena still checks ownership before recycling.

The final instrumented diagnostic had normal Clang links of 1.276–1.296 s and a stressed link of 1.629 s with backoff active. Blender had normal links of 2.170–2.241 s and a stressed link of 2.796 s. [All six retained diagnostic experiments](windows-consistency-retained-diagnostics.json) are reported separately from scored timings. The backoff is a heuristic, not a hard latency bound: requests already in flight complete, and ordinary-page faults and release still cost time.

The ICF optimization schedules whole equivalence classes only when a referenced class changes, using reverse dependencies. Exact comparisons and earliest-input representatives are preserved. Native and Linux tests cover collisions, cycles, delayed propagation and equivalence with full refinement. Large pages also cover independent buffers from 2 MiB, matching the magazine cutoff. Benchmark reports now include means, ranges, standard deviations and the inherited allocator/worker environment.

## Method, validation and retention

Each application ran eight measured rounds plus one warmup per linker, with position and predecessor balanced. Arms were Bald, RAD 0.9.28-alpha, RAD with large pages, and LLVM LLD 22.1.8. Both scored runs rebuilt clean commit 9e9b739f. `BALD_LARGE_PAGES` and `RAYON_NUM_THREADS` were unset in both runs, retaining automatic allocation and worker policies. All 108 outputs passed native execution and source/typed-value/stack debugger checks. Full PDB generation, GC/ICF and pinned input/tool identities were retained. The timer covers the complete linker process; building, hashing and validation are outside it.

Blender and Clang wrote to D:. LLD wrote to C: because preserving all prior scored artifacts left insufficient space for another combined run on one volume. Every arm within an application used the same volume. Historical cross-volume changes must not be attributed solely to code.

After reclaiming completed temporary diagnostic/test binaries, each final run re-read and independently rehashed all 510 retained a090674d artifacts (179,837,712,312 bytes) before its warmups to restore retained-file cache pressure. [Conditioning metadata](windows-consistency-9e9b739f-cache-conditioning.json) and the [exact helper](windows-consistency-cache-conditioning.py) record that step. No file was changed by conditioning. No extra native profiling or OS diagnostics ran during scored samples, and no security settings were changed.

Windows Clippy with warnings denied, 13 allocator/section unit tests, six allocator tests with large pages disabled, 56 PE integration tests and 18 harness tests passed. The isolated backoff test checks live allocations across the switch to ordinary pages, resizing, zeroing, cross-thread recycling and foreign mappings. Native application/debugger probes also passed for SQLite, ripgrep, Godot, Clang and LLD. Linux Clippy, nine allocator/section unit tests, 55 PE integration tests, 18 harness tests, formatting and diff checks passed.

All scored artifacts from every candidate remain on Windows, including the regressing 7ce642f0 run. Completed temporary diagnostic/test binaries were independently rehashed and reclaimed after validation; their source overlays, logs, metadata, hashes and every timing remain. Reproducible development-build cache was also reclaimed. No workload binaries were exported.

- Blender and Clang: `2026-09-06T21:51:48.594868+00:00` to `2026-09-06T22:05:46.742423+00:00`. Independent post-run audit matched all 198 artifacts (75,132,584,952 bytes) and 18,396 runtime-support paths. Output volume: D:.
- LLD: `2026-09-06T22:08:26.253162+00:00` to `2026-09-06T22:12:22.503230+00:00`. Independent post-run audit matched all 72 artifacts (20,075,622,912 bytes) and 0 runtime-support paths. Output volume: C:.

Native run directories:

- `D:\bald-workloads\comparisons\consistency-budget-9e9b739f`
- `C:\Users\Administrator\bald-results\consistency-budget-lld-9e9b739f`

```powershell
uv run --python 3.13 scripts/bench-windows-apps.py --only blender clang --rounds 8 --output D:\bald-workloads\comparisons\<fresh-run>
uv run --python 3.13 scripts/bench-windows-apps.py --only lld --rounds 8 --output C:\Users\Administrator\bald-results\<fresh-run>
```

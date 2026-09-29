# Final Windows full-link comparisons — cef4e5e8

Bald source commit `cef4e5e8b4be6cfc286b53a8f00c980dd754ab31` on `codex/windows-perf`.
All seven available public workloads were measured again against RAD 0.9.28-alpha
(ordinary and large pages) and LLVM LLD 22.1.8. This is one final run of the same
immutable Bald release binary across the complete suite.

Bald leads the faster RAD configuration on both median and arithmetic mean for
all seven workloads, winning all 56 corresponding measured pairs. Every paired
95% interval favors Bald on this host.

## Full-link results

Times are complete linker-process wall time in seconds. The RAD column selects
the faster RAD configuration by median for each workload. Time saved is
`1 - Bald median / RAD median`; speedup is `RAD median / Bald median`.

| Program | Bald median (s) | Fastest RAD median (s) | RAD setting | Time saved | Speedup |
| --- | ---: | ---: | --- | ---: | ---: |
| SQLite 3.50.4 | 0.031952 | 0.058583 | Ordinary | 45.46% | 1.83× |
| ripgrep 15.1.0 | 0.097006 | 0.132481 | Ordinary | 26.78% | 1.37× |
| Godot 4.4.1 | 1.015775 | 1.313240 | Large pages | 22.65% | 1.29× |
| Clang 22.1.8 | 1.165472 | 1.438423 | Large pages | 18.98% | 1.23× |
| LLD 22.1.8 | 0.710061 | 0.875967 | Large pages | 18.94% | 1.23× |
| Blender 4.5.3 | 1.992270 | 2.388716 | Large pages | 16.60% | 1.20× |
| Chromium | 16.023484 | 28.294699 | Large pages | 43.37% | 1.77× |

| Program | Bald mean (s) | Fastest RAD mean (s) | Bald range (s) | RAD range (s) | Bald pair wins |
| --- | ---: | ---: | --- | --- | ---: |
| SQLite 3.50.4 | 0.032083 | 0.058701 | 0.031656–0.033055 | 0.058302–0.059305 | 8/8 |
| ripgrep 15.1.0 | 0.095980 | 0.132842 | 0.091763–0.100292 | 0.130623–0.136528 | 8/8 |
| Godot 4.4.1 | 1.016108 | 1.312533 | 1.010071–1.023843 | 1.295758–1.321142 | 8/8 |
| Clang 22.1.8 | 1.167315 | 1.438736 | 1.156805–1.183994 | 1.430939–1.453259 | 8/8 |
| LLD 22.1.8 | 0.709129 | 0.875052 | 0.700525–0.720293 | 0.868043–0.878080 | 8/8 |
| Blender 4.5.3 | 1.985668 | 2.389186 | 1.953064–2.007526 | 2.376001–2.403462 | 8/8 |
| Chromium | 16.098243 | 28.266721 | 15.884101–16.494618 | 28.120454–28.493434 | 8/8 |

No measured samples were removed. Individual slow links remain in these ranges,
means and the [compact data](final-full-link-summary.json).

## Method and limits

“Cold” here means a fresh **full link**, with no previous output or incremental
link state. `BALD_CACHE=0` disables Bald's persistent reuse. Filesystem caches are
**warm/as-is**, with one excluded warmup per linker; caches were not flushed and
the machine was not rebooted between samples. These results do not establish
first-link-after-boot or cold-disk performance. The measured commands retain full
PDB generation and the captured GC/ICF configuration, with no LTO or incremental
linking. Statistics and profiling are disabled.

Each workload has eight measured rounds per linker, using the established
position-and-predecessor-balanced eight-round order. Fresh outputs use the same
D: volume for every arm. Every successful output receives fresh native runtime
and source/typed-variable/stack debugger checks, then independent SHA-256
verification before temporary artifact reclamation. Hashing, validation, idle
settling, reclamation and input preparation are outside the timed interval;
process startup, linking, PDB generation, output writes and process exit are
inside it. This reclaim-after-validation policy differs from historical runs
that retained every output, so historical differences cannot be attributed
solely to linker optimizations.

The final metadata audit checked **252 sample records** (28 warmups
and 224 measured links), matching runtime/debugger proofs
to every artifact identity. The runner independently rehashed all
**594 generated artifacts**, covering 397,616,851,616 bytes,
before reclaiming them. Input contents, native sources, tool binaries and
validation scripts were checked. The four existing benchmark/iteration test
suites also passed locally (54 tests). The 677-file native source inventory matches
the retained build and clean committed checkout; the previously verified release
binary was reused without rebuilding it. Its SHA-256 is
`9967de27c0d2fd3bbc94a1604230bb21f29f9b9cd4ed326953874058492e5c3f`.

Host: AMD Ryzen 9 7950X, 16 physical cores / 32 logical processors, native Windows
Server 2025. The recorded power plan and exact tool/input identities are in the
compact data and private evidence. No worker-count or large-page override was
applied to Bald. Native large-page allocation was verified before the comparison.

RAD's Chromium command removes unsupported `/OPT:NOLLDTAILMERGE` and translates
the captured timestamp/environment behavior to RAD equivalents. RAD 0.9.28-alpha
omits requested CFG tables and CET metadata; Bald retains them. Full PDBs are
requested from every linker, but PDB representations are not byte-equivalent.
The probes establish the tested runtime and debugging behavior, not exhaustive
application correctness. Only the available public captures are covered; this
suite does not include private UE5/Fortnite inputs.

## Variability and all four linkers

Paired median competitor/Bald ratios and bootstrap 95% intervals for the RAD
configuration selected above follow. Ratios above 1 favor Bald. Intervals use
whole-round pairs and describe this short run on one host; they are not a
cross-machine guarantee. Both RAD configurations and all raw measured values
remain in the compact JSON, including the unselected configuration.

| Program | Paired RAD/Bald ratio | 95% interval |
| --- | ---: | --- |
| SQLite 3.50.4 | 1.8261 | [1.8002, 1.8606] |
| ripgrep 15.1.0 | 1.3747 | [1.3376, 1.4356] |
| Godot 4.4.1 | 1.2926 | [1.2828, 1.3001] |
| Clang 22.1.8 | 1.2348 | [1.2296, 1.2369] |
| LLD 22.1.8 | 1.2339 | [1.2163, 1.2493] |
| Blender 4.5.3 | 1.1987 | [1.1949, 1.2122] |
| Chromium | 1.7561 | [1.7533, 1.7707] |

| Program | Bald median (s) | RAD median (s) | RAD large pages median (s) | LLD median (s) |
| --- | ---: | ---: | ---: | ---: |
| SQLite 3.50.4 | 0.031952 | 0.058583 | 0.100698 | 0.069648 |
| ripgrep 15.1.0 | 0.097006 | 0.132481 | 0.168845 | 0.185058 |
| Godot 4.4.1 | 1.015775 | 1.345294 | 1.313240 | 2.405019 |
| Clang 22.1.8 | 1.165472 | 1.485592 | 1.438423 | 2.201095 |
| LLD 22.1.8 | 0.710061 | 0.884834 | 0.875967 | 1.315441 |
| Blender 4.5.3 | 1.992270 | 2.406791 | 2.388716 | 3.395590 |
| Chromium | 16.023484 | 30.052419 | 28.294699 | 23.912589 |

## Evidence and reproduction

Run started `2026-09-08T22:00:55.137936+00:00` and finished `2026-09-08T23:09:39.248776+00:00`.
The [exact run helper](final-full-link-run.py) composes the existing application
and Chromium link/probe functions, adds source-verified immutable-tool reuse,
and uses audited reclamation to stay within the server's available space.
The original comparison report SHA-256 is `e99c5008feca43ea8414a4a956d7c4772f968ba7f554c76d2e458f2ee4c8e169`.

All detailed reports, response files, link/debugger/runtime logs, source/build
inventories, harness files and measured Bald/RAD tools were downloaded to the
current machine before server retirement. They are kept under the Git-ignored
`.tmp/windows-final-2026-09-09/`, including
`final-full-link-cef4e5e8-evidence.zip` (11,373,478 bytes;
SHA-256 `7b4a8c059dd67eb7fc236e9f0f888d3fe8582d363913c79ac2082919ee81fdde`). Captured workload object/archive binaries and generated
EXE/PDBs are not included. Source pins and preparation recipes remain in the
repository's [Windows performance runbook](../../windows-perf.md).
Only this report, compact aggregate/sample data, and the small run helper are
published; raw evidence and linker binaries are not pushed to GitHub.

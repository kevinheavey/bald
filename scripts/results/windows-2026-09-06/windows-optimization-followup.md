# Windows optimisation follow-up

The [full-suite verification](windows-full-suite-75b41bdb.md) confirms median and mean wins over RAD on all seven public workloads using the cumulative large-page cost backoff implementation. This follow-up tested two further changes. Neither is promoted: the buffer pool did not pass the initial performance screen, and ICF pruning showed only a 0.38% median improvement in its paired Blender trial. The intended 15–20% mean margin on the smaller wins has not been reached.

## Isolated prototypes

- [Buffer reuse patch](windows-buffer-pool-prototype.patch): cache up to 128 MiB of freed 2–64 MiB virtual reservations across workers, round allocations to 2 MiB classes, zero recycled storage when requested, and resize within a class without allocating. Native allocator tests passed with large pages enabled and disabled, and native Clippy passed. The source and native tool remain retained separately from the scored baseline.
- [ICF pruning patch](windows-icf-pruning-prototype.patch), commit `14bab2c9`: perform the initial exact section partition before resolving targets; keep singleton identities for incoming references, but omit their outgoing graph. Release lookup tables before refinement. Seven section tests, 67 Linux PE integration tests and 68 native Windows PE integration tests passed, as did native Clippy. The implementation is reverted after the trial; the new singleton/relocation correctness test is retained. All four ICF integration tests also pass against the restored implementation on both Linux and Windows. The final Windows checkout also passes all 19 Chromium retention/recovery tests; the [final native log](windows-optim-final-native-checks.log) records both checks.

These are isolated changes to baseline `75b41bdb`, not a combined candidate. Native source paths are `C:\src\bald-perf-pool` and `C:\src\bald-perf-icf`. Their release tools are retained under `C:\Users\Administrator\bald-results\buffer-pool-build` and `icf-pruned-build` respectively. Exact source/tool hashes are in the diagnostic reports. [Pool checks](windows-optim-pool-native-checks.log) and [ICF checks](windows-optim-icf-native-checks.log) retain the native output.

## Initial screen

[Raw report](windows-optim-icf-pool-screen.json), [exact helper](windows-optim-screen-icf-pool.py), [phase log](windows-optim-screen.log). Each application ran one warmup in baseline/pool/ICF order, followed by one reverse-order sample. Full PDB generation and native execution/debug checks remained enabled. These are diagnostic samples, not scored competitive results.

| Application | Baseline seconds | Pool seconds | ICF seconds |
| --- | ---: | ---: | ---: |
| Blender | 2.451273 | 2.510167 | 2.599078 |
| Clang | 1.535730 | 1.498302 | 1.529523 |

All 12 outputs passed native validation; all 36 primary artifacts were independently rehashed after the screen (13,764,192,588 bytes). Both prototypes produced identical `.text` bytes to the baseline. The pool's small Clang improvement accompanied a Blender regression; one sample per arm, plus substantial warmup drift, is insufficient to promote it.

PDB hashes initially differed. [Logical-stream analysis](windows-optim-icf-pool-pdb-comparison.json), using the [retained helper](windows-optim-compare-screen-pdb.py), found exactly two differing 32-bit fields: `.rdata` size in the DBI section map and in the COFF section-header stream. The size differences were exactly the output PDB path-length differences (four bytes for `pool`, five for `icf`). All other logical stream bytes and page layouts were identical. The embedded CodeView path changes `.rdata` size; this was not missing debug information.

## Paired ICF trial

[Raw report](windows-optim-icf-paired-blender.json), [exact helper](windows-optim-windows-optimization-diagnostic.py), [phase log](windows-optim-icf-paired-blender.log).

One warmup pair preceded four AB/BA pairs. Each member of two measured pairs followed RAD then LLD; each member of the other two followed RAD with large pages. This includes the predecessor conditions observed before earlier stalls. Baseline/candidate output paths were padded to equal lengths. All links used fresh retained outputs; native probes, hashing and idle checks were outside the complete linker-process timer. Profiling was enabled equally for both Bald versions, so this remains an optimisation diagnostic rather than a new RAD score.

| Blender | Median | Mean | Minimum | Maximum |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 2.218592 | 2.374516 | 2.163418 | 2.897462 |
| ICF prototype | 2.210143 | 2.280109 | 2.127930 | 2.572218 |

Every measured pair, in seconds:

| Pair | Baseline | ICF |
| --- | ---: | ---: |
| 1 | 2.256940 | 2.214109 |
| 2 | 2.180243 | 2.206177 |
| 3 | 2.897462 | 2.572218 |
| 4 | 2.163418 | 2.127930 |

The mean improves 3.98%, but most of that difference comes from one slower pair. The median improves only 0.38%, one pair regresses, and both versions still stall. This does not establish the desired repeatable improvement, so the production implementation is restored to the already scored baseline. This is a conservative promotion decision, not proof that pruning can never help.

All 24 links, including the conditioning linkers, passed native execution/debug checks. All 86 primary artifacts were independently rehashed after the complete trial (28,332,896,888 bytes). Every baseline and candidate PDB has the identical SHA-256 `ec1c09e5cb6708b7220343a0a0b0fe6b8fb7109718c9ee209bbc1ee708ea3c74` with the equal-length output paths.

## Retention and next target

The temporary screen and paired diagnostic outputs were each independently rehashed again before reclaiming their explicitly listed primary output files. Original reports, every timing, validation records, hashes, response files, phase logs, runtime support and prototype source/tools remain. No scored comparison output was deleted. The [screen reclamation audit](windows-optim-screen-reclamation.json), [paired reclamation audit](windows-optim-icf-paired-blender-reclamation.json) and [exact helper](windows-optim-reclaim-optimization-diagnostic.py) record the scope and every removed temporary path. D: ended with 51,846,889,472 free bytes.

The [phase summary](windows-optim-archive-phase-summary.json) identifies eight archive-extraction passes per measured Blender link, totaling 320–409 ms. Default-library discovery currently restarts reachability after each newly discovered library. Reducing this repeated work is the next concrete optimisation target. Any change must preserve lazy-member order, weak/alternate-name fallback rules, entry-point inference and ordered `/DEFAULTLIB`/`/NODEFAULTLIB` behavior; indiscriminately loading all libraries at once would change semantics. These profiles identify cost, not a measured speedup from a yet-unimplemented change.

Only source, logs and JSON metadata were transferred from Windows. Workload binaries, objects, PDBs and SDK artifacts stayed on the server.

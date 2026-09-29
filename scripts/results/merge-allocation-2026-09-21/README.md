# Distinct-string merge-table sizing experiments

**Qualified memory optimization: all 16 article cells remain clear wins over
Mold in the fixed 48-pair qualification.** Blender debug peak RSS falls by
492 MiB (3.30%). Eight fixed 36-pair incumbent comparisons show no clear
latency change in either direction. This is not a demonstrated speedup over
current Bald. Earlier rejected variants and their failed results remain below.

Base: main `bd067ae1895f1d76e831ac5d8c7fc804fbf712c8`.

Bald's large, duplicate-heavy merge route previously reserved tables using
30% of input fragment occurrences. This badly overestimated distinct strings
on the article's debug workloads. An instrumented diagnostic (`census.py`,
`census.patch`, `census.json`) found 1,214,728 occupied slots out of 16,783,360
on Godot (7.2%), and 3,416,091 out of 34,619,392 on Blender debug (9.9%).
The release workloads do not take this route.

The initial candidate borrows Mold's distinct-count sizing technique, using a
512-register HyperLogLog sketch per output name and content shard. It reads
already-computed fragment hashes; it does not reread string contents. Fx
hashes are avalanched before estimation because raw Fx hashes, particularly
conditioned on shard bits, need not satisfy the estimator's distribution
assumptions. A synthetic integer-stream test caught that issue before any
candidate measurements. Small-cardinality correction handles empty and tiny
groups. A 10% estimate margin and 1.5x bucket reservation leave room below the
existing two-thirds occupancy growth limit. Estimates never decide identity:
full byte comparisons, alignment checks and on-demand growth remain intact.
The ordinary hashbrown route retains its previous sizing policy.

The initial candidate’s instrumented census retains exactly the same distinct entries:
Godot uses 2,427,520 slots (85.5% fewer); Blender debug uses 8,864,256 (74.4%
fewer). These are transient table reservations, not total process RSS.

## Isolated experiments

All screens use 24 balanced pairs, full links, warm inputs, cache off, reused
ext4 output, and matching fork-enabled modes. The harness checks identical
output bytes. Each experiment has its own control; ratios must not be pooled.

| Experiment | Godot control/candidate [95% CI] | Blender debug control/candidate [95% CI] |
|---|---:|---:|
| Anonymous mapped allocation + huge-page advice, original sizing | 0.8798 [0.8669, 0.8922] | 0.8479 [0.8276, 0.8702] |
| Distinct-count sizing, original 2x reservation | 1.0225 [1.0082, 1.0375] | 1.0158 [0.9942, 1.0532] |
| Add mapped allocation to distinct-count sizing | 1.0046 [0.9909, 1.0120] | 0.9994 [0.9724, 1.0181] |
| Reduce distinct-count reservation from 2x to 1.5x | 1.0127 [0.9944, 1.0327] | 1.0227 [0.9858, 1.0495] |

Mapped allocation is rejected: it regresses the original tables and provides
no demonstrated benefit after resizing them. Its patch and allocation module
are retained as evidence, not production code. Denser reservation was provisionally included in the initial candidate
for memory reduction; it was subsequently rejected with that candidate.
The initial PGO qualification compares the complete candidate to both
incumbent Bald and frozen Rust Mold, rather than multiplying screen ratios.

Inspiration: frozen Rust Mold revision
`0e9fa3df085572d61ba452a64118838856c201ba`,
`src/util/hyperloglog.rs`, `src/chunks/merged.rs`, and
`src/util/concurrent_map.rs`. The implementation retains Bald's existing
shard ownership, deterministic output order and collision checks.

## Validation and qualification

The initial fixed run is complete. `qualification-plan.json` fixes 36 rounds per
cell, all 16 cells, and three arms before the run. Every six-round block
balances all arm positions and pairwise order. No optional extension or
omission of cells is planned. Comparisons use matching fork/no-fork modes
and the existing caller-latency boundary, with descendants drained outside
the timer before another sample.

The fresh profile retains 37,561 structurally unchanged function records and
five fresh records. The original instruction control and +1.50% limit are
unchanged. The four table/estimator tests and 126 ELF integration tests pass,
as do Clippy, formatting and the 405-crate size guard.

- Candidate: `083b81e2af62999309dfff3936620275fe6049504848dd72fad18c206b3530ab`.
- Source key: `ee152c1d8cfebfcf2ed9c625fdb335cd018c0528333768eb2d6765e131997de8`.
- Uncompressed profile: `d111aea5483d2e6dd5c5ad4778bc4f7cbf287a7b227aafbde87bf427acc002af`.


## Initial PGO result and follow-up diagnostics

`matrix.json` contains the complete fixed three-arm, 36-round matrix.
All 16 Mold comparisons are wins. Against incumbent Bald there are two wins
(Blender debug reused, both modes), two losses (Blender release and Godot
reused/fork), and twelve inconclusive comparisons. The original acceptance
condition is therefore **not met**. Do not describe this as a qualified
no-regression optimization.

The initial candidate passes 126 integration tests, all 144 captured output
validations, all 135 non-LTO byte comparisons, 14 export audits and four
runtime smokes. All four article outputs match incumbent Bald byte for byte.
Its independent original instruction gate passes at approximately +1.48%
on the worst row. Separate four-pair memory diagnostics show median peak
RSS reductions of 173.55 MiB (2.21%) on Godot and 520.04 MiB (3.45%) on
Blender debug. Those memory results belong to the initial candidate only.

`shared-output.py` provides a stricter diagnostic for Bald-to-Bald comparisons
whose outputs are byte-identical. Both arms use the same allocated inode,
matching fork mode, cache disabled, the same timing boundary, and drained
teardown descendants. It verifies output identity, size and inode throughout.
This cannot be used for rivals whose output layouts differ. The original
separate-inode results remain recorded; these are independent experiments,
not added samples or replacements for the failed matrix.

The two 64-pair diagnostics were fixed in `diagnostic-plan.json` before the
follow-up. Blender release is inconclusive: incumbent/candidate
0.9965 [0.9843, 1.0387]. Godot still loses: 0.9869 [0.9664, 0.9955].
Shared output changes the observed magnitude; it does not establish the
cause of the original difference or excuse the remaining regression.

A profile-only experiment refreshes seven table-related records because
changed occupancy can change probe frequencies without changing a function's
control-flow hash. It passes the original instruction gate but provides no
measured benefit over the initial candidate in 32 shared-inode Godot pairs:
0.9898 [0.9745, 1.0152]. Thus stale retained counters were a hypothesis,
not an established cause. `refresh-merge-profile.py`, its audit and archived
profiles preserve this experiment.

A whole-section parallel estimation pass with the original 2x reservation
is inconclusive on Godot in 32 shared-inode plain-build pairs:
0.9787 [0.9604, 1.0019]. Blender debug improves:
1.0266 [1.0009, 1.0561]. `global-candidate.patch` preserves this version.

A fused sampled sketch, gathered during the existing bucketing pass rather
than a second hash-array traversal, is inconclusive on both workloads in
32 shared-inode plain-build pairs: Godot 0.9937 [0.9724, 1.0170]; Blender debug
1.0073 [0.9856, 1.0225]. A subsequent compact-metadata variant passes eleven
unit tests but its fresh PGO build fails the original W1 instruction gate
at +2.34%. It is rejected. Its source, tests, profile and gate log are retained.

## Selective sizing candidate

The narrower sizing-only PGO version restores the original 2x reservation.
In 64 shared-inode fork-enabled pairs it improves Blender debug by
1.5772 [1.5157, 1.6556], but gives no clear gain on Godot
(0.9822 [0.9721, 1.0045]) or Blender release (1.0097 [0.9689, 1.0472]).
These are independent experiments, not extra qualification samples.

Instrumented operation counts (`probes-base.json`, `probes-sized.json`)
expose the tradeoff. Godot processes 24,606,988 lookups; sizing raises probes
from 24,791,243 to 25,509,809 while reducing buckets from 16,783,360 to
4,198,272. Blender debug processes 45,961,139 lookups; probes rise from
46,567,914 to 49,064,929 while buckets fall from 34,619,392 to 8,977,920.
Unique-entry counts and output bytes remain identical. These counters are
removed from the candidate and are not wall-time evidence.

The selective candidate enables estimation only above 32 million binary
fragments (32 * 1024 * 1024) on the existing duplicate-heavy long-table route.
Below that threshold it keeps the original reservation. This is an empirical
policy tuned on this host and corpus, not a universal crossover or a held-out
performance claim. It does not inspect workload names. Exact byte comparison,
alignment checks and growth still determine correctness.

`selective-qualification-plan.json` fixes eight shared-inode incumbent
comparisons at 36 pairs each and the full 16-cell Mold matrix at 48 pairs each.
Both fork modes are matched. There are no optional extensions or dropped cells.
Acceptance requires correctness, the unchanged instruction gate, no clear
incumbent regressions in the shared-output checks, and all 16 Mold wins.

Selective candidate provenance:

- Binary: `0de2d15624dd2dfaf1ca542537bbae81b6f3b1c927948806a9dceedaaa564723`.
- Source: `43faea394d02dd43f997002ea09d6693b32922133aa782cd2d662834782e4613`.
- Profile: `754a3b0e4f1ee0a6073302462597c2713a04d9062cadc36ce9777b6538d9ac5a`.

Its independent original instruction gate passes (worst row +1.44%, against
the unchanged +1.50% limit). Nine unit tests, 126 ELF integration tests,
Clippy, formatting and the 405-crate size guard pass. All four article outputs
match incumbent Bald byte for byte. All 144 captured outputs validate; all 135 non-LTO outputs are byte-identical,
14 export audits and four runtime smokes pass. These are correctness replays;
the older corpus's wall times are not remeasured for this executable.

The fixed shared-inode checks are complete. All eight intervals include one:
there are zero clear regressions and zero clear latency improvements.
The earlier 1.5772 Blender speedup does **not** reproduce in this qualification
and must not be attributed to the selective candidate. Reducing table storage
is demonstrated; a latency improvement over incumbent Bald is not.

| Shared reused-output case | Incumbent/candidate [95% CI] |
|---|---:|


| clang-release.no-fork | 1.0015 [0.9700, 1.0512] |
| blender-release.no-fork | 1.0122 [0.9706, 1.0680] |
| godot-debug.no-fork | 0.9944 [0.9768, 1.0058] |
| blender-debug.no-fork | 1.0227 [0.9914, 1.0653] |
| clang-release.fork | 0.9987 [0.9401, 1.0621] |
| blender-release.fork | 1.0048 [0.9490, 1.0361] |
| godot-debug.fork | 0.9977 [0.9867, 1.0214] |
| blender-debug.fork | 1.0013 [0.9900, 1.0185] |

Separate four-pair no-fork memory diagnostics (`selective-memory.json`) show
Blender debug median peak RSS falling from 15,255,828 to 14,752,018 KiB:
492.0 MiB (3.30%) less. Godot changes from 7,708,934 to 7,691,420 KiB;
its table policy is unchanged, so that small difference is not attributed to
table sizing. Memory-run wall times are diagnostic only.

## Selective candidate final competitive result

The full fixed 48-pair matrix passes: `complete` and `all_wins` are true,
and `--require-wins` exits zero. All 16 cells are clear wins over frozen Rust
Mold, with matching fork modes. Values are paired median Mold/Bald ratios
with pointwise paired-bootstrap 95% intervals, not ratios of marginal medians.
These are known, tuned workloads on one host, not unseen holdouts. Ratios
from separate experiments are not multiplied or pooled.

| Case | Mold/candidate [95% CI] |
|---|---:|

| clang-release.ext4.fresh.no-fork | 1.3438 [1.3247, 1.3876] |
| clang-release.ext4.fresh.fork | 1.3703 [1.3372, 1.4563] |
| clang-release.ext4.reuse.no-fork | 1.2102 [1.1926, 1.2506] |
| clang-release.ext4.reuse.fork | 1.2245 [1.1851, 1.2772] |
| blender-release.ext4.fresh.no-fork | 1.1969 [1.1708, 1.2167] |
| blender-release.ext4.fresh.fork | 1.1766 [1.1430, 1.2136] |
| blender-release.ext4.reuse.no-fork | 1.0804 [1.0268, 1.0987] |
| blender-release.ext4.reuse.fork | 1.0890 [1.0649, 1.1059] |
| godot-debug.ext4.fresh.no-fork | 1.3024 [1.2941, 1.3282] |
| godot-debug.ext4.fresh.fork | 1.3818 [1.3706, 1.3939] |
| godot-debug.ext4.reuse.no-fork | 1.0372 [1.0278, 1.0463] |
| godot-debug.ext4.reuse.fork | 1.0549 [1.0441, 1.0646] |
| blender-debug.ext4.fresh.no-fork | 1.3358 [1.3183, 1.3454] |
| blender-debug.ext4.fresh.fork | 1.3570 [1.3408, 1.3749] |
| blender-debug.ext4.reuse.no-fork | 1.1167 [1.0813, 1.1485] |
| blender-debug.ext4.reuse.fork | 1.1712 [1.1363, 1.1868] |

The first dense-table candidate, mapped allocation, profile-only refresh and
fused scan variants are not shipped. The production change contains only the
selective estimator, its unit tests and a source-matched PGO profile. This
campaign evaluates merge-table sizing/allocation; it does not establish that
every beneficial Mold technique has been exhausted.

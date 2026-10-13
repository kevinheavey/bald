# Ordinal instruction diagnosis

Callgrind 3.24.0, Debian package SHA256
`0359e30820ccee7ee5c8d4c951ca276e3978b18f157d71bd77981de05b344907`,
locally extracted under `/workspace/tooling/valgrind`. Native hardware cycles and
instructions counters report unsupported on this host; software task-clock works.

Three fixed rotations, two existing corpus workloads, one worker, one pinned CPU,
no fork, cache disabled. All 18 outputs executed with the expected result.
These instrumentation runs diagnose executed user instructions, not elapsed-time
qualification; no timing conclusions or statistical pooling with prior cohorts.
Frozen original baseline 30bb37cb4, ordinal 246ad4743, compact/hot-order 6fdf77748.
SHA256 receipts are in results.json. Raw profiles, stderr and annotations archived.

| Median instructions | Baseline | Ordinal | Compact |
| --- | ---: | ---: | ---: |
| Dense archive | 20,306,530 | 20,541,806 | 20,462,989 |
| 12,288 custom sections | 50,847,204 | 46,069,086 | 46,057,908 |

Ordinal adds 1.1586% dense-case instructions while saving 9.3970% custom-case
instructions. Compact reduces the dense increase to 0.7705%, not zero.

Two geometry helpers have separate function bodies in the ordinal profile but
are inlined in the baseline packing function: ObjectFile::section_geometry and
Deletions::total. Dense-case self instruction counts in these newly separate
bodies are 72,060 and 14,412 respectively. This does not mean their whole bodies
are newly added work: the baseline executes their inlined logic. Compilation
and call-site changes require a fresh isolated trial to establish their effect.
Other increases include packing and preclassification work. Differences in
inlined function attribution must be combined before interpreting profile deltas.

The trial branch forces these two helpers inline on the original 246ad4743
source, preserving semantics and original toolchain/build settings. It is not a
qualified fix and must not be promoted on instruction counts alone. Neither the
ordinal optimization nor compact prototype is merged into main by this report.

## Grouped dense-case work

First repetition self counts, combining inline attribution:

| Group | Baseline | Ordinal | Compact | Forced inline |
| --- | ---: | ---: | ---: | ---: |
| Preclassification | 1,198,856 | 1,276,871 | 1,230,032 | 1,276,871 |
| Packing plus geometry/deletions | 839,513 | 976,422 | 976,422 | 999,241 |
| Bulk memcpy | 245,665 | 260,077 | 231,286 | 260,100 |

These groups account for 229,336 of the ordinal's 235,516 additional instructions
in the first repetition, about 97%. Compact metadata leaves the packing increase
unchanged. Baseline packing reads geometry/deletions before lookup; the ordinal
wrapper finds the chunk before invoking the geometry helper. The ordering and
inlining changes are concrete next investigation targets, not a demonstrated
exclusive explanation of the native elapsed-time difference. Callgrind runs
under instrumentation; these are not native hardware retired-instruction counts.

## Rejected forced-inlining trial

Source a6374fc9d, original ordinal source plus inline(always) on section_geometry
and Deletions::total. Build 6m43s, same ordinary release flags/toolchain. Actual
release passed 35 existing ELF core tests and 2 ordinal boundary tests; clock
helper passed its 8 tests. Median dense instructions rose another 0.1063% versus
ordinal; custom instructions fell 0.2664%. Inlining alone did not remove the
packing overhead.

Fixed predeclared 48 independent preparations, 4 blocks, 24 rounds, 3 arms,
2 cases, one worker, two CPU affinity. All 27,648 links verified. Zero throttling
in every block and across the entire cohort including preparations. Corrected
clock throughout; no pooling with historical old-clock measurements. Inference
clustered by preparation, four simultaneous contrasts, worst same-source control
bound 1.0194165839. Original ordinal / forced-inline ratios:

| Case | Point ratio | Simultaneous CI | Control-corrected CI |
| --- | ---: | --- | --- |
| Dense archive | 0.9992826 | [0.9857388, 1.0130126] | [0.9669637, 1.0326818] |
| Custom sections | 0.9900714 | [0.9786416, 1.0016346] | [0.9600017, 1.0210830] |

No qualified gain or loss. Predeclared retention gate failed; prototype rejected
and remains isolated. No valid statistical retry, trimming or threshold change.
This is not evidence of equivalence or a solved native slowdown.

Original compact/hot-order and older cargo-install-test frozen pairs were moved
to verified lossless gzip storage to satisfy unchanged disk guards. Exact paths,
SHA256, modes and mtimes are in the cold-storage manifests. Untimed debug Cargo
executables, which did not match any active frozen image, were reclaimed as
regenerable build cache (manifest included). Frozen forced-inline pair remains
available locally in the receipts' paths.

Default target/release pair restored to original baseline 30bb37cb4. It is **not
a current-main build**; restore receipts included. Main receives evidence only,
not the rejected Rust annotations or the ordinal optimization.

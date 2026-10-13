# Geometry-before-lookup packing trial

Isolated production patch 9e916cd25 on original ordinal source 246ad4743.
Restores geometry/deletion validation before ordinary chunk lookup, and records
new chunks before updating their geometry, matching original baseline ordering.
A monomorphized Lookup trait keeps both ordinary name lookup and direct ordinal
lookup on one shared geometry/placement implementation. No dynamic dispatch,
metadata layout change, CPU feature change, compiler flag change, or forced
inlining of section_geometry/Deletions::total.

Benchmark plan committed before timings. Original ordinal / new order, plus an
independent same-original control, 48 ordinary-copy preparations, two cases,
4 blocks and 24 rounds: 27,648 verified links planned. Corrected clock, one worker,
two pinned CPUs, quiet host/no compiler checks, zero block and whole-cohort quota
delta required. Four simultaneous contrasts clustered by preparation; worst
same-source bound corrects source intervals. At least one qualified gain and no
qualified other loss required; broader validation required before promotion.

Instruction profiles are diagnosis under Callgrind, not native latency evidence.
Results and final disposition will be appended after the fixed campaign.

## Completed result: rejected as a speed fix

Actual release build 6m45s. Both frozen images recorded in receipts.json. Median
Callgrind counts from three fresh paired repetitions:

| Case | Original ordinal | Restored order | Instruction reduction |
| --- | ---: | ---: | ---: |
| Dense archive | 20,541,720 | 20,502,210 | 0.19234% |
| Custom sections | 46,068,380 | 45,983,232 | 0.18483% |

This recovers a small part of the original dense instruction increase; neither
ordering nor inlining alone accounts for the whole native elapsed-time signal.
Counts are instrumented Callgrind Ir, not native hardware counters or proof of
latency improvement. Four native execve traces verified that both workloads and
both images execute only the primary bald; there is no dynamic-buddy re-exec.

Fixed 27,648 native links completed and verified. Every block and the whole
campaign (including preparation) have zero throttling delta. Original ordinal /
new-order ratios; four simultaneous clustered contrasts, control bias bound
1.0164756065, with the predeclared practical margin unchanged:

| Case | Point ratio | Simultaneous interval | Control-corrected interval |
| --- | ---: | --- | --- |
| Dense archive | 0.9928387 | [0.9794003, 1.0064615] | [0.9635256, 1.0230436] |
| Custom sections | 0.9880357 | [0.9790571, 0.9970967] | [0.9631880, 1.0135244] |

Point estimates imply 0.72% and 1.21% more elapsed time respectively. Neither
source comparison is a qualified gain or loss after control correction. These
intervals do not establish equivalence. No sample trimming, pooling, relaxed
margin, or retry of the valid cohort. The retention gate failed. Production
patch remains isolated on perf/cloud-ordinals-pack-order, not promoted to main.

## Correctness and operational notes

Actual frozen candidate passed 35 existing ELF core tests, both ordinal boundary
tests, and both classifier unit tests. Clippy passed for the two changed crates;
crate-size and import guards passed; corrected-clock helper's 8 tests passed.
Two initial core failures were missing-executable errors: those tests embed the
old debug executable path at compile time, unlike the runtime override used by
other tests. Temporary debug-path symlinks to the **same frozen candidate** fixed
the fixture. All 35 then passed with no assertion changes. Symlinks removed after
validation to avoid leaving Cargo destinations pointing at frozen executables.
Initial failure log preserved; no benchmark links were taken before this fix.

An additional end-to-end check tested the ordinary lookup past its hash threshold:
120 named outputs with repeated input contributors, alignment and NOBITS followed
by file-backed data. Small and 8,200-extra-section versions exercise serial and
preclassified paths, GC/no-GC, one/four threads. All 16 before/after outputs ran
with expected exit 17 and matched byte-for-byte in each paired cell. Inputs,
input hashes, script, and output hashes included. These are correctness checks,
not additional timing samples.

Rejected forced-inline images moved to lossless gzip storage, with verified SHA,
mode, mtime and exact original/compressed paths in inline-cold-storage.json.
New-order frozen pair remains at receipt paths. Default target/release restored
to original baseline 30bb37cb4: **not a current-main build**. Restore receipts
included. Environment restarted after all measurements and verification finished;
completed data and image hashes survived and were rechecked before archival.

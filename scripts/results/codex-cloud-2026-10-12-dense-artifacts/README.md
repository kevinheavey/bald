# Independent-copy dense archive diagnostic

All 48 independent preparations complete: 27,648 verified links, balanced
preparation/execution and one/two-CPU affinity order, with no active compiler
and zero whole-cohort quota delta including preparation. The original frozen
baseline `30bb37cb4` and ordinal candidate `246ad4743` remain unchanged.
No successful earlier cohort is repeated or pooled with this diagnostic.

Five simultaneous contrasts cluster by preparation. Baseline/candidate ratios:
one CPU 0.982511 [0.971335, 0.993815], two CPUs 0.989965
[0.976442, 1.003676]. The worst same-source bound is 1.016139. Corrected
source intervals are [0.955907, 1.009854] and [0.960933, 1.019875]. Neither
source contrast qualifies a practical loss or gain. The source-affinity
interaction is 0.992470 [0.977847, 1.007311], also inconclusive. No core-setting
advantage or absence of regression is inferred.

A separate 384-link CPU/fault diagnostic completes with zero quota delta.
The ordinal image has approximately 55 more minor faults than baseline and
identical-baseline control images, at both affinity settings. Earlier --stats
logs place most extra faults in resolve and layout. Reaping takes about
22 microseconds and is nearly equal across images. rusage includes untimed
shell setup; profile timing and CPU medians are diagnostic, not qualification.

Compiler metadata reports identical Rust 1.99, GCC 14.2 and LLD 23.1.1
versions. Cached dependency layout probes show old PreFile and Result<PreFile>
are 96 bytes; ordinal versions are 112. For 1,201 entries this grows each of
the two par_collect_ok arrays from 115,296 to 134,512 bytes, crossing the
allocator's 128 KiB to 256 KiB bucket boundary. This motivated the subsequent
compact-header trial; this report does not claim a timing repair.

The exact original Python helper is retained. Its clock included exit-event
cleanup and reaping. A later regression test reproduces this discrepancy and
the helper is corrected separately; historical samples remain unchanged and
are not relabeled as corrected-clock observations.

# Compact header with original hot-array order: not retained

Source `6fdf77748` preserves the compact annotation header while restoring
the original names/link-order/priority arena allocation order. Rare arrays
and the optional annotation header follow hot arrays. Only the original
ordinal source base `246ad4743` and this new source are compared. The actual
ordinary release image passes both ordinal/warning integration fixtures.
The underlying compact-header patch passes 62 relevant integration tests and
three classifier unit tests. No flags, stripping, padding or PGO are added.

All fixed 48 independent preparations complete, producing 27,648 verified
links across dense archives and custom sections, with balanced preparation,
execution and case order. All 384 blocks and the whole cohort have zero
quota delta, including preparation. No active compiler is permitted. No
valid cohort is repeated, trimmed, pooled or selected for speed.

Four simultaneous contrasts cluster by independent preparation. Ratios are
original ordinal / hot-order prototype. Dense archive ratio 1.006668
[0.993827, 1.019675]; custom ratio 0.989653 [0.977762, 1.001688]. Worst
same-source control bound is 1.016112. Corrected source intervals are
[0.978069, 1.036104] and [0.962259, 1.017827]. Dense point elapsed time is
about 0.7% lower; custom point about 1.0% higher. Neither source comparison
qualifies a gain or loss. The predeclared retention gate fails. These are
not promoted as fixes or evidence that all prior wins are preserved.

This dataset uses the corrected Python helper for every arm. Its clock stops
at exit observation, before closing exit-event descriptors and before
reaping/timeout cleanup. The delayed-reaping regression test fails on the
old helper; all eight helper tests pass on the correction, including timeout
and nonzero-exit handling. Earlier cohorts are unchanged and retain their
original clock semantics; no old-clock data is pooled here. The canonical
Rust helper already used the correct boundary.

The original and compact allocation trials establish a memory-footprint
change: PreFile grows 96 to 112 bytes in the ordinal source, crossing the
128 KiB collector bucket at roughly 1,200 inputs. A compact header is 88
bytes and keeps those arrays within the original bucket. A separate resource
profile observes minor faults falling from about 1,112-1,113 to 1,053.
That memory improvement is not treated as a qualified elapsed-time repair.
The added clock reaping cost is only about 22 microseconds and nearly equal
across the compared images, so it does not explain the source slowdown.

The metadata variants remain preserved only on their isolated trial branch.
The rebased ordinal branch restores its original production code, while
retaining the new warning/boundary regression fixtures and clock correction.
No ordinal optimization is merged into main. The report documents the
remaining uncertainty rather than asserting the original slowdown was noise.

The first compact frozen pair is losslessly compressed with decompressed
SHA verification; cold-storage.json records original paths, hashes, modes
and timestamps. The current hot-order pair and original ordinal images stay
raw. Restore compressed images before rerunning earlier receipt checks.
This dataset's inference script independently checks all expected counts,
uniqueness, preparation/execution balance, frozen hashes and quota guards.

The validated baseline release pair is restored byte-for-byte from `30bb37cb4`;
restored-release.json records both hashes. This is not a build of latest main.
Only the clock correction and evidence are merged into main. Performance
prototypes remain on their trial branches. All 82,944 controlled links in
these three cohorts pass verification and zero-quota guards; the two separate
384-link resource profiles are not pooled into qualification.

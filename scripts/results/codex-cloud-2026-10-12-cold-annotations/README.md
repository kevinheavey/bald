# Compact annotation header: first trial not retained

Source `c058246f9` applies the rebased patch `97d5718c9` to the original
ordinal source `246ad4743`, avoiding unrelated main changes. Warning records
and overflow IDs move behind a single optional arena-retained reference.
Ordinary files allocate no annotation header and PreFile fits below its
original 96-byte limit (88 bytes on this host). Existing packing arithmetic,
indices and GC cursor rules are unchanged. The first implementation allocates
rare arrays before the hot names array; a later trial restores original order.

All 27,648 fixed links complete and verify across 48 balanced independent
preparations, with zero block/whole-cohort quota delta. Four simultaneous
contrasts cluster by preparation. Original-ordinal / compact source ratios:
dense archive 1.002888 [0.990244, 1.015693], custom sections 0.990450
[0.980406, 1.000597]. Worst control bound 1.013622 yields corrected intervals
[0.976936, 1.029530] and [0.967230, 1.014227]. Both are inconclusive; the fixed
dense-gain retention condition fails. No timing repair or custom preservation
is claimed, and no source is promoted to main. No valid statistical retry.

A separate 384-link resource profile verifies all outputs with zero quota
delta. Minor faults drop from about 1,112-1,113 in ordinal/control images to
1,053 in the compact image. This removes the observed extra memory touches;
it does not establish an elapsed-time gain. The record includes untimed shell
CPU usage and is not qualification evidence.

The rebased patch passes 62 relevant integration tests and three classifier
unit tests, changed-crate Clippy, format/size/import checks. New fixtures cover
warnings-only, overflow-only and combined annotations, GC holes, the 251-name
boundary, execution and one/four-thread byte identity. The actual release
image passes both ordinal/warning tests. An initial fixture expected a warning
for an intra-file reference; the fixture is corrected to use an external
reference and passes. No assertion is disabled.

A profile staging attempt fills tmpfs before collecting any samples; it is
preserved and restarts from zero after retaining same-filesystem companion
hard links. The benchmark output-space guard also stops before collecting
samples. Older rejected images are losslessly compressed with decompressed
SHA verification before raw removal; counts/thresholds/guards remain intact.
The compact frozen pair is later compressed with verified hashes by the
hot-order trial's cold-storage manifest; restore it before rerunning its
receipt audit. The original ordinal image remains raw.

The old Python clock is used for both arms of this first trial. The delayed
reaping regression test fails on that helper and eight tests pass after the
separate clock correction. Later trials use the corrected clock for all arms;
these observations are preserved with their original boundary.

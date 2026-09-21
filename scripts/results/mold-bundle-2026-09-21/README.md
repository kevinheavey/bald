# Combined relocation-prefetch and XXH3 experiment

Question: can two individually inconclusive changes produce a measurable
combined gain, or were their earlier screens underpowered?

This tests the union of the exact archived patches from
[the separate screens](../mold-followup-2026-09-21/README.md). No additional
runtime optimization is mixed in. `bundle.patch` preserves the combined source;
`plan.json` records its digest, binary identities and the fixed sampling plan.
The current production source is unchanged while the frozen candidate is tested.

## Design

- Plain release control and candidate. The control is byte-identical to the
  earlier screens' plain control; neither arm uses stale PGO counters.
- 64 balanced pairs per cell, all four article workloads, fresh/reused ext4
  output, matching no-fork modes, full links, cache disabled and warm inputs.
- Counts fixed before any sample; no optional extension, dropped cell, pooling
  with prior experiments or multiplication of earlier point estimates.
- Timing ends at original-process exit; descendants are drained before the next
  sample. Builds and other benchmark jobs are not run concurrently.
- XXH3 changes deterministic shard/output order. Each arm must produce stable
  bytes across identical links, matching dynamic exports and passing the
  harness's workload runtime checks. Output inodes are reused within each arm
  for reuse cells; different layouts preclude the shared-inode byte-identical
  Bald comparison used for prefetch alone.

The screen requires a clear gain on at least one debug-workload cell and no
clear loss anywhere. A passing development screen would still need fresh PGO,
the original instruction-count gate, correctness replay and full shipping
qualification with matched fork/no-fork modes. This screen alone cannot claim
shipping performance or wins over Mold.

More samples improve precision but cannot make a nonexistent effect real.
Testing the bundle directly measures its total effect; it does not separately
identify an interaction between the two changes. That would require a new
same-run factorial experiment. The earlier individual runs are not pooled.

## Correctness

The combined build passes nine unit tests (fragment maps and merge scanning)
and one compile-fail doc test before timing. Runtime/output checks are recorded
with the measurements. These are focused checks, not full upstream suites.

## Result

**The bundle fails the fixed screen: one clear win, one clear loss, six
inconclusive comparisons.** It is not promoted to PGO or production. The
larger sample count found a tradeoff, not a uniformly beneficial combination.

Ratios below are paired median control/candidate with pointwise paired-bootstrap
95% intervals; greater than one favors the bundle. These are development
plain-build results, not shipping-PGO performance claims. `summary.json`
contains the concise result; `bundle.json.xz` losslessly archives all samples,
orders, commands, export lists and runtime/output validations. `archives.json`
records compressed and uncompressed SHA-256 hashes.

| Case | Control/candidate [95% CI] | Verdict |
|---|---:|---|

| clang-release.ext4.fresh.tauto | 0.9816 [0.9690, 1.0129] | inconclusive |
| clang-release.ext4.reuse.tauto | 0.9813 [0.9617, 1.0128] | inconclusive |
| blender-release.ext4.fresh.tauto | 0.9951 [0.9855, 1.0132] | inconclusive |
| blender-release.ext4.reuse.tauto | 0.9997 [0.9660, 1.0339] | inconclusive |
| godot-debug.ext4.fresh.tauto | 0.9979 [0.9804, 1.0092] | inconclusive |
| godot-debug.ext4.reuse.tauto | 1.0273 [1.0121, 1.0347] | win |
| blender-debug.ext4.fresh.tauto | 0.9911 [0.9842, 1.0038] | inconclusive |
| blender-debug.ext4.reuse.tauto | 0.9720 [0.9599, 0.9985] | loss |

Godot reused-output improves by a ratio of 1.0273 [1.0121, 1.0347]. Blender
debug reused-output regresses: 0.9720 [0.9599, 0.9985], equivalent to about
2.9% greater candidate latency at the point estimate. The latter upper bound
is close to one, but still fails the declared no-clear-regression rule. No
samples are added to change that verdict.

All eight cells pass deterministic per-arm output, dynamic-export parity and
the harness's workload runtime checks. The experiment supports testing bundles
rather than assuming inconclusive components cannot combine usefully. It does
not show that the prior uncertainty was solely measurement noise, or establish
which component caused either change; those would require a different design.

No runtime source or PGO profile is retained from this candidate. Any future
selective policy or alternative combination would be a new hypothesis requiring
its own predeclared screen and shipping qualification, not a relabelling of this
failed screen.

# Mold follow-up: relocation prefetch and merge hashing

Base is main `491eab2aeac822d743a0986672dfd08626b4e8a8`.
This campaign tests previously untried Mold techniques independently. Both screens are complete. All twelve comparisons are inconclusive; neither
experimental runtime change is selected. Shipping source and PGO are unchanged.

## Current-binary profiles

`profile.py` profiles the exact qualified Bald executable and frozen Rust Mold
`0e9fa3df085572d61ba452a64118838856c201ba`. Both arms link four times with
no-fork, cache disabled, warm inputs and reused ext4 output. Raw perf data is
temporary; self and inclusive text reports, commands, binary hashes and perf
stderr are retained. There are no lost samples. These separate cycle profiles
are diagnostics, not competitive latency samples or proof of critical path.
Inclusive percentages overlap and must not be summed.

Godot Bald's largest identified self costs include kernel spinlocking (16.23%),
long-fragment deduplication (13.89%) and relocation application (10.99%).
Blender debug shows 23.47%, 11.61% and 7.72%, respectively. Mold's corresponding
kernel spinlock share is 33.93% on Godot and 38.92% on Blender debug;
nonallocated relocation application accounts for 17.82% and 15.79%.
Different total cycle counts make these percentages unsuitable as direct
absolute-work comparisons. Summed CPU work is not caller latency.

Godot's whole scan function, which includes fragment hashing and redistribution,
accounts for 5.32% inclusive cycles in Bald. The profile does not isolate the
redistribution portion or establish it as a critical-path bottleneck. Therefore
it does not yet justify replacing shard ownership with a concurrent map.
The deduplication and relocation costs do justify the two bounded screens below.

## Independent screens

`screen-plan.json` fixes sample counts and binaries before timing. Both screens
compare plain release builds with a plain release baseline, never stale PGO
against shipping PGO. They are development screens, not shipping qualification.

- **Relocation prefetch:** after finding a fragment, prefetch metadata seven
  entries ahead, adapting Mold's `fragment_with_file` lookahead to Bald's flat
  map. The existing exact lookup is unchanged. Use 24 balanced pairs on all four
  workloads, reused ext4 output, matching no-fork modes and a shared inode.
  The harness requires byte-identical outputs and stable inode/size throughout.
- **XXH3:** replace fused Fx boundary/hash scanning with memchr plus XXH3,
  using Mold's `xxhash-rust` implementation. Change all fragment hashing paths
  consistently, preserving whole-section hash/equality. This changes shard and
  output order. Use 24 balanced pairs on all four workloads, fresh and reused
  ext4 output, matching no-fork modes. Require deterministic per-arm bytes,
  matching dynamic exports and runtime smokes. These checks are not complete
  upstream application test suites. Cross-binary cache reuse is already rejected
  by Bald's executable-identity check.

The patches retain rejected experiments reproducibly. A favorable screen still
requires source-matched PGO, the unchanged instruction gate, correctness and a
full matched-mode qualification before any production performance claim.

## Results

Ratios are paired median control/candidate with pointwise paired-bootstrap
95% intervals. Every interval includes one. This is evidence of no demonstrated
benefit at this sample size, not proof that the effects are exactly zero.
There are no optional extensions or pooled reruns.

| Candidate / case | Control/candidate [95% CI] |
|---|---:|
| prefetch: prefetch.clang-release.shared.reuse.no-fork | 1.0490 [0.9502, 1.1017] |
| prefetch: prefetch.blender-release.shared.reuse.no-fork | 1.0289 [0.9417, 1.0488] |
| prefetch: prefetch.godot-debug.shared.reuse.no-fork | 1.0058 [0.9935, 1.0291] |
| prefetch: prefetch.blender-debug.shared.reuse.no-fork | 1.0064 [0.9859, 1.0269] |
| xxh3: clang-release.ext4.fresh.tauto | 0.9695 [0.9330, 1.0361] |
| xxh3: clang-release.ext4.reuse.tauto | 1.0043 [0.9389, 1.0365] |
| xxh3: blender-release.ext4.fresh.tauto | 1.0027 [0.9644, 1.0421] |
| xxh3: blender-release.ext4.reuse.tauto | 0.9590 [0.9338, 1.0108] |
| xxh3: godot-debug.ext4.fresh.tauto | 0.9764 [0.9652, 1.0052] |
| xxh3: godot-debug.ext4.reuse.tauto | 1.0033 [0.9802, 1.0180] |
| xxh3: blender-debug.ext4.fresh.tauto | 0.9918 [0.9757, 1.0081] |
| xxh3: blender-debug.ext4.reuse.tauto | 0.9873 [0.9790, 1.0178] |

The prefetch fragment-map suite passes six unit tests and one compile-fail
doc test. The XXH3 scanner suite passes three unit tests, including boundary
and hash consistency checks. All four prefetch outputs are byte-identical to
the baseline. All eight XXH3 cells pass per-arm output determinism, export
parity and the harness's workload runtime checks. Both binaries' identities
and the full raw sample/order records are retained.

No PGO training, full shipping instruction gate or shipping Mold qualification
was run for these rejected candidates. Existing production qualification is
unchanged and must not be relabelled as either experimental binary's result.

## Interpretation and remaining question

Mold's seven-fragment lookahead follows indirect map entries; Bald's nearby
fragment metadata is already contiguous. That is a plausible reason the same
hint does not help here, not an experimentally isolated explanation. Likewise,
Mold's XXH3 plus separate terminator scan does not establish an improvement over
Bald's existing fused boundary/hash pass. The complete link matters more than
the isolated hash algorithm.

The cycle profiles identify deduplication, relocations and kernel page work as
major CPU consumers, but do not establish how much each delays the final
completion. A concurrent-map rewrite would exchange the redistribution pass
for atomic insertion and contention. The current profile does not establish
that this trade is worthwhile. It remains untried rather than declared slower.
The next investigation should measure the critical path through deduplication
and output preparation before another architectural rewrite. These results do
not establish that Bald has exhausted Mold's useful techniques or reached a
performance ceiling.

`xxh3.json.xz` losslessly archives the large per-arm export lists and raw
samples; `archives.json` records compressed and uncompressed hashes. Perf
text reports have trailing whitespace removed; sample values are unchanged.

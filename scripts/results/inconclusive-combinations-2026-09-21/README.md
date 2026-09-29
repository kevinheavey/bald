# Revisit inconclusive optimizations as a factorial experiment

Base: `bdedad25368974b19d95f60245ee1c37fe3d2fbc`. Three factors,
eight plain release binaries, including all singles, pairs and the triple:

- `a`: share immutable scans of repeated regular archive paths during one
  expansion, requiring identical retained mappings. Thin/whole archives retain
  ordinary behavior. Try-lock fallback avoids blocking across nested Rayon work.
- `w`: choose 48 workers on sufficiently large automatic non-GC workloads and
  allow 48 distinct physical cores for placement. Adapt the earlier experiment
  to today's complete-census single-pool route as well as late refinement.
  The single-pool route keeps its existing 32-worker behavior below 48 available
  cores; explicit/environment choices and GC retain their existing routes.
- `p`: eight-fragment lookahead probes the current direct merge table and hints
  stored comparison strings with matching full hash and length. Exact bytes and
  alignment still determine identity. This adapts the historical hashbrown
  candidate; it is not the recently rejected relocation-map prefetch.

`plan.json` fixes the sample count, comparisons, validation and promotion rule
before timing. `apply.py` reconstructs each variant from the pinned base and the
archived original source. It overwrites its enumerated source files: use a clean,
isolated checkout at the recorded base. `build.py` builds arms sequentially with
identical plain release settings and freezes binaries and source patches.

The initial worker route audit caught that changing late expansion alone leaves
Godot on today's early 32-worker complete-census route. No wall-time screen used
that incomplete worker variant. `routes-initial-missed-census.log` records the
failure; the four worker-containing arms were rebuilt after correcting it.

`screen.py` derives from the existing corpus runner and retains input inventory,
resolved input provenance, poisoned reused-output validation, GNU dynamic-export
coverage, runtime smokes, compiler-interference checks, and binary identity checks.
It additionally requires identical output bytes across all arms. All arms use
one output pathname; reused cells require the same inode across arms and rounds.
Every cell uses matching fork settings. Fresh mode unlinks before each link.
Fork timing ends at parent exit and drains descendants outside the timer, using
the same shared runner as production benchmarks.

`analyze.py` reports paired baseline/candidate ratios (above one is better),
pointwise paired-bootstrap 95% intervals, and an equal-cell aggregate. It also
reports same-run incremental bundle comparisons. These are exploratory multiple
comparisons, not multiplicity-adjusted shipping claims. At most one candidate
can advance to a separate fixed-count confirmation, then matching PGO and the
unchanged production qualification gates. Historical samples are never pooled.


## Validation before timing

The combined candidate passes 32 focused unit tests, the existing cyclic thin
archive / whole-archive integration test, and Clippy with warnings denied.
After correcting early worker routing, all 24 policy/topology tests and their
Clippy checks pass again. All 405 first-party crates satisfy the size guard.
`archive-check.py` additionally checks regular and thin repeated archives at
1/8/48 workers: 12 successful links match baseline bytes and return 42; all 12
whole-archive duplicate cases diagnose duplicates. Seven production-shaped
route checks confirm automatic widths and GC/environment/explicit overrides.

The initial rebuild exhausted the dedicated tmpfs build target. Cargo's clean
command removed this worktree's disposable dev-profile artifacts; the release
rebuild then succeeded. No timing samples were taken during builds or cleanup.

`archive-occurrences.json` inventories directly named archive paths in each
response file: Clang has 42 extra occurrences; both Blender workloads have 218;
Godot has none. This identifies opportunities, not observed cache-hit counts.

## Completed factorial screen

All 4,096 timed links completed: 32 balanced rounds, eight arms, sixteen cells.
All cross-arm byte checks, GNU-export coverage, poisoned-output checks, runtime
smokes and final input/binary identity checks pass. No compiler interference
was detected. This is a plain Bald A/B screen, not a new Mold qualification.

Ratios below are baseline/candidate (above one is faster), with pointwise 95%
paired-bootstrap intervals. The aggregate weights each of the sixteen cells
equally; it does not estimate an unseen-workload population.

| Candidate | Equal-cell aggregate [95% CI] | Cell wins / losses / inconclusive |
|---|---:|---:|
| Archive scans | 1.00928 [1.00180, 1.01722] | 0 / 0 / 16 |
| 48-worker/placement policy | 1.00648 [0.99603, 1.01399] | 1 / 1 / 14 |
| Stored-string prefetch | 1.00092 [0.99167, 1.00977] | 0 / 0 / 16 |
| Archive + workers | 1.00930 [0.99985, 1.01702] | 2 / 1 / 13 |
| Archive + prefetch | 0.99913 [0.99168, 1.00851] | 0 / 0 / 16 |
| Workers + prefetch | 1.00116 [0.99055, 1.00979] | 2 / 1 / 13 |
| All three | 1.00876 [0.99997, 1.01571] | 2 / 1 / 13 |

Every worker-containing variant regresses Blender-debug fresh/no-fork. The
worker-only policy improves Godot reuse/no-fork, but the bundle does not remove
that cross-workload trade-off. The original promotion rule selects no candidate.

Archive sharing alone has an aggregate signal of about 0.9% lower latency,
while every individual case is inconclusive. `aggregate-confirmation-plan.json`
explicitly records an additional, post-screen decision to test that aggregate-only
hypothesis independently. The original rule/result is not rewritten. This is
important because selecting a positive estimate from seven correlated candidates
can select noise. The confirmation has 48 fixed two-arm rounds per cell and
uses no pooled samples. Production source was restored while it runs.

All nine direct incremental bundle comparisons have aggregate intervals that
include one. Their point estimates do not establish that an added factor
helps or offsets another. Per-cell analysis inverts the runner's stored
intervals rather than drawing another bootstrap for the same comparison;
aggregate and incremental comparisons use the retained paired raw rounds.

The inherited runner labels the baseline `bald`; its raw `rival_over_bald`
values therefore mean candidate/baseline. `analyze.py` and the tables above
invert those per-cell values to baseline/candidate, consistently making values
above one favorable to the experimental candidate.

## Independent confirmation and final decision

The additional fixed-count confirmation completes all sixteen cells, 48 paired
rounds per cell (1,536 timed links). Validation passes throughout. Its equal-cell
aggregate is **0.999036 [0.991433, 1.005942]**, effectively flat.
There are zero resolved wins, one loss, and fifteen inconclusive comparisons.
Blender release reuse/fork is 0.959569 [0.932198, 0.995871] baseline/candidate:
the candidate takes **4.21% longer [0.41%, 7.27%]**. The aggregate improvement
from the exploratory screen does not reproduce. These runs are not pooled.

**No runtime optimization is retained.** The campaign completes 5,632 timed
links in total. All seven experimental variants, source patches, raw orders,
samples, output hashes and validation records are retained for review. The
source and committed PGO profile are restored, and the source-key check passes.
No experimental PGO training, full captured-corpus replay, new production
instruction gate or new Mold qualification was run for these rejected changes.
Existing shipping qualification must not be attributed to these binaries.

The measurements support a workload/output-state trade-off for the wider
worker/placement policy, not a general win from stacking these optimizations.
A reuse-only worker policy would be a new, untested candidate; this campaign
does not establish a dispatch rule or justify choosing workload names.

## Result storage

`screen.json.xz` and `confirmation.json.xz` losslessly retain the raw JSON.
`archives.json` records both archive and original-data SHA-256 hashes.
`analyze.py` accepts either the archived or uncompressed report. The two
pre-existing oversized gzip reports from the earlier XXH3 and bundle screens
were also losslessly recompressed as XZ: their original data hashes are unchanged,
and each now fits the repository's 10 MiB file limit. No measurements were edited.

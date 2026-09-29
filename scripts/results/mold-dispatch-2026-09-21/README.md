# Input-size dispatch for the prefetch/XXH3 bundle

The prior unconditional bundle improved Godot reused-output and regressed
Blender debug reused-output. This tests whether one general, early workload
feature can retain the former without the latter. The first implementation
fails its fixed screen. The specialized-loop variant also fails its focused
gate; neither is selected for production.

Base worktree: `6c70a726a13046a788c3185c761240904feab3ca`.

## Candidate policy and limits

Use the bundle when the existing full-input census is **at least 2 GiB and
less than 8 GiB**. Unknown estimates and other sizes retain Fx hashing without
relocation prefetch. The census already exists only on the large non-GC ELF
route (at least 64 inputs and the existing initial-estimate guard); this adds
no new file probes. It uses neither workload names nor output-file state.

`census.json` records the already-computed input totals:

| Workload | Input bytes | Selected strategy |
|---|---:|---|
| Clang release | 660,273,912 | baseline |
| Blender release | 1,743,955,222 | baseline |
| Godot debug | 4,733,381,422 | bundle |
| Blender debug | 24,904,959,886 | baseline |

The earlier fragment-count distinction is unsuitable for cheaply choosing a
hash: fragment count is known after scanning/hashing. Input size is available
before that work and is a plausible proxy for workload size, not proof of the
mechanism behind the previous tradeoff. The 2–8 GiB window is **tuned on known
workloads**, not a demonstrated universal crossover or held-out validation.
This screen cannot establish that neighboring or differently shaped links
benefit. A policy is useful only if the implementation's actual measured cost
passes, not merely because it classifies these four examples correctly.

## Implementation and correctness

The link-owned storage carries an immutable strategy selected before parsing.
Speculative archive scans and ordinary scans therefore use the same hash for
equal fragments. Fragment maps retain the same choice for relocation prefetch.
The choice does not change during a link and is independent of output reuse.

The binary identity alone is insufficient to protect warm caches: one binary
can switch strategy when its input set changes. The previously unused cache
header byte 103 records the merge strategy. A mismatch rejects the entire
cache before name-key installation, input reuse or fast relinking. The unit
test verifies rejection in both directions and acceptance of matching tags.
Its source is retained as `cache-strategy-test.rs.txt`; `dispatch.patch`
preserves the tracked candidate changes.

The candidate passes 28 unit tests, the cache strategy integration test and
one compile-fail doc test, plus Clippy, formatting and the 405-crate size guard.
`route-audit.py` checks actual output bytes against the selected frozen control:
all four default routes, Godot with GC (baseline), and Godot with four explicit
workers (bundle). All six pass. Diagnostics and route tests are untimed.

## Fixed development screen

`plan.json` freezes policy, binary/patch hashes and sample counts before timing.
`screen.py` derives from the established large-C++ runner, restricting its loop
to eight no-fork cells; all inventory, binary-identity, GNU-export, runtime,
poisoned-output, determinism and inode checks remain. It runs 60 balanced
three-arm rounds per cell, four workloads, fresh/reused ext4 output, warm
inputs and cache off. All arms receive `--no-fork`. These are matched plain
release builds, not shipping-PGO comparisons. Builds and other benchmark jobs
are kept out of the timing run. Raw paired samples and arm orders are retained.

The dispatch candidate is named `bald` in the runner's report; `base` is the
unchanged plain binary and `bundle` is the unconditional combined candidate.
Ratios are rival/dispatch, with pointwise paired-bootstrap 95% intervals.
No earlier runs are pooled, no cells dropped and no optional extension planned.
The screen requires a clear Godot reused-output win over baseline and no clear
baseline regression anywhere. Bundle comparisons are independently reported.
A passing screen still needs fresh PGO, the original instruction gate and full
shipping qualification; route correctness does not waive those requirements.

## First implementation: rejected

The complete eight-cell screen has one clear baseline regression (Godot reused)
and seven inconclusive comparisons. All runtime, GNU export, output stability,
poisoned-output and provenance checks pass. Ratios below are control/dispatch.

| Case | Baseline/dispatch [95% CI] | Unconditional bundle/dispatch [95% CI] |
|---|---:|---:|
| clang-release.ext4.fresh.no-fork | 1.0226 [0.9789, 1.0504] | 0.9988 [0.9798, 1.0315] |
| clang-release.ext4.reuse.no-fork | 0.9878 [0.9616, 1.0061] | 1.0012 [0.9664, 1.0371] |
| blender-release.ext4.fresh.no-fork | 0.9986 [0.9709, 1.0180] | 1.0081 [0.9912, 1.0293] |
| blender-release.ext4.reuse.no-fork | 0.9954 [0.9637, 1.0303] | 0.9714 [0.9296, 1.0029] |
| godot-debug.ext4.fresh.no-fork | 0.9983 [0.9671, 1.0111] | 1.0093 [0.9971, 1.0150] |
| godot-debug.ext4.reuse.no-fork | 0.9697 [0.9574, 0.9788] | 0.9694 [0.9500, 0.9802] |
| blender-debug.ext4.fresh.no-fork | 1.0055 [0.9898, 1.0118] | 1.0011 [0.9907, 1.0113] |
| blender-debug.ext4.reuse.no-fork | 0.9863 [0.9482, 1.0067] | 0.9890 [0.9719, 1.0128] |

Godot reused-output loses to both controls by about 3.1% at the point estimate.
The policy correctly selects the intended bytes, but that is not enough:
dynamic decisions inside hot code and changed code generation are plausible
costs. This experiment does not isolate which caused the regression.

A descriptive paired comparison between the two frozen controls in this same
run finds baseline/unconditional bundle 0.9975 [0.9918, 1.0038] on Godot reuse.
Thus the earlier unconditional bundle's 1.0273 win does not reproduce here.
`summary.json` retains that comparison for every cell. It is not pooled with
older results and is not used to change the fixed acceptance rule. This
weakens the premise of selecting a size window from the earlier two outcomes;
it does not establish that all previous differences were solely noise.

## Specialized-loop follow-up

`specialized.patch` keeps the same size rule and cache guard. It specializes
scanning once per section and the relocation loop once per job, removing
repeated strategy decisions from those loops. Relocation lookups explicitly
select a prefetching variant; ordinary offset-map callers keep the unprefetched
lookup. All maps in a link inherit the same immutable storage strategy.
The compact-radix test also checks the specialized prefetch lookup across
70,000 offsets. Unit tests, Clippy and the crate-size guard pass.

`specialized-plan.json` is fixed before samples: first run 60 three-arm rounds
on Godot reused/no-fork. Require a clear gain over baseline and no clear loss
against the unconditional bundle. If it fails, stop. Only a pass advances to
the other seven cells at 60 rounds each, followed by PGO qualification if those
also pass. This staged screen avoids spending a whole second matrix on a
candidate that cannot achieve its primary purpose. No optional extensions or
pooling with the first implementation are permitted.

### Specialized result: rejected

The fixed 60-round gate is complete. Baseline/specialized is
**0.9633 [0.9540, 0.9781]**, a clear regression (about 3.8% more latency).
Unconditional bundle/specialized is **0.9499 [0.9427, 0.9617]**, also a clear
regression. The specialized output matches the unconditional bundle byte for
byte and all runtime, export, stability and provenance checks pass. Correct
routing and equivalent output do not establish equivalent performance.

Per the fixed plan, stage two is not run. No additional samples, PGO training
or shipping qualification are performed for either rejected candidate. The
specialized attempt does not demonstrate that per-iteration branch cost was
the cause of the first regression. Both screens use separate output inodes;
no shared-inode causal attribution of these differences is established.

## Outcome

A workload dispatch rule is feasible, and the existing census can choose it
without extra file probes. The tested rule does **not** solve the tradeoff:
both implementations regress on the very case they are intended to improve.
The earlier unconditional Godot benefit also fails to reproduce in the first
same-run control comparison. This is insufficient evidence for shipping an
input-size window or selecting a narrower threshold from these measurements.
The rule and all candidate changes are reverted; production runtime source
and PGO are unchanged by this campaign.

The reports are archived losslessly as `screen.json.gz` and
`specialized-gate.json.gz`; `archives.json` records raw and archive hashes.
The concise summaries remain plain JSON. Samples from different experiments
are not pooled, and this investigation does not prove that no useful dispatch
rule exists for these techniques.

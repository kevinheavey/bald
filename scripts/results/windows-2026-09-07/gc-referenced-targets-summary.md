# Avoid unreferenced PE garbage-collection symbol lookups

The parallel GC target pass now resolves only symbols referenced by sections
selected after COMDAT processing and removal of debug/directive sections.
It memoizes both resolved targets and misses in the target table, avoiding a
separate bitmap and repeated lookups. Root resolution still uses the existing
bindings, and the graph walk consumes the resulting object-qualified targets.

ICF timing now separates definition-table construction, relocation resolution,
and the remaining target setup. A regression with 600 COMDATs verifies repeated
weak references with different absolute fallbacks across object and work-batch
boundaries, including the emitted relocation values.

## Paired native results

Baseline: `7ab68b42`. The final candidate was built once and reused as an
immutable tool. Full source-inventory equality checks tie the confirmation and
repeat to that exact build, including restoration of rejected experiments.
Each application/block had one warmup pair and four AB/BA measured pairs. The
initial Blender/Clang block was confirmed in the six-application block; ripgrep
and LLD were repeated after small slowdowns and write-time outliers appeared.
The table pools every measured sample of this candidate, without trimming.

| Application | Pairs | Baseline median | Candidate median | Baseline mean | Candidate mean | Candidate pair wins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| blender | 8 | 2.136467 s | 2.104623 s | 2.131936 s | 2.108392 s | 6/8 |
| clang | 8 | 1.223945 s | 1.224707 s | 1.222605 s | 1.224714 s | 3/8 |
| godot | 4 | 1.088171 s | 1.082619 s | 1.087489 s | 1.082774 s | 4/4 |
| sqlite | 4 | 0.043809 s | 0.043120 s | 0.043683 s | 0.043179 s | 3/4 |
| ripgrep | 8 | 0.109606 s | 0.110576 s | 0.109966 s | 0.110401 s | 4/8 |
| lld | 8 | 0.766073 s | 0.765657 s | 0.783748 s | 0.792031 s | 5/8 |

Blender improved in both blocks: its pooled mean fell 1.10% (23.54 ms), with
six of eight pair wins. Mean GC phases fell 25.79 ms. A paired bootstrap of
log baseline/candidate ratios gives a geometric ratio of 1.0112 and an
approximate 95% interval of [1.0017, 1.0191] (10,000 draws, seed 617). This
small sample supports a modest gain, not a tail-latency claim.

Godot improved in all four pairs (mean 0.43%, median 0.51%); SQLite's mean fell
1.15%. Clang was effectively flat (mean 0.17% slower, median 0.06% slower).
Ripgrep's pooled mean was 0.40% slower and median 0.88% slower, with mixed
pair outcomes. LLD's median was effectively flat; its mean was 1.06% slower
including outliers. One candidate LLD sample spent 163.763 ms in `pe-write`,
and an earlier baseline sample spent 80.428 ms there. Both are included.
These results do not establish an overall speedup for ripgrep or LLD or solve
Windows write-time variability.

These are Bald-only development diagnostics with as-is OS caches and full
PDB generation, not new RAD scores. No build or heavy audit overlapped measured
links. Every measured baseline/candidate PDB pair was byte-identical (40 pairs).

## Rejected experiments

Skipping already-defined archive queue entries did not establish a whole-link
gain in the initial Blender/Clang screen. A per-batch ICF external-target cache
also failed the paired check: Blender median 2.119596 -> 2.120732 s and mean
2.117773 -> 2.124774 s; Clang median 1.222998 -> 1.218430 s. That cache was
removed; only the useful timing split and regression remain.

The first referenced-symbol GC prototype used a separate bitmap and did not
establish a whole-link gain in its screen. The final implementation avoids that
allocation by memoizing lookup state directly in the target table.
Preallocating NameMap's temporary buckets improved local construction roughly
9–11% on evenly distributed workloads, but adding it to the GC candidate did
not improve the paired native result: Blender median 2.112954 -> 2.117583 s,
Clang median 1.229929 -> 1.228802 s. Bucket preallocation was removed.

## Correctness and private evidence

The final source passes 88 Linux and 90 native Windows PE integration tests,
14 relevant unit tests on each host, Clippy on both hosts, and formatting.
Existing tests compare serial and parallel GC on an 18,000-node cyclic graph,
with duplicate COMDATs and an unreachable component; alias, export, import,
common-symbol and late-directive cases remain covered.

All 100 final-candidate paired-suite outputs passed fresh runtime and debugger
validation. Chromium also passed a fresh runtime/live-debugger check with
pinned input/context verification (one 19.665 s correctness link, not a speed
comparison). Temporary diagnostic artifacts were independently rehashed before
audited reclamation. Scored artifacts are preserved, and compiled workloads
remain on Windows. Raw logs, reports, source snapshots, tools and audits stay
private; this commit contains only code, the regression and this small summary.

Under `D:\bald-workloads\.bald-iteration`, final evidence is in
`runs/20260907-121707-748745` and
`pairs/20260907-121913-338962`, `pairs/20260907-123305-335220`,
`pairs/20260907-124241-622411`. Chromium evidence is at
`D:\bald-workloads\perf-validation\gc-referenced-targets-chromium`.
Rejected paired trials remain at `pairs/20260907-120901-652307` and
`pairs/20260907-122614-305768`; local notes and metadata are in
`/tmp/bald-symbol-experiments` and `/tmp/bald-buckets-probe`.

Tool SHA-256 identities:

- Baseline: `8697fbe5ec58733801ff4eb0644a766ae9c64def787c110bf572cf7f88d3903a`
- Candidate: `eb7c5fc69d963900a3188284c3f89c0ccc16420bfa85ce18e4d4dfce1981b3c2`

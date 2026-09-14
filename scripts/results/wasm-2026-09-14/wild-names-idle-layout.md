# Name tables, worker waits and unchanged code layout

Five Wild rows remain unresolved on optimized source `6f1e2719`: archive-tail
and ripgrep at eight/automatic workers, plus pulldown at eight. Its paired
primary wins 50/54, but the automatic ripgrep result does not override the failed
independent 16-sample confirmation. These ordinary experiments select a new
optimized candidate; they establish no new Wild wins.

All seven trials use frozen ordinary source-6f binary
`/tmp/bald-wasm-frontier-strings-plain.5jmlgh55/frontier-plain`. Each has 50 paired
before/after rows, eight elapsed/instruction samples and two RSS samples. Every
trial passes 185 integration tests (nine skips), 46 GC32, 46 GC64 and 2,694
malformed-input comparisons. Every output identity, runtime preflight, sample
and counter check passes. The instruction guard failure below is retained.

| Trial | Wasm units | Maximum instruction ratio | Decision |
|---|---:|---:|---|
| Reuse interned selected keys; smaller definition slots | 87 | 1.01220051 | Reject: more instructions on target cases |
| Collect native function names by object across workers | 88 | 1.00170245 | Provisional optimized evaluation |
| Direct dispatch for more integer validator operations | 86 | 1.00111544 | Provisional optimized evaluation |
| Four-round idle search for Wasm workers | 86 | 1.00012027 | Select, with wide-pool scope refinement |
| Prune unprovided native names and deduplicate parse frontier | 86 | 1.01001175 | Do not select combined variant |
| Fill unchanged CODE starts directly by object | 87 | 1.00349430 | Select |
| One name shard per worker, lower 4K-provider threshold | 86 | 1.12223923 | Original threshold fails; refine before optimized evaluation |

The smaller slots preserve first-selected spelling identity but increase tail
instructions about 1.1% and ripgrep about 0.3%. Ripgrep8 changes
29.852 → 30.596 ms and tail8 35.320 → 35.882 ms. No source is retained.

Parallel function-name collection lends disjoint output ranges by object and
preserves first aliases, explicit debug overrides, dead-function gaps, imports
and synthetic names. Tail parallel instructions fall roughly 0.3–0.5%, while
elapsed results are inconclusive. The expanded integer dispatch still calls the
same wasmparser validator and passes differential successful/malformed/truncated
operator tests. Ripgrep instructions fall about 0.6% at one/eight workers, but
there is no reliable ordinary elapsed gain.

## Parallel calibration limits small elapsed comparisons

The earlier paired A/A calibration covered one worker. A new eight-worker
calibration uses two byte-identical copies of the ordinary source-6f binary,
then swaps their before/after assignments. Three cases are measured in each
assignment. Median differences reach 5.13%, despite identical code; the largest
case and direction are not consistent across the two assignments. Preserve this
spread when interpreting the small elapsed differences above. These records do
not establish a systematic paired role correction. No correction factor is
applied, and failed Wild confirmations remain unresolved.

## Worker and layout candidates

The four-round idle path uses the existing Rayon latch and condition-variable
protocol in a separately dispatched loop. All 102 Rayon unit tests pass, including
nested-work/wakeup checks with spawned workers and caller participation. The
ordinary trial cuts pulldown8 instructions by 2.49%, ripgrep8 by 1.54%, and
tail8 by 0.53%. Tail8 changes 34.874 → 34.415 ms and automatic changes
35.785 → 34.846 ms. Ripgrep/pulldown elapsed differences remain within the A/A
spread. The combined candidate limits this policy to pools through 32 workers;
wider pools retain the existing 256-round window, and the builder default retains
the prior policy. That refinement requires fresh optimized validation.

Objects with no segment-index operands keep their input body lengths. CODE
layout can fill compact start rows directly, avoiding per-function rewrite
results and representation checks. Adjusted layouts keep the original path.
Tail instructions fall 2.5–2.6% at every width. Tail8 changes
35.331 → 34.346 ms, automatic 34.727 → 33.178 ms, and two workers
47.113 → 46.269 ms. Ripgrep instructions fall about 0.4%.

Native frontier pruning plus early member-ID deduplication increases ripgrep
instructions about 0.6% at one worker and 0.4% at eight. Its elapsed results are
mixed, so the combined variant is not selected. The source patch remains available
for a possible isolated deduplication follow-up.

The fewer-shard trial revisits medium provider tables with fewer allocations
than the previous experiment: eight tables instead of 32 at eight workers, plus
the intervening unique-name shortcut. Tail8 changes 35.401 → 33.305 ms, but the
lower 4K-provider threshold increases archive-sparse8 instructions by 12.22%.
That original binary fails acceptance. The combined candidate requires at least
256 KiB of spelling data for medium tables with 4K–32K providers; large tables
retain their count-based eligibility. This refinement is not claimed to pass
until the fresh optimized matrix establishes it.

Source `21f79294` combines name collection, integer dispatch, worker waits,
unchanged CODE layout and refined name-table scheduling. It passes 89 Wasm and
102 Rayon unit tests. Its fixed-corpus PGO build is pending, followed by full
correctness/publication checks, paired before/after across 56 rows for changes
and the instruction guard, and paired after/Wild across 54 supported rows.
Acceptance fixtures remain held out; no global profile is promoted.

`wild-names-idle-layout-records.tar.gz` contains 23 records / 356 rows: seven
ordinary trials plus two parallel A/A assignments. It includes source patches,
frozen identities, manifests, raw samples, unit/build/correctness logs, the
failed threshold and new source-line attribution from the prior profile. It is
3,358,505 bytes, SHA-256
`07696ea4be037635c3be70d202cc6b8dfaed1248b5cdbdc2427708abfb753dc6`.
Readback verifies integrity and identifies the one guard failure above. Timing
is isolated from builds, correctness, profiling and archive work.

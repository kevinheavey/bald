# Name storage, archive frontiers and validator checks

Three Wild gaps remain on optimized source `21f79294`: ripgrep at eight and
automatic workers, and archive-tail automatic. These five ordinary experiments
do not establish new Wild wins. Source `978634fb` selects two candidates for a
fresh optimized evaluation; that evaluation is pending.

Every trial uses frozen ordinary source-21 baseline
`/tmp/bald-wasm-frontier-layout-plain.0lx1r2kv/layout-plain`, with 50 paired
before/after rows, eight elapsed/instruction samples and two RSS samples.
Each passes 185 integration tests (nine skips), 46 GC32, 46 GC64 and 2,694
malformed-input comparisons. All output identities, runtime preflights,
sample/median checks and counter-running checks pass. Two instruction guard
failures are retained below.

| Trial | Wasm units | Maximum instruction ratio | Decision |
|---|---:|---:|---|
| Compact borrowed name storage, promote for owned names | 89 | 1.06189770 | Reject |
| Deduplicate member frontier before cache lookup and partial ordering | 89 | 1.00157385 | Optimized evaluation |
| Update native unresolved names from reference/definition deltas | 89 | 1.09281608 | Reject |
| Check validator frame completion at end/general operators | 89 | 1.00694138 | Optimized evaluation |
| SIMD validation for long input names | 90 | 1.01297222 | Reject |

Compact names fail the guard on mostly-dead8. Ripgrep8 changes
29.681 → 29.555 ms with effectively unchanged instructions; archive-tail8
changes 33.038 → 33.520 ms and automatic 33.878 → 34.288 ms. No source is retained.

Frontier deduplication rejects repeated member IDs before hash-table lookup,
partitions to the same earliest bounded batch, then sorts that batch in input
order. It preserves extraction and deferred-error order. Ripgrep8 instructions
fall 0.25% and pulldown8 0.36%; elapsed changes 29.598 → 29.680 ms and
12.114 → 12.007 ms. Tail automatic changes 33.789 → 32.960 ms, with other
widths inconclusive. This is distinct from the previously rejected combined
provider-pruning/deduplication trial: unresolved names are not pruned here.

Native unresolved-name deltas fail the pulldown8 guard. Ripgrep instructions
fall about 0.34%, but tail instructions rise 0.7–0.9% at every width, with
mixed elapsed results. The draft's initial compile error is repaired and its
log preserved; the measured binary passes correctness. No source is retained.

The validator no longer asks whether the control stack is empty before every
common operator. Direct non-end operations cannot remove a control frame;
end and the general decoder check completion, then the original decoder handles
any trailing operator to retain its exact diagnostic. Expanded differential
tests include nested control and legacy exception endings, every opcode and
truncations after completed functions. Ripgrep instructions fall 0.87–0.92% at
one/eight workers and pulldown8 0.55%. Ripgrep1 changes 48.457 → 48.260 ms,
but eight changes 30.676 → 31.294 ms. CPU savings justify optimized evaluation;
parallel elapsed improvement is not established.

The SIMD trial pins simdutf8 0.1.5 and replays errors through the standard UTF-8
validator. It passes Unicode/malformed boundary tests but increases tail
instructions 0.43–0.46% at every width. Ripgrep8 saves 0.34% instructions while
changing 30.006 → 30.583 ms; tail automatic changes 32.488 → 34.246 ms.
Neither source nor dependency is retained.

## Instruction variability remains unresolved

The failed pulldown8 instruction series contains after-arm samples from roughly
89 million to 171 million; its before arm stays near 90 million. The compact
names trial also has variable mostly-dead8 samples in both arms. A diagnostic
run records instructions for 16 links per arm on pulldown8. Its 32 profiles do
not reproduce the largest spikes; this does not establish their cause and does
not override either failed guard. Reports and raw local perf files are retained;
only reports are archived. UTF-8 validation contributes roughly 6% of sampled
instructions in representative profiles and motivated the rejected SIMD trial.

Previous parallel A/A calibration showed elapsed differences up to 5.13% for
identical binaries. Small ordinary timing differences remain inconclusive.
No unchanged acceptance reruns erase losses. All acceptance timing is isolated
from builds, correctness, diagnostic profiling and archiving.

The combined source passes 89 unit tests. Its next step is fixed-corpus PGO,
full correctness/publication checks, the 56-row paired instruction guard and
54 supported paired Wild rows. Acceptance fixtures remain held out and no
global training profile is promoted.

`wild-names-frontier-validation-records.tar.gz` contains 15 benchmark records
and 250 rows, all five source patches, frozen baseline/candidate identities,
manifests, raw samples, correctness/build logs and diagnostic reports. Readback
verifies integrity and identifies exactly the two guard failures above.
It is 1,714,457 bytes, SHA-256
`1b1e0fea67d5b634ea594bf2de86c513b1e87b384721f2d7947356807ad78dd3`.

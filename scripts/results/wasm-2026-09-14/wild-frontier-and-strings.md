# Archive frontier and string lookup experiments

The preceding optimized source `a48ac8dc` remains at **49/54 comparable Wild wins**
and 56/56 LLD wins. Its five remaining losses are archive-tail and ripgrep at eight
and automatic workers, plus pulldown at eight. These ordinary experiments select
the next candidate; no additional Wild wins are claimed here.

All trials compare against the frozen ordinary source-a48 binary
`/tmp/bald-wasm-archive-output-plain.5gt7f6xf/archive-plain`, SHA-256
`151772eba4d771ff9e9617ece39a253ba30990fc950c4f08e57df75db5af1748`.
Each uses the unchanged runner, 50 rows, eight elapsed/instruction samples and two
RSS samples. All output hashes, runtime preflights, sample/counter checks and the
3% instruction guard pass. Every trial passes 185 integration tests (nine skips),
46 GC32, 46 GC64 and 2,694 malformed-input comparisons.

| Trial | Wasm units | Maximum instruction ratio | Decision |
|---|---:|---:|---|
| Skip empty shared/stub tables in extraction | 85 | 1.00079679 | Select for reduced work; parallel latency mostly flat |
| Skip compaction of already-unique provider names | 86 | 1.00471668 | Select; faster parallel archive-tail |
| Use native mergeable-string flags as negative lookup hints | 85 | 1.00249989 | Select; faster ripgrep/pulldown with fewer instructions |
| Use foldhash 0.2.0 for Wasm provider names | 85 | 1.00207332 | Reject: no consistent elapsed gain |
| Dispatch merged segment prefixes by their leading bytes | 86 | 1.00717754 | Reject: no consistent parallel gain or material instruction reduction |

Empty-table handling preserves nonempty shared-library and stub behavior. It
reduces ripgrep instructions about 0.7%, pulldown about 1%, and archive-dense about
1.6%. Ripgrep1 improves 50.362 → 49.679 ms, but ripgrep8 is nearly flat at
30.120 → 30.049 ms. Archive-tail automatic regresses 34.296 → 35.571 ms in this
isolated trial; the combined optimized run must assess elapsed tradeoffs.

The unique-name path observes that every canonical ID still equals its original
input position, so it can retain the existing values/table IDs and skip both
compaction and the final parallel remapping join. Alias cases keep the complete
existing path. Archive-tail changes 36.895 → 36.246 ms (eight),
37.359 → 36.434 (automatic), and 48.163 → 47.839 (two), with about 0.6% fewer
instructions on those paths. Serial and medium-name paths are unchanged in policy.

Native string pools only admit data segments with the existing string flag.
Unflagged data can therefore skip pool lookup during layout, symbol addressing,
relocation and output segment collection. Custom metadata retains its original
lookup path. Ripgrep8 improves 31.564 → 30.640 ms and pulldown8 improves
12.763 → 11.817 ms, with roughly 1–1.4% fewer instructions on Rust/large rows.
Archive-dense8 regresses 10.842 → 11.112 ms despite fewer instructions; this is
another reason to recheck the full optimized matrix rather than extrapolate wins.

The foldhash trial uses the public fixed-state API/version used by the pinned Wild
source, retains full-name equality checks and preserves first-occurrence IDs.
It passes correctness but ripgrep8 changes 30.408 → 30.955 ms and archive-dense8
10.684 → 11.349 ms. The dependency/hash change is not selected. The segment-prefix
rewrite similarly has no consistent parallel benefit and is not selected.

`wild-frontier-and-strings-records.tar.gz` contains 15 records / 250 rows, source
patches, binary hashes, raw samples, manifests, unit/build/correctness logs,
audits and decisions. It is 1,511,522 bytes, SHA-256
`fa0cc0da0ad0c2be39be585129dd1a81844eee1d6bd9d8644241c86fef38d57d`.
Readback verifies all records with no guard failures. Timing is isolated from
builds, correctness and archive work; there are no excluded rows in this archive.

Combined source `6f1e2719` selects the first three changes and passes 86 Wasm unit
tests. Its fresh fixed-corpus PGO build and full 56-row comparison against source
a48's optimized `42d5b658d4bf3239f06e231cba44c917f0128bba85608496509fe3dc1f0c48db`
are pending at this checkpoint. Acceptance inputs remain held out and no global
PGO profile is promoted.

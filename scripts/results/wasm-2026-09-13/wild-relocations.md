# Closing the Wild gaps: relocation storage and code emission

This follows [the first optimization round](wild-gap-optimizations.md). It is
another measured improvement, **not comprehensive leadership**. In the
19-case native-wasm32 screen at one/eight workers, Wild still has lower medians
on 19 of 38 rows. Bald has lower medians than LLD22 on all 38. Including the
seven-case two/default-worker follow-up, Wild is lower on 28 of 52 rows and
LLD22 on none. These counts describe medians, not statistically resolved wins.

The [next parser/scheduling round](wild-routing.md) expands the archive corpus
and refreshes the optimized comparison; its larger cases expose further gaps.

## Implementation

Production commit `4b9c7158` contains:

- Store relocation symbol/type indices as their encoded `u32`, including for
  memory64. On this 64-bit host the record shrinks from 32 to 24 bytes. Host
  indexing widens explicitly; offsets remain `usize` and addends remain `i64`.
- Copy and patch ordinary uncompressed function bodies directly into their
  planned CODE output ranges. Large bodies reuse the existing worker pool,
  with at most four consecutive output spans per worker. There is no second
  executor or per-function staging/result-buffer collection.
- Freeze the existing serial symbol-resolution cache into read-only entries
  before emission. Workers need no locks or atomic updates per relocation;
  unvisited entries still use the unchanged resolution policy.
- Keep compressed output and growing data/element-index rewrites on their
  existing encoding paths. Preserve function-order errors, full validation,
  and atomic output publication.

Wild's pinned source (`bfc64fd6da2812351e9b4047613cb2dbadcfa936`) uses compact
relocation fields and disjoint output slices in `libwild/src/wasm_writer.rs`.
The architecture informed this change; no Wild source was copied.

## Attribution before profile refresh

The ordinary-release builds use the same ThinLTO settings, without Rust PGO.
Eight-worker medians, milliseconds:

| Workload | Before | Compact records only | Compact + direct writer |
| --- | ---: | ---: | ---: |
| Dense | 25.010 | 24.553 | 24.146 |
| Mostly dead | 20.508 | 20.248 | 20.018 |
| Many small | 15.737 | 15.720 | 15.371 |
| Debug-stripped | 27.257 | 26.844 | 25.743 |
| Dense archive | 22.310 | 21.953 | 21.259 |
| ripgrep | 91.769 | 87.567 | 86.388 |
| Tiny | 1.124 | 1.120 | 1.132 |

The separate two-arm compact-only screen independently measures ripgrep at
90.162→85.684ms. In the three-arm attribution screen its peak RSS falls from
128,116 to 117,944KiB with both changes. All 14 rows preserve output hashes;
the largest instruction-count increase is 0.14%.

## Refreshed optimized build

The existing native/LTO training corpus and the previous round's additional
native Wasm training families were rerun against the new instrumented source.
Training inputs remain separate from acceptance fixtures, although workload
families overlap. Training timings are not acceptance evidence. The unchanged
LLVM backend is producer-matched; the repository-wide installed PGO profile
has not been promoted by this experiment.

Selected eight-worker medians, milliseconds:

| Workload | Previous optimized Bald | New optimized Bald | Wild dev | LLD22 |
| --- | ---: | ---: | ---: | ---: |
| Dense | 21.887 | 21.383 | 11.388 | 31.936 |
| Mostly dead | 19.116 | 18.970 | 11.006 | 51.432 |
| Debug-stripped | 23.571 | 23.007 | 10.345 | 38.185 |
| ripgrep | 77.152 | 71.213 | 24.566 | 98.685 |
| 16MiB data | 21.602 | 21.827 | 20.272 | 24.410 |
| Tiny | 1.079 | 1.132 | 2.246 | 5.339 |

Every row passes runtime/section checks and preserves Bald's output hash.
The largest instruction-count increase across the 38 rows is 0.24%.
Do not interpret close medians as resolved wins. Cross-arm CPU-state carryover
was observed in the previous round, even with the performance governor; a
separate Bald-only confirmation is retained with these records.

The 16-sample Bald-only confirmation does not reproduce the screen's apparent
single-worker regressions: dense 21.482→21.192ms, many-small 13.517→13.347ms,
zlib 4.293→4.217ms, pulldown-cmark 16.942→16.280ms, sparse archive
4.291→4.293ms, dense archive 15.806→15.653ms, and tiny 1.050→1.048ms.
Across its 16 rows, the largest higher median is zlib at eight workers,
5.988→6.033ms (0.8%). These small differences remain unresolved.

The two/default-worker follow-up measures ripgrep at 78.825→74.096ms and
76.947→72.599ms, respectively. A targeted Bald-only confirmation also clears
the remaining higher TLS/dense-archive medians: TLS is 1.654→1.634ms at two
workers and 1.649→1.631ms at default; dense archive is 17.090→16.687ms and
17.914→17.817ms.

## Subsequent definition-table simplification

Commit `4a078fa2` keeps the input symbol names' existing borrowed/owned
representation in the definition table and uses one entry probe for selection.
Owned synthesized/renamed names remain independent; LTO's owned-name interface
still receives owned strings. This removes copies and repeated hashes, not
symbol-selection checks.

Its separate ordinary-release screen compares against the direct-writer build,
without mixing in PGO changes. Eight-worker mostly-dead drops
20.459→18.642ms with 8.18% fewer instructions; dense drops 24.085→23.733ms
with 2.68% fewer instructions. The other code-heavy rows have lower medians,
but ripgrep's 85.961→84.668ms is a much smaller effect. Tiny is effectively
unchanged at 1.115→1.116ms. All 14 output hashes match. The new ownership unit
test passes alongside the existing tests; the 179-test integration run passes
with the same nine dependency skips. **This change is not included in the
optimized table above** and still needs a refreshed optimized comparison.

A further experiment replaced per-function relocation hash tables in the
typed/runtime-segment checker with lazy ordered-slice lookups. It passed
correctness tests but did not materially reduce instructions on this native
Wasm corpus. The production patch was reverted; its patch, logs and measurements
are retained as rejected evidence. The new unordered-type-relocation regression
is kept independently.

## Correctness and reproducibility

- 45 Rust unit tests and four ragged-table tests pass. Coverage includes
  full-width relocation indices/addends, canonical body-length headers,
  disjoint output ranges, ordered failures, and frozen-cache behavior.
- The optimized binary completes 179 LLVM18 differential integration tests,
  with nine dependency-based skips. The new parallel regression covers large
  relocated function bodies at 1/2/8 workers in wasm32 and wasm64, including
  retained relocations and compressed output.
- The bounded malformed-input campaign completes 2,694 cases with zero
  failures, checking structured rejection oracles and output preservation;
  arbitrary mutations are not assumed to be invalid. LLD outcomes are recorded
  independently, not treated as the correctness oracle.
- Timings use CPUs24–31, warm inputs, fresh outputs, two initial warmups,
  eight alternating samples per metric and two RSS samples. The governor was
  temporarily `performance` on those eight CPUs and restored to `schedutil`.
  No compilation, test or profiling work overlapped timing.

Scratch root: `/tmp/bald-wasm-relocations.4zUcjl`.
Raw measurements, manifests, symbol-only profiles, training identity/profile,
test logs and the rejected patch are in
[`wild-relocation-records.tar.gz`](wild-relocation-records.tar.gz)
(91 entries, SHA256
`f139850b496844c8265c12298f26600a90ae60926d2cebd9af3443e9a9141d45`).
The additional roots are `/tmp/bald-wasm-definitions.2ZsnSJ` and
`/tmp/bald-wasm-reloc-lookup.I1v0df`. Raw sampled stack captures are not included.
The independent `audit.jq` recomputes medians and checks sample/counter coverage,
runtime status, identical Bald outputs and the 3% instruction guard. All
included timing reports pass; passing the guard does not turn a rejected
experiment or a close median into a performance win.

Acceptance inputs are the previously archived
[`wild-inputs.tar.gz`](https://github.com/kevinheavey/bald/blob/fc16800948cddf8e9fa167b141d95cf937d56dd5/scripts/results/wasm-2026-09-13/wild-inputs.tar.gz). Restore records/inputs into a fresh
directory and remap the manifest's absolute paths before replaying with
`scripts/bench-wasm-linkers.py`; never overwrite an existing result directory.
The `optimized-manifest.json` arms identify the exact before/after binaries and
retain the section/runtime contracts. Ordinary screens use eight samples;
targeted confirmations use 16. No 128-sample campaign was run.

Optimized source: `4b9c7158`, source key
`c12cdc171660cb1a65d40e124b456b581a8fdef220dafdf8b93db1caeb7a8ced`.
Binary SHA256:
`796079e98a7c07dc061f98a86ae312f22c55e476ee4662749f447f8aeead75f5`.
Retained profile SHA256:
`68b28cc6b4ab5bfbab330ea662078a7e3cc4801d1fb58027e918ec4343b6d73a`.
The previous optimized binary is the exact `e2be9332…` artifact documented in
the first round, not a rebuild silently substituted for it.

The remaining large gaps are code-heavy linking, selected archive work,
validation and large-data output. No fastest-linker claim follows from these
results.

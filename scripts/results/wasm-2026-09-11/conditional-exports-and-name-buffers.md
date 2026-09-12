# Conditional archive exports and bounded name buffers (2026-09-13)

This increment fixes a correctness gap before accepting further performance
claims. `--export-if-defined=name` must select a lazy archive definition when
one exists. Previously Bald exported only definitions selected for another
reason. SDK LLD 22 and the LLVM 23 snapshot both select the lazy member; the
SDK's `lld/wasm/Driver.cpp` calls `handleUndefined` for both kinds of exports.

The fix uses the existing archive index to seed optional extraction roots.
These are not required exports: an absent symbol remains absent, and an absent
stub name does not activate its dependencies. Full recomputation after LTO
retirement retains the optional roots. Existing definitions, wrapping, archive
member order, visibility and final validation still use the existing paths.

## Audit

Seventeen captured application links were replayed before/after and with the
SDK reference: eleven native/partial-final cases and six warm ThinLTO cases.
All corrected outputs execute successfully, and all requested export names
match the reference. Comparing filenames consistently is important because the
output basename is embedded in the name section.

Native Emscripten zlib32/zlib64, warm zlib64 and warm SQLite32 gain the missing
`fflush` export. JSON native/warm outputs change bytes but retain their export
sets and sizes. Lua, WASI, partial-final, Rust and C++ fixtures in this audit
retain exact previous bytes. Earlier performance reports used weaker runtime
oracles and are annotated rather than silently rewritten.

## Allocation changes

Name rendering reuses one demangler scratch string per serial map or parallel
chunk. Workers encode 64-entry chunks, collected in original order, directly
into the final name subsection; no per-name owned strings or intermediate full
subsection copy are needed. The existing name thresholds and worker pool remain
unchanged. Failed demangling falls back to the original spelling, including
when rendering has already written a partial prefix.

Stub dependencies and shared-library definitions now use the project's
existing hash map. These two tables are lookup-only: archive/library iteration
still determines resolution winners. No unordered output iteration is added.

The isolated eight-pair plain-release screen before the correctness fix showed
44.725 vs 45.133 ms for C++, 54.495 vs 57.077 ms for JSON32 and 54.415 vs 55.609 ms
for JSON64 with the combined allocation changes. These are development signals,
not the corrected head-to-head result. The scratch-only variant with an extra
subsection copy was flat/slower and was not retained.

## Validation and provenance

Corrected warm ThinLTO screen: eight paired samples per metric, two warmups/RSS
observations, four workers on CPUs 24–31. Inputs and cache bytes/mtimes are
checked; fresh plain/PGO outputs are byte-identical, and requested exports match
SDK22, SDK22 with rpmalloc and LLVM23. Medians include process startup/reaping,
not compiler, postprocessing or runtime work.

| Case | Bald PGO ms | SDK22 ms | SDK22 + rpmalloc ms | LLVM23 snapshot ms |
| --- | ---: | ---: | ---: | ---: |
| C++ iostream | 44.528 | 51.309 | 45.556 | 159.153 |
| Lua64 | 34.264 | 35.828 | 35.059 | 157.801 |
| zlib64 | 19.453 | 25.983 | 24.824 | 140.860 |
| JSON32 | 55.168 | 54.887 | 53.326 | 168.964 |
| JSON64 | 54.203 | 65.046 | 53.560 | 173.468 |
| SQLite32 | 35.595 | 37.974 | 37.522 | 159.037 |

JSON32 and JSON64 still lose to the tuned SDK. Small leads on C++/Lua are not
evidence of a universal win. SDK22's untuned JSON64 observation was unusually
slow; the tuned reference remains the relevant harder comparison. There is no
claim of comprehensive leadership from this screen.

All eleven corrected native/partial-final cases beat both SDK and LLVM23 in
the separate six-pair, two-worker screen. Bald medians in milliseconds: JSON32
26.003, JSON64 26.293, Lua32 12.970, Lua64 13.383, zlib32 8.656, zlib64 9.002,
WASI Lua 11.094, WASI zlib 5.746, partial-final Lua 4.927, partial-final zlib64
2.594 and Rust pulldown-cmark 18.677. Raw samples and all reference medians are
in the accompanying records. Fresh LTO timings from earlier reports are not
silently promoted to this corrected binary.

- 36 Wasm unit tests and strict clippy pass.
- 174 integration tests pass, with nine optional skips.
- The new conditional-export differential test covers wasm32/64 native, full
  LTO and ThinLTO; reversed archive order, independently lazy weak definitions,
  absent stub dependencies, wrapping, direct-definition precedence and real
  unresolved-reference failures preserving a previous output.
- Stub dependency closure tests retain archive/import order and Bald's
  existing last-definition-wins policy for repeated stub entries.
- The optimized package passes relocation, 52 isolated links without host LLVM,
  60 seeded runtime checks and 24 duplicate-definition negative controls.

Fresh Rust profile training uses the existing native corpus, Emscripten Lua/zlib
and separate regex inputs, retaining 29,748 unchanged records and 17,534 fresh
records. C++ iostream, JSON and SQLite comparison sources are excluded from this
training; runtime-library overlap remains. The repository-wide PGO profile is
not replaced. LLVM uses the existing pristine optimized SDK backend, not the
experimental GUID patch or warm-cache-only LLVM profile.

Source/toolchain key:
`e2b0cfbf6f6e9f7db0adf83975a08fd85ec16e318c292e74e65c03d20b764307`.
Retained Rust profile SHA256:
`404a0a71e01a36a53146603cae6fa43a51ec345fe2af28b5f83634da9b4091e1`.

Immutable optimized package:
`/tmp/bald-wasm-hostlto.CvvsHG/conditional-pgo-package`.
Fresh profile/build root: `/tmp/bald-wasm-rust-conditional.LaBURD`.
Sample records, export audits, commands, runtime results and build/profile
identities accompany this report in `conditional-exports-records.tar.gz`.

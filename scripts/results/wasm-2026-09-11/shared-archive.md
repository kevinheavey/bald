# Shared WebAssembly archive discovery

Baseline: `ec4a6845`, package `target/dist/bald-wasm-emscripten-perf`.
Updated package: `target/dist/bald-wasm-shared-archive`.

## Reuse boundary

`bald-archive-extract::SymbolState` now owns incremental definition and reference
presence for both the existing reference-order extractor used by Mach-O and
Wasm's archive discovery. It retains references even when satisfied so wrapping
can transform names before definition filtering. Hashers and bulk insertion
behavior remain unchanged for existing callers.

`bald-archive-extract::MemberOrder` owns the ordered provider index and persistent
member selections formerly implemented inside Wasm. It selects one member per
step, independently of root iteration order, and retains alternative providers
when a selected member's advertised definition is discarded. Symbol presence
can be cleared after LTO retirement without clearing selected members.

Wasm supplies live symbol information after COMDAT filtering, transforms roots
for wrapping and stub libraries, runs LTO when discovery reaches closure, and
performs its full final symbol/signature resolution. Those policies remain in
the Wasm driver. Its local provider map and per-member selected flags are removed.

This does not route Wasm through ELF data structures. ELF's specialized sharded
resolver and PE's dense-ID extraction path remain intact. The existing
reference-order API also remains intact; forcing Wasm into that order could
change which weak definition wins.

## Validation method

The shared extractor's existing generic/dense order comparisons continue to run.
New tests compare member-order selection with full archive scans across 64
generated graphs and both root orders, including cycles and discarded claims.
A restart test checks alternative providers and earlier members becoming eligible
while previously selected members stay selected.

Performance uses the same Emscripten compiler and LLVM 22 backend as the baseline,
with both linkers explicitly receiving `--threads=2`. Each C++/exception fixture
has seven alternating instruction samples and seven separately timed samples,
warm inputs, fresh outputs, and Node verification for both bald and LLD.
Builds and correctness tests finish before these sequential measurements.

## Results

| Fixture | Before ms | After ms | Before instructions | After instructions |
| --- | ---: | ---: | ---: | ---: |
| cpp | 51.13 | 52.30 | 297,477,865 | 297,270,991 |
| exceptions | 67.31 | 53.26 | 439,067,059 | 438,505,988 |

Instruction counts differ by under 0.2%, preserving the earlier archive
optimization. These samples do not establish another algorithmic speedup.
Bald output sizes are unchanged and both bald/LLD programs pass runtime checks.

Raw samples: [before](shared-archive-before.json), [after](shared-archive-after.json).

Validation completed:

- 27 Rust unit tests across the shared extractor, Wasm, Mach-O input loader, and PE driver.
- All 146 Wasm linker regression tests.
- Three targeted tests through unified bald: COMDAT archives, archive encounter
  order, and full/ThinLTO lazy archives.
- All 33 SDK fixtures (11 each in native/full/ThinLTO), plus both native signature
  recovery checks.
- Clippy for the shared extractor, Wasm, and Mach-O loader; formatting and
  whitespace checks.

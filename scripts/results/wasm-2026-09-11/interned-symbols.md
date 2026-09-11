# Interned WebAssembly archive symbols

Baseline: `7b5dd240`, package `target/dist/bald-wasm-shared-archive`.
Updated package: `target/dist/bald-wasm-interned-symbols`.

Wasm now uses the collision-safe `bald-name-table` interning engine for archive
symbol spellings as well as function signatures. A Wasm adapter keeps validated
UTF-8 names available for diagnostics and assigns dense `usize` IDs.

Provider lookup, native definition/reference presence, required-symbol sets,
wrapping, and LTO required-symbol calculation carry IDs. Native symbol presence
uses `bald-archive-extract::IdState`, also used by the PE dense extraction path.
References are recorded before definition filtering, preserving wrapping rules.
Retiring generated LTO objects clears dense presence and the reference list;
interned IDs and selected archive members remain stable.

This targets repeated archive-discovery work. Final full symbol resolution,
signature-variant handling, and emission still use their existing representations.
LLVM session setup and ELF string-merging consolidation remain separate work.

The new shared state test checks definition/reference interaction, duplicate
references, late IDs, reset/repopulation, and ID overflow. Existing shared name
table tests verify collision-safe equality and growth.

Benchmarks compare native C++ and exceptions with seven alternating instruction
samples and seven separately timed samples per linker. Both bald and LLD receive
`--threads=2`. Builds and correctness checks finish before the sequential
before/after benchmarks. Both tools use identical SDK arguments and inputs within
each run; output files are removed before samples, inputs are warm, and final
programs are checked in Node.

## Results

| Fixture | Before ms | After ms | Before instructions | After instructions | Instructions saved |
| --- | ---: | ---: | ---: | ---: | ---: |
| cpp | 50.95 | 50.32 | 297,398,940 | 264,910,589 | 10.9% |
| exceptions | 53.47 | 49.58 | 438,775,857 | 402,789,541 | 8.2% |

C++ wall time is effectively unchanged despite the lower instruction count.
The exception fixture is faster in this sample set. These are small SDK
fixtures; the results do not establish a general workload speedup.
Output sizes are unchanged. LTO correctness was tested, but LTO performance
was not measured in this change.

Raw samples: [before](interned-symbols-before.json), [after](interned-symbols-after.json).

Validation: 28 unit tests (shared archive state, shared name table, PE driver,
and Wasm), all 146 Wasm linker regressions, four targeted tests through unified
bald (COMDAT archives, archive order, full/ThinLTO lazy archives, and wrapping),
all 33 native/full/ThinLTO SDK cases, both native signature-recovery cases,
clippy, formatting, and whitespace checks pass.

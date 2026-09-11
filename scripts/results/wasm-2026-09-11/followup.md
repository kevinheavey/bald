# Wasm acceptance and performance follow-up — 2026-09-11

The five follow-up areas now have implementation and local Linux evidence.
Native macOS and Windows package verification remains pending the first hosted
manual run; neither host has been claimed validated from this Linux machine.

## CI and packaging

`.github/workflows/wasm.yml` has only `workflow_dispatch`. Wasm acceptance was
removed from the automatic main/PR workflow; other existing CI jobs remain.
The manual workflow includes LLVM 18 regressions, a checksum-pinned LLVM 22
runtime matching Emscripten 4.0.14, full/ThinLTO through both entry points,
SQLite, Linux isolation, and native macOS/Windows packaging jobs. SDK installs
are cached by host and build recipe. Workflow syntax passed actionlint 1.7.7.
No workflow was dispatched, and no changes were pushed during this work.

The portable packager handles ELF rpaths, Mach-O relative dependencies and
ad-hoc signing, and Windows colocated LLVM DLLs. It records host identity and
system dependencies. The validated Linux baseline is Ubuntu 24.04 x86_64,
glibc 2.39; this does not promise older host compatibility. The macOS job sets
its deployment target to 14.0. Host dependency parser tests pass on Linux but
are not substitutes for native loader checks.

The pinned SDK recipe was exercised against the existing LLVM 22 build,
including installation of llvm-readobj and cache-hit validation. A redundant
fresh build was stopped before completion; a clean hosted SDK build is pending.

## Applications and retention

SQLite 3.50.4 (checksum-pinned amalgamation) passes native, debug, full-LTO and
ThinLTO checks through bald and the Emscripten linker: 10,000-row transaction,
index, rollback, aggregate and JSON. Raw evidence: [followup-sqlite.json](followup-sqlite.json).
Rust 1.96.0 additionally passes C WASI, Rust WASI and Rust core direct/partial
links, supplementing the existing Rust 1.97.1 coverage.

Local NO_STRIP deliberately retains marked functions, including stripped
output and partial-to-final linking. The minimal regression compares LLD 18
and pinned LLVM 22, both of which drop the local marked function. Unmarked
dead functions still disappear. This resolves the policy question by documenting
and testing the existing behavior, not by removing explicit retention for a
smaller exception benchmark.

## Performance

Three changes: maintain the native unresolved-symbol frontier across archive
extraction, compact the serial resolution cache from 24 to 16 bytes per entry
on 64-bit hosts, and borrow final name strings rather than cloning them.
LTO retirement and wrapping retain full unresolved-set recomputation. The cache
continues to use shared RaggedTable storage; format-specific resolution remains
in the Wasm backend. Partial-link metadata still uses owned names.

Measurements compare the previous verified package (source 53b7188a) against
all three changes, seven samples each, CPUs 0–1, two linker threads, warm inputs
and fresh output. Counters, elapsed time and peak RSS are measured separately,
with no concurrent builds/tests. Every corpus case checks output hashes and
runtime results. Raw data: [followup-performance.json](followup-performance.json).

| Case | Instructions change | Elapsed change | Peak RSS change (KiB) |
|---|---:|---:|---:|
| dense | -2.86% | -2.63% | -764 |
| mostly-dead | -0.16% | -0.75% | -112 |
| many-small | -2.80% | -2.18% | +0 |
| debug | -1.96% | -1.47% | +4 |
| memory64 | -2.86% | -2.84% | -768 |
| partial | -0.54% | -1.40% | +4 |
| shared | -2.68% | -2.87% | -768 |
| rust | -0.67% | +0.73% | +0 |
| initializers | -2.71% | -1.33% | +0 |
| unmerged-map | -3.67% | +0.39% | +4 |
| comdat-partial | -0.62% | -1.00% | +0 |
| signature-mismatches | -2.39% | -2.50% | -4 |

Mostly-dead memory is effectively unchanged; this is not a general sparse-memory
breakthrough. Tiny wall-time differences, including the small Rust regression,
are within the practical noise of these short links.

The fresh [SDK measurements](followup-sdk-performance.json) report 213.66M
instructions for C++ and 313.84M for exceptions (0.763x and 1.041x LLD).
Against the earlier recorded `export-roots-sdk-after.json` results, those are
7.7% and 6.7% fewer instructions. This historical comparison is separate from
the paired corpus comparison above. Output sizes remain 409,236 and 902,763
bytes; the documented local NO_STRIP difference remains. Both linker outputs
pass runtime checks. Full/ThinLTO performance is not recharacterized by these
native-link measurements.

## Final validation

Implementation commit: `9c11fec3`. The final Linux package passes relocation, packaged-library loading checks,
missing-library negative controls, and all 52 isolated links without host LLVM.
Both standalone and unified entry points pass all 151 regression tests.
SQLite was rerun against this final package and passes all four modes with
both linkers.
All 44 matching-SDK full/ThinLTO application checks pass (11 workloads × two
modes × two entry points). The 12 Rust unit tests, host parser contracts,
formatting, clippy and Python syntax checks pass. Raw package identity and
isolation records: [followup-package.json](followup-package.json),
[followup-isolated.json](followup-isolated.json).

## Subsequent remaining-item run

The independent Linux SDK build and package isolation now pass. Native CI was
explicitly dispatched but rejected before runner allocation by GitHub account
billing/spending limits. See [native-validation.md](native-validation.md) for
the run link, exact blocker, new host inspection checks and Linux evidence.

# Archive-resolution candidate — native measurement pending

Candidate implementation: `d019187d01711038e3aaace77243c9f48d167abe`, based on the verified Windows implementation at `54bd4180`. This candidate is isolated on `codex/windows-archive-cache`; it is not promoted to the verified `codex/windows-perf` branch. No Windows performance result is claimed.

## Change

Default-library discovery previously rebuilt the selected-object graph after every appended library. The candidate records every archive lookup that missed, across every alternate-name fixpoint. Existing successful lookups cannot change because appended archives cannot replace an earlier first definer. If roots, eager objects and all recorded misses are unchanged, the same ordered graph and imports are reused. If any miss now resolves, the full graph is reconstructed from the original roots. Tracking only the final unresolved symbols would be incorrect: a new primary definition may replace a fallback that previously resolved it.

Library directives are still processed in order, one library at a time. Dormant members remain dormant. Entry changes, export-root changes and newly appended eager objects invalidate reuse. The result cache is dropped before final ownership of parsed objects is transferred to the writer.

The eager-object regression also exposed an existing discovery loop: a `/DEFAULTLIB` file containing an ordinary COFF object was never recorded as loaded and could be appended indefinitely. Loaded default-library paths are now remembered for both archives and objects, allowing normal duplicate-definition diagnostics to run.

## Checks

- [85 PE integration tests passed on Linux](archive-resolution-linux-pe.log), including archive ordering, COMDAT, weak aliases, imports, entry points, PDB/debug data, resources and the two new cache regressions.
- [Five driver unit tests passed](archive-resolution-driver-tests.log).
- [Driver Clippy passed](archive-resolution-clippy.log).
- The new fallback regression compares output markers against LLD, verifies unused default-library reuse, and checks that a later primary definition removes the previously selected fallback. The eager-object regression requires a duplicate-entry error rather than hiding the object or looping.

Windows SSH intermittently accepted two read-only commands, then repeatedly reset connections before user authentication. The isolated native checkout was last verified clean at `1568e33e`; the candidate source transfer did not complete. No native candidate build, benchmark, or storage compression was started. Existing scored inputs, outputs, tool binaries and timing reports are unchanged.

## Prepared native work

The exact [native run script](archive-resolution-native-run.ps1), [paired diagnostic](archive-resolution-paired-diagnostic.py) and [storage helper](archive-resolution-compress-retained.py) are retained here. The run script requires the known clean native starting revision, builds and tests the pinned candidate into a fresh directory, then performs a paired Blender diagnostic. Baseline and candidate output paths have equal lengths; all conditioning links and measured outputs require native execution/debugger validation and remain retained throughout the trial. The script hashes every primary artifact after the complete run.

Before timing begins, the storage helper transparently compresses only the existing completed Godot score's PDBs, checking their recorded lengths and SHA-256 hashes both before and after. It preserves every scored byte and path; its audit must finish before the diagnostic starts. It has not been run.

Deployment expects the source-only bundle `archive-cache-source.bundle` (range `1568e33e..d019187d`) and helper files named `paired-diagnostic.py` and `compress-godot-retained.py` under the native Administrator home. The run script itself initializes `C:\src\bald-perf\scripts\windows-env.ps1`. Retry transport and inspect the native revision before executing; the script deliberately rejects unexpected state. A successful paired diagnostic would justify further scored comparisons, not automatically promote the candidate.

Only source, text logs and metadata belong in this report. Native workload binaries, objects, SDK artifacts and PDBs must remain on Windows.

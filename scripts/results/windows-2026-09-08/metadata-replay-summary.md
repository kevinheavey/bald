# Windows incremental metadata and relocation replay

The existing `/INCREMENTAL` null-link and narrow in-place patch paths remain.
An experimental contribution-reuse path (`BALD_PE_REPLAY=1` alongside
`/INCREMENTAL`) now handles:

- Changed CodeView line, checksum, local-symbol and type records.
- PDB contribution size changes and MSF streams growing or shrinking.
- Windows unwind changes, with growth slack for `.xdata`.
- Moved, added or retargeted relocations, including updates to `.reloc`.
- Changed addresses that require relinking otherwise unchanged callers.

This path reruns input selection, layout and symbol resolution. A versioned,
checksummed ledger verifies the old image and exact contribution-slot layout.
Each retained contribution then proves its current source bytes, relocation
sites, resolved targets, PE section numbers and ARM64 thunk placements before
reusing its old relocated bytes. Changed contributions are cleared through their
reserved slack and relocated with the existing checked relocation implementation.
Exception contributions are always rebuilt and sorted; headers, import/export and
security metadata are regenerated. The established PDB writer emits current
modules, types, line tables, indices and stream allocation, including truncation
when the result shrinks. Outputs use the normal output transaction.

The `pe-replay-link` timing phase means nonempty contributions were reused.
Missing/corrupt ledgers, incompatible slots and ICF take the full-image path.
The narrow in-place patch path can invalidate the older replay image proof;
a subsequent edit then refreshes that ledger through a full image build.

This closes these functional gaps for compatible layouts when explicitly enabled.
The experiment is disabled by default: native performance regressed. It does not claim
Linux performance parity: resolving inputs and rebuilding all PDB streams are
still significant costs. Ordinary full links with cache reuse disabled continue
to use their existing relocation path.

## Validation

Seven new integration tests cover AMD64/ARM64 source edits with changing debug
records, moved/added/retargeted relocations, corrupt replay ledgers, PDB files
growing and shrinking, growing unwind records, merged code/data padding on both
incremental paths, and the default-off guard. Each accepted edit is followed
by a null link and compared byte-for-byte with a scratch PE and PDB. Native AMD64
execution is checked where applicable; ARM64 claims are output equality only.
The 16-case incremental suite and PE debug/GC/ICF suites passed locally and
on native Windows. The 20 Linux incremental tests, 19 focused writer unit tests,
formatting and Clippy with
warnings denied also passed.

## Native edited-input comparison

Godot and Blender each link an isolated added translation
unit compiled with embedded CodeView. Only this added object changes between
pairs; original captured inputs are unchanged. This measures a controlled edit
in a large application's link, not a rebuilt production translation unit or a
RAD score. Both arms use the same candidate, incremental layout and disabled ICF.
The baseline disables the cache; the candidate retains its cache and outputs.

Raw logs, source snapshots, host paths and artifact fingerprints remain private.


The first four balanced pairs regressed from 1.011 s to 1.693 s on Godot and
from 2.011 s to 3.087 s on Blender. All 20 links passed runtime/debugger and
artifact validation, and PDBs matched in all eight measured pairs. Those results
rejected enabling replay by default. Phase inspection found substantial ledger
construction/serialization and image-proof costs; even relocation verification
cost more than the full linker’s already-fast copy/relocation pass. PDB generation
was still paid in full. Further speed work needs to reuse debug/type processing,
rather than add more image-only reuse bookkeeping.

The final opt-in build was independently confirmed with one warmup pair followed
by two balanced AB/BA pairs per application, without trimming. Mean link-process
times were:

| Application | Full link | Experimental replay | Change |
| --- | ---: | ---: | ---: |
| Godot | 1.019 s | 1.746 s | 71.4% slower |
| Blender | 1.980 s | 3.008 s | 51.9% slower |

All 12 final links passed runtime/debugger validation and artifact audits; all
four measured PDB pairs matched. The final native build and local source inventory
matched across 674 source files after newline normalization. The pilot and final
build measurements are reported separately, not pooled. Initial cache creation
is excluded from these measured means; the single candidate warmups took 2.034 s
for Godot and 2.883 s for Blender. Statistics were enabled in both arms to prove
which path ran; validation, input audits and artifact reclamation were outside the
link-process timer. OS caches were as-is.

The metadata replay path remains explicitly opt-in. The merged-section padding
correction applies to the existing incremental patch path by default.

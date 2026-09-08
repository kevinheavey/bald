# Rejected Windows metadata replay experiment

The metadata replay implementation and its experimental environment flag were
removed. A slower alternative is not useful for a drop-in linker. The validated
merged-section padding correction remains in the existing incremental patch path.
Correctness tests retain coverage of full-link fallback for debug/PDB resizing,
unwind changes and moved relocations.

The rejected prototype reused image contributions after rerunning input selection,
layout and symbol resolution, then regenerated metadata and the PDB. Proof and
cache-record processing cost more than the image work they saved. Future work
must avoid the expensive debug/type work and demonstrate an automatic net win
before becoming part of the shipped linker.

## Historical native measurements

Godot and Blender each linked an isolated added translation unit compiled with
embedded CodeView. Only that added object changed between pairs; captured inputs
were untouched. These were controlled edited-input diagnostics, not RAD scores.
Both arms used the same prototype binary, incremental layout and disabled ICF.
The baseline disabled caching; the prototype retained its cache and outputs.

| Application | Full link | Rejected prototype | Change |
| --- | ---: | ---: | ---: |
| Godot | 1.019 s | 1.746 s | 71.4% slower |
| Blender | 1.980 s | 3.008 s | 51.9% slower |

One warmup pair preceded two balanced AB/BA pairs per application; no samples
were trimmed. All 12 links passed native runtime/debugger validation and artifact
audits; all four measured PDB pairs matched. Statistics were enabled in both
arms. Validation, input audits and reclamation were outside the process timer;
OS caches were as-is. Single prototype warmups took 2.034 s and 2.883 s respectively.

A separate four-pair pilot also regressed: Godot 1.011 s to 1.693 s, Blender
2.011 s to 3.087 s. Its 20 links validated and all eight measured PDB pairs matched.
The pilot and confirmation measurements are not pooled. Detailed evidence remains
private; these measurements describe the removed prototype, not current code.

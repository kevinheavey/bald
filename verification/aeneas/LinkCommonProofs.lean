import LinkCommonBatch
import LinkCommonKinds
import Lean

/-! Keep the bridge in the same trusted fragment as the reference. -/
open LinkReference.Stream
run_cmd do
  for theoremName in [``LinkBinding.Common.rounded, ``LinkBinding.Common.greater,
      ``LinkBinding.Common.strong, ``LinkBinding.Common.selected,
      ``LinkBinding.Common.weak, ``LinkBinding.Common.undef,
      ``LinkBinding.Common.merge, ``LinkBinding.Common.ordinary,
      ``LinkBinding.Common.cached, ``transition, ``projected_replay, ``scan_rows, ``scan_input, ``reserved_address, ``picked,
      ``LinkReference.Interleaved.common_tag, ``LinkReference.Interleaved.canonical_symbol,
      ``LinkReference.Interleaved.insensitive, ``LinkReference.Interleaved.append_kind,
      ``LinkReference.Interleaved.raw_step, ``LinkReference.Interleaved.raw_resumed,
      ``LinkReference.Interleaved.raw_replay, ``LinkReference.Interleaved.raw_select, ``raw_scan, ``raw_pick,
      ``LinkReference.Batch.requests_correct, ``LinkReference.Batch.link_requests,
      ``LinkReference.Batch.audit_requests, ``LinkReference.Batch.stripped_requests,
      ``LinkReference.Fresh.write_target, ``image_agrees, ``link_agrees, ``audit_agrees] do
    for ax in ← Lean.collectAxioms theoremName do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {theoremName}"

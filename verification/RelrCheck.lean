import Lean
import RelrOrder
import RelrPublished
import RelrConvergence
import RelrEndToEnd
import RelrRevisionRollback
import RelrSourceEditOptimal
import RelrRawReuse
import RelrRawEpoch
import RelrSparseOrder
import RelrDualStrategy
import RelrRustDecodeRestore
import RelrRustEmit

open Relr

-- Fail on an admitted goal or a new axiom anywhere in the proof tree.
run_cmd do
  for theoremName in [
    ``Published.empty, ``Published.observe, ``Published.placed, ``Published.patched, ``Published.selected,
    ``History.checked_history_loader, ``History.wire_history_loader, ``reservation, ``settled,
    ``incrementalSpec, ``scanWindow_eq, ``scanEncode_eq, ``pairScan_eq, ``rotateIndex_eq,
    ``rotateMark_eq, ``machineEncode_eq,
    ``Refinement.atomic, ``Refinement.discard, ``Refinement.production_eq, ``Refinement.history_exact,
    ``Refinement.incremental_bound, ``Refinement.retry_fits, ``Refinement.patch_commits_iff,
    ``Refinement.history_loader, ``Decisions.checked_read, ``Decisions.checkpoint,
    ``Decisions.checkpoint_loader, ``Decisions.history_exact, ``Decisions.history_loader,
    ``Order.permuted, ``Order.aligned_run, ``Order.distinguish,
    ``Convergence.exhausted, ``Convergence.execution, ``Convergence.settled_loader,
    ``Store.last_byte, ``Store.frame, ``Store.reopen_table, ``Store.sweep_sound, ``Store.admission,
    ``Store.scheduled_events, ``Store.store_scheduled, ``Store.store_error, ``Store.staged_replay,
    ``Store.certificate_sound, ``Store.parallel_certificate,
    ``FileHistory.scheduled_loader, ``FileHistory.trace_events, ``FileHistory.rollback,
    ``FileHistory.load_frame, ``FileHistory.history_frame, ``FileHistory.execute_exact,
    ``FileHistory.issued_bound, ``FileHistory.publish_tags, ``FileHistory.addends_exact,
    ``Mapping.offsetOf_first, ``Mapping.mapRange_sound, ``Mapping.mapRange_disjoint,
    ``Mapping.loaded_range, ``Mapping.bss, ``Mapping.patchOffset_eq, ``Mapping.patchOffset_disjoint,
    ``MappedHistory.safe_of_check, ``MappedHistory.room_of_available,
    ``MappedHistory.write_virtual, ``MappedHistory.execute_virtual, ``MappedHistory.history_loader,
    ``Directory.locate_step, ``Directory.parse_exact, ``Directory.runRaw_exact, ``EndToEnd.publication,
    ``Mixed.permutation, ``Mixed.exact, ``Elf.frame, ``Elf.sound, ``Elf.equivalent, ``Elf.audit_sound,
    ``Dual.rela_roundtrip, ``Dual.scan_exact, ``Dual.transition, ``Dual.scheduled, ``Dual.restart,
    ``Dual.independent, ``Dual.publication, ``Dual.Rebuild.publication, ``Dual.Rebuild.reordered,
    ``Dual.Compact.sparse_exact, ``Dual.Compact.hole_balance, ``Dual.Compact.partition,
    ``Dual.InPlace.sparse_commit, ``Dual.Strategy.publication, ``Dual.Rust.publication, ``Dual.Compact.sparse_wire, ``Dual.Compact.placed,
    ``Elf.source_sound, ``Elf.source_equivalent, ``Elf.Objects.object_sound,
    ``Elf.Objects.object_prediction, ``Elf.Objects.object_equivalent, ``Elf.Metadata.parse_sound,
    ``Elf.Metadata.checkpoint, ``Elf.Metadata.dual, ``Elf.Metadata.absent, ``Elf.Metadata.present,
    ``Elf.Metadata.signed_records, ``Elf.Metadata.publication, ``Elf.Restart.history, ``Elf.Restart.directory, ``Elf.Restart.reparse_tags,
    ``RustDecode.peak_bound, ``RustDecode.peak_attained, ``RustDecode.vector_budget, ``RustDecode.decoder_peak, ``RustDecode.decoder_peak_attained,
    ``RustDecode.push_exact, ``RustDecode.words_exact, ``RustDecode.decode_exact, ``RustDecode.decode_spec,
    ``RustTables.signed_bits, ``RustTables.table_exact, ``RustTables.parsed_records, ``RustTables.inspect_exact,
    ``RustTables.relatives_exact, ``RustTables.checkpoint_records, ``RustTables.history_records,
    ``RustImage.span_exact, ``RustImage.segment_exact, ``RustImage.offset_exact, ``RustImage.scan_exact,
    ``RustImage.get_exact, ``RustImage.image_exact, ``RustImage.headers_exact, ``RustImage.restore_exact,
    ``RustImage.restored_after, ``RustImage.cold_outcome, ``RustImage.restored_records,
    ``RustImage.reader_after, ``RustImage.restart_from_bytes, ``Pipeline.continuations,
    ``RustEncode.correct, ``RustEncode.simulate, ``RustEncode.paired,
    ``RustEncode.skip_exact, ``RustEncode.flush_exact, ``RustEncode.public, ``RustSettle.active,
    ``RustSettle.history, ``RustSettle.converges, ``RustEmit.admission, ``RustEmit.traversal, ``RustEmit.exact_write,
    ``RustEmit.wrapper, ``RustEmit.physical, ``RustEmit.settled_loader, ``RustEmit.publication,
    ``RustEdit.consume_exact, ``RustEdit.rewrite_exact, ``RustEdit.transaction_exact, ``RustEdit.file_exact,
    ``RustEdit.run_exact, ``RustEdit.publication, ``RustEdit.rebuilt, ``Pipeline.from_objects,
    ``Elf.Raw.audited, ``Elf.Raw.complete, ``Elf.Raw.valid, ``Elf.Raw.compare, ``Elf.Raw.identical_iff,
    ``Elf.Raw.published, ``Elf.Raw.refusal, ``Elf.Raw.split_run, ``Elf.Raw.history, ``Elf.Raw.equivalent,
    ``Elf.Raw.same_revisions, ``Elf.Raw.placed, ``Elf.Raw.unchanged, ``Elf.Raw.reuse_iff, ``Elf.Raw.reuse_domain,
    ``Elf.Raw.reusable_exact, ``Elf.Raw.withdrawn, ``Elf.Raw.advance_exact, ``Elf.Raw.after_withdrawal,
    ``Elf.Raw.checked_sequence, ``Elf.Raw.epochs, ``Elf.Raw.same_decisions,
    ``Elf.Metadata.recovered,
    ``RustOrder.search_exact, ``RustOrder.probe_bounds, ``RustOrder.ordered, ``RustOrder.stable_reference,
    ``RustOrder.wire, ``RustOrder.writes, ``RustOrder.rebuild_exact, ``RustOrder.prepare_exact,
    ``RustOrder.run_exact, ``RustOrder.publication,
    ``Sparse.admitted, ``Sparse.ascending, ``Sparse.fill_exact, ``Sparse.stage_exact, ``Sparse.arithmetic,
    ``Sparse.rollback, ``Sparse.publication, ``Sparse.plan_exact, ``Sparse.equivalent,
    ``Elf.Cold.ranges, ``Elf.Cold.resume, ``Elf.Cold.simulation, ``Elf.Cold.publication, ``Elf.Cold.unpacked_exact,
    ``Elf.Cold.tables, ``Elf.Cold.reparse, ``Elf.Cold.publication_parsed, ``Elf.Cold.checkpoint,
    ``Elf.Cold.observations, ``Elf.Cold.arrayRun_exact,
    ``Elf.Cold.rollback, ``Elf.Cold.refused_history,
    ``SourceEdit.feasible, ``SourceEdit.admission, ``SourceEdit.success, ``SourceEdit.signature,
    ``SourceEdit.signature_iff,
    ``SourceEdit.Delta.feasible, ``SourceEdit.Delta.allowed, ``SourceEdit.Delta.valid,
    ``SourceEdit.Delta.admission, ``SourceEdit.Delta.same, ``SourceEdit.Delta.signature,
    ``SourceEdit.Delta.signature_iff, ``SourceEdit.Delta.achieved, ``SourceEdit.Delta.incoming_exact,
    ``SourceEdit.Delta.minimal,
    ``Revision.start_sound, ``Revision.from_bytes, ``Revision.eligible_exact, ``Revision.legal_exact,
    ``Revision.checked, ``Revision.decisions, ``Revision.forecast_prefix, ``Revision.length, ``Revision.compile,
    ``Revision.publication, ``Revision.end_to_end, ``Revision.equivalent, ``Revision.restart,
    ``Elf.stage_exact, ``Elf.replay_exact,
    ``FileHistory.materialize_step, ``FileHistory.loadArray_exact] do
    for ax in ← Lean.collectAxioms theoremName do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {theoremName}"

private def numbers (field : String) : IO (List Nat) := do
  if field.isEmpty then return []
  (field.splitOn ",").mapM fun s => do
    let some n := s.toNat? | throw (IO.userError s!"bad number {s}")
    return n

-- The input is generated by relr_cases.rs using the production encoder.
-- Check exact bytes as well as the sequence recovered by the loader.
private def check (line : String) : IO Unit := do
  let [width, raw, le, be] := line.trimAscii.toString.splitOn "|"
    | throw (IO.userError "expected width, input sites and two byte streams")
  let some w := width.toNat? | throw (IO.userError "bad width")
  let input ← numbers raw
  let sites := History.canonical input
  let words := Refinement.production w input
  unless words == encode w sites do
    throw (IO.userError s!"machine and canonical encoders disagree at width {w}, sites {raw}")
  for (big, field) in [(false, le), (true, be)] do
    let data ← numbers field
    unless data == serialize w big words && readWire w big data == sites do
      throw (IO.userError s!"RELR mismatch for width {w}, big endian {big}, sites {raw}")

def main : IO Unit := do
  let input ← IO.getStdin
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    check line
    count := count + 1
  if count == 0 then throw (IO.userError "no Rust comparisons")
  IO.println s!"Checked {count} Rust tables against Lean in both byte orders"

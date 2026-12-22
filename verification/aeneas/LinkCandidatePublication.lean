import LinkCandidateExecute

/-! From the cache-and-ELF check to the projected Rust service result
and comparison with a separate fresh link. No validation decision,
final buffer or service receipt is supplied by the incremental run. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result Relr Relr.Store Relr.Elf Partition
open Mutation Mutation.Route LinkObjects LinkPlan LinkReference

theorem published {cache data old template : ByteArray} {before now : List ByteArray}
    {names : List String} {hashed : Bool} {api : Api} {lookup : Blobs}
    {p : Predict.Prediction} {ref compact}
    (capacity : old.size * 2 + 1 ≤ Std.Usize.max)
    (source : Source cache data old.size before now names hashed api lookup)
    (made : Predict.predict old before now hashed = .ok p)
    (pass : Stored.expected cache data old.size before now names hashed p.edits = .ok template)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (work : Launch.windows (bytes old) p.edits ≠ [])
    (cold : Runtime.link (Predict.request now) = .ok ref)
    (checked : auditImage p.job ref = .ok compact)
    (unwind : Unwind.audit now p.job compact ref true = .ok ())
    (here : Bool) (threads : Nat) :
    let ops := Launch.windows (bytes old) p.edits
    let used := eligible here threads true ops
    Runtime.check (Predict.request now) ref ∧
    Agree p.job.source (observed p.job.source p.native p.out) (observed p.job.source compact ref) ∧
    ∃ host fits, ∀ order sort, Ordered (order ops) ops → Ordered (sort ops) ops →
      validated api lookup before now (Field.buffer old host) old.size order = ok (some ops) ∧
      ∀ (s : Services) final, Run {s with validated := true} here threads ops sort (Field.buffer old host) final ↔
        final = result {s with validated := true} used (Field.buffer p.out fits) (dirty ops) := by
  have host : old.size ≤ Std.Usize.max := by omega
  have good := fromCache host source pass
  obtain ⟨_,_,_,_,valid,_,_,agrees⟩ := Predict.fresh made cold checked unwind
  exact ⟨valid,agrees,host,direct capacity made pure work good here threads⟩

end LinkPatch.Builder
#print axioms LinkPatch.Builder.published

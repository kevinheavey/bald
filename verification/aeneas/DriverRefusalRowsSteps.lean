import DriverRefusalRowsAccess

/-! Check the diagnostic foreign iterator equations against the translated
callee in input-parse, for arbitrary tables and iterator positions. The
shared-reference IntoIterator implementation delegates to iter(). -/
namespace LinkReference.Equivalence.DriverRefusalRows
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open bald_reloc_records
open bald_input_parse.DriverProductionCarry (across decode)
variable {σ : Type} [Foreign σ] [Calls σ] (a : Access σ)

def cursor : bald_input_parse.bald_reloc_records.iter.Iter → iter.Iter (σ := σ)
  | .Full it => .Full ⟨across project it.slice,it.i⟩
  | .Compact it => .Compact ⟨across a.pack it.slice,it.i⟩

theorem start (t : bald_input_parse.bald_reloc_records.Relocations) :
    Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter (convert a t) =
      (do let it ← t.iter; ok (cursor a it)) := by
  cases t <;> simp only [convert,a.full,a.compact,bald_input_parse.bald_reloc_records.Relocations.iter,
    core.slice.Slice.iter,bind_ok,cursor]

open bald_input_parse.bald_reloc_records.iter.IteratorIterRela.next.closure.Insts in
theorem step (it : bald_input_parse.bald_reloc_records.iter.Iter) :
    iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next (cursor a it) = (do
      let (x,t) ← bald_input_parse.bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next it
      ok (x.map project,cursor a t)) := by
  cases it with
  | Full it =>
    obtain ⟨s,i⟩ := it
    simp only [cursor,a.nextFull,
      bald_input_parse.bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next]
    have drop : (across project s).val.drop i = (s.val.drop i).map project := by simp [across]
    cases eq : s.val.drop i with
    | nil =>
      rw [eq] at drop
      rw [LoopRounds.noItem _ _ drop,LoopRounds.noItem _ _ eq]
      simp
    | cons x xs =>
      rw [eq] at drop
      rw [(LoopRounds.item _ _ _ _ eq).1,(LoopRounds.item _ _ _ _ drop).1]
      simp
  | Compact it =>
    obtain ⟨s,i⟩ := it
    simp only [cursor,a.nextCompact,
      bald_input_parse.bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next]
    have drop : (across a.pack s).val.drop i = (s.val.drop i).map a.pack := by simp [across]
    cases eq : s.val.drop i with
    | nil =>
      rw [eq] at drop
      rw [LoopRounds.noItem _ _ drop,LoopRounds.noItem _ _ eq]
      simp [core.option.Option.map]
    | cons x xs =>
      rw [eq] at drop
      rw [(LoopRounds.item _ _ _ _ eq).1,(LoopRounds.item _ _ _ _ drop).1]
      simp [core.option.Option.map,CoreOpsFunctionFnOnceTupleShared2CompactRelaRela.call_once,decode,a.unpack]

#print axioms start
#print axioms step
end LinkReference.Equivalence.DriverRefusalRows

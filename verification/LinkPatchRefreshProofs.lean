import LinkPatchRefresh
import LinkPatchPredictProofs

/-! A checked template is the result of disjoint word updates, with
the exact new value at each slot and all other bytes unchanged. The
same candidate list gives the executable and its agreement with a
fresh reference link. -/
namespace LinkPatch.Stored
open Relr Relr.Store Relr.Elf LinkObjects

structure Refreshed (cache : ByteArray) (es : List Entry) (ns : List Note) (out : ByteArray) : Prop where
  localSlots : ∀ n ∈ ns, ∃ e ∈ es, contains e n
  disjoint : ns.Pairwise separate
  value : ∀ n ∈ ns, number out n.offset 8 = n.value
  size : out.size = cache.size
  frame : ∀ i, (∀ n ∈ ns, i < n.offset ∨ n.offset + 8 ≤ i) → bytes out i = bytes cache i

private theorem missing (f : File) (i : Nat) {ns : List Note}
    (h : ∀ n ∈ ns, i < n.offset ∨ n.offset + 8 ≤ i) :
    queue f (ns.map Note.write) i = f i := by
  induction ns generalizing f with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons,queue_cons,ih _ (fun a m => h a (List.mem_cons_of_mem _ m))]
    apply unchanged
    simpa only [Note.write,word_size] using h n (by simp)

theorem refreshed {cache es ns out} (ok : patch cache es ns = .ok out) :
    Refreshed cache es ns out := by
  obtain ⟨_,locality,rest⟩ := bind_read ok
  obtain ⟨_,different,rest⟩ := bind_read rest
  split at rest
  · rename_i _ ran
    obtain ⟨_,values,done⟩ := bind_read rest
    cases done
    obtain ⟨size,exact⟩ := ByteStore.batchExact _ _ _ ran
    refine ⟨?_,of_decide_eq_true (LinkObjects.checked different),?_,size,?_⟩
    · simpa only [List.all_eq_true,List.any_eq_true] using LinkObjects.checked locality
    · simpa only [List.all_eq_true,beq_iff_eq] using LinkObjects.checked values
    · intro i h
      rw [exact]
      exact missing _ _ h
  · contradiction

variable {cache data : ByteArray} {size : Nat} {before now : List ByteArray}
    {names : List String} {incremental : Bool} {edits : List Selection.Body}

theorem checked {es ns} (ok : audit cache data size before now names incremental edits = .ok (es,ns)) :
    ∃ xs, read cache data size before now names incremental = .ok (es,xs) ∧
      bodies size xs = some edits ∧ ns = notes xs := by
  obtain ⟨⟨_,xs⟩,parsed,rest⟩ := bind_read ok
  dsimp only at rest
  split at rest
  · rename_i _ hit
    obtain ⟨_,same,done⟩ := bind_read rest
    cases done
    rw [Selection.same_iff.mp (LinkObjects.checked same)] at hit
    exact ⟨xs,parsed,hit,rfl⟩
  · contradiction

theorem certified {out} (ok : expected cache data size before now names incremental edits = .ok out) :
    ∃ es xs, read cache data size before now names incremental = .ok (es,xs) ∧
      bodies size xs = some edits ∧ Refreshed cache es (notes xs) out := by
  obtain ⟨⟨es,ns⟩,pass,post⟩ := bind_read ok
  obtain ⟨xs,parsed,selected,rfl⟩ := checked pass
  exact ⟨es,xs,parsed,selected,refreshed post⟩

open LinkPlan LinkReference

theorem fresh {old out : ByteArray} {p : Predict.Prediction} {ref compact}
    (made : Predict.predict old before now incremental = .ok p)
    (ok : expected cache data old.size before now names incremental p.edits = .ok out)
    (cold : Runtime.link (Predict.request now) = .ok ref)
    (validated : auditImage p.job ref = .ok compact)
    (unwind : Unwind.audit now p.job compact ref true = .ok ()) :
    ∃ es xs bs, read cache data old.size before now names incremental = .ok (es,xs) ∧
      bodies old.size xs = some bs ∧ Refreshed cache es (notes xs) out ∧
      ByteStore.batch old (Selection.requests (bytes old) bs) = some p.out ∧
      Runtime.check (Predict.request now) ref ∧
      Agree p.job.source (observed p.job.source p.native p.out) (observed p.job.source compact ref) := by
  obtain ⟨es,xs,parsed,pass,done⟩ := certified ok
  obtain ⟨_,_,_,wrote,checked,_,_,agrees⟩ := Predict.fresh made cold validated unwind
  exact ⟨es,xs,p.edits,parsed,pass,done,wrote,checked,agrees⟩

end LinkPatch.Stored

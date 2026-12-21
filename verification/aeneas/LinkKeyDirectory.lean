import LinkKeyLive

/-! Indexing the independently enumerated labels recovers the ID
returned by both translated paths. This also works for a file with
unused rows or no initialized contributions. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 2800000

def idFor (ss : List Shard) (q : Label) : Std.U32 :=
  narrow ((sequence 0 ss).idxOf q)

variable {ss : List Shard} {total : Std.U32} {bs : Bases} {t : Table}
    {q : Label} {id : Std.U32} {x : Occurrence}

theorem idFor_at (distinct : (sequence 0 ss).Nodup)
    (hit : (sequence 0 ss)[id.val]? = some q) : idFor ss q = id := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  rw [idFor,distinct.idxOf_getElem _ lt]
  exact UScalar.eq_of_val_eq (narrow_val id.bv.isLt)

theorem Allocated.direct (alloc : Allocated ss total bs t) (distinct : (sequence 0 ss).Nodup)
    (route : Routed ss bs q x) :
    Numbered t x (idFor ss q) ∧ (idFor ss q).val < total.val ∧
      (sequence 0 ss)[(idFor ss q).val]? = some q ∧
      publish t x = ok (idFor ss q) ∧ lookup t x = ok (some (idFor ss q)) := by
  obtain ⟨_,i,_,_,number,_,bound⟩ := alloc.number route
  have hit := alloc.read_label route number
  rw [idFor_at distinct hit]
  exact ⟨number,bound,hit,agreement number⟩

theorem Allocated.file (alloc : Allocated ss total bs t) (distinct : (sequence 0 ss).Nodup)
    (qs : List Label) (valid : ∀ q ∈ qs, Admits ss q) :
    ∃ xs, List.Forall₂ (Routed ss bs) qs xs ∧
      xs.mapM (publish t) = ok (qs.map (idFor ss)) ∧
      xs.mapM (lookup t) = ok ((qs.map (idFor ss)).map some) := by
  induction qs with
  | nil => exact ⟨[],.nil,rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨x,route⟩ := alloc.route head
    obtain ⟨_,_,_,write,read⟩ := alloc.direct distinct route
    obtain ⟨xs,rows,pub,get⟩ := ih rest
    refine ⟨x :: xs,.cons route rows,?_,?_⟩
    · rw [List.mapM_cons,write,bind_tc_ok,pub,bind_tc_ok]
      rfl
    · rw [List.mapM_cons,read,bind_tc_ok,get,bind_tc_ok]
      rfl

end LinkReference.Keys

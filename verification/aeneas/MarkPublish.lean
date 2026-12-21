import MarkRows

/-! The production operation and the checked copy return the same
vector. Every push and full-word extension respects the original reserve,
and the last assertion recovers the entire requested element count. -/
open Aeneas Aeneas.Std Result bitmap alloc.vec core.iter.traits.iterator
namespace Wasm.Marks

theorem samePoint : Function.Injective point := by
  intro p q h
  exact Prod.ext (UScalar.eq_of_val_eq (congrArg Prod.fst h))
    (UScalar.eq_of_val_eq (congrArg Prod.snd h))

theorem sameOutput : Function.Injective project := by
  intro a b e
  exact Vec.ext _ _ (List.map_injective_iff.mpr samePoint e)

theorem materialize (watch : Bool) (ds : Rows) (ws : Words) (cap : Std.Usize)
    (shape : Shape ds.val ws.val) (size : cap.val = count ws.val) :
    ∃ out, (if watch then Reachable.audit_bits ds ws cap
      else Reachable.materialize_bits ds ws cap) = ok out ∧
      project out = table 0 ds.val ws.val ∧ Vec.len out = cap := by
  let v := Vec.with_capacity Cell cap
  have len : (table 0 ds.val ws.val).length = cap.val := by
    rw [exactLength _ _ shape.layout,List.drop_zero,size]
  obtain ⟨out,run,get⟩ := suffixRows watch cap 0#usize ws v ds.deref ds.val
    (by simp only [show 0#usize.val = 0 by rfl,List.drop_zero,Vec.deref,Slice.from_val])
    (fun d mem => ⟨(shape.layout.bounds.2 d mem).2, shape.padding d mem⟩)
    (by change 0 + (table 0 ds.val ws.val).length ≤ _; omega)
  have actual : project out = table 0 ds.val ws.val := get
  have exactSize : Vec.len out = cap := by
    apply UScalar.eq_of_val_eq
    rw [Vec.len_val,← len,← actual,projection]
  refine ⟨out,?_,actual,exactSize⟩
  have calls := rowCalls cap ws (cursor ds.deref 0#usize) v
  simp only [cursor,show 0#usize.val = 0 by rfl,v] at calls run
  cases watch <;> simp only [Bool.false_eq_true,↓reduceIte,Reachable.materialize_bits,
    Reachable.audit_bits,core.slice.Slice.iter,Iterator.enumerate.trait_default,
    Iterator.enumerate.default,bind_ok,calls,run,exactSize,massert]

theorem publish (ds : Rows) (ws : Words) (cap : Std.Usize)
    (shape : Shape ds.val ws.val) (size : cap.val = count ws.val) :
    ∃ out, Reachable.into_sorted_positions (.Bits ds ws cap) = ok out ∧
      Reachable.audit_bits ds ws cap = ok out ∧ project out = table 0 ds.val ws.val ∧
      Vec.len out = cap := by
  obtain ⟨out,prod,actual,n⟩ := materialize false ds ws cap shape size
  obtain ⟨seen,checked,audit,_⟩ := materialize true ds ws cap shape size
  have e := sameOutput (audit.trans actual.symm)
  subst seen
  exact ⟨out,prod,checked,actual,n⟩

#print axioms samePoint
#print axioms sameOutput
#print axioms materialize
#print axioms publish
end Wasm.Marks

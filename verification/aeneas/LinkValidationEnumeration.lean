import LinkValidationPublication
import LinkPatchGroupedReceipt

/-! A native receipt enumerates changed operations only. Lift its
permutation through unchanged sections back to an enumeration of the
admitted typed inputs. No worker tags or validation results are
inputs to the construction. -/
namespace LinkPatch.Validation.Combined
open Aeneas Aeneas.Std Result Admission Relr Relr.Store Relr.Elf Partition

theorem lift {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (p : ys.Perm (xs.filterMap f)) :
    ∃ zs : List α, zs.Perm xs ∧ ys = zs.filterMap f := by
  induction ys generalizing xs with
  | nil => exact ⟨xs,List.Perm.refl _,(List.Perm.eq_nil p.symm).symm⟩
  | cons y ys ih =>
    obtain ⟨x,mem,eq⟩ := List.mem_filterMap.mp (p.mem_iff.mp List.mem_cons_self)
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
    have move : (x :: (l ++ r)).Perm (l ++ x :: r) := List.perm_middle.symm
    have rest := p.trans (move.symm.filterMap f)
    rw [List.filterMap_cons,eq] at rest
    obtain ⟨zs,h,h'⟩ := ih (List.Perm.cons_inv rest)
    exact ⟨x::zs,(h.cons _).trans move,by rw [List.filterMap_cons,eq,h']⟩

theorem enumerated {old : ByteArray} {p : Predict.Prediction}
    {host : old.size ≤ Std.Usize.max} {ops : List Mixed.Operation} {is : List Input}
    (encoded : Encodes (Field.buffer old host) p.edits is)
    (perm : ops.Perm (Mixed.forecast old p)) :
    ∃ actual : List Input, actual.Perm is ∧ operations old [actual] = ops := by
  unfold Mixed.forecast Mixed.program at perm
  rw [← encoded.2,List.filterMap_map] at perm
  obtain ⟨actual,order,eq⟩ := lift perm
  exact ⟨actual,order,by simp [operations,Mixed.program,List.filterMap_map,eq]⟩

end LinkPatch.Validation.Combined
#print axioms LinkPatch.Validation.Combined.enumerated

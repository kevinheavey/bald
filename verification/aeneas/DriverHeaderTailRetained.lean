import DriverHeaderTailInputs

/-! Turn the size trace of the assigned vector and the actual drop of
the empty BSS into the retention condition of DriverHeaderShape.pc. -/
namespace DriverHeaderTail
open Aeneas Aeneas.Std LoadStage

theorem retain {before after : Slice LoadBody.Id} {ys : Slice Step.Section}
    (sizes : before.val.map (fun id => (ys.val[LoadBody.number id]?).map (·.size)) =
      [some 9#u64,some 2#u64,some 0#u64])
    (cut : after.val = before.val.take 2 ∨ after.val = before.val)
    (sub : ∃ f : LoadBody.Id → Bool, after.val = before.val.filter f) :
    ∃ f : LoadBody.Id → Bool, after.val = before.val.filter f ∧
      ∀ i ∈ before.val, f i = false →
        ∃ o, (ys.val.map staged)[LoadBody.number i]? = some o ∧ o.size.val = 0 := by
  obtain ⟨f,h⟩ := sub
  refine ⟨f,h,?_⟩
  intro i mem gone
  have outside : i ∉ after.val := by
    rw [h]
    simp [gone]
  rcases cut with two | allKept
  case inr => exact (outside (allKept.symm ▸ mem)).elim
  obtain ⟨k,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have le : 2 ≤ k := by
    by_contra! early
    apply outside
    rw [two]
    exact List.mem_iff_getElem.mpr ⟨k,by simp [lt,early],List.getElem_take⟩
  have len : before.val.length = 3 := by simpa using congrArg List.length sizes
  obtain rfl : k = 2 := by omega
  have last := congrArg (·[2]?) sizes
  rw [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some] at last
  obtain ⟨s,get,sz⟩ := Option.map_eq_some_iff.mp (Option.some.inj last)
  refine ⟨staged s,by rw [List.getElem?_map,get]; rfl,?_⟩
  change s.size.val = 0
  rw [sz]; rfl

#print axioms retain
end DriverHeaderTail

import PropertyFold

/-! Two files: the first promises IBT and the shadow stack, and the second only IBT, in two notes. -/
open Aeneas Aeneas.Std Result bald_gnu_property_fold
namespace PropertyFoldExample

def plan : SystemLink.Plan :=
  let source : SystemLink.Resolved := { (default : SystemLink.Resolved) with files := #[{ (default : SystemLink.ObjectFile) with features := 3 },{ (default : SystemLink.ObjectFile) with features := 1 }] }
  { options := {}, link := ⟨source,#[]⟩, atoms := #[] }

def notes : List PropertyFold.Note := [(0#u32,3#u32),(1#u32,0#u32),(1#u32,1#u32)]

/-- **The program promises IBT.** -/
theorem promised : ∃ v, PropertyFold.merged (0#u32,3#u32) [(1#u32,0#u32),(1#u32,1#u32)] 2#usize = ok v ∧ v.val.testBit 0 = true ∧ v.val.testBit 1 = false := by
  obtain ⟨v,run,is⟩ := PropertyFold.claimed plan (0#u32,3#u32) [(1#u32,0#u32),(1#u32,1#u32)] (by decide +kernel) 2#usize rfl (by decide) (by decide +kernel) (by
    intro f g at_
    have : f.val = 0 ∨ f.val = 1 := by
      have := (Array.getElem?_eq_some_iff.mp at_).1
      have : f.val < 2 := this
      omega
    rcases this with h | h
    · obtain rfl : f = 0#u32 := UScalar.eq_of_val_eq h
      obtain rfl := Option.some.inj at_
      unfold PropertyFold.Has; decide +kernel
    · obtain rfl : f = 1#u32 := UScalar.eq_of_val_eq h
      obtain rfl := Option.some.inj at_
      unfold PropertyFold.Has; decide +kernel)
  have forced : plan.options.forced = 0 := rfl
  rw [forced] at is
  simp only [Nat.or_zero] at is
  exact ⟨v,run,(is 0 (by decide)).trans (by decide +kernel),(is 1 (by decide)).trans (by decide +kernel)⟩

#print axioms promised
end PropertyFoldExample

import PropertyMerge

/-! Two inputs, of which the first has IBT and SHSTK in two notes and the second IBT and another property, meet the hypotheses of `PropertyMerge`. -/
open Aeneas Aeneas.Std Result bald_gnu_properties PropertyMerge
namespace PropertyMergeExample

def rows : List Row := [(0#u32,feature,1#u32),(0#u32,feature,2#u32),(1#u32,0xc0010002#u32,2#u32),(1#u32,feature,1#u32)]

theorem words : features rows = [(0#u32,1#u32),(0#u32,2#u32),(1#u32,1#u32)] := by simp [features,rows,feature]

/-- Only IBT is left. -/
theorem example_merged : ∃ m s v, adds rows ⟨⟨[]⟩,⟨[]⟩,⟨[]⟩⟩ = ok m ∧ look m.and_props feature = some s ∧ bald_gnu_properties.bald_gnu_property_fold.Shared.finish s 2#usize = ok v ∧
    v.val.testBit 0 = true ∧ v.val.testBit 1 = false := by
  obtain ⟨m,run,all⟩ := merges rows (by simp [rows]; scalar_tac) (by rw [words]; simp) [0#u32,1#u32] (by simp) (by rw [words]; simp) 2#usize rfl
  cases found : look m.and_props feature with
  | none => rw [found] at all; rw [words] at all; cases all
  | some s =>
    rw [found] at all
    obtain ⟨v,go,bits⟩ := all
    rw [words] at bits
    exact ⟨m,s,v,run,found,go,(bits 0).mpr (by simp [PropertyFold.Has]),Bool.eq_false_iff.mpr fun on => by
      have := (bits 1).mp on; simp [PropertyFold.Has,Nat.testBit] at this⟩

#print axioms example_merged
end PropertyMergeExample

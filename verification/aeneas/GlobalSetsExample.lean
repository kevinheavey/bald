import GlobalSets

/-! A short list, for which Bald makes a hash set, and one with 65 names, for which it makes a table. -/
open Aeneas Aeneas.Std Result bald_layout_types
open bald_layout_types.bald_input_types (GlobalId)
namespace GlobalSetsExample

/-- The names 1 and 3 of a link with 100. -/
def short : Slice GlobalId := .from [1#u32,3#u32] (by scalar_tac)

/-- Eight groups of eight names, and one more. -/
def long : alloc.vec.Vec GlobalId := .from (List.replicate 64 2#u32 ++ [98#u32]) (by simp; scalar_tac)

/-- **Each set has the names of its list and no others.** -/
theorem both : (∃ s, GlobalSet.from_slice short 100#usize = ok s ∧ s.contains 3#u32 = ok true ∧ s.contains 2#u32 = ok false) ∧
    ∃ s, GlobalSet.from_indices long 100#usize = ok s ∧ s.contains 2#u32 = ok true ∧ s.contains 98#u32 = ok true ∧ s.contains 3#u32 = ok false := by
  have a : short.val = [1#u32,3#u32] := by simp [short]
  have b : long.val = List.replicate 64 2#u32 ++ [98#u32] := by simp [long]
  obtain ⟨s,run⟩ := GlobalSets.slice_made (l := short) (n := 100#usize) (by rw [a]; decide)
  obtain ⟨t,run'⟩ := GlobalSets.indices_made (l := long) (n := 100#usize) (by rw [b]; decide)
  have has := GlobalSets.slice_has run
  have has' := GlobalSets.indices_have run'
  rw [a] at has
  rw [b] at has'
  exact ⟨⟨s,run,(has 3#u32 (by decide)).trans (congrArg ok (by decide)),(has 2#u32 (by decide)).trans (congrArg ok (by decide))⟩,
    t,run',(has' 2#u32 (by decide)).trans (congrArg ok (by decide)),(has' 98#u32 (by decide)).trans (congrArg ok (by decide)),(has' 3#u32 (by decide)).trans (congrArg ok (by decide))⟩

#print axioms both
end GlobalSetsExample

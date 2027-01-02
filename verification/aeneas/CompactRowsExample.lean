import CompactRows

/-! Two sections with a large offset that shrinks back to an inline value. -/
open Aeneas Aeneas.Std Result bald_layout_placement
open CompactRows

namespace CompactRowsExample

private def file : Placements :=
  ⟨.from [⟨0#u32,0#u32⟩,⟨0#u32,0#u32⟩] (by simp; scalar_tac), .from [] (by simp)⟩
private def zero : Placement := ⟨0#u32,0#u64⟩
private def high : Placement := ⟨11#u32,4294967296#u64⟩
private def low : Placement := ⟨11#u32,12#u64⟩

private theorem empty : Holds file [zero,zero] := by
  refine ⟨rfl,Or.inl rfl,?_⟩
  intro i c p stored found
  have inside := (List.getElem?_eq_some_iff.mp found).choose
  change i < 2 at inside
  interval_cases i <;> simp [file] at stored found <;> subst c <;> subst p <;> exact ⟨rfl,rfl⟩

theorem shrink :
    ∃ t u, file.set 1#usize high = ok t ∧ t.at 1#usize = ok high ∧
      t.set_offset 1#usize 12#u64 = ok u ∧ u.get 0#usize = ok (some zero) ∧ u.get 1#usize = ok (some low) := by
  obtain ⟨t,put,held⟩ := CompactRows.set empty 1#usize high (by decide)
  have read := CompactRows.read held 1#usize (p := high) rfl
  obtain ⟨u,put',held'⟩ := CompactRows.set_offset held 1#usize 12#u64 (p := high) rfl
  exact ⟨t,u,put,read.1,put',CompactRows.get held' 0#usize,CompactRows.get held' 1#usize⟩

#print axioms shrink
end CompactRowsExample

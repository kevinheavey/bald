import OutputApplyTypes

/-! How the placement of an input section is encoded. The stage
statements read placements through these two functions. -/
open Aeneas Aeneas.Std Result
namespace bald_output_apply_types
open bald_layout_placement

/-- Output sections count down from the largest number. The first three
targets are a dropped section, unwind records and merged entries. -/
theorem output_exact (t : PlacementTarget) : ∃ r, t.output_section = ok r ∧
    ∀ o : bald_layout_merge_types.OutputSectionId, r = some o ↔ 2 < t.val ∧ o.val + t.val = 2^32 - 1 := by
  change Std.U32 at t
  unfold PlacementTarget.output_section PlacementTarget.MERGE
  have flip : (~~~t).val = 2^32 - 1 - t.val := by
    change (~~~t.bv).toNat = _
    rw [BitVec.toNat_not]
    rfl
  have bound := t.hBounds
  by_cases h : t > 2#u32
  · refine ⟨some (~~~t),by simp [h,lift,bald_layout_merge_types.OutputSectionId.from_u32],?_⟩
    intro o
    change Std.U32 at o
    have : 2 < t.val := by scalar_tac
    constructor
    · intro same
      cases same
      exact ⟨this,by simp only [flip]; scalar_tac⟩
    · rintro ⟨_,sum⟩
      exact congrArg some (UScalar.eq_of_val_eq (by simp only [flip]; omega))
  · refine ⟨none,by simp [h],?_⟩
    intro o
    have : ¬2 < t.val := by scalar_tac
    simp [this]

-- Without overflow checks the translation has no debug assertions.
set_option linter.unusedSimpArgs false in
/-- A merged section names its table of entries instead of an offset. -/
theorem merge_exact (p : Placement) : ∃ r, p.checked_merge_map = ok r ∧
    ∀ n : bald_layout_merge_types.MergeMapId, r = some n ↔ p.out_sec.val = 2 ∧ n.val = p.offset.val := by
  obtain ⟨t,off⟩ := p
  change Std.U32 at t
  unfold Placement.checked_merge_map Placement.merge_map PlacementTarget.MERGE
  dsimp only
  have limit : (UScalar.cast .U64 core.num.U32.MAX : Std.U64).val = 2^32 - 1 := by simp [core.num.U32.MAX]; rfl
  have wide : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32 - 1 := by
    simp [core.num.U32.MAX]
    scalar_tac
  by_cases h : t = 2#u32
  · by_cases small : off ≤ UScalar.cast .U64 core.num.U32.MAX
    · have low : off.val ≤ 2^32 - 1 := by scalar_tac
      have same : (UScalar.cast .Usize off : Std.Usize).val = off.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      refine ⟨some (UScalar.cast .U32 (UScalar.cast .Usize off : Std.Usize)),?_,?_⟩
      · have low : off.val ≤ U32.rMax := by scalar_tac
        have narrow : off.val % 2^System.Platform.numBits ≤ U32.rMax := by
          exact Nat.le_trans (Nat.mod_le ..) low
        simp [h,lift,massert,bald_layout_merge_types.MergeMapId.from_usize_unchecked,low,narrow]
      · have back : (UScalar.cast .U32 (UScalar.cast .Usize off : Std.Usize) : Std.U32).val = off.val := by
          rw [UScalar.cast_val_eq,same]
          exact Nat.mod_eq_of_lt (by scalar_tac)
        intro n
        change Std.U32 at n
        constructor
        · intro eq
          cases eq
          exact ⟨by rw [h]; rfl,back⟩
        · rintro ⟨_,eq⟩
          exact congrArg some (UScalar.eq_of_val_eq (back.trans eq.symm))
    · have high : ¬off.val ≤ U32.rMax := by scalar_tac
      refine ⟨none,by simp [h,high,lift],?_⟩
      intro n
      change Std.U32 at n
      have : ¬n.val = off.val := by
        have := n.hBounds
        scalar_tac
      simp [this]
  · refine ⟨none,by simp [h],?_⟩
    intro n
    have : ¬t.val = 2 := fun e => h (UScalar.eq_of_val_eq e)
    simp [this]

#print axioms output_exact
#print axioms merge_exact
end bald_output_apply_types

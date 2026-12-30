import PeComdatFollow
import PeComdatCases
import RunMore

/-! The object of the cases, whose sections go with others over two steps, for the theorem about them. -/
open Aeneas Aeneas.Std Result bald_pe_comdat_select PeComdatCases RunForward
namespace PeComdatRust
set_option linter.unusedSimpArgs false

theorem number_index {n : Nat} (h : n < 2^32) : bald_pe_write_types.InputSectionId.index (number n) = ok (UScalar.ofNatCore (ty := .Usize) n (below_two (by omega))) := by
  unfold bald_pe_write_types.InputSectionId.index number
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [UScalar.ofNatCore_val_eq]
  exact (UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by cases System.Platform.numBits_eq <;> simp_all)).trans (Nat.mod_eq_of_lt h)

set_option maxRecDepth 100000 in
/-- **The function, run**: section 4 goes with a copy that lost, and 5 and 7 aren't for the image. -/
theorem ran : ∃ kept', resolve_comdat_associations object roles kept = ok (.Ok (), kept') ∧ kept'.val = [true,true,false,true,false,false,true,false] := by
  unfold resolve_comdat_associations
  forward [object, roles, kept, few, calls, number_index]

/-- **The example for `follow_ok`.** -/
theorem followed : ∃ (kept' : Slice Bool) (first : List Bool), kept'.val = [true,true,false,true,false,false,true,false] ∧
    (∀ (j : Nat) b, kept.val[j]? = some b → ∃ b', first[j]? = some b' ∧ Drops object j b b') ∧
      ∀ i < roles.val.length, ∃ t, Root (up roles) i t ∧ kept'.val[i]? = first[t]? := by
  obtain ⟨kept', run, is⟩ := ran
  obtain ⟨first, -, drops, all⟩ := follow_ok rfl run
  exact ⟨kept', first, is, drops, all⟩
#print axioms followed

end PeComdatRust

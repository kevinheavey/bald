import MachoUnwindWrite

/-! The row that stops a function's unwind rules at its end. -/
open Aeneas Aeneas.Std Result bald_macho_unwind_write bald_macho_unwind_table
namespace UnwindEnd

/-- An entry and an empty one at the function's end, unless the end needs more than 32 bits. -/
theorem ended (e : UnwindEntry) (length : Std.U32) : ∃ r, UnwindEntry.with_end e length = ok r ∧
    (r = none ↔ 2 ^ 32 ≤ e.func_off.val + length.val) ∧
    ∀ p, r = some p → ∃ stop : Std.U32, stop.val = e.func_off.val + length.val ∧ p.val = [e,⟨stop,0#u32,none⟩] := by
  have sum := U32.checked_add_bv_spec e.func_off length
  unfold UnwindEntry.with_end
  cases h : U32.checked_add e.func_off length with
  | none =>
    rw [h] at sum
    have sum : Std.U32.max < e.func_off.val + length.val := sum
    refine ⟨none,by simp [lift,core.option.Try.branch,core.option.FromResidual.from_residual],?_,by simp⟩
    simp only [true_iff]
    scalar_tac
  | some z =>
    rw [h] at sum
    obtain ⟨small,is,-⟩ := sum
    refine ⟨some (Array.make 2#usize [e,⟨z,0#u32,none⟩] (by simp)),by simp only [lift,bind_ok,core.option.Try.branch],?_,?_⟩
    · simp only [reduceCtorEq,false_iff]; scalar_tac
    · rintro p ⟨⟩; exact ⟨z,is,rfl⟩

#print axioms ended
end UnwindEnd

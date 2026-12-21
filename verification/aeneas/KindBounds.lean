import Kind
import OverflowMode

/-! Check both overflow diagnostics and their priority. A table's
minimum includes the reserved prefix in both address widths. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
namespace Wasm.Kind

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

def allowed (wide : Bool) (n : Nat) : Prop := n < if wide then 2^64 else 2^32

instance (wide n) : Decidable (allowed wide n) := by unfold allowed; infer_instance

def overflow (n : Nat) : Str :=
  if n < 2^64 then toStr "32-bit function table size overflow"
  else toStr "function table size overflow"

theorem bounds (base entries : Std.U64) (wide : Bool) :
    let n := base.val + entries.val
    if allowed wide n then
      ∃ t, extent base entries wide = ok (.Ok t) ∧ t.base = base ∧ t.end.val = n
    else extent base entries wide = ok (.Err (overflow n)) := by
  have h := Std.U64.checked_add_bv_spec base entries
  simp only [extent,table.Extent.new,lift,bind_ok]
  cases add : Std.U64.checked_add base entries with
  | none =>
    rw [add] at h
    have full : ¬ base.val + entries.val < 18446744073709551616 := by scalar_tac
    have big : ¬ allowed wide (base.val + entries.val) := by
      unfold allowed;split <;> omega
    simp [big,overflow,full,core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some u =>
    rw [add] at h
    have size := h.2.1
    have fits : base.val + entries.val < 18446744073709551616 := by scalar_tac
    have width : (Std.U32.rMax < base.val + entries.val) ↔
        ¬ (base.val + entries.val < 4294967296) := by
      change (4294967295 < base.val + entries.val) ↔ _
      omega
    cases wide <;>
      simp [allowed,overflow,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        width,fits,size]
    split <;> simp_all
    rename_i small
    simp [Nat.not_le.mpr small, size]

#print axioms bounds

end Wasm.Kind

import DynOrderMir
import RecordCopy

/-! A successful size calculation returns the exact cursor. The two
overflow paths have different diagnostics in Rust. -/
open Aeneas Aeneas.Std Result bald_output_record_copy
namespace Relr.Dynamic.Order.Extracted

private theorem widen (x : Std.Usize) (fit : x.val < 2^64) :
    (UScalar.cast .U64 x).val = x.val := by
  change (UScalar.cast .U64 x).bv.toNat = _
  rw [UScalar.cast_bv_eq, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt fit

def matchesEnd (expected : Nat) (issue : Option Issue)
    (out : Result (core.result.Result Std.U64 Str)) : Prop :=
  match issue with
  | some .multiply => out = ok (.Err (toStr "relative prefix size overflows"))
  | some .addition => out = ok (.Err (toStr "relative prefix end overflows"))
  | some .wrongEnd | none => ∃ n, out = ok (.Ok n) ∧ n.val = expected

theorem cursor (start count : Std.U64) (stride : Std.Usize) (fit : stride.val < 2^64)
    (actual : Nat) :
    matchesEnd (start.val + count.val * stride.val)
      (checkEnd start.val count.val stride.val actual)
      (coverage.expected_end (start,count,stride)) := by
  let w := UScalar.cast .U64 stride
  have h : w.val = stride.val := widen stride fit
  have m := Std.U64.checked_mul_bv_spec count w
  simp only [coverage.expected_end,lift,bind_ok,checkEnd]
  change matchesEnd _ _ (do
      let r ← core.option.Option.ok_or (Std.U64.checked_mul count w) (toStr "relative prefix size overflows")
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          core.option.Option.ok_or (Std.U64.checked_add start val) (toStr "relative prefix end overflows")
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Std.U64 (core.convert.FromSame Str) residual)
  cases e : Std.U64.checked_mul count w with
  | none =>
    rw [e] at m
    rw [Std.U64.max,Std.U64.numBits] at m
    change 2^64 - 1 < count.val * w.val at m
    rw [h] at m
    rw [ite_eq_left (by omega)]
    simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      matchesEnd]
  | some n =>
    rw [e] at m
    obtain ⟨le,eq,_⟩ := m
    rw [Std.U64.max,Std.U64.numBits] at le
    change count.val * w.val ≤ 2^64 - 1 at le
    rw [h] at eq le
    rw [ite_eq_right (by omega)]
    have a := Std.U64.checked_add_bv_spec start n
    cases ea : Std.U64.checked_add start n with
    | none =>
      rw [ea] at a
      rw [Std.U64.max,Std.U64.numBits] at a
      change 2^64 - 1 < start.val + n.val at a
      rw [ite_eq_left (by omega)]
      simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,ea,matchesEnd]
    | some z =>
      rw [ea] at a
      obtain ⟨al,ae,_⟩ := a
      rw [Std.U64.max,Std.U64.numBits] at al
      change start.val + n.val ≤ 2^64 - 1 at al
      rw [ite_eq_right (by omega)]
      split <;> simp [core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,ea,matchesEnd,ae,eq]

#print axioms cursor
end Relr.Dynamic.Order.Extracted

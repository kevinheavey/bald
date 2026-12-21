import CliLimitSigned

/-! The final bound is signed 32-bit. Casting to usize wraps a negative
value modulo the pointer width, just as in the Rust driver. -/
open Aeneas Aeneas.Std Result CliCount
namespace CliLimit
set_option maxRecDepth 8192
open bald_args_spelling.numbers

def toLimit (x : Int) : Option Nat :=
  if -2^31 ≤ x ∧ x < 2^31 then some (x % 2^UScalarTy.Usize.numBits).toNat else none

def limit (bs : List Nat) : Option Nat := (readSigned bs).bind toLimit

theorem count (text : Str) :
    ∃ v, coff_error_limit text = ok v ∧ v.map UScalar.val = limit (code text) := by
  obtain ⟨v, read, val⟩ := decimalSigned text
  rw [coff_error_limit, read, bind_ok, limit, ← val]
  cases v with
  | none => exact ⟨none,by simp [core.option.Option.and_then,core.option.Option.map],rfl⟩
  | some x =>
    simp only [core.option.Option.and_then,
      coff_error_limit.closure.Insts.CoreOpsFunctionFnOnceTupleI64OptionI32.call_once,
      core.convert.num.TryFromI32I64.try_from, Option.map_some, Option.bind_some, toLimit]
    split
    · rename_i bounds
      simp only [bind_ok, core.result.Result.ok, core.option.Option.map,
        coff_error_limit.closure_1.Insts.CoreOpsFunctionFnOnceTupleI32Usize.call_once]
      simp only [Bind.bind, bind_ok]
      exact ⟨_,rfl,by rw [Option.map_some, IScalar.hcast_val_eq, Std.I32.ofInt_val_eq bounds]⟩
    · exact ⟨none,by simp [core.result.Result.ok,core.option.Option.map],rfl⟩

private theorem outside (x : Int) (h : ¬ (-2^31 ≤ x ∧ x < 2^31)) : toLimit x = none :=
  ite_eq_right h

theorem signedRange (minus : Bool) (n : Nat) :
    (signed minus n).bind toLimit = toLimit (if minus then -(n:Int) else (n:Int)) := by
  cases minus
  · change (if n < 2^63 then some (n:Int) else none).bind toLimit = toLimit (n:Int)
    by_cases small : n < 2^63
    · rw [ite_eq_left small, Option.bind_some]
    · rw [ite_eq_right small, Option.bind_none]
      exact (outside _ (by omega)).symm
  · change (if n ≤ 2^63 then some (-(n:Int)) else none).bind toLimit = toLimit (-(n:Int))
    by_cases small : n ≤ 2^63
    · rw [ite_eq_left small, Option.bind_some]
    · rw [ite_eq_right small, Option.bind_none]
      exact (outside _ (by omega)).symm

theorem accepted (x : Int) : (toLimit x).isSome = true ↔ -2^31 ≤ x ∧ x < 2^31 := by
  simp [toLimit]

end CliLimit

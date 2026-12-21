import CliLimit.Funs
import CliCountRefines

/-! The signed LLVM reader accepts one optional minus before the decimal
digits. The magnitude 2^63 is representable only with that minus. -/
open Aeneas Aeneas.Std Result CliText CliCount
namespace CliLimit
open bald_args_spelling.numbers
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1800000

def signed (minus : Bool) (n : Nat) : Option Int :=
  if minus then if n ≤ 2^63 then some (-(n : Int)) else none
  else if n < 2^63 then some (n : Int) else none

def readSigned (w : List Nat) : Option Int :=
  match w with
  | 45 :: tail => (number 10 tail).bind (signed true)
  | _ => (number 10 w).bind (signed false)

private theorem positive (m : Option Nat) :
    ∃ v, core.option.Option.and_then
        (llvm_signed.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionI64 10#u32) (m.bind wide) () =
      ok v ∧ v.map IScalar.val = m.bind (signed false) := by
  cases m with
  | none => exact ⟨none,rfl,rfl⟩
  | some n =>
    by_cases fits : n < 2^64
    · simp only [wide, fits, ↓reduceDIte, Option.bind_some, core.option.Option.and_then,
        llvm_signed.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionI64.call_once,
        core.convert.num.TryFromI64U64.try_from, UScalar.ofNatCore_val_eq]
      split <;> simp_all [bind_ok, core.result.Result.ok, signed]
      omega
    · have big : ¬ n < 2^63 := by omega
      simp only [wide, Option.bind_some, dite_eq_right fits, signed, ite_eq_right big, core.option.Option.and_then]
      exact ⟨none,rfl,rfl⟩

private theorem neg (x : Std.I64) (pos : 0 ≤ x.val) :
    ∃ y, (-. x) = ok y ∧ y.val = -x.val := by
  have small := x.hBounds
  change -2^63 ≤ x.val ∧ x.val < 2^63 at small
  have valid : IScalar.check_bounds .I64 (-x.val) := by
    simp [IScalar.check_bounds]
    omega
  simp only [HNeg.hNeg, IScalar.neg, IScalar.tryMk, IScalar.tryMkOpt, dite_eq_left valid, Result.ofOption]
  exact ⟨_,rfl,IScalar.ofInt_val_eq _⟩

private theorem negative (m : Option Nat) :
    ∃ v, (do
      let branch ← core.option.Try.branch (m.bind wide)
      match branch with
      | .Continue val =>
        let bit ← 1#u64 <<< 63#i32
        if val = bit then ok (some core.num.I64.MIN)
        else
          let r ← core.convert.num.TryFromI64U64.try_from val
          let arg ← core.result.Result.ok r
          core.option.Option.map
            (llvm_signed.closure.Insts.CoreOpsFunctionFnOnceTupleI64I64 10#u32) arg ()
      | .Break residual => core.option.FromResidual.from_residual Std.I64 residual) =
      ok v ∧ v.map IScalar.val = m.bind (signed true) := by
  cases m with
  | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],rfl⟩
  | some n =>
    by_cases fits : n < 2^64
    · have shift : 1#u64 <<< 63#i32 = ok (9223372036854775808#u64) := by rfl
      have same : UScalar.ofNatCore (ty := .U64) n fits = 9223372036854775808#u64 ↔ n = 2^63 := by
        rw [UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
        rfl
      simp only [wide, fits, ↓reduceDIte, Option.bind_some, core.option.Try.branch, bind_ok, shift, same]
      split
      · subst n
        exact ⟨_,rfl,by decide +kernel⟩
      · rename_i ne
        simp only [core.convert.num.TryFromI64U64.try_from, UScalar.ofNatCore_val_eq]
        split
        · rename_i small
          simp only [bind_ok, core.result.Result.ok, core.option.Option.map,
            llvm_signed.closure.Insts.CoreOpsFunctionFnOnceTupleI64I64.call_once]
          obtain ⟨y,r,e⟩ := neg (Std.I64.ofIntCore (n:Int)
            (show -(2:Int)^63 ≤ (n:Int) ∧ (n:Int) < 2^63 by omega)) (by simp)
          simp only [r,Bind.bind, bind_ok]
          refine ⟨_,rfl,?_⟩
          simp only [Option.map_some, signed, ↓reduceIte, small.le, e, Std.I64.ofInt_val_eq]
        · have big : ¬ n ≤ 2^63 := by omega
          exact ⟨none,by simp [core.result.Result.ok,core.option.Option.map],
            by simp only [signed, ↓reduceIte, big, Option.map_none]⟩
    · have big : ¬ n ≤ 2^63 := by omega
      rw [show (some n).bind wide = none by simp only [Option.bind_some, wide, dite_eq_right fits]]
      exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],
        by simp only [Option.bind_some, signed, ↓reduceIte, big, Option.map_none]⟩

theorem decimalSigned (s : Str) :
    ∃ v, llvm_signed 10#u32 s = ok v ∧ v.map IScalar.val = readSigned (code s) := by
  have dash : core.str.pattern.character '-' = [45#u8] := by decide +kernel
  rw [llvm_signed, stripByte s '-' _ dash, bind_ok]
  cases h : Slice.val s with
  | nil =>
    simp only [bytes, h, List.head?_nil, reduceCtorEq, ↓reduceIte, llvm_unsigned, CliCount.decimal,
      bind_ok, CliCount.code, List.map_nil, readSigned]
    exact positive _
  | cons x xs =>
    by_cases hx : x = 45#u8
    · subst x
      simp only [bytes, h, List.head?_cons, ↓reduceIte, llvm_unsigned, CliCount.decimal, bind_ok,
        CliCount.code, List.map_cons, Str.dropBytes, List.drop_succ_cons, List.drop_zero]
      simpa only [Bind.bind, show (45#u8).val = 45 by rfl, readSigned, Slice.from_val]
        using! negative (number 10 (xs.map UScalar.val))
    · have neq : x.val ≠ 45 := mt (UScalar.eq_equiv x 45#u8).mpr hx
      simp only [bytes, h, List.head?_cons, Option.some.injEq, hx, ↓reduceIte, llvm_unsigned,
        CliCount.decimal, bind_ok, CliCount.code, List.map_cons]
      rw [show readSigned (x.val :: xs.map UScalar.val) =
          (number 10 (x.val :: xs.map UScalar.val)).bind (signed false) by
            unfold readSigned
            split <;> simp_all]
      exact positive _

end CliLimit

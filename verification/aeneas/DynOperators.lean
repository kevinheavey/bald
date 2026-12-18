import ScriptOperators.Funs
import DynPlaceScriptMir

open Aeneas Aeneas.Std Result bald_script_operators

namespace Relr.Dynamic.Place.Script.Extracted

def value : core.result.Result Std.U64 bald_error.Diagnostic → Option Nat
  | .Ok x => some x.val
  | .Err _ => none

def index : BinOp → Nat
  | .Add => 0 | .Sub => 1 | .Mul => 2 | .Div => 3 | .Mod => 4
  | .Shl => 5 | .Shr => 6 | .And => 7 | .Or => 8 | .Xor => 9
  | .AndAnd => 10 | .OrOr => 11 | .Eq => 12 | .Ne => 13
  | .Lt => 14 | .Gt => 15 | .Le => 16 | .Ge => 17

theorem align (x a : Std.U64) :
    align_n x a ⦃ r => r.val = Mir.align x.val a.val ⦄ := by
  unfold align_n
  split
  · simp only [WP.spec_ok, Mir.align]
    rw [ite_eq_left (by scalar_tac)]
  · have large : ¬ a.val ≤ 1 := by scalar_tac
    step*
    simp [*, Mir.align, bound, Std.U64.size, Std.U64.numBits]

theorem validPower (x : Std.U64) : valid x.val ↔ x.val.isPowerOfTwo := by
  have h : x.val < bound := x.bv.isLt
  rw [← Nat.isPowerOfTwo'_iff]
  simp only [valid, Nat.isPowerOfTwo', h, decide_true, Bool.and_true, beq_iff_eq, decide_eq_true_eq]
  exact eq_comm

theorem legal (lld : Bool) (x : Std.U64) :
    alignment x lld ⦃ r => value r =
      if Mir.legal lld x.val then some x.val else none ⦄ := by
  simp [alignment, Mir.legal, value, core.num.U64.is_power_of_two,
    UScalar.is_power_of_two, validPower, core.convert.IntoFrom.into,
    bald_error.Diagnostic.Insts.CoreConvertFromShared0Str.from]
  split_ifs <;> simp_all

theorem shift (y : Std.U64) :
    (UScalar.cast .U32 y).val % 64 = y.val % 64 := by
  change (UScalar.cast .U32 y).bv.toNat % 64 = _
  rw [UScalar.cast_bv_eq, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]
  rfl

theorem asSigned (x : Std.U64) : (UScalar.hcast .I64 x).bv = x.bv := by
  rw [UScalar.hcast_bv_eq]
  exact BitVec.setWidth_eq _

theorem asWord (x : Std.I64) : (IScalar.hcast .U64 x).bv = x.bv := by
  rw [IScalar.hcast_bv_eq]
  exact BitVec.signExtend_eq _

set_option maxHeartbeats 2000000 in
theorem binary (lld : Bool) (op : BinOp) (x y : Std.U64) :
    bald_script_operators.eval lld op x y
      ⦃ r => value r = Mir.binary lld x.val y.val (index op) ⦄ := by
  cases op <;> simp [lift, WP.spec_ok, bald_script_operators.eval, value, Mir.binary, index,
    Mir.bit, bound, Std.U64.size, Std.U64.numBits, core.convert.num.FromU64Bool.from]

  case Sub =>
    have h : y.val < 2^64 := y.bv.isLt
    congr 1
    omega
  case Shl =>
    change (core.num.U64.wrapping_shl x _).bv.toNat = _
    rw [core.num.U64.wrapping_shl_bv_eq, shift]
    exact BitVec.toNat_shiftLeft (x := x.bv) (n := y.val % 64)
  case Shr =>
    change (core.num.U64.wrapping_shr x _).bv.toNat = _
    rw [core.num.U64.wrapping_shr_bv_eq, shift]
    exact BitVec.toNat_ushiftRight x.bv (y.val % 64)
  case Div | Mod =>
    by_cases zero : y = 0#u64
    · subst y
      simp [bald_error.Diagnostic.invalid_input_cause]
    · have ne : y.val ≠ 0 := by scalar_tac
      have bits : y.bv ≠ 0 := by
        intro h
        apply ne
        change y.bv.toNat = 0
        rw [h]
        rfl
      cases lld
      · simp only [zero, ne, Bool.false_eq_true, ↓reduceIte]
        step*
        change some (IScalar.hcast .U64 i2).bv.toNat = _
        rw [asWord, i2_post]
        simp only [Std.I64.bv, asSigned]
      · simp only [zero, ne, ↓reduceIte]
        step*
  case AndAnd | OrOr =>
    by_cases a : x.val = 0 <;> by_cases b : y.val = 0 <;> simp [a,b]
  all_goals split_ifs <;> scalar_tac

#print axioms binary
#print axioms align
#print axioms legal

end Relr.Dynamic.Place.Script.Extracted

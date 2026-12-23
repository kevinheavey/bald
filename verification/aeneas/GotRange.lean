import Straight
import GotReach

/-! When a relaxed GOT load reaches its target, and why the scan between two
layouts can use narrower limits than the final write. -/
open Aeneas Aeneas.Std Result bald_got_reach bald_got_reach.bald_x86_got_relax
set_option linter.unusedSimpArgs false

namespace Got.Range

deriving instance DecidableEq for GotUse, Prefix
instance : DecidableEq Relaxation := inferInstanceAs (DecidableEq Prefix)
deriving instance DecidableEq for GotReach

/-- Within a signed 32-bit field, and `margin` inside it at both ends. -/
def Near (margin v : Int) : Prop := -2 ^ 31 + margin ≤ v ∧ v < 2 ^ 31 - margin

instance (m v : Int) : Decidable (Near m v) := inferInstanceAs (Decidable (_ ∧ _))

/-- The ALU forms, which no `lea` or direct branch can replace. -/
def Arithmetic (kind : GotUse) : Prop := kind = .RelaxAluToImmediate ∨ kind = .RelaxAlu32ToImmediate

/-- The target as an immediate operand: a 64-bit form extends its sign. -/
def Constant (margin : Int) (kind : GotUse) (symbol : Int) : Prop :=
  match kind with
  | .RelaxMovToLea | .RelaxAluToImmediate => Near margin symbol
  | .RelaxMov32ToLea | .RelaxAlu32ToImmediate => 0 ≤ symbol ∧ symbol < 2 ^ 32
  | _ => False

/-- The displacement, which wraps at 64 bits like the program's own addresses. -/
def distance (symbol addend place : Int) : Int := (symbol + addend - place).bmod (2 ^ 64)

def Direct (margin : Int) (kind : GotUse) (d : Int) : Prop := ¬ Arithmetic kind ∧ Near margin d

/-- What the relocation type promises about the prefix. GOTPCREL promises nothing. -/
def promise (rtype : Nat) : Option Prefix :=
  if rtype = 41 then some .None else if rtype = 42 then some .Rex else if rtype = 43 then some .Rex2 else none

instance (k : GotUse) : Decidable (Arithmetic k) := by
  cases k <;> first | exact isTrue (.inl rfl) | exact isTrue (.inr rfl) | exact isFalse (by rintro (h | h) <;> cases h)
instance (m : Int) (k : GotUse) (s : Int) : Decidable (Constant m k s) := by
  cases k <;> simp only [Constant] <;> infer_instance
instance (m : Int) (k : GotUse) (d : Int) : Decidable (Direct m k d) := inferInstanceAs (Decidable (_ ∧ _))

/-- The decision: an immediate for an absolute target or one out of reach, if the image has a fixed address. -/
def settle (margin : Int) (kind : GotUse) (rtype : Nat) (pic absolute : Bool) (symbol d : Int) : GotReach :=
  match (if pic = false ∧ Constant margin kind symbol ∧ (absolute = true ∨ ¬ Direct margin kind d) then promise rtype
    else none) with
  | some p => .Immediate p
  | none => if Direct margin kind d then .PcRelative else .Slot

theorem promised (rtype : Std.U32) : Relaxation.for_relocation rtype = ok (promise rtype.val) := by
  unfold Relaxation.for_relocation
  split
  · rfl
  · rfl
  · rfl
  · rename_i a b c
    have a : ¬ rtype.val = 41 := fun e => a ((UScalar.eq_equiv _ _).mpr e)
    have b : ¬ rtype.val = 42 := fun e => b ((UScalar.eq_equiv _ _).mpr e)
    have c : ¬ rtype.val = 43 := fun e => c ((UScalar.eq_equiv _ _).mpr e)
    simp [promise, a, b, c]

private theorem near_exact (margin v : Std.I64) (range : 0 ≤ margin.val ∧ margin.val ≤ 2 ^ 30) :
    gotpcrel_reach.closure.Insts.CoreOpsFunctionFnTupleI64Bool.call margin () v = ok (decide (Near margin.val v.val)) := by
  have edge : (1#i64 <<< 31#i32 : Result Std.I64) = ok 2147483648#i64 := by
    rfl
  have edge' : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 31#i32) = 2147483648#i64 := by decide +kernel
  have under : (-. 2147483648#i64 : Result Std.I64) = ok (-2147483648)#i64 := by rfl
  have under' : Std.I64.wrapping_neg 2147483648#i64 = (-2147483648)#i64 := by decide +kernel
  have low : ((-2147483648)#i64 : Std.I64).val = -2 ^ 31 := by decide +kernel
  have high : (2147483648#i64 : Std.I64).val = 2 ^ 31 := by decide +kernel
  obtain ⟨x, rx, wx, vx⟩ := Straight.plusI64 (-2147483648)#i64 margin (by omega) (by omega)
  obtain ⟨y, ry, wy, vy⟩ := Straight.minusI64 2147483648#i64 margin (by omega) (by omega)
  unfold gotpcrel_reach.closure.Insts.CoreOpsFunctionFnTupleI64Bool.call
  simp only [edge, edge', under, under', lift, bind_ok, bind_tc_ok, rx, wx, ry, wy, IScalar.le_equiv, IScalar.lt_equiv,
    vx, vy, low, high]
  by_cases h : -2 ^ 31 + margin.val ≤ v.val <;> simp only [h, Near, ite_true, ite_false, true_and, false_and, decide_false]

private theorem word (s : Std.I64) : ∃ r, core.convert.num.TryFromU32I64.try_from s = ok r ∧
    core.result.Result.is_ok r = ok (decide (0 ≤ s.val ∧ s.val < 2 ^ 32)) := by
  unfold core.convert.num.TryFromU32I64.try_from
  by_cases h : 0 ≤ s.val ∧ s.val < 2 ^ 32
  · rw [dite_eq_left h]; exact ⟨_, rfl, by simp only [core.result.Result.is_ok, h, and_self, decide_true]⟩
  · rw [dite_eq_right h]; exact ⟨_, rfl, by simp only [core.result.Result.is_ok, h, decide_false]⟩

private theorem apart (s a p : Std.I64) :
    (core.num.I64.wrapping_sub (core.num.I64.wrapping_add s a) p).val = distance s.val a.val p.val := by
  have add : (core.num.I64.wrapping_add s a).val = (s.val + a.val).bmod (2 ^ 64) := by
    change (s.bv + a.bv).toInt = _
    rw [BitVec.toInt_add]; rfl
  have sub : ∀ x : Std.I64, (core.num.I64.wrapping_sub x p).val = (x.val - p.val).bmod (2 ^ 64) := by
    intro x
    change (x.bv - p.bv).toInt = _
    rw [BitVec.toInt_sub]; rfl
  rw [sub, add, distance]
  simp

theorem reach_exact (margin : Std.I64) (kind : GotUse) (rtype : Std.U32) (pic absolute : Bool) (s a p : Std.I64)
    (range : 0 ≤ margin.val ∧ margin.val ≤ 2 ^ 30) : gotpcrel_reach margin kind rtype pic absolute (s, a, p) =
    ok (settle margin.val kind rtype.val pic absolute s.val (distance s.val a.val p.val)) := by
  obtain ⟨u, run, wordy⟩ := word s
  unfold gotpcrel_reach
  simp only [uncurry, lift, bind_ok, bind_tc_ok, near_exact margin _ range, apart, promised]
  generalize distance s.val a.val p.val = d
  unfold settle
  cases hq : promise rtype.val <;> cases kind <;> cases pic <;> cases absolute <;>
    simp only [Constant, Direct, Arithmetic, run, wordy, bind_ok, bind_tc_ok, reduceCtorEq, or_self, or_true, true_or, or_false,
      false_or, not_true_eq_false, not_false_eq_true, true_and, false_and, and_false, and_true, ite_true, ite_false,
      decide_eq_true_eq, Bool.false_eq_true, Bool.true_eq_false] <;>
    by_cases h : Near margin.val d <;> by_cases k : Near margin.val s.val <;>
    by_cases w : 0 ≤ s.val ∧ s.val < 2 ^ 32 <;>
    first
      | rfl
      | (simp only [h, k, w, bind_ok, bind_tc_ok, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
          ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, ite_self]; done)
      | (simp only [h, k, w, bind_ok, bind_tc_ok, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
          ite_true, ite_false, decide_true, decide_false, Bool.false_eq_true, ite_self]; rfl)

#print axioms reach_exact

end Got.Range

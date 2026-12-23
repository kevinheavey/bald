import Aeneas
import Mathlib.Tactic.IntervalCases

/-! Evaluate branch-free bit code in both overflow modes. A shift by a
constant below the word size cannot fail, so the checked and wrapping
translations reduce to the same bit-vector expression. -/
open Aeneas Aeneas.Std Result
namespace Straight

theorem shl {t} (x : UScalar t) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < t.numBits) :
    x <<< s = ok ⟨x.bv <<< s.toNat⟩ := by
  change UScalar.shiftLeft_IScalar x s = _
  simp only [UScalar.shiftLeft_IScalar,UScalar.shiftLeft,h,ite_true]
  rfl

theorem shr {t} (x : UScalar t) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < t.numBits) :
    x >>> s = ok ⟨x.bv >>> s.toNat⟩ := by
  change UScalar.shiftRight_IScalar x s = _
  simp only [UScalar.shiftRight_IScalar,UScalar.shiftRight,h,ite_true]
  rfl

theorem sar {t} (x : IScalar t) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < t.numBits) :
    x >>> s = ok ⟨x.bv.sshiftRight s.toNat⟩ := by
  change IScalar.shiftRight_IScalar x s = _
  simp only [IScalar.shiftRight_IScalar,IScalar.shiftRight,h,ite_true]

theorem sal {t} (x : IScalar t) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < t.numBits) :
    x <<< s = ok ⟨x.bv <<< s.toNat⟩ := by
  change IScalar.shiftLeft_IScalar x s = _
  simp only [IScalar.shiftLeft_IScalar,IScalar.shiftLeft,h,ite_true]
  rfl

private theorem count (s : Std.I32) (n : Nat) (h : 0 ≤ s.val ∧ s.toNat < n) :
    (IScalar.hcast .U32 s).val % n = s.toNat := by
  have hi : s.val < 2 ^ UScalarTy.U32.numBits := by scalar_tac
  rw [IScalar.hcast_val_eq,Int.emod_eq_of_lt h.1 hi]
  exact Nat.mod_eq_of_lt h.2

theorem shlU16 (x : Std.U16) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 16) :
    Std.U16.wrapping_shl x (IScalar.hcast .U32 s) = ⟨x.bv <<< s.toNat⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.shiftLeft _ = _
  exact congrArg x.bv.shiftLeft (count s 16 h)

theorem shlU32 (x : Std.U32) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 32) :
    Std.U32.wrapping_shl x (IScalar.hcast .U32 s) = ⟨x.bv <<< s.toNat⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.shiftLeft _ = _
  exact congrArg x.bv.shiftLeft (count s 32 h)

theorem shrU32 (x : Std.U32) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 32) :
    Std.U32.wrapping_shr x (IScalar.hcast .U32 s) = ⟨x.bv >>> s.toNat⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.ushiftRight _ = _
  exact congrArg x.bv.ushiftRight (count s 32 h)

theorem shlU64 (x : Std.U64) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 64) :
    Std.U64.wrapping_shl x (IScalar.hcast .U32 s) = ⟨x.bv <<< s.toNat⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.shiftLeft _ = _
  exact congrArg x.bv.shiftLeft (count s 64 h)

theorem shlU128 (x : Std.U128) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 128) :
    Std.U128.wrapping_shl x (IScalar.hcast .U32 s) = ⟨x.bv <<< s.toNat⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.shiftLeft _ = _
  exact congrArg x.bv.shiftLeft (count s 128 h)

theorem shrU64 (x : Std.U64) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 64) :
    Std.U64.wrapping_shr x (IScalar.hcast .U32 s) = ⟨x.bv >>> s.toNat⟩ := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.ushiftRight _ = _
  exact congrArg x.bv.ushiftRight (count s 64 h)

theorem shlI64 (x : Std.I64) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 64) :
    Std.I64.wrapping_shl x (IScalar.hcast .U32 s) = ⟨x.bv <<< s.toNat⟩ := by
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.shiftLeft _ = _
  exact congrArg x.bv.shiftLeft (count s 64 h)

theorem shrI64 (x : Std.I64) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 64) :
    Std.I64.wrapping_shr x (IScalar.hcast .U32 s) = ⟨x.bv.sshiftRight s.toNat⟩ := by
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.sshiftRight _ = _
  exact congrArg x.bv.sshiftRight (count s 64 h)

theorem shlI32 (x : Std.I32) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 32) :
    Std.I32.wrapping_shl x (IScalar.hcast .U32 s) = ⟨x.bv <<< s.toNat⟩ := by
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.shiftLeft _ = _
  exact congrArg x.bv.shiftLeft (count s 32 h)

theorem shrI32 (x : Std.I32) (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 32) :
    Std.I32.wrapping_shr x (IScalar.hcast .U32 s) = ⟨x.bv.sshiftRight s.toNat⟩ := by
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  change x.bv.sshiftRight _ = _
  exact congrArg x.bv.sshiftRight (count s 32 h)

theorem shlBy {t} (x : UScalar t) (s : Std.U32) (h : s.val < t.numBits) :
    x <<< s = ok ⟨x.bv <<< s.val⟩ := by
  change UScalar.shiftLeft x s.val = _
  simp only [UScalar.shiftLeft,h,ite_true]
  rfl

theorem shrBy {t} (x : UScalar t) (s : Std.U32) (h : s.val < t.numBits) :
    x >>> s = ok ⟨x.bv >>> s.val⟩ := by
  change UScalar.shiftRight x s.val = _
  simp only [UScalar.shiftRight,h,ite_true]
  rfl

theorem shrU32By (x : Std.U32) (s : Std.U32) (h : s.val < 32) :
    Std.U32.wrapping_shr x s = ⟨x.bv >>> s.val⟩ :=
  (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt h))

theorem salBy {t} (x : IScalar t) (s : Std.U32) (h : s.val < t.numBits) :
    x <<< s = ok ⟨x.bv <<< s.val⟩ := by
  change IScalar.shiftLeft x s.val = _
  simp only [IScalar.shiftLeft,h,ite_true]
  rfl

theorem shlU64By (x : Std.U64) (s : Std.U32) (h : s.val < 64) :
    Std.U64.wrapping_shl x s = ⟨x.bv <<< s.val⟩ :=
  (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.shiftLeft (Nat.mod_eq_of_lt h))

theorem shlI64By (x : Std.I64) (s : Std.U32) (h : s.val < 64) :
    Std.I64.wrapping_shl x s = ⟨x.bv <<< s.val⟩ :=
  (IScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.shiftLeft (Nat.mod_eq_of_lt h))

private theorem total {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ v, m = ok v := by
  cases m with
  | ret v => exact ⟨v,rfl⟩
  | vis e k => simp at h
  | div => simp at h

/-- Split a specification into the result and its property. -/
theorem result {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ v, m = ok v ∧ p v := by
  obtain ⟨v,run⟩ := total h
  rw [run,WP.spec_ok] at h
  exact ⟨v,run,h⟩

/-- Step over a computation whose value is known. -/
theorem pass {α β} {r : Result α} {x : α} (run : r = ok x) (f : α → Result β) : (r >>= f) = f x := by
  rw [run]; simp

/-- An overflow check that holds. -/
theorem holds (p : Prop) [Decidable p] (h : p) : massert p = ok () := by
  simp only [massert,h,ite_true]

theorem add {t} (x y : UScalar t) (h : x.val + y.val ≤ UScalar.max t) : x + y = ok ⟨x.bv + y.bv⟩ := by
  obtain ⟨z,run⟩ := total (UScalar.add_spec h)
  have := UScalar.add_equiv x y
  rw [run] at this ⊢
  exact congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr this.2.2)

theorem sub {t} (x y : UScalar t) (h : y.val ≤ x.val) : x - y = ok ⟨x.bv - y.bv⟩ := by
  obtain ⟨z,run⟩ := total (UScalar.sub_spec h)
  have := UScalar.sub_equiv x y
  rw [run] at this ⊢
  exact congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr this.2.2)

theorem mul {t} (x y : UScalar t) (h : x.val * y.val ≤ UScalar.max t) : x * y = ok ⟨x.bv * y.bv⟩ := by
  obtain ⟨z,run⟩ := total (UScalar.mul_spec h)
  have spec := UScalar.mul_equiv x y
  change UScalar.mul x y = ok z at run
  rw [run] at spec
  have e : z = ⟨x.bv * y.bv⟩ := (UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2
  rw [← e]
  exact run

theorem addI {t} (x y : IScalar t) (lo : IScalar.min t ≤ x.val + y.val) (hi : x.val + y.val ≤ IScalar.max t) :
    x + y = ok ⟨x.bv + y.bv⟩ := by
  obtain ⟨z,run⟩ := total (IScalar.add_spec lo hi)
  have := IScalar.add_equiv x y
  rw [run] at this ⊢
  exact congrArg ok ((IScalar.eq_equiv_bv_eq _ _).mpr this.2.2)

/-! Checked and wrapping arithmetic agree in range. Each lemma names the
common result, so a proof rewrites whichever form its translation has. -/

private theorem plus {t} (x y : UScalar t) (h : x.val + y.val ≤ UScalar.max t) :
    x + y = ok ⟨x.bv + y.bv⟩ ∧ (⟨x.bv + y.bv⟩ : UScalar t).val = x.val + y.val := by
  have run := add x y h
  have := UScalar.add_equiv x y
  rw [run] at this
  exact ⟨run,this.2.1⟩

private theorem minus {t} (x y : UScalar t) (h : y.val ≤ x.val) :
    x - y = ok ⟨x.bv - y.bv⟩ ∧ (⟨x.bv - y.bv⟩ : UScalar t).val = x.val - y.val := by
  have run := sub x y h
  have := UScalar.sub_equiv x y
  rw [run] at this
  have := this.2.1
  exact ⟨run,by omega⟩

private theorem times {t} (x y : UScalar t) (h : x.val * y.val ≤ UScalar.max t) :
    x * y = ok ⟨x.bv * y.bv⟩ ∧ (⟨x.bv * y.bv⟩ : UScalar t).val = x.val * y.val := by
  have run := mul x y h
  have := UScalar.mul_equiv x y
  change UScalar.mul x y = _ at run
  rw [run] at this
  exact ⟨run,this.2.1⟩

theorem plusSize (x y : Std.Usize) (h : x.val + y.val ≤ Std.Usize.max) : ∃ z, x + y = ok z ∧
    Std.Usize.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  obtain ⟨run,v⟩ := plus x y (by scalar_tac)
  exact ⟨_,run,rfl,v⟩

theorem plus64 (x y : Std.U64) (h : x.val + y.val ≤ Std.U64.max) : ∃ z, x + y = ok z ∧
    Std.U64.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  obtain ⟨run,v⟩ := plus x y (by scalar_tac)
  exact ⟨_,run,rfl,v⟩

theorem plus32 (x y : Std.U32) (h : x.val + y.val ≤ Std.U32.max) : ∃ z, x + y = ok z ∧
    Std.U32.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  obtain ⟨run,v⟩ := plus x y (by scalar_tac)
  exact ⟨_,run,rfl,v⟩

theorem minusSize (x y : Std.Usize) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧
    Std.Usize.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  obtain ⟨run,v⟩ := minus x y (by exact h)
  exact ⟨_,run,rfl,v⟩

theorem minus64 (x y : Std.U64) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧
    Std.U64.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  obtain ⟨run,v⟩ := minus x y (by exact h)
  exact ⟨_,run,rfl,v⟩

theorem minus16 (x y : Std.U16) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧
    Std.U16.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  obtain ⟨run,v⟩ := minus x y (by exact h)
  exact ⟨_,run,rfl,v⟩

theorem minus32 (x y : Std.U32) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧
    Std.U32.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  obtain ⟨run,v⟩ := minus x y (by exact h)
  exact ⟨_,run,rfl,v⟩

theorem timesSize (x y : Std.Usize) (h : x.val * y.val ≤ Std.Usize.max) : ∃ z, x * y = ok z ∧
    Std.Usize.wrapping_mul x y = z ∧ z.val = x.val * y.val := by
  obtain ⟨run,v⟩ := times x y (by scalar_tac)
  exact ⟨_,run,rfl,v⟩

theorem times64 (x y : Std.U64) (h : x.val * y.val ≤ Std.U64.max) : ∃ z, x * y = ok z ∧
    Std.U64.wrapping_mul x y = z ∧ z.val = x.val * y.val := by
  obtain ⟨run,v⟩ := times x y (by scalar_tac)
  exact ⟨_,run,rfl,v⟩

theorem times32 (x y : Std.U32) (h : x.val * y.val ≤ Std.U32.max) : ∃ z, x * y = ok z ∧
    Std.U32.wrapping_mul x y = z ∧ z.val = x.val * y.val := by
  obtain ⟨run,v⟩ := times x y (by scalar_tac)
  exact ⟨_,run,rfl,v⟩

theorem plusI64 (x y : Std.I64) (lo : -2 ^ 63 ≤ x.val + y.val) (hi : x.val + y.val < 2 ^ 63) : ∃ z, x + y = ok z ∧
    Std.I64.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have lo' : IScalar.min .I64 ≤ x.val + y.val := by rw [IScalar.min]; exact lo
  have hi' : x.val + y.val ≤ IScalar.max .I64 := by rw [IScalar.max]; change _ ≤ (2 : Int) ^ 63 - 1; omega
  obtain ⟨z,run,v⟩ := result (IScalar.add_spec lo' hi')
  have made := addI x y lo' hi'
  rw [run] at made
  have made : z = ⟨x.bv + y.bv⟩ := by simpa using made
  exact ⟨z,run,made.symm,v⟩

theorem minusI64 (x y : Std.I64) (lo : -2 ^ 63 ≤ x.val - y.val) (hi : x.val - y.val < 2 ^ 63) : ∃ z, x - y = ok z ∧
    Std.I64.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  have lo' : IScalar.min .I64 ≤ x.val - y.val := by rw [IScalar.min]; exact lo
  have hi' : x.val - y.val ≤ IScalar.max .I64 := by rw [IScalar.max]; change _ ≤ (2 : Int) ^ 63 - 1; omega
  obtain ⟨z,run,v⟩ := result (IScalar.sub_spec lo' hi')
  have same := IScalar.sub_equiv x y
  rw [run] at same
  exact ⟨z,run,((IScalar.eq_equiv_bv_eq _ _).mpr same.2.2).symm,v⟩

theorem minusI128 (x y : Std.I128) (lo : -2 ^ 127 ≤ x.val - y.val) (hi : x.val - y.val < 2 ^ 127) : ∃ z, x - y = ok z ∧
    Std.I128.wrapping_sub x y = z ∧ z.val = x.val - y.val := by
  have lo' : IScalar.min .I128 ≤ x.val - y.val := by rw [IScalar.min]; exact lo
  have hi' : x.val - y.val ≤ IScalar.max .I128 := by rw [IScalar.max]; change _ ≤ (2 : Int) ^ 127 - 1; omega
  obtain ⟨z,run,v⟩ := result (IScalar.sub_spec lo' hi')
  have same := IScalar.sub_equiv x y
  rw [run] at same
  exact ⟨z,run,((IScalar.eq_equiv_bv_eq _ _).mpr same.2.2).symm,v⟩

theorem bvAnd {t} (x y : UScalar t) : (x &&& y).bv = x.bv &&& y.bv := rfl
theorem bvOr {t} (x y : UScalar t) : (x ||| y).bv = x.bv ||| y.bv := rfl
theorem bvXor {t} (x y : UScalar t) : (x ^^^ y).bv = x.bv ^^^ y.bv := rfl
theorem bvNot {t} (x : UScalar t) : (~~~x).bv = ~~~x.bv := rfl
theorem bvMk {t} (x : BitVec t.numBits) : (UScalar.mk x : UScalar t).bv = x := rfl
theorem bvMkI {t} (x : BitVec t.numBits) : (IScalar.mk x : IScalar t).bv = x := rfl
theorem bvHcast {t} (u : UScalarTy) (x : IScalar t) : (IScalar.hcast u x).bv = x.bv.signExtend u.numBits := rfl
theorem bvHcastU {t} (u : IScalarTy) (x : UScalar t) : (UScalar.hcast u x).bv = x.bv.setWidth u.numBits := rfl
theorem bvCast {t} (u : UScalarTy) (x : UScalar t) : (UScalar.cast u x).bv = x.bv.setWidth u.numBits := rfl

/-- `1 << s` as a size, such as that of the pieces that threads take. -/
theorem sizeOne (s : Std.I32) (h : 0 ≤ s.val ∧ s.toNat < 32) : ∃ n : Std.Usize, 1#usize <<< s = ok n ∧ n.val = 2^s.toNat := by
  have wide : s.toNat < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
  refine ⟨_,shl _ _ ⟨h.1,wide⟩,?_⟩
  change ((1#usize : Std.Usize).bv <<< s.toNat).toNat = _
  have one : (1#usize : Std.Usize).bv.toNat = 1 := rfl
  rw [BitVec.toNat_shiftLeft,one,Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) wide)

end Straight

/-- Reduce branch-free code to `ok` of its shifts and masks. -/
macro "straight" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := decide) only [$fs,*, lift, bind_ok, Straight.shl, Straight.shr, Straight.sar, Straight.sal,
    Straight.shlU32, Straight.shrU32, Straight.shlU64, Straight.shrU64, Straight.shlI64, Straight.shrI64,
    Straight.shlI32, Straight.shrI32, Straight.holds]
  try rfl))

/-- Prove an equation between bit vectors of literal width one bit at a time.
The hypothesis supplies any bit of the inputs the equation relies on. -/
macro "bitwise" "[" fs:Lean.Parser.Tactic.simpLemma,* "]" "using" e:term : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [$fs,*, Straight.bvAnd, Straight.bvOr, Straight.bvNot, Straight.bvMk, Straight.bvMkI, Straight.bvHcast, Straight.bvHcastU, Straight.bvCast,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases k <;> first
    | (simp [BitVec.getLsbD_signExtend, BitVec.getElem_signExtend, BitVec.getElem_sshiftRight]; done)
    | simpa [BitVec.getLsbD_signExtend, BitVec.getElem_signExtend, BitVec.getElem_sshiftRight] using $e))
macro "bitwise" "using" e:term : tactic => `(tactic| bitwise [Straight.bvAnd] using $e)

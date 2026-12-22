import LeFields
import ElfIncrEndbrScalar

/-! An x86-64 relocation field repaired in place holds what a fresh link would write there. -/
open Aeneas Aeneas.Std Result bald_elf_incr_endbr_scalar
open bald_elf_incr_endbr_scalar.numeric (Scalar)
namespace ScalarWord

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The signed value of a four-byte field. -/
def signed (w : Nat) : Int := if w < 2 ^ 31 then w else w - 2 ^ 32

/-- The field `w` stands for the address `v`, which the processor takes modulo 2^64. -/
def Holds (s : Scalar) (v : Int) (w : Nat) : Prop :=
  match s with
  | .Absolute64 | .Relative64 => w < 2 ^ 64 ∧ (v - w) % 2 ^ 64 = 0
  | .Unsigned32 => w < 2 ^ 32 ∧ (v - w) % 2 ^ 64 = 0
  | .Signed32 | .Relative32 => w < 2 ^ 32 ∧ (v - signed w) % 2 ^ 64 = 0

def Relative : Scalar → Bool
  | .Relative64 | .Relative32 => true
  | _ => false

def bytes : Scalar → Nat
  | .Absolute64 | .Relative64 => 8
  | _ => 4

/-- The x86-64 relocation types with a scalar field, by number. -/
def named : Nat → Option Scalar
  | 1 => some .Absolute64
  | 24 => some .Relative64
  | 10 => some .Unsigned32
  | 11 => some .Signed32
  | 2 | 4 => some .Relative32
  | _ => none

theorem width (s : Scalar) : ∃ n, s.width = ok n ∧ n.val = bytes s := by
  cases s <;> exact ⟨_,rfl,rfl⟩

theorem low {t : IScalarTy} (u : UScalarTy) (x : IScalar t) (h : u.numBits ≤ t.numBits) :
    ((IScalar.hcast u x).val : Int) = x.val % 2 ^ u.numBits := by
  change ((x.bv.signExtend u.numBits).toNat : Int) = x.bv.toInt % 2 ^ u.numBits
  rw [BitVec.signExtend_eq_setWidth_of_le _ h,BitVec.toNat_setWidth,BitVec.toInt_eq_toNat_bmod]
  have : ((2 ^ u.numBits : Nat) : Int) ∣ ((2 ^ t.numBits : Nat) : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 h
  rw [← Int.emod_emod_of_dvd (Int.bmod _ _) (by exact_mod_cast this : (2 ^ u.numBits : Int) ∣ ((2 ^ t.numBits : Nat) : Int)),
    Int.bmod_emod,Int.emod_emod_of_dvd _ (by exact_mod_cast this)]
  push_cast; rfl

theorem half (x : Std.U64) : (UScalar.hcast .I64 x).val = if x.val < 2 ^ 63 then (x.val : Int) else x.val - 2 ^ 64 := by
  change (x.bv.setWidth 64).toInt = _
  rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond]
  change (if 2 * x.val < 2 ^ 64 then _ else _) = _
  split_ifs <;> first | rfl | omega

theorem half32 (x : Std.U64) (h : x.val < 2 ^ 32) : (UScalar.hcast .I32 x).val = signed x.val := by
  change (x.bv.setWidth 32).toInt = _
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth]
  change (if 2 * (x.val % 2 ^ 32) < 2 ^ 32 then ((x.val % 2 ^ 32 : Nat) : Int) else (x.val % 2 ^ 32 : Nat) - _) = _
  simp only [Nat.mod_eq_of_lt h,signed]
  split_ifs <;> first | rfl | omega

theorem less (x y : Std.U64) : ((core.num.U64.wrapping_sub x y).val : Int) = ((x.val : Int) - y.val) % 2 ^ 64 := by
  have h := UScalar.wrapping_sub_val_eq x y
  have size : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
  have bx := x.hBounds; have by_ := y.hBounds
  change x.val < 2 ^ 64 at bx; change y.val < 2 ^ 64 at by_
  rw [size] at h
  change ((UScalar.wrapping_sub x y).val : Int) = _
  omega

theorem more (x y : Std.U64) : ((core.num.U64.wrapping_add x y).val : Int) = ((x.val : Int) + y.val) % 2 ^ 64 := by
  have h := UScalar.wrapping_add_val_eq x y
  have size : UScalar.size .U64 = 2 ^ 64 := by simp [UScalar.size_def]
  have bx := x.hBounds; have by_ := y.hBounds
  change x.val < 2 ^ 64 at bx; change y.val < 2 ^ 64 at by_
  rw [size] at h
  change ((UScalar.wrapping_add x y).val : Int) = _
  omega

theorem fit32 (x : Std.U64) :
    (∃ y, core.convert.num.TryFromU32U64.try_from x = ok (.Ok y) ∧ y.val = x.val ∧ x.val < 2 ^ 32) ∨
    (core.convert.num.TryFromU32U64.try_from x = ok (.Err ()) ∧ 2 ^ 32 ≤ x.val) := by
  obtain ⟨r,run,good,bad⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec x)
  have : Std.U32.max = 2 ^ 32 - 1 := by scalar_tac
  by_cases h : x.val < 2 ^ 32
  · obtain ⟨y,rfl,is⟩ := good (by omega); exact .inl ⟨y,run,is,h⟩
  · rw [bad (by omega)] at run; exact .inr ⟨run,by omega⟩

theorem fitI32 (x : Std.I64) :
    (∃ y, core.convert.num.TryFromI32I64.try_from x = ok (.Ok y) ∧ y.val = x.val ∧ -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31) ∨
    (core.convert.num.TryFromI32I64.try_from x = ok (.Err ()) ∧ ¬ (-2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31)) := by
  unfold core.convert.num.TryFromI32I64.try_from
  split
  · rename_i h; exact .inl ⟨_,rfl,I32.ofInt_val_eq h,h⟩
  · rename_i h; exact .inr ⟨rfl,h⟩

theorem fitI128 (x : Std.I128) :
    (∃ y, core.convert.num.TryFromI32I128.try_from x = ok (.Ok y) ∧ y.val = x.val ∧ -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31) ∨
    (core.convert.num.TryFromI32I128.try_from x = ok (.Err ()) ∧ ¬ (-2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31)) := by
  unfold core.convert.num.TryFromI32I128.try_from
  split
  · rename_i h; exact .inl ⟨_,rfl,I32.ofInt_val_eq h,h⟩
  · rename_i h; exact .inr ⟨rfl,h⟩

theorem plusI128 (x y : Std.I128) (lo : -2 ^ 127 ≤ x.val + y.val) (hi : x.val + y.val < 2 ^ 127) : ∃ z, x + y = ok z ∧
    Std.I128.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have lo' : IScalar.min .I128 ≤ x.val + y.val := by rw [IScalar.min]; exact lo
  have hi' : x.val + y.val ≤ IScalar.max .I128 := by rw [IScalar.max]; change _ ≤ (2 : Int) ^ 127 - 1; omega
  obtain ⟨z,run,v⟩ := Straight.result (IScalar.add_spec lo' hi')
  have made := Straight.addI x y lo' hi'
  rw [run] at made
  exact ⟨z,run,(by simpa using made : z = ⟨x.bv + y.bv⟩).symm,v⟩

theorem refused (T : Type) : core.option.FromResidual.from_residual T none = ok none := rfl

theorem fit32wide (y : Std.U32) : (core.convert.num.FromU64U32.from y).val = y.val := by simp

theorem low32 (y : Std.I32) : ((IScalar.hcast .U32 y).val : Int) = y.val % 2 ^ 32 := low .U32 y (by decide)

/-- A fresh field holds the target, less the place if it is relative. It is refused exactly when no field does. -/
theorem encoded (s : Scalar) (target place : Std.U64) (v : Int)
    (is : (v - (if Relative s then (target.val : Int) - place.val else target.val)) % 2 ^ 64 = 0) :
    ∃ o, s.encode target place = ok o ∧ ∀ w : Std.U64, o = some w ↔ Holds s v w.val := by
  have small := target.hBounds
  change target.val < 2 ^ 64 at small
  have l := less target place
  cases s <;> simp only [Relative,ite_true,Bool.false_eq_true,ite_false] at is <;> simp only [Scalar.encode,lift,bind_ok]
  · refine ⟨_,rfl,fun w => ?_⟩
    have := w.hBounds; change w.val < 2 ^ 64 at this
    simp only [Option.some.injEq,UScalar.eq_equiv,Holds]; omega
  · refine ⟨_,rfl,fun w => ?_⟩
    have := w.hBounds; change w.val < 2 ^ 64 at this
    simp only [Option.some.injEq,UScalar.eq_equiv,Holds]; omega
  · rcases fit32 target with ⟨y,run,isy,h⟩ | ⟨run,h⟩ <;>
      simp only [run,bind_ok,core.result.Result.ok,core.option.Try.branch,refused] <;> refine ⟨_,rfl,fun w => ?_⟩
    · simp only [Option.some.injEq,UScalar.eq_equiv,Holds,fit32wide]; omega
    · simp only [reduceCtorEq,false_iff,Holds]; omega
  · have k := half target
    rcases fitI32 (UScalar.hcast .I64 target) with ⟨y,run,isy,h⟩ | ⟨run,h⟩ <;>
      simp only [run,bind_ok,core.result.Result.ok,core.option.Try.branch,refused] <;> refine ⟨_,rfl,fun w => ?_⟩
    · have := low32 y
      simp only [Option.some.injEq,UScalar.eq_equiv,Holds,fit32wide,signed]; split_ifs at * <;> omega
    · simp only [reduceCtorEq,false_iff,Holds,signed]; split_ifs at * <;> omega
  · have k := half (core.num.U64.wrapping_sub target place)
    rcases fitI32 (UScalar.hcast .I64 (core.num.U64.wrapping_sub target place)) with ⟨y,run,isy,h⟩ | ⟨run,h⟩ <;>
      simp only [run,bind_ok,core.result.Result.ok,core.option.Try.branch,refused] <;> refine ⟨_,rfl,fun w => ?_⟩
    · have := low32 y
      simp only [Option.some.injEq,UScalar.eq_equiv,Holds,fit32wide,signed]; split_ifs at * <;> omega
    · simp only [reduceCtorEq,false_iff,Holds,signed]; split_ifs at * <;> omega

/-- The delta is the exact difference of the two targets. -/
theorem between (old new : BoundTarget) : ∃ d, numeric.TargetDelta.between old new = ok d ∧
    d.val = (new.address.val + new.addend.val) - (old.address.val + old.addend.val) := by
  have one (t : BoundTarget) : ∃ z, numeric.TargetDelta.between.closure.Insts.CoreOpsFunctionFnTupleBoundTargetI128.call () t = ok z ∧
      z.val = t.address.val + t.addend.val ∧ -2 ^ 63 ≤ z.val ∧ z.val < 2 ^ 65 := by
    have a := t.address.hBounds; change t.address.val < 2 ^ 64 at a
    have b := t.addend.hBounds; change -2 ^ 63 ≤ t.addend.val ∧ t.addend.val < 2 ^ 63 at b
    have p : (core.convert.num.FromI128U64.from t.address).val = t.address.val := by simp
    have q : (core.convert.num.FromI128I64.from t.addend).val = t.addend.val := by simp
    obtain ⟨z,run,wrun,is⟩ := plusI128 (core.convert.num.FromI128U64.from t.address) (core.convert.num.FromI128I64.from t.addend)
      (by omega) (by omega)
    exact ⟨z,by simp only [numeric.TargetDelta.between.closure.Insts.CoreOpsFunctionFnTupleBoundTargetI128.call,lift,bind_ok,run,wrun],
      by omega,by omega,by omega⟩
  obtain ⟨a,runa,isa,_,_⟩ := one new
  obtain ⟨b,runb,isb,_,_⟩ := one old
  obtain ⟨d,run,wrun,is⟩ := Straight.minusI128 a b (by omega) (by omega)
  exact ⟨d,by simp only [numeric.TargetDelta.between,runa,runb,lift,bind_ok,run,wrun],by omega⟩

theorem load {n : Std.Usize} (s : Slice Std.U8) (h : s.val.length = n.val) :
    ∃ a : Std.Array Std.U8 n, core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 s = ok (.Ok a) ∧ a.val = s.val := by
  refine ⟨.from s.val (by simp [h]),?_,by simp⟩
  unfold core.array.TryFromArrayCopySlice.try_from
  exact dite_eq_left (show s.length = n.val from h)

/-- A field which holds the old target is repaired to hold the new one, and the answer says whether it changed.
The repair is refused when no field holds the new target. A relative field is also refused if it only holds the
new target after the displacement wraps. -/
theorem repaired (s : Scalar) (field : Slice Std.U8) (delta : Std.I128) (old : Int)
    (size : field.val.length = bytes s) (holds : Holds s old (Stub.unsigned field.val))
    (near : -2 ^ 100 < delta.val ∧ delta.val < 2 ^ 100) :
    ∃ o, s.adjust field delta = ok o ∧ ∀ (w : Std.U64) (c : Bool), o = some (w,c) ↔
      Holds s (old + delta.val) w.val ∧ (c = true ↔ w.val ≠ Stub.unsigned field.val) ∧
      (s = .Relative32 → -2 ^ 31 ≤ signed (Stub.unsigned field.val) + delta.val ∧
        signed (Stub.unsigned field.val) + delta.val < 2 ^ 31) := by
  have d64 := low .U64 delta (by decide)
  change _ = delta.val % 2 ^ 64 at d64
  have flag (a b : Std.U64) (c : Bool) : (a != b) = c ↔ (c = true ↔ a.val ≠ b.val) := by
    cases c <;> simp [bne_iff_ne,UScalar.eq_equiv]
  have n8 : ((8#usize : Std.Usize) = 8#usize) = True := by simp
  have n4 : ((4#usize : Std.Usize) = 8#usize) = False := by simp
  cases s <;> simp only [bytes] at size <;> simp only [Holds] at holds
  case Absolute64 | Relative64 =>
    obtain ⟨a,copy,isa⟩ := load (n := 8#usize) field size
    have isw : (core.num.U64.from_le_bytes a).val = Stub.unsigned field.val := by rw [Stub.word64,isa]
    simp only [Scalar.adjust,Scalar.width,bind_ok,n8,ite_true,copy,core.result.Result.ok,core.option.Try.branch,lift]
    generalize core.num.U64.from_le_bytes a = stored at isw ⊢
    have m := more stored (IScalar.hcast .U64 delta)
    refine ⟨_,rfl,fun w c => ?_⟩
    have := w.hBounds; change w.val < 2 ^ 64 at this
    simp only [Option.some.injEq,Prod.mk.injEq,flag,UScalar.eq_equiv,Holds,← isw,reduceCtorEq,false_implies,and_true] at *
    constructor
    · rintro ⟨e,f⟩; rw [e] at f; exact ⟨by omega,f⟩
    · rintro ⟨e,f⟩
      have : (core.num.U64.wrapping_add stored (IScalar.hcast .U64 delta)).val = w.val := by omega
      exact ⟨this,by rw [this]; exact f⟩
  all_goals
    obtain ⟨a,copy,isa⟩ := load (n := 4#usize) field size
    have isw : (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes a)).val = Stub.unsigned field.val := by
      rw [fit32wide,Stub.word32,isa]
    simp only [Scalar.adjust,Scalar.width,bind_ok,n4,ite_false,copy,core.result.Result.ok,core.option.Try.branch,lift]
    generalize core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes a) = stored at isw ⊢
    rw [← isw] at holds ⊢
  case Unsigned32 =>
    have m := more stored (IScalar.hcast .U64 delta)
    rcases fit32 (core.num.U64.wrapping_add stored (IScalar.hcast .U64 delta)) with ⟨y,run,isy,h⟩ | ⟨run,h⟩ <;>
      simp only [run,bind_ok,refused] <;> refine ⟨_,rfl,fun w c => ?_⟩
    · have isy := isy.symm.trans (fit32wide y).symm
      simp only [Option.some.injEq,Prod.mk.injEq,flag,UScalar.eq_equiv,Holds,reduceCtorEq,false_implies,and_true]
      constructor
      · rintro ⟨e,f⟩; rw [e] at f; exact ⟨by omega,f⟩
      · rintro ⟨e,f⟩
        have : (core.convert.num.FromU64U32.from y).val = w.val := by omega
        exact ⟨this,by rw [this]; exact f⟩
    · simp only [reduceCtorEq,false_iff,Holds]; omega
  case Signed32 =>
    have lo := half32 stored holds.1
    have mid : (core.convert.num.FromI64I32.from (UScalar.hcast .I32 stored)).val = signed stored.val := by rw [← lo]; simp
    have wide := low .U64 (core.convert.num.FromI64I32.from (UScalar.hcast .I32 stored)) (by decide)
    change _ = _ % 2 ^ 64 at wide
    have m := more (IScalar.hcast .U64 (core.convert.num.FromI64I32.from (UScalar.hcast .I32 stored))) (IScalar.hcast .U64 delta)
    generalize core.num.U64.wrapping_add (IScalar.hcast .U64 (core.convert.num.FromI64I32.from (UScalar.hcast .I32 stored)))
      (IScalar.hcast .U64 delta) = sum at m ⊢
    have k := half sum
    have := sum.hBounds; change sum.val < 2 ^ 64 at this
    rcases fitI32 (UScalar.hcast .I64 sum) with ⟨y,run,isy,h⟩ | ⟨run,h⟩ <;>
      simp only [run,bind_ok,refused] <;> refine ⟨_,rfl,fun w c => ?_⟩
    · have l := low32 y
      have e32 := fit32wide (IScalar.hcast .U32 y)
      simp only [Option.some.injEq,Prod.mk.injEq,flag,UScalar.eq_equiv,Holds,reduceCtorEq,false_implies,and_true]
      have same : (core.convert.num.FromU64U32.from (IScalar.hcast .U32 y)).val = w.val ↔
          w.val < 2 ^ 32 ∧ (old + delta.val - signed w.val) % 2 ^ 64 = 0 := by
        rw [e32]; simp only [signed] at *; split_ifs at * <;> omega
      constructor
      · rintro ⟨e,f⟩; exact ⟨same.mp e,by rw [← e]; exact f⟩
      · rintro ⟨e,f⟩; exact ⟨same.mpr e,by rw [same.mpr e]; exact f⟩
    · simp only [reduceCtorEq,false_iff,Holds,signed] at *; split_ifs at * <;> omega
  case Relative32 =>
    have lo := half32 stored holds.1
    have mid : (core.convert.num.FromI128I32.from (UScalar.hcast .I32 stored)).val = signed stored.val := by rw [← lo]; simp
    have range : -2 ^ 31 ≤ signed stored.val ∧ signed stored.val < 2 ^ 31 := by
      have := holds.1; simp only [signed]; split_ifs <;> omega
    obtain ⟨sum,add,wadd,iss⟩ := plusI128 (core.convert.num.FromI128I32.from (UScalar.hcast .I32 stored)) delta (by omega) (by omega)
    simp only [add,wadd,bind_ok]
    rcases fitI128 sum with ⟨y,run,isy,h⟩ | ⟨run,h⟩ <;>
      simp only [run,bind_ok,refused] <;> refine ⟨_,rfl,fun w c => ?_⟩
    · have l := low32 y
      have e32 := fit32wide (IScalar.hcast .U32 y)
      simp only [Option.some.injEq,Prod.mk.injEq,flag,UScalar.eq_equiv,Holds,true_implies]
      have same : (core.convert.num.FromU64U32.from (IScalar.hcast .U32 y)).val = w.val ↔
          w.val < 2 ^ 32 ∧ (old + delta.val - signed w.val) % 2 ^ 64 = 0 := by
        rw [e32]; simp only [signed] at *; split_ifs at * <;> omega
      constructor
      · rintro ⟨e,f⟩; exact ⟨same.mp e,by rw [← e]; exact f,by omega⟩
      · rintro ⟨e,f,_⟩; exact ⟨same.mpr e,by rw [same.mpr e]; exact f⟩
    · simp only [reduceCtorEq,false_iff,true_implies]; omega

theorem ne (a : Std.U32) (n : Std.U32) (h : a = n → False) : a.val ≠ n.val := fun e => h (UScalar.eq_of_val_eq e)

/-- A type may change only if both types write the same field. -/
theorem compatible (old new : Std.U32) : Scalar.transition old new =
    ok (if old = new ∨ ((old.val = 2 ∨ old.val = 4) ∧ (new.val = 2 ∨ new.val = 4)) then named new.val else none) := by
  have other (n : Nat) (a : n ≠ 1) (b : n ≠ 24) (c : n ≠ 10) (d : n ≠ 11) (e : n ≠ 2) (f : n ≠ 4) : named n = none := by
    unfold named; split <;> first | rfl | contradiction
  delta numeric.Scalar.transition
  by_cases same : old = new
  · subst same
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false,true_or,ite_true]
    split
    all_goals first
      | rfl
      | (rename_i a b c d e f
         rw [other _ (ne _ _ a) (ne _ _ b) (ne _ _ c) (ne _ _ d) (ne _ _ e) (ne _ _ f)])
  · have same' : (old != new) = true := by simpa using same
    simp only [same',ite_true,same,false_or]
    split
    all_goals simp only [bind_ok,ite_true]
    rotate_left 2
    · rename_i a b
      simp only [ne _ _ a,ne _ _ b,Bool.false_eq_true,ite_false,false_and]
      have a := ne _ _ a
      have b := ne _ _ b
      rw [ite_eq_right (by rintro ⟨h | h,_⟩; exacts [a h,b h])]
    all_goals
      split
      all_goals simp only [bind_ok,ite_true]
      rotate_left 2
      · rename_i a b
        have a := ne _ _ a
        have b := ne _ _ b
        simp only [Bool.false_eq_true,ite_false]
        refine congrArg ok (ite_eq_right ?_).symm
        rintro ⟨_,h | h⟩
        exacts [a h,b h]
      all_goals first | rfl | exact absurd rfl same

/-- Bytes a recorded relocation covers, by type number. -/
def covers : Nat → Option Nat
  | 0 => some 0
  | 1 | 24 => some 8
  | 10 | 11 | 2 | 4 => some 4
  | _ => none

/-- A record covers its field, unless the type is unknown or the field leaves the address space. -/
theorem owned (row : Std.Array Std.U8 24#usize) :
    ∃ o, coverage.field row = ok o ∧ ∀ a b : Std.U64, o = some (a,b) ↔
      a.val = Stub.unsigned (row.val.take 8) ∧ ∃ n, covers (Stub.unsigned ((row.val.drop 8).take 4)) = some n ∧ b.val = a.val + n := by
  have len : (Array.to_slice row).val.length = 24 := by simp
  obtain ⟨k,cutk,isk⟩ := Stub.middle (Array.to_slice row) 8#usize 12#usize (by decide) (by rw [len]; decide)
  obtain ⟨p,cutp,isp⟩ := Stub.head (Array.to_slice row) 8#usize (by rw [len]; decide)
  have isk : k.val = (row.val.drop 8).take 4 := by simpa using isk
  have isp : p.val = row.val.take 8 := by simpa using isp
  obtain ⟨ka,copyk,iska⟩ := load (n := 4#usize) k (by rw [isk]; simp)
  obtain ⟨pa,copyp,ispa⟩ := load (n := 8#usize) p (by rw [isp]; simp)
  have kind := Stub.word32 ka
  have start := Stub.word64 pa
  rw [iska,isk] at kind
  rw [ispa,isp] at start
  have readk : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) row
      { start := 8#usize, «end» := 12#usize } = ok k := cutk
  have readp : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) row
      { «end» := 8#usize } = ok p := cutp
  simp only [coverage.field,readk,readp,copyk,copyp,bind_ok,core.result.Result.ok,core.option.Try.branch,lift,refused]
  rw [← kind,← start]
  generalize core.num.U32.from_le_bytes ka = kind_
  generalize core.num.U64.from_le_bytes pa = start_
  have step (n : Std.U64) (m : Nat) (is : n.val = m) (c : covers kind_.val = some m) : ∃ o, (do
      let cf2 ← core.option.Try.branch (U64.checked_add start_ n)
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 => ok (some (start_, val2))
      | core.ops.control_flow.ControlFlow.Break residual => core.option.FromResidual.from_residual (Std.U64 × Std.U64) residual) = ok o ∧
      ∀ a b : Std.U64, o = some (a,b) ↔ a.val = start_.val ∧ ∃ n, covers kind_.val = some n ∧ b.val = a.val + n := by
    have cap : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
    rcases Stub.add start_ n with ⟨sum,over⟩ | ⟨z,sum,isz,fits⟩ <;> simp only [sum,core.option.Try.branch,bind_ok,refused] <;>
      refine ⟨_,rfl,fun a b => ?_⟩
    · have := b.hBounds; change b.val < 2 ^ 64 at this
      simp only [reduceCtorEq,false_iff,c,Option.some.injEq,not_and,not_exists]
      rintro e k rfl; omega
    · simp only [Option.some.injEq,Prod.mk.injEq,UScalar.eq_equiv,c,exists_eq_left']; omega
  split
  any_goals exact step _ _ rfl rfl
  refine ⟨_,rfl,fun a b => ?_⟩
  have : covers kind_.val = none := by
    rename_i h1 h2 h3 h4 h5 h6 h7
    have := ne _ _ h1; have := ne _ _ h2; have := ne _ _ h3; have := ne _ _ h4; have := ne _ _ h5; have := ne _ _ h6; have := ne _ _ h7
    unfold covers; split <;> first | rfl | contradiction
  simp [this]

#print axioms encoded
#print axioms between
#print axioms repaired
#print axioms compatible
#print axioms owned

end ScalarWord

import ArchiveProbe.Funs
import LinkKeyChoice
import Batteries.Tactic.OpenPrivate

/-! The slot index is zero-based. The two low provider flags
never change the nonzero key returned to name resolution. -/
open Aeneas Aeneas.Std Result ArchiveProbe ArchiveProbe.bald_resolve_lazy_buffers
namespace LinkReference.Archive
set_option maxHeartbeats 3000000

def raw (x : NameOrdinal) := x.inner.val

theorem ordinal (i : Std.Usize) (fit : (i.val+1)*4 ≤ Std.Usize.max) :
    ∃ x, NameOrdinal.impl.new i = ok (some x) ∧ (raw x).val = (i.val+1)*4 := by
  have add := Usize.checked_add_bv_spec i 1#usize
  cases ha : Usize.checked_add i 1#usize with
  | none => rw [ha] at add; simp at add; omega
  | some k =>
    rw [ha] at add
    have kval : k.val = i.val+1 := add.2.1
    have mul := Usize.checked_mul_bv_spec k 4#usize
    cases hm : Usize.checked_mul k 4#usize with
    | none => rw [hm] at mul; simp at mul; omega
    | some v =>
      rw [hm] at mul
      have eq : v.val = (i.val+1)*4 := by rw [← kval]; exact mul.2.1
      have nz : v.val ≠ 0 := by omega
      refine ⟨⟨⟨v,nz⟩⟩,?_,eq⟩
      simp [NameOrdinal.impl.new,lift,ha,hm,core.option.Try.branch,
        nz,core.option.Option.map,
        P.Insts.CoreOpsFunctionFnOnceTupleNonZeroUsizeNonZeroUsizeInnerNameOrdinal.call_once,
        NameOrdinal.constructor]

theorem overflow (i : Std.Usize) (big : Std.Usize.max < (i.val+1)*4) :
    NameOrdinal.impl.new i = ok none := by
  have add := Usize.checked_add_bv_spec i 1#usize
  cases ha : Usize.checked_add i 1#usize with
  | none => simp [NameOrdinal.impl.new,lift,ha,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some k =>
    rw [ha] at add
    have kval : k.val = i.val+1 := add.2.1
    have mul := Usize.checked_mul_bv_spec k 4#usize
    cases hm : Usize.checked_mul k 4#usize with
    | some v =>
      rw [hm] at mul
      have : k.val*4 ≤ Std.Usize.max := mul.1
      omega
    | none =>
      simp [NameOrdinal.impl.new,lift,ha,hm,core.option.Try.branch,core.option.FromResidual.from_residual]

-- Use the same in-range two-bit decode as occurrence_key.
open private decodeBoth from LinkKeyChoice in
theorem key (x : NameOrdinal) :
    EntryRef.impl.key ⟨x,()⟩ = ok (Keys.saved (raw x)) := by
  rw [EntryRef.impl.key,NameOrdinal.impl.key]
  simp only [core.num.nonzero.NonZero.get,bind_ok,decodeBoth,raw]

private def one (b : Bool) := core.convert.num.FromUsizeBool.from b
private def two (b : Bool) : Std.Usize := ⟨(one b).bv <<< 1⟩

private theorem shift (b : Bool) : core.convert.num.FromUsizeBool.from b <<< 1#i32 = ok (two b) := by
  change UScalar.shiftLeft (one b) 1 = _
  have small : 1 < UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  rw [UScalar.shiftLeft,ite_eq_left small]
  rfl

private theorem bothShift (b : Bool) :
    core.convert.num.FromUsizeBool.from b <<< 1#i32 = ok (two b) ∧
    lift (Std.Usize.wrapping_shl (core.convert.num.FromUsizeBool.from b)
      (IScalar.hcast .U32 1#i32)) = ok (two b) := by
  refine ⟨shift b,congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)⟩
  change (one b).bv <<< (1 % UScalarTy.Usize.numBits) = (one b).bv <<< 1
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem flags (x : NameOrdinal) (multi dup : Bool) (pos : 0 < (raw x).val/4) :
    ∃ y, NameOrdinal.impl.with_flags x multi dup = ok y ∧ (raw y).val/4 = (raw x).val/4 := by
  let bits := raw x ||| one multi ||| two dup
  have low : (one multi).val < 4 := by cases multi <;> decide
  have hi : (two dup).val < 4 := by
    change ((one dup).bv <<< 1).toNat < 4
    rw [BitVec.toNat_shiftLeft]
    have bound := Nat.mod_le ((one dup).val <<< 1) (2^UScalarTy.Usize.numBits)
    exact bound.trans_lt (by cases dup <;> decide)
  have same : bits.val / 4 = (raw x).val/4 := by
    change (raw x ||| one multi ||| two dup).val / 2^2 = _
    rw [UScalar.val_or,UScalar.val_or,Nat.or_div_two_pow,Nat.or_div_two_pow,
      Nat.div_eq_of_lt low,Nat.div_eq_of_lt hi,Nat.or_zero,Nat.or_zero]
  have nz : bits.val ≠ 0 := by omega
  refine ⟨⟨⟨bits,nz⟩⟩,?_,same⟩
  rw [NameOrdinal.impl.with_flags,show core.num.nonzero.NonZero.get
    core.num.nonzero.ZeroablePrimitiveUsize x = ok (raw x) from rfl,bind_ok,lift,bind_ok,
    lift,bind_ok,lift,bind_ok]
  simp only [bothShift,bind_ok]
  rw [lift,bind_ok]
  have nonzero : (raw x).val ≠ 0 := x.inner.property
  simp [nonzero,core.option.Option.unwrap]
  rfl

theorem create (i : Std.Usize) (fit : (i.val+1)*4 ≤ Std.Usize.max) (multi dup : Bool) :
    ∃ x y k, NameOrdinal.impl.new i = ok (some x) ∧
      NameOrdinal.impl.with_flags x multi dup = ok y ∧ EntryRef.impl.key ⟨y,()⟩ = ok k ∧
      k.val = i.val+1 := by
  obtain ⟨x,new,eq⟩ := ordinal i fit
  obtain ⟨y,add,same⟩ := flags x multi dup (by rw [eq]; omega)
  exact ⟨x,y,_,new,add,key y,by rw [Keys.saved_value,same,eq]; omega⟩

end LinkReference.Archive

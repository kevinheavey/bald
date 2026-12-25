import ResolveLazyShard
import Straight

/-! The number of an archive name: its slot with one added, times four, and two flags in the low bits. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_shard
open bald_resolve_lazy_shard.bald_resolve_lazy_buffers
namespace NameOrdinals
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- What names the entry in the table. -/
def label (o : NameOrdinal) : Nat := o.inner.val.val / 4
/-- Several archives have the name. -/
def several (o : NameOrdinal) : Prop := o.inner.val.val % 2 = 1
/-- Two members of one archive have the name. -/
def twice (o : NameOrdinal) : Prop := o.inner.val.val / 2 % 2 = 1

theorem new_exact (i : Std.Usize) (room : (i.val + 1) * 4 ≤ Usize.max) :
    ∃ o, NameOrdinal.new i = ok (some o) ∧ label o = i.val + 1 ∧ ¬several o ∧ ¬twice o := by
  have one := Usize.checked_add_bv_spec i 1#usize
  have v1 : (1#usize).val = 1 := rfl
  have v4 : (4#usize).val = 4 := rfl
  cases a : Usize.checked_add i 1#usize with
  | none => rw [a] at one; simp only [v1] at one; omega
  | some x =>
    rw [a] at one
    have ex : x.val = i.val + 1 := by have := one.2.1; rw [v1] at this; exact this
    have two := Usize.checked_mul_bv_spec x 4#usize
    cases b : Usize.checked_mul x 4#usize with
    | none => rw [b] at two; simp only [v4] at two; omega
    | some y =>
      rw [b] at two
      have ey : y.val = (i.val + 1) * 4 := by have := two.2.1; rw [v4, ex] at this; exact this
      have pos : y.val ≠ 0 := by omega
      have pos' : ¬ y = 0#usize := fun h => pos (by rw [h]; rfl)
      refine ⟨⟨⟨y, by first | exact pos | exact pos' | simpa using pos⟩⟩, ?_, ?_, ?_, ?_⟩
      · simp [NameOrdinal.new, a, b, lift, core.option.Try.branch, core.num.nonzero.NonZero.new, core.option.Option.map, pos,
          P.Insts.CoreOpsFunctionFnOnceTupleNonZeroUsizeNonZeroUsizeInnerNameOrdinal.call_once, NameOrdinal.constructor]
      · show y.val / 4 = _; omega
      · show ¬ y.val % 2 = 1; omega
      · show ¬ y.val / 2 % 2 = 1; omega

theorem key_exact (o : NameOrdinal) : ∃ k, o.key = ok k ∧ k.val = label o := by
  obtain ⟨⟨x, hx⟩⟩ := o
  refine ⟨⟨x.bv >>> 2⟩, ?_, ?_⟩
  · unfold NameOrdinal.key
    simp only [core.num.nonzero.NonZero.get, bind_ok]
    have wide : 2 < UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    first
    | exact Straight.shr x 2#i32 ⟨by decide, wide⟩
    | refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
      exact congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt wide)
  · change (x.bv >>> 2).toNat = x.val / 4
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl

theorem index_exact (o : NameOrdinal) (pos : 1 ≤ label o) : ∃ k, o.index = ok k ∧ k.val = label o - 1 := by
  obtain ⟨k, run, ek⟩ := key_exact o
  obtain ⟨z, sub, wrap, ez⟩ := Straight.minusSize k 1#usize (by rw [ek]; exact pos)
  refine ⟨z, ?_, by rw [ez, ek]; rfl⟩
  unfold NameOrdinal.index
  refine (Straight.pass run _).trans ?_
  first | exact sub | exact congrArg ok wrap

theorem multi_exact (o : NameOrdinal) : ∃ b, o.multi = ok b ∧ (b = true ↔ several o) := by
  obtain ⟨⟨x, hx⟩⟩ := o
  refine ⟨_, by unfold NameOrdinal.multi; simp only [core.num.nonzero.NonZero.get, bind_ok, lift]; rfl, ?_⟩
  have v : (x &&& 1#usize).val = x.val % 2 := by
    rw [UScalar.val_and]; exact Nat.and_one_is_mod _
  rw [bne_iff_ne, Ne, UScalar.eq_equiv, v]
  show ¬ x.val % 2 = 0 ↔ x.val % 2 = 1
  omega

private theorem pack (v a b : Nat) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ((v ||| a) ||| (b * 2)) / 4 = v / 4 ∧ (((v ||| a) ||| (b * 2)) % 2 = 1 ↔ v % 2 = 1 ∨ a = 1) ∧
      (((v ||| a) ||| (b * 2)) / 2 % 2 = 1 ↔ v / 2 % 2 = 1 ∨ b = 1) := by
  have q (x y : Nat) : (x ||| y) / 4 = x / 4 ||| y / 4 := Nat.or_div_two_pow (n := 2)
  have h (x y : Nat) : (x ||| y) / 2 = x / 2 ||| y / 2 := Nat.or_div_two_pow (n := 1)
  have m (x y : Nat) : (x ||| y) % 2 = x % 2 ||| y % 2 := Nat.or_mod_two_pow (n := 1)
  rw [q, q, m, m, h, h, m, m]
  have o1 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  have o2 : v / 2 % 2 = 0 ∨ v / 2 % 2 = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases o1 with e | e <;> rcases o2 with f | f <;> rw [e, f] <;> simp

/-- The flags are added, and the name stays. -/
theorem flags_exact (o : NameOrdinal) (multi dup : Bool) : ∃ p, o.with_flags multi dup = ok p ∧ label p = label o ∧
    (several p ↔ several o ∨ multi = true) ∧ (twice p ↔ twice o ∨ dup = true) := by
  obtain ⟨⟨x, hx⟩⟩ := o
  have ea : (core.convert.num.FromUsizeBool.from multi).val = if multi then 1 else 0 := by cases multi <;> rfl
  have eb : (core.convert.num.FromUsizeBool.from dup).val = if dup then 1 else 0 := by cases dup <;> rfl
  have wide : 1 < UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  let b : Std.Usize := ⟨(core.convert.num.FromUsizeBool.from dup).bv <<< 1⟩
  have vb : b.val = (if dup then 1 else 0) * 2 := by
    show ((core.convert.num.FromUsizeBool.from dup).bv <<< 1).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    show (core.convert.num.FromUsizeBool.from dup).val * 2 ^ 1 % _ = _
    rw [eb]
    refine Nat.mod_eq_of_lt ?_
    have : 2 ^ 2 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) wide
    refine Nat.lt_of_lt_of_le ?_ this
    split <;> decide
  let z : Std.Usize := (x ||| core.convert.num.FromUsizeBool.from multi) ||| b
  have vz : z.val = (x.val ||| (if multi then 1 else 0)) ||| ((if dup then 1 else 0) * 2) := by
    show ((x ||| core.convert.num.FromUsizeBool.from multi) ||| b).val = _
    rw [UScalar.val_or, UScalar.val_or, ea, vb]
  have p := pack x.val (if multi then 1 else 0) (if dup then 1 else 0) (by split <;> simp) (by split <;> simp)
  rw [← vz] at p
  have pos : z.val ≠ 0 := by
    intro c
    rw [vz] at c
    have := (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp c).1).1
    exact hx this
  refine ⟨⟨⟨z, pos⟩⟩, ?_, p.1, ?_, ?_⟩
  · unfold NameOrdinal.with_flags
    have shift : ((core.convert.num.FromUsizeBool.from dup) <<< 1#i32 : Result Std.Usize) = ok b := Straight.shl _ 1#i32 ⟨by decide, wide⟩
    simp only [core.num.nonzero.NonZero.get, bind_ok, lift]
    first
    | refine (Straight.pass shift _).trans ?_
    | rw [show Std.Usize.wrapping_shl (core.convert.num.FromUsizeBool.from dup) (IScalar.hcast .U32 1#i32) = b from
        (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (core.convert.num.FromUsizeBool.from dup).bv.shiftLeft (Nat.mod_eq_of_lt wide))]
    show ((core.num.nonzero.NonZero.new core.num.nonzero.ZeroablePrimitiveUsize z) >>= _) = _
    simp [core.num.nonzero.NonZero.new, pos]
    rfl
  · exact p.2.1.trans (by cases multi <;> simp [several])
  · exact p.2.2.trans (by cases dup <;> simp [twice])

#print axioms new_exact
#print axioms flags_exact
end NameOrdinals

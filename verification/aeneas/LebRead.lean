import LebDigits

/-! What the LEB128 readers share: the shifts 0, 7, …, 63, the next byte and its digit. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_binary_read
set_option linter.unusedSimpArgs false

abbrev Shifts := core.iter.adapters.step_by.StepBy (core.ops.range.RangeInclusive Std.I32)

def last : Std.I32 := 63#i32
def seven : Std.Usize := 7#usize
theorem last_val : last.val = 63 := by simp [last]
theorem seven_val : seven.val = 7 := by simp [seven]

/-- The shifts 0, 7, …, 63 after the first `k` of them. -/
def shifts (k : Nat) : Shifts :=
  if k < 10 then ⟨⟨⟨BitVec.ofNat 32 (7 * k)⟩,last,false⟩,seven⟩ else ⟨⟨last,last,true⟩,seven⟩

def shift (k : Nat) : Std.I32 := ⟨BitVec.ofNat 32 (7 * k)⟩

theorem i32_val (a : Nat) (h : a < 2 ^ 31) : (⟨BitVec.ofNat 32 a⟩ : Std.I32).val = a := by
  change (BitVec.ofNat 32 a).toInt = a
  rw [show BitVec.ofNat 32 a = BitVec.ofNat 32 a from rfl,BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega

theorem shift_val (k : Nat) (h : k < 10) : (shift k).val = 7 * k := by
  rw [shift,i32_val _ (by omega)]; simp

private theorem step (a : Nat) (h : a < 63) :
    core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepI32
      ⟨⟨BitVec.ofNat 32 a⟩,last,false⟩ = ok (some ⟨BitVec.ofNat 32 a⟩,⟨⟨BitVec.ofNat 32 (a + 1)⟩,last,false⟩) := by
  have v := i32_val a (by omega)
  have top : last.val = 63 := last_val
  have max : IScalar.max .I32 = 2 ^ 31 - 1 := by simp [IScalar.max_def]
  have next : core.iter.range.IScalarStep.forward_checked (⟨BitVec.ofNat 32 a⟩ : Std.I32) 1#usize =
      ok (some ⟨BitVec.ofNat 32 (a + 1)⟩) := by
    unfold core.iter.range.IScalarStep.forward_checked
    rw [dite_eq_left (by rw [v,max]; simp; omega)]
    congr 2
    apply IScalar.eq_of_val_eq
    refine (Std.I32.ofInt_val_eq _).trans ?_
    refine Eq.trans ?_ (i32_val _ (by omega)).symm
    have one : (1#usize : Std.Usize).val = 1 := rfl
    rw [v,one]
    simp
  have le : core.iter.range.StepI32.partialOrdInst.le ⟨BitVec.ofNat 32 a⟩ last = ok true := by
    change ok (decide _) = _; rw [v,top]; simp; omega
  have lt : core.iter.range.StepI32.partialOrdInst.lt ⟨BitVec.ofNat 32 a⟩ last = ok true := by
    change ok (decide _) = _; rw [v,top]; simp; omega
  have next : core.iter.range.StepI32.forward_checked (⟨BitVec.ofNat 32 a⟩ : Std.I32) 1#usize =
      ok (some ⟨BitVec.ofNat 32 (a + 1)⟩) := next
  have no : (pure false : Result Bool) = ok false := rfl
  simp only [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,core.ops.range.RangeInclusive.is_empty,
    le,lt,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,Bool.not_true,ite_true,no]
  exact Straight.pass next _

private theorem skip (n a : Nat) (h : a + n ≤ 63) :
    core.iter.adapters.step_by.skipN (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepI32)
      ⟨⟨BitVec.ofNat 32 a⟩,last,false⟩ n = ok ⟨⟨BitVec.ofNat 32 (a + n)⟩,last,false⟩ := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold core.iter.adapters.step_by.skipN
    rw [show (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepI32).next _ = _ from
      step a (by omega)]
    refine (Straight.pass rfl _).trans ((ih (a + 1) (by omega)).trans ?_)
    rw [show a + 1 + n = a + (n + 1) by omega]

theorem next_shift (k : Nat) (h : k < 10) :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepI32) (shifts k) =
      ok (some (shift k),shifts (k + 1)) := by
  unfold core.iter.adapters.step_by.IteratorStepBy.next
  rcases Nat.lt_or_ge k 9 with low | high
  · have at_ : shifts k = ⟨⟨⟨BitVec.ofNat 32 (7 * k)⟩,last,false⟩,seven⟩ := ite_eq_left h
    have next : shifts (k + 1) = ⟨⟨⟨BitVec.ofNat 32 (7 * (k + 1))⟩,last,false⟩,seven⟩ := ite_eq_left (by omega)
    rw [at_,next]
    refine (Straight.pass (step (7 * k) (by omega)) _).trans ?_
    refine (Straight.pass (show core.iter.adapters.step_by.skipN _ _ (seven.val - 1) = _ by
      rw [seven_val]; exact skip 6 (7 * k + 1) (by omega)) _).trans ?_
    rfl
  · obtain rfl : k = 9 := by omega
    have at_ : shifts 9 = ⟨⟨⟨BitVec.ofNat 32 63⟩,last,false⟩,seven⟩ := rfl
    have next : shifts (9 + 1) = ⟨⟨last,last,true⟩,seven⟩ := rfl
    have v := i32_val 63 (by omega)
    have same : (⟨BitVec.ofNat 32 63⟩ : Std.I32) = last := IScalar.eq_of_val_eq (by rw [v,last_val]; rfl)
    have final : core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepI32
        ⟨last,last,false⟩ = ok (some last,⟨last,last,true⟩) := by
      have le : core.iter.range.StepI32.partialOrdInst.le last last = ok true := by change ok (decide _) = _; simp
      have lt : core.iter.range.StepI32.partialOrdInst.lt last last = ok false := by change ok (decide _) = _; simp
      have copy : core.iter.range.StepI32.cloneInst.clone last = ok last := rfl
      simp [core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,core.ops.range.RangeInclusive.is_empty,
        le,lt,copy,show (pure false : Result Bool) = ok false from rfl]
    rw [at_,next,same]
    refine (Straight.pass final _).trans ?_
    refine (Straight.pass (show core.iter.adapters.step_by.skipN _ _ (seven.val - 1) = ok ⟨last,last,true⟩ by
      rw [seven_val]
      simp [core.iter.adapters.step_by.skipN,core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.RangeInclusive.is_empty]) _).trans ?_
    exact congrArg (fun s => ok (some s,_)) same.symm

theorem no_shift :
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepI32) (shifts 10) =
      ok (none,shifts 10) := by
  simp [shifts,core.iter.adapters.step_by.IteratorStepBy.next,core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.RangeInclusive.is_empty]

/-- The readers' `(7 * k..=63).step_by(7)`. -/
theorem first_shifts (k : Nat) (start : Std.I32) (h : k < 10) (is : start = shift k) :
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepI32) ⟨start,63#i32,false⟩ 7#usize =
      ok (shifts k) := by
  subst is
  rw [show shifts k = ⟨⟨shift k,last,false⟩,seven⟩ from ite_eq_left h]
  simp [core.iter.traits.iterator.Iterator.step_by.trait_default,core.iter.traits.iterator.Iterator.step_by.default,last,seven]

/-- Digits joined above the ones before them. -/
theorem join {w : Nat} (a d n : Nat) (h : a < 2 ^ n) :
    (BitVec.ofNat w a ||| (BitVec.ofNat w d <<< n)) = BitVec.ofNat w (a + d * 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  rw [Nat.add_comm,← Nat.shiftLeft_eq,Nat.shiftLeft_add_eq_or_of_lt h]
  simp only [BitVec.toNat_or,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.or_mod_two_pow]
  rw [Nat.or_comm]
  congr 1
  simp [Nat.shiftLeft_eq,Nat.mod_mul_mod]

/-- Advance past one byte. -/
def after (p : Std.Usize) : Std.Usize := Std.Usize.wrapping_add p 1#usize

theorem byte_at (bytes : Slice Std.U8) (p : Std.Usize) (h : p.val < bytes.val.length) :
    leb128.byte bytes p = ok (.Ok bytes.val[p.val],after p) ∧ (after p).val = p.val + 1 := by
  have cap := bytes.property
  obtain ⟨q,add,wadd,is⟩ := Straight.plusSize p 1#usize (by change _ + 1 ≤ _; omega)
  refine ⟨?_,by rw [after,wadd,is]; rfl⟩
  simp [leb128.byte,core.slice.Slice.get,core.slice.index.Usize.get,h,core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or,add,after,wadd,lift]

theorem no_byte (bytes : Slice Std.U8) (p : Std.Usize) (h : bytes.val.length ≤ p.val) :
    leb128.byte bytes p = ok (.Err .Truncated,p) := by
  simp [leb128.byte,core.slice.Slice.get,core.slice.index.Usize.get,h,core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem low_bits (b : Std.U8) : (b &&& 127#u8).val = b.val % 128 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 7

theorem high_bit (b : Std.U8) : (b &&& 128#u8 = 0#u8) ↔ b.val < 128 := by
  have all : ∀ b : BitVec 8, (b &&& 128#8 = 0#8) ↔ b.toNat < 128 := by decide +kernel
  rw [UScalar.eq_equiv_bv_eq]
  exact all b.bv

/-- The digit of `b` joined to `v` after `k` others. -/
def joined (v : BitVec 64) (b : Std.U8) (k : Nat) : BitVec 64 := v ||| (BitVec.ofNat 64 (b.val % 128) <<< (7 * k))

theorem widen (b : Std.U8) : (core.convert.num.FromU64U8.from (b &&& 127#u8)).bv = BitVec.ofNat 64 (b.val % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [← low_bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := (b &&& 127#u8).bv.isLt; exact Nat.lt_trans this (by decide))]
  change (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = _
  simp

end bald_binary_read

import ApplyStore
import OutputApplyX8664Section
import SystemLinkX86

/-! Numbers in the applier are 64-bit words. The reference computes with
integers and takes the low bits last, which gives the same field. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
set_option linter.unusedSimpArgs false

namespace Apply

/-- The word holds this number, up to a multiple of 2^64. -/
def Is (v : Std.I64) (x : Int) : Prop := v.bv = BitVec.ofInt 64 x

theorem Is.self (v : Std.I64) : Is v v.val := (BitVec.ofInt_toInt (x := v.bv)).symm

theorem Is.add {v w : Std.I64} {x y : Int} (h : Is v x) (k : Is w y) : Is (core.num.I64.wrapping_add v w) (x + y) := by
  change v.bv + w.bv = _
  rw [h, k, BitVec.ofInt_add]

theorem Is.sub {v w : Std.I64} {x y : Int} (h : Is v x) (k : Is w y) : Is (core.num.I64.wrapping_sub v w) (x - y) := by
  change v.bv - w.bv = _
  rw [h, k, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem Is.eq {v : Std.I64} {x y : Int} (h : Is v x) (same : x = y) : Is v y := same ▸ h

theorem Is.unsigned (u : Std.U64) : Is (UScalar.hcast .I64 u) u.val := by
  change u.bv.setWidth 64 = _
  rw [BitVec.setWidth_eq]
  exact BitVec.eq_of_toNat_eq (by simp)

/-- Its value is the reference's signed reading. -/
theorem Is.val {v : Std.I64} {x : Int} (h : Is v x) : v.val = SystemLink.reduce .signed x := by
  change v.bv.toInt = _
  rw [h, BitVec.toInt_ofInt, SystemLink.reduce]
  simp only [Int.bmod]
  split <;> omega

private theorem low (n : Nat) (small : 2 ^ n ∣ 2 ^ 64) (le : n ≤ 64) (x : Int) :
    ((BitVec.ofInt 64 x).signExtend n).toNat = (x % ((2 ^ n : Nat) : Int)).toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_le _ le, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have pos : (0 : Int) < ((2 ^ n : Nat) : Int) := by positivity
  have dvd : ((2 ^ n : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := Int.natCast_dvd_natCast.mpr small
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod_of_dvd _ dvd]

theorem Is.word64 {v : Std.I64} {x : Int} (h : Is v x) : (IScalar.hcast .U64 v).val = CoreLink.Patch.word 8 x := by
  change (v.bv.signExtend 64).toNat = _
  rw [h]; exact low 64 (by decide) (by decide) x

theorem Is.word32 {v : Std.I64} {x : Int} (h : Is v x) : (IScalar.hcast .U32 v).val = CoreLink.Patch.word 4 x := by
  change (v.bv.signExtend 32).toNat = _
  rw [h]; exact low 32 (by decide) (by decide) x

theorem Is.word16 {v : Std.I64} {x : Int} (h : Is v x) : (IScalar.hcast .U16 v).val = CoreLink.Patch.word 2 x := by
  change (v.bv.signExtend 16).toNat = _
  rw [h]; exact low 16 (by decide) (by decide) x

theorem Is.word8 {v : Std.I64} {x : Int} (h : Is v x) : (IScalar.hcast .U8 v).val = CoreLink.Patch.word 1 x := by
  change (v.bv.signExtend 8).toNat = _
  rw [h]; exact low 8 (by decide) (by decide) x

/-- A field without instruction bits holds the value alone. -/
theorem insert_whole (value : SystemLink.Value) (width old : Nat) (fit : SystemLink.Fit) (x : Int) (small : old < 2 ^ (8 * width)) :
    (SystemLink.Rule.whole value width fit).insert old x = CoreLink.Patch.word width x := by
  simp only [SystemLink.Rule.whole, SystemLink.Rule.insert, SystemLink.Shape.apply, List.foldl_cons, List.foldl_nil, SystemLink.Part.erase,
    SystemLink.Part.read, SystemLink.Part.take, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mod_eq_of_lt small,
    Nat.sub_self, Nat.zero_add, CoreLink.Patch.word]
  norm_num

def Small (n : Nat) (v : Int) : Prop := -2 ^ (n - 1) ≤ v ∧ v < 2 ^ (n - 1)
instance (n : Nat) (v : Int) : Decidable (Small n v) := inferInstanceAs (Decidable (_ ∧ _))

private theorem narrowed (v : Std.I64) (w : Std.I32) (same : w.val = v.val) : IScalar.hcast .U32 w = IScalar.hcast .U32 v := by
  apply (UScalar.eq_equiv _ _).mpr
  rw [(Is.self v).word32, ← same]
  change (w.bv.signExtend 32).toNat = _
  rw [BitVec.signExtend_eq, ← BitVec.ofInt_toInt (x := w.bv), BitVec.toNat_ofInt]
  rfl

theorem signed_word (v : Std.I64) : ∃ o, bald_arithmetic.signed_word32 v = ok o ∧
    (Small 32 v.val → o = some (IScalar.hcast .U32 v)) ∧ (¬ Small 32 v.val → o = none) := by
  unfold bald_arithmetic.signed_word32 core.convert.num.TryFromI32I64.try_from
  by_cases h : Small 32 v.val
  · have h' := h
    simp only [Small] at h'
    split
    · refine ⟨some (IScalar.hcast .U32 v), ?_, fun _ => rfl, fun n => absurd h n⟩
      simp only [bind_ok, bind_tc_ok, core.result.Result.ok, core.option.Option.map,
        bald_arithmetic.signed_word32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once, lift]
      exact congrArg (fun w => ok (some w)) (narrowed v _ (by simp))
    · omega
  · have h' := h
    simp only [Small] at h'
    split
    · omega
    · exact ⟨none, by simp [core.result.Result.ok, core.option.Option.map], fun n => absurd n h, fun _ => rfl⟩

theorem check_i32 (v : Std.I64) : bald_output_apply_util.check_i32 v = ok (if Small 32 v.val then .Ok () else .Err ()) := by
  obtain ⟨o, run, yes, no⟩ := signed_word v
  unfold bald_output_apply_util.check_i32
  rw [run]
  by_cases h : Small 32 v.val
  · rw [yes h]; simp [h, core.option.Option.ok_or, core.result.Result.map, bald_output_apply_util.check_i32.closure.Insts.CoreOpsFunctionFnOnceTupleU32Tuple.call_once]
  · rw [no h]; simp [h, core.option.Option.ok_or, core.result.Result.map]

theorem pc32_value (s a p : Std.I64) (h : Small 32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add s a) p).val) :
    bald_output_apply_util.pc32_value s a p =
      ok (.Ok (IScalar.hcast .U32 (core.num.I64.wrapping_sub (core.num.I64.wrapping_add s a) p))) := by
  obtain ⟨o, run, yes, _⟩ := signed_word (core.num.I64.wrapping_sub (core.num.I64.wrapping_add s a) p)
  simp only [bald_output_apply_util.pc32_value, lift, bind_ok, bind_tc_ok, run, yes h, core.option.Option.ok_or]

theorem check_word32 (v : Std.I64) (signed : Bool) (h : 0 ≤ v.val ∧ v.val < 2 ^ 32) (low : signed = true → v.val < 2 ^ 31) :
    bald_output_apply_util.check_word32 v signed = ok (.Ok ()) := by
  cases signed
  · simp only [bald_output_apply_util.check_word32, Bool.false_eq_true, ite_false, core.convert.num.TryFromU32I64.try_from]
    split <;> simp [core.result.Result.is_ok]
  · have small : Small 32 v.val := ⟨by omega, low rfl⟩
    simp only [bald_output_apply_util.check_word32, ite_true, check_i32, small]

private theorem slice_val {n : Std.Usize} (a : Std.Array Std.U8 n) : a.to_slice.val = a.val := by simp [Array.to_slice]

theorem write32 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ s.val.length) :
    ∃ t, bald_output_apply_util.write32_at_off s k v = ok t ∧ t.val = s.val.setSlice! k.val (little 4 v.val) := by
  obtain ⟨m, a, back, r, add, wrap, cut, copy, done, is⟩ :=
    LeFields.store s (Array.to_slice (core.num.U32.to_le_bytes v)) k 4#usize
      (by rw [slice_val]; exact (core.num.U32.to_le_bytes v).property) room
  refine ⟨r, ?_, by rw [is, slice_val, bytes32]⟩
  simp only [bald_output_apply_util.write32_at_off, add, wrap, cut, copy, done, lift, bind_ok, bind_tc_ok, uncurry]

theorem write64 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U64) (room : k.val + 8 ≤ s.val.length) :
    ∃ t, bald_output_apply_util.write64_at_off s k v = ok t ∧ t.val = s.val.setSlice! k.val (little 8 v.val) := by
  obtain ⟨m, a, back, r, add, wrap, cut, copy, done, is⟩ :=
    LeFields.store s (Array.to_slice (core.num.U64.to_le_bytes v)) k 8#usize
      (by rw [slice_val]; exact (core.num.U64.to_le_bytes v).property) room
  refine ⟨r, ?_, by rw [is, slice_val, bytes64]⟩
  simp only [bald_output_apply_util.write64_at_off, add, wrap, cut, copy, done, lift, bind_ok, bind_tc_ok, uncurry]

private theorem seen {n : Std.Usize} (a : Std.Array Std.U8 n) : Array.Insts.CoreConvertAsRefSlice.as_ref a = ok a.to_slice := rfl

theorem inside (low high v : Std.I64) (h : low.val ≤ v.val ∧ v.val < high.val) : core.ops.range.Range.contains
    core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 { start := low, «end» := high } v = ok true := by
  simp [core.ops.range.Range.contains, core.cmp.impls.PartialOrdI64.le, core.cmp.impls.PartialOrdI64.lt, h.2, Int.not_lt.mpr h.1]

open bald_binary_read.endian in
theorem put16 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U16) (room : k.val + 2 ≤ s.val.length) :
    ∃ t, ByteOrder.put_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
        U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s k v = ok t ∧
      t.val = s.val.setSlice! k.val (little 2 v.val) := by
  obtain ⟨m, a, back, r, add, wrap, cut, copy, done, is⟩ :=
    LeFields.store s (Array.to_slice (core.num.U16.to_le_bytes v)) k 2#usize
      (by rw [slice_val]; exact (core.num.U16.to_le_bytes v).property) room
  refine ⟨r, ?_, by rw [is, slice_val, bytes16]⟩
  simp only [ByteOrder.put_at.default, U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
    Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN, U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes,
    Array.Insts.CoreConvertAsRefSlice, seen, core.ops.index.IndexMutSlice, Bool.false_eq_true, ite_false,
    add, wrap, cut, copy, done, lift, bind_ok, bind_tc_ok, uncurry]

open bald_binary_read.endian in
/-- An `i16` is stored as the `u16` with its bits. -/
theorem put_signed16 (s : Slice Std.U8) (k : Std.Usize) (v : Std.I16) (room : k.val + 2 ≤ s.val.length) :
    ∃ t, ByteOrder.put_at.default (Order.Insts.Bald_binary_readEndianByteOrder false)
        I16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s k v = ok t ∧
      t.val = s.val.setSlice! k.val (little 2 (⟨v.bv⟩ : Std.U16).val) := by
  have same : core.num.I16.to_le_bytes v = core.num.U16.to_le_bytes ⟨v.bv⟩ := rfl
  obtain ⟨m, a, back, r, add, wrap, cut, copy, done, is⟩ :=
    LeFields.store s (Array.to_slice (core.num.U16.to_le_bytes ⟨v.bv⟩)) k 2#usize
      (by rw [slice_val]; exact (core.num.U16.to_le_bytes ⟨v.bv⟩).property) room
  refine ⟨r, ?_, by rw [is, slice_val, bytes16]⟩
  simp only [ByteOrder.put_at.default, I16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
    Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN, I16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes, same,
    Array.Insts.CoreConvertAsRefSlice, seen, core.ops.index.IndexMutSlice, Bool.false_eq_true, ite_false,
    add, wrap, cut, copy, done, lift, bind_ok, bind_tc_ok, uncurry]

theorem Is.signed16 {v : Std.I64} {x : Int} (h : Is v x) : (⟨(IScalar.cast .I16 v).bv⟩ : Std.U16).val = CoreLink.Patch.word 2 x := h.word16

theorem Is.signed8 {v : Std.I64} {x : Int} (h : Is v x) : (IScalar.hcast .U8 (IScalar.cast .I8 v)).val = CoreLink.Patch.word 1 x := by
  change (((v.bv.signExtend 8)).signExtend 8).toNat = _
  rw [BitVec.signExtend_eq]; exact h.word8

/-- `a.wrapping_add(b)` as addresses, then read as signed. -/
theorem Is.address (a b : Std.U64) : Is (UScalar.hcast .I64 (core.num.U64.wrapping_add a b)) (a.val + b.val) := by
  change (a.bv + b.bv).setWidth 64 = _
  rw [BitVec.setWidth_eq, BitVec.ofInt_add]
  congr 1 <;> exact BitVec.eq_of_toNat_eq (by simp)

theorem Is.apart {a b : Std.U64} {x y : Int} (h : Is (UScalar.hcast .I64 a) x) (k : Is (UScalar.hcast .I64 b) y) :
    Is (UScalar.hcast .I64 (core.num.U64.wrapping_sub a b)) (x - y) := by
  change (a.bv - b.bv).setWidth 64 = _
  change a.bv.setWidth 64 = _ at h
  change b.bv.setWidth 64 = _ at k
  rw [BitVec.setWidth_eq] at *
  rw [h, k, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem sap (s a p : Std.I64) : got.sap s a p = ok (core.num.I64.wrapping_sub (core.num.I64.wrapping_add s a) p) := by
  simp only [got.sap, lift, bind_ok, bind_tc_ok]

end Apply

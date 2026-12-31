import EhFrameRead
import StubBytes

/-! Four- and eight-byte reads of an unwind section, in either byte order. -/
open Aeneas Aeneas.Std Result bald_eh_frame_read
namespace EhFrame
open Stub
set_option maxRecDepth 4000

/-- The value of octets in the section's byte order. -/
def number (big : Bool) (bs : List Std.U8) : Nat := if big then unsigned bs.reverse else unsigned bs

private theorem inj (l m : List Std.U8) (len : l.length = m.length) (eq : unsigned l = unsigned m) : l = m := by
  induction l generalizing m with
  | nil => exact (List.length_eq_zero_iff.mp len.symm).symm
  | cons a xs ih =>
    cases m with
    | nil => simp at len
    | cons b bs =>
      have ha : a.val < 256 := a.bv.isLt
      have hb : b.val < 256 := b.bv.isLt
      simp only [unsigned] at eq
      rw [UScalar.eq_of_val_eq (show a.val = b.val by omega),
        ih bs (by simpa using len) (by omega)]

private theorem bytes32 (x : Std.U32) : unsigned (core.num.U32.to_le_bytes x).val = x.val := by
  have same : ((core.num.U32.to_le_bytes x).val).map Std.U8.bv = x.bv.toLEBytes := by
    simp only [core.num.U32.to_le_bytes,Array.from_val,List.map_map]
    exact List.map_id _
  rw [← little,same,BitVec.fromLEBytes_toLEBytes (by decide),BitVec.toNat_cast]
  rfl

private theorem bytes64 (x : Std.U64) : unsigned (core.num.U64.to_le_bytes x).val = x.val := by
  have same : ((core.num.U64.to_le_bytes x).val).map Std.U8.bv = x.bv.toLEBytes := by
    simp only [core.num.U64.to_le_bytes,Array.from_val,List.map_map]
    exact List.map_id _
  rw [← little,same,BitVec.fromLEBytes_toLEBytes (by decide),BitVec.toNat_cast]
  rfl

theorem swapped32 (a : Array Std.U8 4#usize) :
    (core.num.U32.swap_bytes (core.num.U32.from_le_bytes a)).val = unsigned a.val.reverse := by
  have back : (core.num.U32.to_le_bytes (core.num.U32.from_le_bytes a)).val = a.val :=
    inj _ _ (by simp) (by rw [bytes32,word32])
  rw [← little,← back,List.map_reverse]
  exact (BitVec.toNat_cast (by simp) _).trans (BitVec.toNat_cast (by simp) _)

theorem swapped64 (a : Array Std.U8 8#usize) :
    (core.num.U64.swap_bytes (core.num.U64.from_le_bytes a)).val = unsigned a.val.reverse := by
  have back : (core.num.U64.to_le_bytes (core.num.U64.from_le_bytes a)).val = a.val :=
    inj _ _ (by simp) (by rw [bytes64,word64])
  rw [← little,← back,List.map_reverse]
  exact (BitVec.toNat_cast (by simp) _).trans (BitVec.toNat_cast (by simp) _)

theorem cut (s : Slice Std.U8) (i n : Std.Usize) :
    ∃ o, bald_binary_read.slice s i n = ok o ∧
      if i.val + n.val ≤ s.val.length then ∃ v, o = some v ∧ v.val = (s.val.drop i.val).take n.val
      else o = none := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec i n
  cases h : Std.Usize.checked_add i n with
  | none =>
    rw [h] at add
    simp at add
    refine ⟨none,?_,by rw [ite_eq_right (by omega)]⟩
    simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
      core.option.Try.branch,core.option.FromResidual.from_residual]
  | some j =>
    rw [h] at add
    have eq : j.val = i.val + n.val := add.2.1
    by_cases fit : i.val + n.val ≤ s.val.length <;>
      simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.Try.branch,core.option.FromResidual.from_residual,eq,fit,
        core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,List.slice]

/-- The four bytes at an offset, if the section holds them all. -/
theorem read32 (r : Records) (i : Std.Usize) :
    ∃ o, Records.u32 r i = ok o ∧
      if i.val + 4 ≤ r.bytes.val.length then
        ∃ v, o = some v ∧ v.val = number r.big ((r.bytes.val.drop i.val).take 4)
      else o = none := by
  obtain ⟨o,run,is⟩ := cut r.bytes i 4#usize
  change if i.val + 4 ≤ _ then _ else _ at is
  split at is <;> rename_i fit
  · obtain ⟨v,rfl,val⟩ := is
    have len : v.length = (4#usize : Std.Usize).val := by
      rw [Slice.length,val]; simp; omega
    simp only [Records.u32,bald_binary_read.read_u32_le,run,bind_ok,core.option.Try.branch,
      core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift,core.option.Option.map,
      Records.u32.closure.Insts.CoreOpsFunctionFnOnceTupleU32U32.call_once]
    cases big : r.big
    · simp [word32,val,number,fit]
    · simp [swapped32,val,number,fit]
  · subst is
    simp [fit,Records.u32,bald_binary_read.read_u32_le,run,core.option.Try.branch,
      core.option.FromResidual.from_residual,core.option.Option.map]

/-- The eight bytes at an offset, if the section holds them all. -/
theorem read64 (r : Records) (i : Std.Usize) :
    ∃ o, Records.u64 r i = ok o ∧
      if i.val + 8 ≤ r.bytes.val.length then
        ∃ v, o = some v ∧ v.val = number r.big ((r.bytes.val.drop i.val).take 8)
      else o = none := by
  obtain ⟨o,run,is⟩ := cut r.bytes i 8#usize
  change if i.val + 8 ≤ _ then _ else _ at is
  split at is <;> rename_i fit
  · obtain ⟨v,rfl,val⟩ := is
    have len : v.length = (8#usize : Std.Usize).val := by
      rw [Slice.length,val]; simp; omega
    simp only [Records.u64,bald_binary_read.read_u64_le,run,bind_ok,core.option.Try.branch,
      core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift,core.option.Option.map,
      Records.u64.closure.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]
    cases big : r.big
    · simp [word64,val,number,fit]
    · simp [swapped64,val,number,fit]
  · subst is
    simp [fit,Records.u64,bald_binary_read.read_u64_le,run,core.option.Try.branch,
      core.option.FromResidual.from_residual,core.option.Option.map]

/-- The low and high halves of a little-endian record header are its
length and CIE id, respectively. -/
theorem header (bs : List Std.U8) (room : 8 ≤ bs.length) (h : Std.U64)
    (read : h.val = number false (bs.take 8)) :
    (UScalar.cast .U32 h : Std.U32).val = number false (bs.take 4) ∧
    h.val / 2^32 = number false ((bs.drop 4).take 4) := by
  have join (a b : List Std.U8) : unsigned (a ++ b) = unsigned a + 256 ^ a.length * unsigned b := by
    induction a with
    | nil => simp [unsigned]
    | cons x a ih => simp only [List.cons_append,unsigned,ih,List.length_cons,Nat.pow_succ]; ring
  have four : (bs.take 4).length = 4 := by simp; omega
  have size : unsigned (bs.take 4) < 2 ^ 32 := by
    rw [← little]
    have bound := (BitVec.fromLEBytes ((bs.take 4).map Std.U8.bv)).isLt
    exact bound.trans_eq (by rw [List.length_map,four])
  simp only [number,Bool.false_eq_true,ite_false] at read ⊢
  rw [show 8 = 4 + 4 by rfl,List.take_add,join,four] at read
  rw [UScalar.cast_val_eq]
  change h.val % 2^32 = _ ∧ _
  omega

end EhFrame

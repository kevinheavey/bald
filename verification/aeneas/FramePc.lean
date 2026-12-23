import LinkFields
import SystemLinkFrames
import EhFramePcBegin

/-! The address and size that a frame description covers. Where the reference reads
both fields in the encoding of the CIE, so does Bald, with the same results. -/
open Aeneas Aeneas.Std Result bald_eh_frame_pc_begin LinkBytes
open SystemLink (Machine)
open SystemLink.Frames (address extent pointerSize)
open Relr.Elf (number)
namespace FramePc
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

private theorem reads (b : ByteArray) (p n : Nat) : Machine.x86.read b p n = number b p n := rfl
private theorem space : Machine.x86.space = 2^64 := rfl
private theorem wide_word : Machine.x86.word = 8 := rfl

private theorem cut (s : Slice Std.U8) (i n : Std.Usize) (fit : i.val + n.val ≤ s.val.length) :
    ∃ v, bald_binary_read.slice s i n = ok (some v) ∧ v.val = Stub.field s.val i.val n.val := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec i n
  cases h : Std.Usize.checked_add i n with
  | none => rw [h] at add; simp at add; omega
  | some j =>
    rw [h] at add
    have eq : j.val = i.val + n.val := add.2.1
    simp [bald_binary_read.slice,bald_binary_read.range_end,lift,h,core.option.Option.filter,
      bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
      core.option.Try.branch,eq,fit,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
      List.slice,Stub.field]

/-- The number that the reference reads at a position. -/
abbrev at_ (s : Slice Std.U8) (i n : Nat) := number (bytes s.val) i n

theorem read16 (s : Slice Std.U8) (i : Std.Usize) (fit : i.val + 2 ≤ s.val.length) :
    ∃ v, bald_binary_read.read_u16_le s i = ok (some v) ∧ v.val = at_ s i.val 2 := by
  obtain ⟨v,run,val⟩ := cut s i 2#usize fit
  have len : v.length = (2#usize : Std.Usize).val := by rw [Slice.length,val]; simp [Stub.field]; omega
  refine ⟨core.num.U16.from_le_bytes (.from v.val len),by simp only [bald_binary_read.read_u16_le,run,bind_ok,core.option.Try.branch,
    core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift],?_⟩
  rw [Stub.word16,at_,LinkFields.number_unsigned _ _ _ fit,Array.from_val]
  exact congrArg Stub.unsigned val

theorem read32 (s : Slice Std.U8) (i : Std.Usize) (fit : i.val + 4 ≤ s.val.length) :
    ∃ v, bald_binary_read.read_u32_le s i = ok (some v) ∧ v.val = at_ s i.val 4 := by
  obtain ⟨v,run,val⟩ := cut s i 4#usize fit
  have len : v.length = (4#usize : Std.Usize).val := by rw [Slice.length,val]; simp [Stub.field]; omega
  refine ⟨core.num.U32.from_le_bytes (.from v.val len),by simp only [bald_binary_read.read_u32_le,run,bind_ok,core.option.Try.branch,
    core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift],?_⟩
  rw [Stub.word32,at_,LinkFields.number_unsigned _ _ _ fit,Array.from_val]
  exact congrArg Stub.unsigned val

theorem read64 (s : Slice Std.U8) (i : Std.Usize) (fit : i.val + 8 ≤ s.val.length) :
    ∃ v, bald_binary_read.read_u64_le s i = ok (some v) ∧ v.val = at_ s i.val 8 := by
  obtain ⟨v,run,val⟩ := cut s i 8#usize fit
  have len : v.length = (8#usize : Std.Usize).val := by rw [Slice.length,val]; simp [Stub.field]; omega
  refine ⟨core.num.U64.from_le_bytes (.from v.val len),by simp only [bald_binary_read.read_u64_le,run,bind_ok,core.option.Try.branch,
    core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift],?_⟩
  rw [Stub.word64,at_,LinkFields.number_unsigned _ _ _ fit,Array.from_val]
  exact congrArg Stub.unsigned val

/-- The same eight bytes as a signed number. -/
theorem readI64 (s : Slice Std.U8) (i : Std.Usize) (fit : i.val + 8 ≤ s.val.length) :
    ∃ v, bald_binary_read.read_i64_le s i = ok (some v) ∧ v.bv.toNat = at_ s i.val 8 := by
  obtain ⟨v,run,val⟩ := cut s i 8#usize fit
  have len : v.length = (8#usize : Std.Usize).val := by rw [Slice.length,val]; simp [Stub.field]; omega
  refine ⟨core.num.I64.from_le_bytes (.from v.val len),by simp only [bald_binary_read.read_i64_le,run,bind_ok,core.option.Try.branch,
    core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift],?_⟩
  rw [at_,LinkFields.number_unsigned _ _ _ fit]
  refine Eq.trans ?_ ((Stub.word64 (.from v.val len)).trans (congrArg Stub.unsigned ((Array.from_val ..).trans val)))
  rfl

private theorem small : ∀ l : List Std.U8, Stub.unsigned l < 256^l.length
  | [] => by simp [Stub.unsigned]
  | b :: l => by
    have := small l
    have : b.val < 256 := b.hBounds
    simp only [Stub.unsigned,List.length_cons,Nat.pow_succ]
    omega

theorem below {s : Slice Std.U8} {i n : Nat} (fit : i + n ≤ s.val.length) : at_ s i n < 256^n := by
  have len : (Stub.field s.val i n).length = n := by simp [Stub.field]; omega
  have := small (Stub.field s.val i n)
  rwa [len,← LinkFields.number_unsigned _ _ _ fit] at this

/-- The encodings of an address that the reference reads. -/
theorem encodings {b : ByteArray} {enc p a pc : Nat} (h : address b enc p a = .ok pc) :
    enc ∈ [0x00,0x02,0x03,0x04,0x0a,0x0b,0x0c,0x10,0x12,0x13,0x14,0x1a,0x1b,0x1c] := by
  unfold address at h
  cases w : pointerSize .x86 enc with
  | none => simp [w] at h
  | some n =>
    have low : enc%16 ∈ [0,4,12,3,11,2,10] := by
      unfold pointerSize at w
      split at w <;> simp_all
    have high : enc/16 = 0 ∨ enc/16 = 1 := by
      rw [w] at h
      simp only at h
      split at h
      · left; assumption
      · right; assumption
      · cases h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at low ⊢
    omega

/-! What the decoder's closures give for fields that are there. -/

private theorem word (s : Slice Std.U8) (fit : 4 ≤ s.val.length) : ∃ v, ∀ t : Str,
    decode_pc_begin_in.closure_1.Insts.CoreOpsFunctionFnTupleShared4SliceU8ResultU32Error.call ((),t,false) s =
      ok (.Ok v) ∧ v.val = at_ s 0 4 := by
  obtain ⟨v,run,is⟩ := read32 s 0#usize fit
  refine ⟨v,fun t => ⟨?_,is⟩⟩
  simp [decode_pc_begin_in.closure_1.Insts.CoreOpsFunctionFnTupleShared4SliceU8ResultU32Error.call,run,
    core.option.Option.ok_or_else,core.result.Result.map,
    decode_pc_begin_in.closure_1.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U32.call_once]

private theorem half (s : Slice Std.U8) (fit : 2 ≤ s.val.length) : ∃ v, ∀ t : Str,
    decode_pc_begin_in.closure_4.Insts.CoreOpsFunctionFnTupleShared4SliceU8ResultU16Error.call ((),t,false) s =
      ok (.Ok v) ∧ v.val = at_ s 0 2 := by
  obtain ⟨v,run,is⟩ := read16 s 0#usize fit
  refine ⟨v,fun t => ⟨?_,is⟩⟩
  simp [decode_pc_begin_in.closure_4.Insts.CoreOpsFunctionFnTupleShared4SliceU8ResultU16Error.call,run,
    core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,anyhow.Ok]

private theorem empty4 (s : Slice Std.U8) (fit : 8 ≤ s.val.length) :
    decode_pc_begin_in.closure_2.Insts.CoreOpsFunctionFnTupleShared1SliceU8Bool.call () s =
      ok (decide (at_ s 4 4 = 0)) := by
  obtain ⟨v,run,is⟩ := read32 s 4#usize fit
  rw [show at_ s 4 4 = v.val from is.symm]
  simp [decode_pc_begin_in.closure_2.Insts.CoreOpsFunctionFnTupleShared1SliceU8Bool.call,run,
    core.option.Option.is_some_and,decode_pc_begin_in.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once,
    UScalar.eq_equiv]

private theorem empty2 (s : Slice Std.U8) (fit : 4 ≤ s.val.length) :
    decode_pc_begin_in.closure_3.Insts.CoreOpsFunctionFnTupleShared1SliceU8Bool.call () s =
      ok (decide (at_ s 2 2 = 0)) := by
  obtain ⟨v,run,is⟩ := read16 s 2#usize fit
  rw [show at_ s 2 2 = v.val from is.symm]
  simp [decode_pc_begin_in.closure_3.Insts.CoreOpsFunctionFnTupleShared1SliceU8Bool.call,run,
    core.option.Option.is_some_and,decode_pc_begin_in.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU16Bool.call_once,
    UScalar.eq_equiv]

private theorem empty8 (v : Std.I64) : decode_pc_begin_in.closure_6.Insts.CoreOpsFunctionFnOnceTupleI64Bool.call_once () v =
    ok (decide (v.bv.toNat = 0)) := by
  have : v = 0#i64 ↔ v.bv.toNat = 0 :=
    ⟨fun h => by rw [h]; rfl,fun h => (IScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toNat_eq h)⟩
  simp [decode_pc_begin_in.closure_6.Insts.CoreOpsFunctionFnOnceTupleI64Bool.call_once,this]

/-- A sign bit extends to all higher bits. -/
private theorem wide {w : Nat} (pos : 0 < w) (le : w ≤ 64) (x : BitVec w) :
    (x.signExtend 64).toNat = if x.toNat ≥ 2^(w-1) then x.toNat+2^64-2^w else x.toNat := by
  have lt := x.isLt
  have top : 2^w ≤ 2^64 := Nat.pow_le_pow_right (by decide) le
  rw [BitVec.toNat_signExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega)]
  have half : 2^w = 2*2^(w-1) := by rw [← Nat.pow_succ']; congr 1; omega
  by_cases h : x.toNat ≥ 2^(w-1)
  · rw [ite_eq_left (by rw [BitVec.msb_eq_decide]; simpa using h),ite_eq_left h]; omega
  · rw [ite_eq_right (by rw [BitVec.msb_eq_decide]; simpa using h),ite_eq_right h]; omega

private theorem sext32 (x : Std.U32) : (IScalar.cast .I64 (UScalar.hcast .I32 x) : Std.I64).bv.toNat =
    if x.val ≥ 2^31 then x.val+2^64-2^32 else x.val :=
  wide (by decide) (by decide) x.bv

private theorem sext16 (x : Std.U16) : (IScalar.cast .I64 (UScalar.hcast .I16 x) : Std.I64).bv.toNat =
    if x.val ≥ 2^15 then x.val+2^64-2^16 else x.val :=
  wide (by decide) (by decide) x.bv

private theorem zext32 (x : Std.U32) : (UScalar.hcast .I64 x : Std.I64).bv.toNat = x.val :=
  (BitVec.toNat_setWidth ..).trans (Nat.mod_eq_of_lt (Nat.lt_trans x.bv.isLt (by decide)))

private theorem zext16 (x : Std.U16) : (UScalar.hcast .I64 x : Std.I64).bv.toNat = x.val :=
  (BitVec.toNat_setWidth ..).trans (Nat.mod_eq_of_lt (Nat.lt_trans x.bv.isLt (by decide)))

private theorem absolute (v : Std.I64) : (IScalar.hcast .U64 v : Std.U64).val = v.bv.toNat % 2^64 := by
  change (v.bv.signExtend 64).toNat = _
  rw [BitVec.signExtend_eq]
  exact (Nat.mod_eq_of_lt v.bv.isLt).symm

private theorem relative (a : Std.U64) (v : Std.I64) :
    (IScalar.hcast .U64 (core.num.I64.wrapping_add (UScalar.hcast .I64 a) v) : Std.U64).val = (v.bv.toNat + a.val) % 2^64 := by
  change ((a.bv.setWidth 64 + v.bv).signExtend 64).toNat = _
  rw [BitVec.signExtend_eq,BitVec.setWidth_eq,BitVec.toNat_add,Nat.add_comm]
  rfl

set_option hygiene false in
/-- One encoding: its number of bytes, format and base, and what the reads of its fields give. -/
local macro "encoding" k:term "," n:num "," low:term "," high:term "," first:term "," second:term : tactic => `(tactic| (
  obtain rfl := lit $k h
  have w : n = $n := by simpa [pointerSize,wide_word] using width.symm
  subst w
  have and : ($k &&& 15#u8 : Std.U8) = ⟨$low⟩ := rfl
  have top : ($k &&& 112#u8 : Std.U8) = ⟨$high⟩ := rfl
  have none : ($k : Std.U8) ≠ DW_EH_PE_OMIT := by unfold DW_EH_PE_OMIT; decide
  obtain ⟨x,rx⟩ := $first
  have ry := $second
  have vx := (rx (toStr "")).2
  simp [extent,pointerSize,reads,wide_word,pure,Except.pure] at covers
  subst covers
  simp only [decode_pc_begin_in,lift,(rx _).1,ry,and,top,none,ite_false,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine ⟨_,rfl,?_⟩
  simp [address,pointerSize,reads,space,wide_word,pure,Except.pure,← vx] at start
  first | rw [relative] | rw [absolute]
  first | rw [sext32] | rw [sext16] | rw [zext32] | rw [zext16]
  simp [← start]))

set_option hygiene false in
/-- The same for a field of eight bytes. -/
local macro "eight" k:term "," low:term "," high:term : tactic => `(tactic| (
  obtain rfl := lit $k h
  have w : n = 8 := by simpa [pointerSize,wide_word] using width.symm
  subst w
  have and : ($k &&& 15#u8 : Std.U8) = ⟨$low⟩ := rfl
  have top : ($k &&& 112#u8 : Std.U8) = ⟨$high⟩ := rfl
  have none : ($k : Std.U8) ≠ DW_EH_PE_OMIT := by unfold DW_EH_PE_OMIT; decide
  obtain ⟨x,rx,vx⟩ := readI64 s 0#usize (by change 0+8 ≤ _; omega)
  obtain ⟨y,ry,vy⟩ := readI64 s 8#usize (by change 8+8 ≤ _; omega)
  change _ = at_ s 0 8 at vx
  change _ = at_ s 8 8 at vy
  simp [extent,pointerSize,reads,wide_word,pure,Except.pure] at covers
  subst covers
  simp only [decode_pc_begin_in,lift,rx,ry,and,top,none,ite_false,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.ok_or_else,core.option.Option.is_some_and,empty8,Bool.false_eq_true]
  refine ⟨_,by rw [vy]; rfl,?_⟩
  simp [address,pointerSize,reads,space,wide_word,pure,Except.pure,← vx] at start
  first | rw [relative] | rw [absolute]
  simp [← start,Nat.add_comm]))

/-- If the reference reads the address and size of a frame description, Bald reads the same
address, and says that the description covers nothing exactly if the size is zero. -/
theorem decodes (s : Slice Std.U8) (enc : Std.U8) (a : Std.U64) (pc size n : Nat)
    (start : address (bytes s.val) enc.val 0 a.val = .ok pc) (covers : extent (bytes s.val) enc.val 0 = .ok size)
    (width : pointerSize .x86 enc.val = some n) (room : 2*n ≤ s.val.length) :
    ∃ v, decode_pc_begin_in s enc a 8#usize false = ok (.Ok (v,decide (size = 0))) ∧ v.val = pc := by
  have known := encodings start
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  have lit (k : Std.U8) (h : enc.val = k.val) : enc = k := UScalar.eq_of_val_eq h
  rcases known with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · eight 0x00#u8, 0#8, 0#8
  · encoding 0x02#u8, 2, 2#8, 0#8, half s (by omega), empty2 s (by omega)
  · encoding 0x03#u8, 4, 3#8, 0#8, word s (by omega), empty4 s (by omega)
  · eight 0x04#u8, 4#8, 0#8
  · encoding 0x0a#u8, 2, 10#8, 0#8, half s (by omega), empty2 s (by omega)
  · encoding 0x0b#u8, 4, 11#8, 0#8, word s (by omega), empty4 s (by omega)
  · eight 0x0c#u8, 12#8, 0#8
  · eight 0x10#u8, 0#8, 16#8
  · encoding 0x12#u8, 2, 2#8, 16#8, half s (by omega), empty2 s (by omega)
  · encoding 0x13#u8, 4, 3#8, 16#8, word s (by omega), empty4 s (by omega)
  · eight 0x14#u8, 4#8, 16#8
  · encoding 0x1a#u8, 2, 10#8, 16#8, half s (by omega), empty2 s (by omega)
  · encoding 0x1b#u8, 4, 11#8, 16#8, word s (by omega), empty4 s (by omega)
  · eight 0x1c#u8, 12#8, 16#8

/-- The size of the described code, read from the whole section. -/
theorem covers (s : Slice Std.U8) (record : Std.Usize) (enc : Std.U8) (size n : Nat)
    (read : extent (bytes s.val) enc.val (record.val+8) = .ok size)
    (width : pointerSize .x86 enc.val = some n) (room : record.val+8+2*n ≤ s.val.length) :
    ∃ v, range_extent s record enc false false = ok (some v) ∧ v.val = size := by
  have mx := s.property
  have low : enc.val%16 ∈ [0,4,12,3,11,2,10] := by
    unfold pointerSize at width
    split at width <;> simp_all
  have mask : (enc &&& 15#u8 : Std.U8) = ⟨BitVec.ofNat 8 (enc.val%16)⟩ := by
    apply UScalar.eq_of_val_eq
    change (enc.bv &&& 15#8).toNat = enc.val%16%256
    rw [BitVec.toNat_and]
    change enc.val &&& (2^4-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  obtain ⟨p,plus,wrap,pis⟩ := Straight.plusSize record 8#usize (by change _+8 ≤ _; omega)
  change p.val = record.val+8 at pis
  have ends (k : Std.Usize) (h : k.val = n) : ∃ q, p+k = ok q ∧ Std.Usize.wrapping_add p k = q ∧ q.val = record.val+8+n := by
    obtain ⟨q,a,b,c⟩ := Straight.plusSize p k (by omega)
    exact ⟨q,a,b,by omega⟩
  simp only [extent,width,reads,pure,Except.pure,Except.ok.injEq] at read
  subst read
  simp only [List.mem_cons,List.not_mem_nil,or_false] at low
  rcases low with h | h | h | h | h | h | h
  all_goals
    simp only [pointerSize,h,wide_word,Option.some.injEq] at width
    subst width
    rw [h] at mask
    first
      | obtain ⟨q,plus',wrap',qis⟩ := ends 8#usize rfl
        obtain ⟨v,run,is⟩ := read64 s q (by omega)
      | obtain ⟨q,plus',wrap',qis⟩ := ends 4#usize rfl
        obtain ⟨v,run,is⟩ := read32 s q (by omega)
      | obtain ⟨q,plus',wrap',qis⟩ := ends 2#usize rfl
        obtain ⟨v,run,is⟩ := read16 s q (by omega)
    rw [qis] at is
    simp only [range_extent,lift,mask,bind_ok,bind_tc_ok,plus,wrap,plus',wrap',run,core.option.Option.map,Bool.false_eq_true,ite_false,
      range_extent.closure.Insts.CoreOpsFunctionFnOnceTupleU16U64.call_once,
      range_extent.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once,
      range_extent.closure_2.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]
    exact ⟨_,rfl,is⟩

#print axioms decodes
#print axioms covers
end FramePc

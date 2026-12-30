import LinkFields
import Straight
import PartialLoop
import ParFold
import MachoLinkUtil

/-! The number that Bald adds to the address of a pointer is what the field holds in the object file, and the addend of a relocation before it. -/
open Aeneas Aeneas.Std Result bald_macho_link_util
open bald_macho_read.pairs (PairedRelocation)
namespace MachoPointerAddend
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem record_at {d : Slice Std.U8} {n : Std.Usize} (room : n.val+8 ≤ d.val.length) :
    ∃ r : bald_binary_read.FixedRecord 8#usize, relocation_field d n = ok (.Ok r) ∧ r.bytes.val = (d.val.drop n.val).take 8 := by
  have top := d.property
  obtain ⟨e,_,_,add_⟩ := Straight.plusSize n 8#usize (by change n.val+8 ≤ _; omega)
  replace add_ : e.val = n.val+8 := add_
  have sum : Usize.checked_add n 8#usize = some e := by
    have := Std.Usize.checked_add_bv_spec n 8#usize
    cases h : Usize.checked_add n 8#usize <;> rw [h] at this <;> simp at this ⊢
    · omega
    · exact UScalar.eq_of_val_eq (by omega)
  have ended_ : bald_binary_read.range_end d n 8#usize = ok (some e) := by
    have keep : bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once d e = ok true := by
      refine congrArg ok (decide_eq_true ?_)
      change e.val ≤ (Slice.len d).val
      rw [show (Slice.len d).val = d.val.length by simp]; omega
    unfold bald_binary_read.range_end
    simp only [sum,lift,bind_ok]
    exact (Straight.pass keep _).trans rfl
  obtain ⟨part_,cut,pv⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨n,e⟩ = ok s ∧ s.val = (d.val.drop n.val).take 8 := by
    have h1 : n ≤ e := by show n.val ≤ e.val; omega
    have h2 : e.val ≤ d.val.length := by omega
    refine ⟨_,by simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index]; rw [ite_eq_left ⟨h1,h2⟩],?_⟩
    rw [Slice.from_val]
    simp [List.slice,add_]
  have len : part_.val.length = 8 := by rw [pv]; simp; omega
  have size : Slice.len part_ = 8#usize := UScalar.eq_of_val_eq (by simp [len])
  have made : core.array.TryFromSharedArraySlice.try_from 8#usize part_ = ok (.Ok (.from part_.val (by scalar_tac))) := by
    unfold core.array.TryFromSharedArraySlice.try_from
    rw [dite_eq_left size]
  refine ⟨⟨.from part_.val (by scalar_tac)⟩,?_,by simp [pv]⟩
  unfold relocation_field bald_binary_read.FixedRecord.at bald_binary_read.slice bald_binary_read.FixedRecord.new
  simp only [ended_,bind_ok,core.option.Try.branch,cut,made,core.result.Result.ok,core.option.Option.ok_or_else]

theorem holds {r : bald_binary_read.FixedRecord 8#usize} : ∃ a : Array Std.U8 8#usize, a.val = r.bytes.val ∧ bald_binary_read.FixedRecord.i64_le 0#usize r = ok (core.num.I64.from_le_bytes a) := by
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,rv⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7, r.bytes.val = [b0,b1,b2,b3,b4,b5,b6,b7] := by
    have len := r.bytes.property
    match e : r.bytes.val, len with
    | [b0,b1,b2,b3,b4,b5,b6,b7], _ => exact ⟨b0,b1,b2,b3,b4,b5,b6,b7,rfl⟩
  have at_ (k : Std.Usize) (x : Std.U8) (h : [b0,b1,b2,b3,b4,b5,b6,b7][k.val]? = some x) : Array.index_usize r.bytes k = ok x := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨y,run,same_⟩ := Straight.result (Array.index_usize_spec r.bytes k (by rw [Array.length,rv]; exact lt))
    rw [run,same_]
    exact congrArg ok (by rw [← is]; simp [rv])
  have sum (k : Std.Usize) : 0#usize + k = ok k ∧ Std.Usize.wrapping_add 0#usize k = k := by
    obtain ⟨z,a,b,v⟩ := Straight.plusSize 0#usize k (by have := k.hBounds; scalar_tac)
    obtain rfl : z = k := UScalar.eq_of_val_eq (by rw [v]; simp)
    exact ⟨a,b⟩
  have eight_ : bald_binary_read.FixedRecord.array8 0#usize r = ok (Array.make 8#usize [b0,b1,b2,b3,b4,b5,b6,b7]) := by
    unfold bald_binary_read.FixedRecord.array8
    simp only [sum,lift,bind_ok,at_ 0#usize b0 rfl,at_ 1#usize b1 rfl,at_ 2#usize b2 rfl,at_ 3#usize b3 rfl,at_ 4#usize b4 rfl,at_ 5#usize b5 rfl,at_ 6#usize b6 rfl,at_ 7#usize b7 rfl]
  refine ⟨Array.make 8#usize [b0,b1,b2,b3,b4,b5,b6,b7],by rw [rv]; rfl,?_⟩
  unfold bald_binary_read.FixedRecord.i64_le
  rw [eight_]
  exact Straight.pass rfl _

private theorem natCast {m n : Nat} (h : m = n) (x : BitVec m) : (x.cast h).toNat = x.toNat := by
  subst n; rfl

theorem number_is (a : Array Std.U8 8#usize) : (core.num.I64.from_le_bytes a).val = (BitVec.ofNat 64 (Stub.unsigned a.val)).toInt := by
  have : (core.num.I64.from_le_bytes a).bv = BitVec.ofNat 64 (Stub.unsigned a.val) := by
    refine BitVec.eq_of_toNat_eq ?_
    have value : (core.num.I64.from_le_bytes a).bv.toNat = Stub.unsigned a.val := by
      change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 64).toNat = _
      rw [natCast,Stub.little]
    rw [BitVec.toNat_ofNat,← value,Nat.mod_eq_of_lt (core.num.I64.from_le_bytes a).bv.isLt]
  change (core.num.I64.from_le_bytes a).bv.toInt = _
  rw [this]

/-- **Bald reads what the field holds.** -/
theorem stored_is {obj : bald_macho_input.MachoObject} {sec : bald_macho_input.MachoSection} {r : bald_macho_types.RelocationInfo} {d : Slice Std.U8} {stored : Nat} {v : Std.I64}
    (whole : bald_macho_input.MachoObject.section_bytes obj sec = ok d) (width : bald_macho_types.RelocationInfo.field_width r = ok 8#usize) (positive : 0 ≤ r.r_address.val)
    (field : CoreLink.field (LinkBytes.bytes d.val) r.r_address.val.toNat 8 = .ok stored) (run : pointer_addend obj sec r = ok (.Ok v)) : v.val = (BitVec.ofNat 64 stored).toInt := by
  have place : (IScalar.hcast .Usize r.r_address : Std.Usize).val = r.r_address.val.toNat := by
    have small : r.r_address.val < 2^31 := by have := r.r_address.hBounds; scalar_tac
    rw [IScalar.hcast_val_eq]
    have bits : (2:Int)^31 ≤ 2^UScalarTy.Usize.numBits := by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h]
    rw [Int.emod_eq_of_lt positive (by omega)]
  have room : r.r_address.val.toNat+8 ≤ d.val.length := by
    unfold CoreLink.field at field
    split at field
    · rename_i h; simpa using h
    · cases field
  obtain ⟨fr,at_,rv⟩ := record_at (d := d) (n := IScalar.hcast .Usize r.r_address) (by rw [place]; exact room)
  obtain ⟨a,av,number⟩ := holds (r := fr)
  unfold pointer_addend at run
  simp only [whole,bind_ok,lift,width] at run
  rw [ite_eq_right (by decide)] at run
  simp only [at_,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,number] at run
  cases ParFold.same run
  rw [number_is,av,rv,place]
  rw [LinkFields.field_unsigned _ _ _ room] at field
  cases field; rfl
#print axioms stored_is

end MachoPointerAddend

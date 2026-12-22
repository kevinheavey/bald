import StubBytes
import ValidateDispatch

/-! A lazy PLT entry is `jmp *slot(%rip)`, `push index`, `jmp header`.
It decodes exactly when the opcodes match and the last jump reaches the
header. The slot and index then come from the first two fields. -/
open Aeneas Aeneas.Std Result bald_validate_dispatch
namespace DispatchStub

set_option linter.unusedSimpArgs false

theorem word_value (s : Slice Std.U8) (h : 4 ≤ s.val.length) :
    ∃ w, word s = ok w ∧ w.val = Stub.unsigned (s.val.take 4) ∧
      (UScalar.hcast .I32 w).val = Stub.signed (s.val.take 4) := by
  obtain ⟨r,a,run,copy,bytes⟩ := Stub.loads s h
  refine ⟨core.num.U32.from_le_bytes a,?_,by rw [Stub.word32,bytes],?_⟩
  · unfold word
    simp only [core.slice.index.Slice.index,run,bind_ok,copy,core.result.Result.unwrap]
  · rw [← bytes,← Stub.offset32]
    exact congrArg BitVec.toInt (BitVec.setWidth_eq (core.num.U32.from_le_bytes a).bv)

theorem rip_value (place : Std.U64) (s : Slice Std.U8) (h : 4 ≤ s.val.length) :
    ∃ t, rip place s = ok t ∧
      (t.val : Int) = (place.val + Stub.signed (s.val.take 4)) % 2 ^ 64 := by
  obtain ⟨w,run,_,sign⟩ := word_value s h
  refine ⟨_,by unfold rip; simp only [run,bind_ok,lift]; rfl,?_⟩
  rw [Stub.wraps,core.convert.num.FromI64I32.from_val_eq,sign]

theorem slice_value (stub : Std.Array Std.U8 16#usize) (k : Std.Usize) (h : k.val ≤ 12) :
    ∃ r, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) stub {start := k} = ok r ∧
      4 ≤ r.val.length ∧ r.val.take 4 = Stub.field stub.val k.val 4 := by
  have len : stub.to_slice.val.length = 16 := by simp
  obtain ⟨r,run,bytes⟩ := Stub.tail stub.to_slice k (by omega)
  refine ⟨r,run,by rw [bytes,List.length_drop]; omega,by rw [bytes]; simp [Stub.field]⟩

/-- The two jumps and the push have their fixed encodings. -/
def Opcodes (stub : List Std.U8) : Prop :=
  Stub.field stub 0 2 = [255#u8,37#u8] ∧ Stub.field stub 6 1 = [104#u8] ∧
    Stub.field stub 11 1 = [233#u8]

theorem decoded (stub : Std.Array Std.U8 16#usize) (entry header : Std.U64) :
    decode stub entry header ⦃ result =>
      (result.isSome ↔ Opcodes stub.val ∧ entry.val + 16 ≤ Std.U64.max ∧
        (entry.val + 16 + Stub.signed (Stub.field stub.val 12 4)) % 2 ^ 64 = (header.val : Int)) ∧
      ∀ slot index, result = some (slot,index) →
        (slot.val : Int) = (entry.val + 6 + Stub.signed (Stub.field stub.val 2 4)) % 2 ^ 64 ∧
        index.val = Stub.unsigned (Stub.field stub.val 7 4) ⦄ := by
  obtain ⟨first,run0,bytes0⟩ := Stub.head stub.to_slice 2#usize (by simp)
  have opening : first.val = Stub.field stub.val 0 2 := by rw [bytes0]; simp [Stub.field]
  obtain ⟨last,run12,size12,bytes12⟩ := slice_value stub 12#usize (by simp)
  obtain ⟨near,run2,size2,bytes2⟩ := slice_value stub 2#usize (by simp)
  obtain ⟨push,run7,size7,bytes7⟩ := slice_value stub 7#usize (by simp)
  obtain ⟨b6,at6,is6⟩ := Stub.at_byte stub 6#usize (by simp)
  obtain ⟨b11,at11,is11⟩ := Stub.at_byte stub 11#usize (by simp)
  have is6' : Stub.field stub.val 6 1 = [b6] := is6
  have is11' : Stub.field stub.val 11 1 = [b11] := is11
  have run0' : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) stub {«end» := 2#usize} = ok first := run0
  unfold decode Opcodes
  rw [is6',is11',Stub.byte_eq,Stub.byte_eq]
  simp only [run0',bind_ok,Stub.differ,opening,Array.make_val,at6,at11]
  by_cases head : Stub.field stub.val 0 2 = [255#u8,37#u8]
  case neg => simp [head]
  by_cases six : b6 = 104#u8
  case neg => simp [head,six]
  by_cases eleven : b11 = 233#u8
  case neg => simp [head,six,eleven]
  rcases Stub.add entry 16#u64 with ⟨over,big⟩|⟨after,over,value,fits⟩
  · have big' : ¬ entry.val + 16 ≤ Std.U64.max := by simpa using big
    simp [head,six,eleven,over,lift,core.option.Try.branch,big',core.option.FromResidual.from_residual]
  have fits' : entry.val + 16 ≤ Std.U64.max := by simpa using fits
  have value' : after.val = entry.val + 16 := by simpa using value
  obtain ⟨landing,runL,isL⟩ := rip_value after last size12
  obtain ⟨here,add,wrap,sum⟩ := Straight.plus64 entry 6#u64 (by simp; omega)
  obtain ⟨slot,runS,isS⟩ := rip_value here near size2
  obtain ⟨index,runI,isI,_⟩ := word_value push size7
  have sum' : here.val = entry.val + 6 := by simpa using sum
  have b12 : last.val.take 4 = Stub.field stub.val 12 4 := bytes12
  have b2 : near.val.take 4 = Stub.field stub.val 2 4 := bytes2
  have b7 : push.val.take 4 = Stub.field stub.val 7 4 := bytes7
  rw [b12,value'] at isL
  rw [b2,sum'] at isS
  rw [b7] at isI
  have wide : (UScalar.cast .Usize index).val = index.val := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
    have small : index.val < 2 ^ 32 := by scalar_tac
    rcases System.Platform.numBits_eq with b | b <;>
      simp only [UScalarTy.Usize_numBits_eq,b] <;> omega
  simp only [Nat.cast_add,Nat.cast_ofNat] at isL isS
  simp only [head,six,eleven,over,lift,core.option.Try.branch,bind_ok,run12,runL,add,wrap,run2,
    runS,run7,runI,fits',true_and,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,
    bne_self_eq_false]
  rw [← isL]
  by_cases same : landing = header
  · subst same
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false,WP.spec_ok,Option.isSome_some,
      Option.some.injEq,Prod.mk.injEq]
    refine ⟨trivial,?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨isS,wide.trans isI⟩
  · have ne : ¬ (landing.val : Int) = header.val := fun e => same (UScalar.eq_of_val_eq (by omega))
    simp [same,ne]

#print axioms decoded
end DispatchStub

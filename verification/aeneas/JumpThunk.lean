import Straight
import StubBytes
import LeFields
import MachoIncrThunks

/-! An x86-64 thunk is one jump to its target, followed by traps. -/
open Aeneas Aeneas.Std Result bald_macho_incr_thunks
namespace JumpThunk
set_option linter.unusedSimpArgs false

theorem fits (x : Std.I128) :
    (∃ y, core.convert.num.TryFromI32I128.try_from x = ok (.Ok y) ∧ y.val = x.val ∧ -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31) ∨
    (core.convert.num.TryFromI32I128.try_from x = ok (.Err ()) ∧ ¬ (-2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31)) := by
  unfold core.convert.num.TryFromI32I128.try_from
  split
  · rename_i h; exact .inl ⟨_,rfl,I32.ofInt_val_eq h,h⟩
  · rename_i h; exact .inr ⟨rfl,h⟩

theorem signed_bytes (v : Std.I32) : (Stub.unsigned (core.num.I32.to_le_bytes v).val : Int) = v.val % 2 ^ 32 := by
  have e : (core.num.I32.to_le_bytes v).val = (core.num.U32.to_le_bytes ⟨v.bv⟩).val := by
    simp [core.num.I32.to_le_bytes,core.num.U32.to_le_bytes]
  rw [e,LeFields.value32]
  change (v.bv.toNat : Int) = v.bv.toInt % _
  have := v.bv.isLt
  change v.bv.toNat < 2 ^ 32 at this
  rw [BitVec.toInt_eq_toNat_bmod]
  change _ = Int.bmod _ (2 ^ 32 : Nat) % ((2 ^ 32 : Nat) : Int)
  rw [Int.bmod_emod]
  omega

def blank : Std.Array Std.U8 12#usize := Array.make 12#usize
  [233#u8,204#u8,204#u8,204#u8,204#u8,204#u8,204#u8,204#u8,204#u8,204#u8,204#u8,204#u8]

/-- The jump exists exactly when a signed 32-bit displacement from its end reaches the target. It then stores
that displacement, and the rest of the thunk traps. -/
theorem x86_jump_exact (here target : Std.U64) :
    ∃ out, x86_jump here target = ok out ∧
      (out.isSome ↔ -2 ^ 31 ≤ (target.val : Int) - (here.val + 5) ∧ (target.val : Int) - (here.val + 5) < 2 ^ 31) ∧
      ∀ code, out = some code → ∃ d : List Std.U8, code.val = 0xe9#u8 :: d ++ List.replicate 7 0xcc#u8 ∧ d.length = 4 ∧
        (Stub.unsigned d : Int) = ((target.val : Int) - (here.val + 5)) % 2 ^ 32 := by
  have wide (x : Std.U64) : (core.convert.num.FromI128U64.from x).val = (x.val : Int) := by simp
  have ht := target.hmax
  have hh := here.hmax
  change target.val < 2 ^ 64 at ht
  change here.val < 2 ^ 64 at hh
  obtain ⟨a,sa,wa,av⟩ := Straight.minusI128 (core.convert.num.FromI128U64.from target) (core.convert.num.FromI128U64.from here)
    (by rw [wide,wide]; omega) (by rw [wide,wide]; omega)
  rw [wide,wide] at av
  have five : (5#i128 : Std.I128).val = 5 := rfl
  obtain ⟨b,sb,wb,bv⟩ := Straight.minusI128 a 5#i128 (by rw [five]; omega) (by rw [five]; omega)
  rw [five] at bv
  unfold x86_jump
  simp only [lift,bind_ok,sa,wa,sb,wb]
  rcases fits b with ⟨d,run,dv,lo,hi⟩ | ⟨run,far⟩
  · simp only [run,bind_ok,core.result.Result.ok,core.option.Try.branch]
    have bytes := signed_bytes d
    have four : (core.num.I32.to_le_bytes d).val.length = 4 := (core.num.I32.to_le_bytes d).property
    generalize core.num.I32.to_le_bytes d = w at bytes four ⊢
    have same : w.to_slice.val = w.val := by simp [Array.to_slice]
    obtain ⟨m,s,back,r,add,_,cut,copy,put,are⟩ := LeFields.store blank.to_slice w.to_slice 1#usize 4#usize
      (by rw [same]; exact four) (by simp [Array.to_slice,blank])
    obtain ⟨n,add',_,five_⟩ := Straight.plusSize 1#usize 4#usize (by scalar_tac)
    obtain rfl : n = m := by simpa [add'] using add
    obtain rfl : n = 5#usize := UScalar.eq_of_val_eq five_
    have opened : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8))
        blank {start := 1#usize, «end» := 5#usize} = ok (s,fun o => Array.from_slice blank (back o)) := by
      rw [core.array.Array.index_mut]
      exact Straight.pass cut _
    refine ⟨some (Array.from_slice blank (back w.to_slice)),?_,⟨fun _ => by omega,fun _ => rfl⟩,?_⟩
    · refine (Straight.pass opened _).trans ?_
      exact (Straight.pass copy _).trans rfl
    · intro code is
      cases is
      have whole : blank.to_slice.val = blank.val := by simp [Array.to_slice]
      have value : (back w.to_slice).val = 0xe9#u8 :: w.val ++ List.replicate 7 0xcc#u8 := by
        rw [put,are,whole,same]
        obtain ⟨p,q,r,s,parts⟩ := List.length_eq_four.mp four
        rw [parts]; simp [blank,List.setSlice!,List.replicate]
      refine ⟨w.val,?_,four,?_⟩
      · rw [Array.from_slice_val _ _ (by rw [value]; simp [four]),value]
      · rw [show (target.val : Int) - (here.val + 5) = d.val by omega,← bytes]
  · simp only [run,bind_ok,core.result.Result.ok,core.option.Try.branch]
    refine ⟨none,rfl,⟨fun h => by simp at h,fun h => absurd (by omega) far⟩,fun _ h => by simp at h⟩

#print axioms x86_jump_exact

end JumpThunk

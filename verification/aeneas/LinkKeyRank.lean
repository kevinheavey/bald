import KeyNumbers
import MarkMask

/-! Count the present, strictly earlier keys in a bitmap word.
Keys start at one. A key at the top of a word shifts by 63. -/
open Aeneas Aeneas.Std Result Wasm.Marks
open KeyNumbers.bald_resolve_names
namespace LinkReference.Keys

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

def word (k : Std.Usize) : Nat := (k.val - 1) / 64

def offset (k : Std.Usize) : Nat := (k.val - 1) % 64

def flag (n : Nat) : Std.U64 := ⟨single n⟩

def prior (bits : Std.U64) (n : Nat) : Nat := ((hot bits.bv).filter (· < n)).length

theorem offset_lt (k : Std.Usize) : offset k < 64 := Nat.mod_lt _ (by decide)

theorem position (k : Std.Usize) (nz : 0 < k.val) :
    ∃ w, key_position k = ok (w,flag (offset k)) ∧ w.val = word k := by
  obtain ⟨idx,sub,hi,_⟩ := returned (UScalar.sub_spec (x := k) (y := 1#usize) nz)
  obtain ⟨w,div,hw⟩ := UScalar.div_spec idx (y := 64#usize) (by decide)
  obtain ⟨s,rem,hs⟩ := returned (UScalar.rem_spec idx (y := 64#usize) (by decide))
  have off : s.val = offset k := by rw [hs,hi]; rfl
  have shift : 1#u64 <<< s = ok (flag (offset k)) := by
    change UScalar.shiftLeft 1#u64 s.val = _
    rw [off,UScalar.shiftLeft,ite_eq_left (show offset k < UScalarTy.U64.numBits from offset_lt k)]
    rfl
  exact ⟨w,by simp [key_position,KEY_WORD,sub,div,rem,shift],by rw [hw,hi]; rfl⟩

theorem masked (bits low : Std.U64) (n : Nat) (value : low.val = 2^n - 1) :
    hot (bits &&& low).bv = (hot bits.bv).filter (· < n) := by
  apply (increasing _).eq_of_mem_iff ((increasing _).filter _)
  intro i
  have test : low.bv.getLsbD i = decide (i < n) := by
    change low.val.testBit i = _
    rw [value,Nat.testBit_two_pow_sub_one]
  change i ∈ hot (bits.bv &&& low.bv) ↔ _
  rw [mem,BitVec.getLsbD_and,test,List.mem_filter,mem]
  simp [and_assoc]

theorem one_bit {n : Nat} (small : n < 64) : (flag n).val = 2^n := by
  change (1#64 <<< n).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  simp
  exact (show 2^n < 2^64 from Nat.pow_lt_pow_right (by decide) small)

theorem counted (bits : Std.U64) : (core.num.U64.count_ones bits).val = (hot bits.bv).length := by
  have cap := capacity bits.bv
  change (bits.bv.cpop.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth,ones]
  exact Nat.mod_eq_of_lt (by omega)

theorem ranked (first : Std.U32) (bits : Std.U64) {n : Nat} (small : n < 64)
    (bound : first.val + prior bits n < 2^32) :
    ∃ id, rank first bits (flag n) = ok id ∧ id.val = first.val + prior bits n := by
  obtain ⟨low,sub,val,_⟩ := returned (UScalar.sub_spec (x := flag n) (y := 1#u64)
    (by rw [one_bit small]; exact Nat.two_pow_pos n))
  have count : (core.num.U64.count_ones (bits &&& low)).val = prior bits n := by
    rw [counted,masked bits low n (by rw [val,one_bit small]; rfl)]
    rfl
  obtain ⟨id,add,h⟩ := returned (UScalar.add_spec (x := first) (y := core.num.U64.count_ones (bits &&& low))
    (by rw [count]; scalar_tac))
  exact ⟨id,by simp [rank,sub,lift,add],by rw [h,count]⟩

end LinkReference.Keys

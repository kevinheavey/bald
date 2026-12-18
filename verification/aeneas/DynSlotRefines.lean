import LayoutBinOrder
import DynMergeRust

/-! Check both boundaries of the incremental headroom policy. Above
the largest safe request the public helper keeps the input size. -/
open Aeneas Aeneas.Std Result bald_layout_bin_order
open bald_layout_bin_order.bald_incremental_slots
namespace Relr.Dynamic.Merge.Extracted

private theorem shift (n : Std.U32) (h : n.val < 64) :
    ∃ b : Std.U64, (1#u64 <<< n) = ok b ∧ b.val = 2^n.val := by
  refine ⟨⟨(1#u64).bv.shiftLeft n.val⟩,?_,?_⟩
  · change UScalar.shiftLeft 1#u64 n.val = _
    rw [UScalar.shiftLeft,ite_eq_left (show n.val < UScalarTy.U64.numBits by exact h)]
  · change ((1#64 <<< n.val).toNat) = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 by rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

private theorem room {n : Nat} (h : n ≤ 2^63 - 32) :
    let need := n+n/2+48
    let k := (need-1).log2
    k < 64 ∧ 2^k + 2^k/2 < 2^64 ∧
      (2^k + 2^k/2 < need → 2^k * 2 < 2^64) := by
  dsimp only
  have k : (n+n/2+48-1).log2 < 64 := (Nat.log2_lt (by omega)).mpr (by omega)
  have cap := Nat.pow_le_pow_right (n := 2) (by decide)
    (show (n+n/2+48-1).log2 ≤ 63 by omega)
  exact ⟨k,by omega,by omega⟩

theorem reserve (n : Std.U64) :
    incremental_slot_of n ⦃ v => v.val = Rust.reserve n.val ⦄ := by
  unfold incremental_slot_of checked_incremental_slot
  split
  · rename_i h
    subst n
    simp [Rust.reserve,core.option.Option.unwrap_or]
  rename_i nz
  have pos : n.val ≠ 0 := by scalar_tac
  have top : 1#u64 <<< 63#i32 = ok 9223372036854775808#u64 := by rfl
  have limit : 9223372036854775808#u64 - 32#u64 = ok 9223372036854775776#u64 := by rfl
  simp only [top,bind_ok,limit]
  split
  · have big : n.val > 2^63-32 := by scalar_tac
    simp only [bind_ok,core.option.Option.unwrap_or,WP.spec_ok,Rust.reserve,decide_eq_true big,
      Bool.or_true,ite_true]
  have small : n.val ≤ 2^63-32 := by scalar_tac
  obtain ⟨k,cap,last⟩ := room small
  step as ⟨half,hh⟩
  step as ⟨sum,hs⟩
  step as ⟨need,hneed⟩
  step as ⟨d,hd⟩
  step as ⟨l,hl⟩
  rw [hh] at hs
  rw [hs] at hneed
  rw [hneed] at hd
  rw [hd] at hl
  obtain ⟨base,he,hb⟩ := shift l (by omega)
  simp only [he,bind_ok]
  rw [hl] at hb
  step as ⟨part,hp⟩
  step as ⟨mid,hm⟩
  rw [hp,hb] at hm
  have ne : (n.val == 0) = false := beq_eq_false_iff_ne.mpr pos
  simp only [Rust.reserve,ne,decide_eq_false (Nat.not_lt.mpr small),Bool.or_self,
    Bool.false_eq_true,ite_false]
  split
  · rename_i h
    have ok : need.val ≤ mid.val := h
    rw [hneed,hm] at ok
    simp only [bind_ok,core.option.Option.unwrap_or,WP.spec_ok,ok,ite_true,hm]
  · rename_i h
    have big : ¬ need.val ≤ mid.val := h
    rw [hneed,hm] at big
    specialize last (Nat.lt_of_not_le big)
    step as ⟨full,eq⟩
    rw [hb] at eq
    simp only [core.option.Option.unwrap_or,big,ite_false,eq]

#print axioms reserve
end Relr.Dynamic.Merge.Extracted

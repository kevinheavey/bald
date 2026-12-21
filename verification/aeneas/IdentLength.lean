import Ident
import WireDigits

/-! The fixed buffer for a custom section uses the same canonical
base-128 numeral as the streaming writer, including the encoding of zero. -/
open Aeneas Aeneas.Std Result ident Wasm.Wire
namespace Wasm.Identifier

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem lowBit (n : Nat) : (n ||| 1).log2 = n.log2 := by
  by_cases zero : n = 0
  · subst n; rfl
  have nz : n ||| 1 ≠ 0 := by have h : 1 ≤ n ||| 1 := Nat.right_le_or; omega
  have upper : n ||| 1 < 2^(n.log2 + 1) :=
    Nat.or_lt_two_pow Nat.lt_log2_self (by
      rw [pow_succ]
      have : 0 < 2^n.log2 := by positivity
      omega)
  have lower := Nat.lt_log2_self (n := n ||| 1)
  have bound : n ≤ n ||| 1 := Nat.left_le_or
  have := (Nat.log2_lt nz).mpr upper
  have := (Nat.log2_lt zero).mpr (lt_of_le_of_lt bound lower)
  omega

theorem leading (x : Std.U32) :
    (core.num.U32.leading_zeros (x ||| 1#u32)).val = 32 - x.val.log2 - 1 := by
  have nz : (x ||| 1#u32).bv ≠ 0 := by
    intro h
    have z : (x ||| 1#u32).val = 0 := by rw [UScalar.val,h];rfl
    rw [UScalar.val_or] at z
    have b : 1 ≤ x.val ||| 1 := Nat.right_le_or
    change x.val ||| 1 = 0 at z
    omega
  change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros (x ||| 1#u32).bv)).toNat = _
  rw [BitVec.toNat_ofNat,Aeneas.Std.BitVec.leadingZeros,ite_eq_right nz,← Nat.log2_eq_log_two]
  change (32 - (x ||| 1#u32).val.log2 - 1) % 2^32 = _
  rw [UScalar.val_or]
  change (32 - (x.val ||| 1).log2 - 1) % 2^32 = _
  rw [lowBit]
  omega

theorem subWord {x y z : Std.U32} (run : x - y = ok z) :
    x - y = ok z ∧ Std.U32.wrapping_sub x y = z := by
  have spec := UScalar.sub_equiv x y
  rw [run] at spec
  exact ⟨run,(UScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm⟩

theorem count (x : Std.U32) :
    ∃ n, uint_len x = ok n ∧ n.val = (leb x.val).length := by
  have bits : x.val.log2 < 32 := by
    by_cases h : x.val = 0
    · rw [h]; decide
    exact (Nat.log2_lt h).mpr x.bv.isLt
  obtain ⟨sig,step,size,_⟩ := returned (UScalar.sub_spec (x := 32#u32)
    (y := core.num.U32.leading_zeros (x ||| 1#u32)) (by rw [leading]; scalar_tac))
  obtain ⟨n,ceil,h₁,h₂⟩ := returned (core.num.U32.div_ceil.spec_bounds sig 7#u32 (by decide))
  refine ⟨UScalar.cast .Usize n,?_,?_⟩
  · simp only [uint_len,lift,bind_ok,subWord step,ceil]
  · rw [leading] at size
    rw [UScalar.cast_val_eq,length_eq,Nat.mod_eq_of_lt]
    · scalar_tac
    · scalar_tac

#print axioms count

end Wasm.Identifier

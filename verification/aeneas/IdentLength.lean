import Ident
import WireDigits

/-! The fixed buffer for a custom section uses the same canonical
base-128 numeral as the streaming writer, including the encoding of zero. -/
open Aeneas Aeneas.Std Result ident Wasm.Wire
namespace Wasm.Identifier

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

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

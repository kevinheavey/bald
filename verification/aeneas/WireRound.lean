import WasmLength
import WireEnd

/-! Connect two real Rust routines. The writer preserves the prefix and
the decoder recovers the value and stops at the first byte after the field. -/
open Aeneas Aeneas.Std Result wire Wasm.Room
namespace Wasm.Wire

theorem decodeDigits (n fuel : Nat) (tail : Bytes) (room : (leb n).length ≤ fuel) :
    digits fuel (leb n ++ tail) = ((leb n).length, some n) := by
  induction fuel generalizing n with
  | zero => have := nonempty n; omega
  | succ fuel ih =>
    rw [leb] at room ⊢
    split at room
    · rename_i small
      simp [small,digits,Nat.mod_eq_of_lt small]
    · rename_i big
      rw [List.length_cons,Nat.succ_le_succ_iff] at room
      simp only [ite_eq_right big,List.cons_append,List.length_cons,digits,partVal,ite_true,
        ite_eq_right (by omega : ¬ n % 128 + 128 < 128),ih (n / 128) room,Option.map_some,
        Prod.mk.injEq,Option.some.injEq]
      omega

theorem consume (n : Std.U64) (s : Slice Std.U8) (pos : Std.Usize) (tail : Bytes)
    (atField : s.val.drop pos.val = leb n.val ++ tail) :
    names.uleb s pos ⦃ r => r.1 = some n ∧
      r.2.val = pos.val + (leb n.val).length ∧ s.val.drop r.2.val = tail ⦄ := by
  apply WP.spec_mono (lengthField s pos)
  intro r result
  have fits : n.val < 2^64 := n.bv.isLt
  rw [atField,decodeDigits _ _ _ (short64 n)] at result
  simp only [fit,Option.filter_some,decide_eq_true fits,ite_true] at result
  refine ⟨?_,result.2,?_⟩
  · have eq := result.1
    cases h : r.1 with
    | none => simp [h] at eq
    | some x => simp [h] at eq; exact congrArg some (UScalar.eq_of_val_eq eq)
  · rw [result.2,← List.drop_drop,atField,List.drop_left]

theorem roundTrip (v : Buffer) (n : Std.U64)
    (room : v.val.length + (leb n.val).length ≤ Std.Usize.max) :
    ∃ w, bald_binary_write.write_uleb128 v n = ok w ∧ w.val = v.val ++ leb n.val ∧
      names.uleb w.deref v.deref.len ⦃ r => r.1 = some n ∧ r.2.val = w.val.length ⦄ := by
  obtain ⟨w,step,data⟩ := write v n room
  refine ⟨w,step,data,?_⟩
  apply WP.spec_mono (consume n _ _ [] (by simp [alloc.vec.Vec.deref,data]))
  intro r output
  exact ⟨output.1,by simp [output.2,alloc.vec.Vec.deref,data]⟩

#print axioms decodeDigits
#print axioms consume
#print axioms roundTrip

end Wasm.Wire

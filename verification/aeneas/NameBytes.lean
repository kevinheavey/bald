import Aeneas

/-! Names as lists of bytes, and what Rust's comparison with a literal says about them. -/
open Aeneas Aeneas.Std Result
namespace NameBytes

def bytes (s : Slice Std.U8) : List Nat := s.val.map (·.val)

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem literal {n : Slice Std.U8} {k : Std.Usize} {a : Array Std.U8 k} {b : Bool}
    (ran : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n a = ok b) : b = true ↔ bytes n = a.val.map (·.val) := by
  have key : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 n (Array.to_slice a) = ok b := by
    have e : (Array.to_slice a).val = a.val := by simp
    unfold core.slice.cmp.PartialEqSlice.eq
    unfold core.array.equality.SliceArray.eq at ran
    simp only [Slice.length,e]
    rw [← ran]
    split
    · congr 1
      funext x
      have : x.1.val = x.2.val ↔ x.1 = x.2 := ⟨UScalar.eq_of_val_eq,fun h => by rw [h]⟩
      simp [this]
    · rfl
  rw [core.slice.cmp.PartialEqSlice.eq_u8] at key
  rw [← same key,beq_iff_eq]
  simp [bytes]

end NameBytes

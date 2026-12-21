import Aeneas

/-! Expose the UTF-8 bytes of a literal prefix and the suffix remaining
after a complete match. String lengths are byte lengths throughout. -/
open Aeneas Aeneas.Std Result core.str.pattern
namespace Wasm.Text

abbrev bytes (s : Str) : List Std.U8 := Slice.val s
abbrev owned := alloc.string.String.bytes

theorem view (x : String) (fit : (owned x).length ≤ Std.Usize.max) :
    ∃ s, alloc.string.String.Insts.CoreBorrowBorrowStr.borrow x = ok s ∧ bytes s = owned x := by
  refine ⟨Slice.from (owned x) fit,?_,Slice.from_val ..⟩
  change (if h : (owned x).length ≤ Std.Usize.max then ok (Slice.from (owned x) h)
    else fail .panic) = _
  rw [dite_eq_left fit]
  rfl

theorem strip (s p : Str) :
    core.str.Str.strip_prefix PatternStr s p =
      ok (if (bytes p).isPrefixOf (bytes s) then some (Str.dropBytes s (bytes p).length)
        else none) := by
  simp [core.str.Str.strip_prefix, width, bytes]

theorem remaining (s : Str) (n : Nat) : bytes (Str.dropBytes s n) = (bytes s).drop n :=
  Slice.from_val ..

end Wasm.Text

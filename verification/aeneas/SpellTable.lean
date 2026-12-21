import Spelling
import SpellKeys
import SpellMember

/-! The length dispatch and equality tests together perform one
membership test against the entire key set. -/
open Aeneas Aeneas.Std Result Wasm.Text
namespace Wasm.Spelling

set_option maxHeartbeats 3800000 in
theorem flags (key : Str) :
    spelling.flag_only key = ok (decide (key ∈ keys)) := by
  simp only [← allowed key]
  simp only [spelling.flag_only,core.str.Str.len,bind_ok,lift,literal]
  rw [show (Slice.len key).val = (bytes key).length by simp [bytes]]
  generalize (bytes key).length = n
  split <;> first | rfl | (unfold row; split <;> first | rfl | contradiction)

#print axioms flags
end Wasm.Spelling

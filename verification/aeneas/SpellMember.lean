import WasmText

/-! Equality for shared strings compares the bytes of the complete key. -/
open Aeneas Aeneas.Std Result Wasm.Text
namespace Wasm.Spelling

theorem contains (s : Slice Str) (key : Str) :
    core.slice.Slice.contains (core.cmp.PartialEqShared core.cmp.PartialEqStr) s key =
    ok (decide (key ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons head tail ih =>
    by_cases eq : key = head
    · subst head
      simp [List.anyM,pure_tc_eq,core.cmp.impls.PartialEqShared.eq,
        core.cmp.PartialEqStr]
    · simp only [List.anyM]
      simpa [core.cmp.PartialEqShared,core.cmp.impls.PartialEqShared.eq,core.cmp.PartialEqStr,eq] using ih

theorem literal {n : Std.Usize} (items : List Str) (size : items.length = n.val) (key : Str) :
    core.slice.Slice.contains (core.cmp.PartialEqShared core.cmp.PartialEqStr)
      (Array.to_slice (Array.make n items size)) key = ok (decide (key ∈ items)) := by
  simp [contains]

#print axioms contains
#print axioms literal
end Wasm.Spelling

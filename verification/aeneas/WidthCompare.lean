import WidthBlob
import WasmIndex

open Aeneas Aeneas.Std Result width
namespace Wasm.Width

private theorem seen (xs : Octets) (b : Std.U8) :
    List.anyM (core.cmp.PartialEqU8.eq b) xs = ok (decide (b ∈ xs)) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    by_cases eq : b = c <;> simp [List.anyM,eq,ih,pure]

theorem contains (s : Bytes) (b : Std.U8) :
    core.slice.Slice.contains core.cmp.PartialEqU8 s b = ok (decide (b ∈ s.val)) :=
  seen _ _

private theorem pairs (xs ys : Octets) (len : xs.length = ys.length) :
    List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (xs.zip ys) =
      ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pure]
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp at len
      by_cases eq : a = b <;> simp [eq,ih ys len,pure]

theorem compareArray {n : Std.Usize} (s : Bytes) (v : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s v = ok (decide (s.val = v.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · exact pairs _ _ ‹_›
  · rename_i h; simp [show s.val ≠ v.val from fun equal => h (congrArg List.length equal)]

#print axioms contains
#print axioms compareArray

end Wasm.Width

import Aeneas

/-! Rust compares a slice of bytes with an array item by item. That tells whether they are the same. -/
open Aeneas Aeneas.Std Result
namespace SameBytes

private theorem all_same : ∀ {x y : List Std.U8}, x.length = y.length → List.allM (fun (p : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq p.1 p.2) (x.zip y) = ok (decide (x = y))
  | [], [], _ => by simp; rfl
  | a :: x, b :: y, h => by
    have rest := all_same (x := x) (y := y) (by simpa using h)
    have one : core.cmp.PartialEqU8.eq a b = ok (decide (a = b)) := rfl
    simp only [List.zip_cons_cons,List.allM,bind_tc_ok]
    by_cases e : a = b
    · simp [e,rest]
    · simp [e]; rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem same (s : Slice Std.U8) {N : Std.Usize} (a : Array Std.U8 N) : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold core.array.equality.SliceArray.eq
  split
  · next h => exact all_same h
  · next h => rw [decide_eq_false]; exact fun k => h (by rw [k])

#print axioms same
end SameBytes

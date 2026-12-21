import MarkArithmetic
import MarkTable

/-! Split a column into its absolute word index and a one-bit mask.
The slice lookup and the mutable lookup address the very same cell. -/
open Aeneas Aeneas.Std Result alloc.vec
namespace Wasm.Marks

theorem read {T : Type} (xs : Vec T) (i : Std.Usize) {x : T} (found : xs.val[i.val]? = some x) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice T) xs i = ok x := by
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp found
  have spec := Vec.index_usize_spec xs i valid
  obtain ⟨a,run,rfl⟩ := returned spec
  exact run

theorem modify (ws : Words) (i : Std.Usize) {w : Std.U64} (hit : ws.val[i.val]? = some w) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) ws i =
      ok (w,ws.set i) := by
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  obtain ⟨⟨x,back⟩,run,rfl,rfl⟩ := returned (Vec.index_mut_usize_spec ws i valid)
  rw [Vec.index_mut_slice_index]
  exact run

theorem locate (ws : Words) (d : Cell) (c : Std.Usize) (fits : stop d ≤ ws.val.length)
    (inside : c.val < width d) :
    ∃ q j r : Std.Usize, c / 64#usize = ok q ∧
      d.1 + q = ok j ∧ j.val = index d c.val ∧
      c % 64#usize = ok r ∧ r.val = c.val%64 := by
  obtain ⟨q,r,div,rem,qv,rv⟩ := divide c
  have ix := (window inside).2.trans_le fits
  have limit := ws.property
  unfold index start at ix
  obtain ⟨j,run,val⟩ := returned (Std.Usize.add_spec (x := d.1) (y := q) (by omega))
  exact ⟨q,j,r,div,run,by rw [index,start,val,qv],rem,rv⟩

theorem unchanged (ws : Words) (j : Std.Usize) {w : Std.U64}
    (hit : ws.val[j.val]? = some w) : ws.set j w = ws := by
  obtain ⟨valid,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  apply Vec.ext
  simp [Vec.set]

#print axioms read
#print axioms modify
#print axioms locate
#print axioms unchanged
end Wasm.Marks

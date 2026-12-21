import StableOutput
import StableBins
import StableIter

/-! Write through the mutable slot selected by the iterator and advance
only its rank's cursor. Both counters are bounded by the total length. -/
open Aeneas Aeneas.Std Result alloc.vec
namespace Wasm.Stable

theorem current (xs seen rest : List Seg) (x : Seg) (layout : xs = seen ++ x :: rest) :
    xs[seen.length]? = some x ∧ position xs seen.length x = cursor xs seen (key x) := by
  subst xs
  constructor
  · rw [List.getElem?_append_right le_rfl,Nat.sub_self]; rfl
  · rw [position,List.take_left]

theorem reserve (xs seen rest : List Seg) (x : Seg) (layout : xs = seen ++ x :: rest)
    (fit : xs.length ≤ Std.Usize.max) (rank : key x < 5)
    (a : Bins) (h : tracks a 5 (cursor xs seen)) :
    let i := core.convert.num.FromUsizeU8.from x.1
    ∃ p v : Std.Usize, Std.Array.index_mut_usize a i = ok (p,a.set i) ∧
      p.val = position xs seen.length x ∧
      (p + 1#usize = ok v ∧ Std.Usize.wrapping_add p 1#usize = v) ∧
      tracks (a.set i v) 5 (cursor xs (seen ++ [x])) := by
  intro i
  have eq : i.val = key x := core.convert.num.FromUsizeU8.from_val_eq x.1
  obtain ⟨hit,idx⟩ := current _ _ _ _ layout
  have fits : cursor xs seen i.val < Std.Usize.max := by
    rw [eq,← idx]
    exact (room hit).trans_le fit
  have effect : ∀ j, cursor xs (seen ++ [x]) j =
      cursor xs seen j + if i.val = j then 1 else 0 := by
    intro j
    rw [cursor,cursor,same_append,same_one,eq,Nat.add_assoc]
  obtain ⟨p,v,atI,val,add,updated⟩ := bump h (by rw [eq]; exact rank) fits effect
  exact ⟨p,v,(read a i atI).2,by rw [val,eq,idx],OverflowMode.addSize add.1,updated⟩

theorem store (xs : List Seg) (out : Output) (k p : Std.Usize) (x : Seg)
    (h : placed xs k.val (ids out)) (small : xs.length ≤ Std.U32.max)
    (hit : xs[k.val]? = some x) (index : p.val = position xs k.val x) :
    ∃ z, Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) out p = ok (z,out.set p) ∧
      placed xs (k.val+1) (ids (out.set p (UScalar.cast .U32 k))) := by
  have len : out.val.length = xs.length := by simpa [ids] using h.1
  have valid : p.val < out.val.length := by rw [index,len]; exact room hit
  obtain ⟨⟨z,back⟩,run,_,rfl⟩ := Cut.returned (Vec.index_mut_usize_spec out p valid)
  have fits := (List.getElem?_eq_some_iff.mp hit).choose.le.trans small
  refine ⟨z,by rw [Vec.index_mut_slice_index]; exact run,?_⟩
  rw [ids,Vec.set_val_eq,List.map_set,index,cast32 k fits]
  exact extend h hit

#print axioms current
#print axioms reserve
#print axioms store
end Wasm.Stable

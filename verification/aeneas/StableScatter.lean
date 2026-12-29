import StableWrite
import StableCounts

/-! The third loop writes the original input index. An unvisited
element never overwrites the slot of an already visited one. -/
open Aeneas Aeneas.Std Result bald_wasm_data_order data_order core.iter.traits.iterator
namespace Wasm.Stable

abbrev segments := IteratorSliceIter Seg

theorem scatterOne (xs seen rest : List Seg) (x : Seg) (layout : xs = seen ++ x :: rest)
    (fit : xs.length ≤ Std.Usize.max) (small : xs.length ≤ Std.U32.max) (rank : key x < 5)
    (s t : SegIter) (step : segments.next s = ok (some x,t))
    (k : Std.Usize) (pos : k.val = seen.length)
    (a : Bins) (h : tracks a 5 (cursor xs seen))
    (out : Output) (old : placed xs k.val (ids out)) :
    ∃ j b v, counting_order_loop2.body ⟨s,k⟩ out a = ok (.cont (⟨t,j⟩,v,b)) ∧
      j.val = k.val+1 ∧ tracks b 5 (cursor xs (seen ++ [x])) ∧ placed xs j.val (ids v) := by
  have short : k.val < Std.Usize.max := by rw [layout] at fit; simp at fit; omega
  obtain ⟨j,nextStep,eq⟩ := advance step k short
  obtain ⟨p,u,read,idx,ops,update⟩ := reserve xs seen rest x layout fit rank a h
  have hit := (current xs seen rest x layout).1
  rw [← pos] at hit idx
  obtain ⟨prev,write,new⟩ := store xs out k p x old small hit idx
  refine ⟨j,_,_,?_,eq,update,by rw [eq]; exact new⟩
  obtain ⟨k',data⟩ := x
  simp only [counting_order_loop2.body,nextStep,bind_ok,uncurry,lift,read,write,ops]

theorem scatter (xs : List Seg) (fit : xs.length ≤ Std.Usize.max) (small : xs.length ≤ Std.U32.max)
    (s : SegIter) (todo seen : List Seg) (layout : xs = seen ++ todo)
    (run : segments.Yields s todo) (ranks : valid todo)
    (k : Std.Usize) (pos : k.val = seen.length)
    (a : Bins) (h : tracks a 5 (cursor xs seen))
    (out : Output) (old : placed xs k.val (ids out)) :
    ∃ v, counting_order_loop2 ⟨s,k⟩ out a = ok v ∧ placed xs xs.length (ids v) := by
  induction run generalizing seen k a out with
  | nil done =>
    have full : k.val = xs.length := by rw [layout]; simpa using pos
    refine ⟨out,?_,full ▸ old⟩
    rw [counting_order_loop2,loop.eq_def]
    simp [counting_order_loop2.body,stop done k]
  | @cons s t x rest step tail ih =>
    simp only [valid,List.forall_mem_cons] at ranks
    obtain ⟨j,b,v,go,eq,more,placedV⟩ :=
      scatterOne xs seen rest x layout fit small ranks.1 s t step k pos a h out old
    obtain ⟨final,res,post⟩ := ih (seen ++ [x]) (by simpa using layout) ranks.2 j
      (by simp [eq,pos]) b more v placedV
    refine ⟨final,?_,post⟩
    rw [counting_order_loop2,loop.eq_def]
    simp only [go,bind_ok]
    exact res

theorem complete (s : Slice Seg) (small : s.val.length ≤ Std.U32.max) (ranks : valid s.val)
    (a : Bins) (h : tracks a 5 (below s.val)) (out : Output) (length : (ids out).length = s.val.length) :
    ∃ v, counting_order_loop2 ⟨⟨s,0⟩,0#usize⟩ out a = ok v ∧ placed s.val s.val.length (ids v) := by
  exact scatter s.val s.property small _ s.val [] rfl (Iterator.Yields.ofSlice s 0)
    ranks 0#usize rfl a (fun i hi => h i hi) out ⟨length,by simp⟩

#print axioms scatterOne
#print axioms scatter
#print axioms complete
end Wasm.Stable

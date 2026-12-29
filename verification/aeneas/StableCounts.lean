import WasmDataOrder
import StableBins

/-! The first loop increments exactly one bin per segment.
No counter can exceed the length of the input. -/
open Aeneas Aeneas.Std Result bald_wasm_data_order data_order core.iter.traits.iterator
namespace Wasm.Stable

abbrev SegIter := core.slice.iter.Iter Seg

theorem tally (s t : SegIter) (x : Seg) (seen : List Seg) (a : Bins)
    (step : core.slice.iter.IteratorSliceIter.next s = ok (some x,t))
    (h : tracks a 5 (same seen)) (rank : key x < 5) (room : seen.length < Std.Usize.max) :
    ∃ b, counting_order_loop0.body s a = ok (.cont (t,b)) ∧
      tracks b 5 (same (seen ++ [x])) := by
  obtain ⟨k,p⟩ := x
  let i := core.convert.num.FromUsizeU8.from k
  have eq : i.val = key (k,p) := core.convert.num.FromUsizeU8.from_val_eq k
  have safe : i.val < 5 := eq ▸ rank
  have fits := (bounded seen i.val).2.trans_lt room
  obtain ⟨u,v,hit,_,ops,update⟩ := bump h safe fits (g := same (seen ++ [(k,p)]))
    (by intro j; rw [same_append,same_one,eq])
  have get := (read a i hit).1
  have set := write a i v safe
  dsimp only [i] at get set
  have both := OverflowMode.addSize ops.1
  exact ⟨_,by simp only [counting_order_loop0.body,step,bind_ok,lift,uncurry,get,both,set,i],update⟩

theorem counts (s : SegIter) (xs seen : List Seg) (a : Bins)
    (run : (IteratorSliceIter Seg).Yields s xs)
    (h : tracks a 5 (same seen)) (ranks : valid xs)
    (room : seen.length + xs.length ≤ Std.Usize.max) :
    ∃ b, counting_order_loop0 s a = ok b ∧ tracks b 5 (same (seen ++ xs)) := by
  induction run generalizing seen a with
  | nil done =>
    change core.slice.iter.IteratorSliceIter.next _ = _ at done
    refine ⟨a,?_,by simpa using h⟩
    rw [counting_order_loop0,loop.eq_def]
    simp [counting_order_loop0.body,done]
  | @cons s t x xs step tail ih =>
    simp only [valid,List.forall_mem_cons] at ranks
    simp only [List.length_cons] at room
    obtain ⟨b,go,next⟩ := tally s t x seen a step h ranks.1 (by omega)
    obtain ⟨c,more,hc⟩ := ih (seen ++ [x]) b next ranks.2 (by simp; omega)
    refine ⟨c,?_,by simpa using hc⟩
    rw [counting_order_loop0,loop.eq_def]
    simp only [go,bind_ok]
    exact more

theorem histogram (s : Slice Seg) (ranks : valid s.val) :
    ∃ counts, counting_order_loop0 ⟨s,0⟩ (Std.Array.repeat 5#usize 0#usize) = ok counts ∧
      tracks counts 5 (same s.val) := by
  simpa using counts ⟨s,0⟩ s.val [] _ (Iterator.Yields.ofSlice s 0) empty ranks
    (by simp)

#print axioms tally
#print axioms counts
#print axioms histogram
end Wasm.Stable

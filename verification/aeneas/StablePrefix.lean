import WasmDataOrder
import StableBins
import StableIter

/-! Store the running total before adding the current count. Every
total counts a subset of all segments, including the last addition. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator bald_wasm_data_order data_order
namespace Wasm.Stable

abbrev binsIt := IteratorIntoIterArray Std.Usize 5#usize

theorem offset (xs : List Seg) (fits : xs.length ≤ Std.Usize.max)
    (k n total : Std.Usize) (rest : List Std.Usize) (a : Bins)
    (bounds : k.val < 5) (size : n.val = same xs k.val) (start : total.val = below xs k.val)
    (prior : tracks a k.val (below xs)) :
    ∃ j b v, counting_order_loop1.body ⟨⟨n::rest⟩,k⟩ a total = ok (.cont (⟨⟨rest⟩,j⟩,b,v)) ∧
      j.val = k.val + 1 ∧ v.val = below xs j.val ∧ tracks b j.val (below xs) := by
  have first : binsIt.next ⟨n::rest⟩ = ok (some n,⟨rest⟩) := rfl
  obtain ⟨j,step,eq⟩ := advance first k (by scalar_tac)
  have bound : total.val + n.val ≤ Std.Usize.max := by
    rw [start,size,← next]
    exact (bounded _ _).1.trans fits
  obtain ⟨v,add,val⟩ := Cut.returned (Std.Usize.add_spec bound)
  have ops := OverflowMode.liftAddSize add
  have update := write a k total bounds
  refine ⟨j,a.set k total,v,?_,eq,?_,by rw [eq]; exact grow prior start bounds⟩
  · simp only [counting_order_loop1.body,step,bind_ok,uncurry,update,ops]
  · rw [val,eq,next,start,size]

theorem offsets (xs : List Seg) (fits : xs.length ≤ Std.Usize.max)
    (counts : Bins) (h : tracks counts 5 (same xs))
    (ns : List Std.Usize) (k total : Std.Usize) (a : Bins)
    (todo : counts.val.drop k.val = ns) (start : total.val = below xs k.val)
    (prior : tracks a k.val (below xs)) :
    ∃ b, counting_order_loop1 ⟨⟨ns⟩,k⟩ a total = ok b ∧ tracks b 5 (below xs) := by
  induction ns generalizing k total a with
  | nil =>
    have limit : 5 ≤ k.val := by simpa using List.drop_eq_nil_iff.mp todo
    have done : binsIt.next ⟨[]⟩ = ok (none,⟨[]⟩) := rfl
    refine ⟨a,?_,fun _ r => prior _ (r.trans_le limit)⟩
    rw [counting_order_loop1,loop.eq_def]
    simp [counting_order_loop1.body,stop done k]
  | cons n ns ih =>
    have hit : counts.val[k.val]? = some n := by rw [← List.head?_drop,todo]; rfl
    have bound : k.val < 5 := by simpa using (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨x,read,size⟩ := h _ bound
    rw [Option.some.inj (read.symm.trans hit)] at size
    obtain ⟨j,b,v,step,eq,val,kept⟩ := offset xs fits k n total ns a bound size start prior
    have tail : counts.val.drop j.val = ns := by rw [eq,← List.drop_drop,todo]; rfl
    obtain ⟨out,run,final⟩ := ih j v b tail val kept
    refine ⟨out,?_,final⟩
    rw [counting_order_loop1,loop.eq_def]
    simp only [step,bind_ok]
    exact run

theorem starts (xs : List Seg) (fits : xs.length ≤ Std.Usize.max) (counts : Bins)
    (h : tracks counts 5 (same xs)) :
    ∃ b, counting_order_loop1 ⟨⟨counts.val⟩,0#usize⟩ (Std.Array.repeat 5#usize 0#usize) 0#usize =
      ok b ∧ tracks b 5 (below xs) := by
  exact offsets xs fits counts h _ _ _ _ (by simp) (by simp [below]) (by simp [tracks])

#print axioms offset
#print axioms offsets
#print axioms starts
end Wasm.Stable

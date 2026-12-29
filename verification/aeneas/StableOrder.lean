import StablePrefix
import StableScatter

/-! The same specification applies to both paths. A nondecreasing
input needs no counting passes. Otherwise, the histogram, exclusive
prefixes and scatter supply the exact stable destination of every ID. -/
open Aeneas Aeneas.Std Result bald_wasm_data_order data_order core.iter.traits.iterator
namespace Wasm.Stable

abbrev getKey := counting_order.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairU8UsizeU8

theorem check (s : Slice Seg) :
    ∃ b, core.slice.Slice.is_sorted_by_key getKey core.cmp.PartialOrdU8 s () = ok b ∧
      (b = true ↔ sorted s.val) := by
  apply core.slice.Slice.is_sorted_by_key.pairwise getKey core.cmp.PartialOrdU8 s () Prod.fst
    (fun x y => x.val ≤ y.val)
  · rintro ⟨_,_⟩; rfl
  · intro x y
    simp [core.cmp.impls.PartialOrdU8.le]
  · exact fun _ _ _ => Nat.le_trans

theorem order (s : Slice Seg) (small : s.val.length ≤ Std.U32.max) (ranks : valid s.val) :
    ∃ out, counting_order s = ok out ∧ placed s.val s.val.length (ids out) := by
  have n : (Slice.len s).val = s.val.length := by simp
  obtain ⟨out,collect,values⟩ := initial (Slice.len s) (by rw [n]; exact small)
  rw [n] at values
  obtain ⟨b,run,sortedIff⟩ := check s
  rw [counting_order,lift,bind_ok,collect,bind_ok,run,bind_ok]
  cases b with
  | true => exact ⟨out,rfl,by rw [values]; exact identity (sortedIff.mp rfl)⟩
  | false =>
    obtain ⟨counts,counted,hist⟩ := histogram s ranks
    obtain ⟨a,computed,table⟩ := starts s.val s.property counts hist
    obtain ⟨v,scatter,finished⟩ := complete s small ranks a table out (by simp [values])
    refine ⟨v,?_,finished⟩
    simp only [Bool.false_eq_true,↓reduceIte,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
      counted,core.array.iter.IntoIter.into_iter,Iterator.enumerate.trait_default,
      Iterator.enumerate.default,computed,core.slice.Slice.iter,scatter]

theorem stable (s : Slice Seg) (small : s.val.length ≤ Std.U32.max) (ranks : valid s.val) :
    ∃ out, counting_order s = ok out ∧
      (ids out).Perm (List.range s.val.length) ∧
      (∀ (i : Nat) x, s.val[i]? = some x → ∀ p : Nat, (ids out)[p]? = some i ↔ p = position s.val i x) ∧
      ∀ (i j : Nat) (x y : Seg) (a b : Nat), s.val[i]? = some x → s.val[j]? = some y →
        (ids out)[a]? = some i → (ids out)[b]? = some j →
        (a < b ↔ key x < key y ∨ key x = key y ∧ i < j) := by
  obtain ⟨v,run,h⟩ := order s small ranks
  exact ⟨v,run,permutation h,fun _ _ hit _ => unique h hit,
    fun _ _ _ _ _ _ left right => relative h left right⟩

#print axioms check
#print axioms order
#print axioms stable
end Wasm.Stable

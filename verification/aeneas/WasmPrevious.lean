import WasmCut

/-! Interpret the index returned by partition_point as the predecessor
or the absence of a qualifying entry. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Cut

variable {T : Type} {p : T → Bool} {xs : List T}

theorem lastEntry (order : monotone p xs) (k : Nat) (h : (xs.filter p).length = k+1) :
    ∃ x, xs[k]? = some x ∧ latest p xs = some x ∧ p x = true := by
  obtain ⟨l,r,eq,get,yes,_⟩ := halves order
  rw [get] at h
  have inside : k < l.length := by omega
  refine ⟨l[k],?_,?_,yes _ (List.getElem_mem _)⟩
  · rw [eq,List.getElem?_append_left inside,List.getElem?_eq_getElem inside]
  · rw [latest,get,List.getLast?_eq_getElem?,h,Nat.add_sub_cancel,List.getElem?_eq_getElem inside]

theorem prior (order : monotone p xs) (n : Std.Usize) (len : n.val = (xs.filter p).length) :
    match Std.Usize.checked_sub n 1#usize with
    | none => latest p xs = none
    | some k => ∃ x, xs[k.val]? = some x ∧ latest p xs = some x ∧ p x = true := by
  have h := Std.Usize.checked_sub_bv_spec n 1#usize
  cases e : Std.Usize.checked_sub n 1#usize with
  | none =>
    rw [e] at h
    have empty : (xs.filter p).length = 0 := by simp at h; omega
    simp [latest,List.length_eq_zero_iff.mp empty]
  | some k =>
    rw [e] at h
    have le := h.1
    have diff := h.2.1
    exact lastEntry order k.val (by simp at le diff; omega)

#print axioms lastEntry
#print axioms prior
end Wasm.Cut

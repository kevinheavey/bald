import StableRank

/-! Different ranks occupy disjoint intervals. Equal ranks use the
number of earlier occurrences to pick strictly increasing positions. -/
open Aeneas Aeneas.Std
namespace Wasm.Stable

variable {xs : List Seg} {x y : Seg} {i j : Nat}

theorem bounds (hit : xs[i]? = some x) :
    below xs (key x) ≤ position xs i x ∧ position xs i x < below xs (key x+1) := by
  have h := interval (xs.take i) (xs.drop (i+1)) x
  dsimp only at h
  rw [← pieces hit] at h
  exact h

theorem room (hit : xs[i]? = some x) : position xs i x < xs.length :=
  (bounds hit).2.trans_le (bounded _ _).1

theorem ordered (xi : xs[i]? = some x) (yj : xs[j]? = some y)
    (lt : key x < key y ∨ key x = key y ∧ i < j) :
    position xs i x < position xs j y := by
  rcases lt with smaller | ⟨eq,earlier⟩
  · exact (bounds xi).2.trans_le ((climbing xs smaller).trans (bounds yj).1)
  · have h := before (show (xs.take j)[i]? = some x by rw [List.getElem?_take_of_lt earlier,xi])
    rw [List.take_take,min_eq_left earlier.le] at h
    simp only [position,cursor,← eq]
    omega

theorem distinct (xi : xs[i]? = some x) (yj : xs[j]? = some y) (lt : i < j) :
    position xs i x ≠ position xs j y := by
  rcases lt_trichotomy (key x) (key y) with h | h | h
  · exact (ordered xi yj (.inl h)).ne
  · exact (ordered xi yj (.inr ⟨h,lt⟩)).ne
  · exact (ordered yj xi (.inl h)).ne'

theorem priority (xi : xs[i]? = some x) (yj : xs[j]? = some y) :
    position xs i x < position xs j y ↔ key x < key y ∨ key x = key y ∧ i < j := by
  refine ⟨fun lt => ?_,ordered xi yj⟩
  rcases lt_trichotomy (key x) (key y) with h | h | h
  · exact .inl h
  · refine .inr ⟨h,?_⟩
    rcases lt_trichotomy i j with le | eq | ge
    · exact le
    · subst j
      rw [Option.some.inj (xi.symm.trans yj)] at lt
      exact (Nat.lt_irrefl _ lt).elim
    · exact ((ordered yj xi (.inr ⟨h.symm,ge⟩)).not_ge lt.le).elim
  · exact ((ordered yj xi (.inl h)).not_ge lt.le).elim

def sorted (xs : List Seg) := xs.Pairwise (fun a b => key a ≤ key b)

theorem fixed (order : sorted xs) (hit : xs[i]? = some x) : position xs i x = i := by
  have l : i < xs.length := (List.getElem?_eq_some_iff.mp hit).choose
  unfold sorted at order
  rw [pieces hit,List.pairwise_append,List.pairwise_cons] at order
  have low : below (xs.take i) (key x+1) = i := by
    have all : ∀ a ∈ xs.take i, decide (key a < key x+1) = true :=
      fun a m => decide_eq_true (Nat.lt_succ_of_le (order.2.2 a m x (by simp)))
    rw [below,List.filter_eq_self.mpr all,List.length_take,min_eq_left l.le]
  have high : below (x :: xs.drop (i+1)) (key x) = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro y m
    simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp m with rfl | e
    · exact lt_irrefl _
    · exact Nat.not_lt_of_ge (order.2.1.1 y e)
  rw [position,cursor]
  conv => lhs; lhs; rw [pieces hit,below_append,high,Nat.add_zero]
  rw [← next,low]

#print axioms bounds
#print axioms room
#print axioms ordered
#print axioms distinct
#print axioms priority
#print axioms fixed
end Wasm.Stable

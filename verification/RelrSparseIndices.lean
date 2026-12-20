import RelrDualCompact

/-!
An ascending filter of the immutable input indices supplies all holes.
The reverse iterator over indices that fail a binary search in that list
supplies exactly the deleted prefix's missing records, in donor order.
-/
namespace Relr.Sparse

open Dual.Compact

variable {α : Type} (gone : α → Bool)

theorem bounds {xs : List α} {n j : Nat} (h : j ∈ holes gone n xs) :
    n ≤ j ∧ j < n + xs.length := by
  induction xs generalizing n with
  | nil => simp [holes] at h
  | cons x xs ih =>
    rw [holes] at h
    rw [List.length_cons]
    by_cases g : gone x
    · simp only [g, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · omega
      · have := ih h; omega
    · simp only [ite_eq_right g] at h
      have := ih h; omega

/-- Precondition of the binary search used by the donor iterator. -/
theorem ascending (xs : List α) (i : Nat) : (holes gone i xs).Pairwise (· < ·) := by
  induction xs generalizing i with
  | nil => simp [holes]
  | cons x xs ih =>
    simp only [holes]
    split
    · rw [List.pairwise_cons]
      exact ⟨fun _ h => (bounds gone h).1, ih _⟩
    · exact ih _

private theorem at_tail (xs : List α) (i : Nat) (x : α) (read : Nat → Option α)
    (h : ∀ j, read (i+j) = (x::xs)[j]?) : ∀ j, read (i+1+j) = xs[j]? := by
  intro j
  rw [show i + 1 + j = i + (j+1) by omega, h, List.getElem?_cons_succ]

private theorem indices_eq (xs : List α) (i : Nat) (read : Nat → Option α)
    (h : ∀ j, read (i+j) = xs[j]?) :
    (List.range' i xs.length).filter (fun j => (read j).elim true gone) = holes gone i xs := by
  induction xs generalizing i with
  | nil => simp [holes]
  | cons x xs ih =>
    have atStart : read i = some x := by simpa using h 0
    rw [List.length_cons, List.range'_succ, List.filter_cons, atStart, ih _ (at_tail xs i x read h)]
    rfl

theorem indices (xs : List α) :
    (List.range' 0 xs.length).filter (fun j => xs[j]?.elim true gone) = holes gone 0 xs :=
  indices_eq gone xs 0 _ (by simp)

private theorem present {xs : List α} {j : Nat} (h : j < xs.length) :
    decide (j ∈ holes gone 0 xs) = xs[j]?.elim true gone := by
  rw [← indices]
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_range'_1, h]

private theorem reads (xs : List α) (i : Nat) (read : Nat → Option α)
    (h : ∀ j, read (i+j) = xs[j]?) :
    ((List.range' i xs.length).filter fun j => !(read j).elim true gone).map read =
      (survivors gone xs).map some := by
  induction xs generalizing i with
  | nil => simp [survivors]
  | cons x xs ih =>
    have atStart : read i = some x := by simpa using h 0
    rw [List.length_cons, List.range'_succ, List.filter_cons, atStart]
    have tail := ih _ (at_tail xs i x read h)
    cases g : gone x <;> simp [g, Option.elim, atStart, tail, survivors] at *

theorem reverse_reads (xs : List α) (n : Nat) :
    (((List.range' n (xs.length-n)).reverse.filter
      fun j => !decide (j ∈ holes gone 0 xs)).map fun j => xs[j]?) =
    ((survivors gone (xs.drop n)).reverse.map some) := by
  rw [List.filter_reverse, List.map_reverse, List.map_reverse]
  have test : ((List.range' n (xs.length-n)).filter fun j => !decide (j ∈ holes gone 0 xs)) =
      ((List.range' n (xs.length-n)).filter fun j => !xs[j]?.elim true gone) := by
    apply List.filter_congr
    intro i hi
    rw [List.mem_range'_1] at hi
    rw [present gone (by omega : i < xs.length)]
  rw [test, ← List.length_drop]
  exact congrArg List.reverse (reads gone (xs.drop n) n (fun j => xs[j]?)
    (fun j => by rw [List.getElem?_drop]))

private theorem decompose (xs ys : List α) (i : Nat) :
    holes gone i (xs ++ ys) = holes gone i xs ++ holes gone (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [holes]
  | cons x xs ih =>
    change holes gone i (x :: (xs ++ ys)) = holes gone i (x :: xs) ++ holes gone (i+(x::xs).length) ys
    simp only [holes, ih, List.length_cons,
      show i+1+xs.length = i+(xs.length+1) by omega]
    split <;> rfl

theorem remaining (xs : List α) (n filled : Nat) (fit : filled ≤ (holes gone 0 (xs.take n)).length) :
    (holes gone 0 xs).take filled = (holes gone 0 (xs.take n)).take filled ∧
    ((holes gone 0 xs).drop filled).filter (fun i => decide (i < n)) =
      (holes gone 0 (xs.take n)).drop filled := by
  by_cases h : xs.length ≤ n
  · rw [List.take_of_length_le h]
    refine ⟨rfl, List.filter_eq_self.mpr ?_⟩
    intro i hi
    have := bounds gone (List.mem_of_mem_drop hi)
    exact decide_eq_true (by omega)
  have splitAt := decompose gone (xs.take n) (xs.drop n) 0
  rw [List.take_append_drop, List.length_take, Nat.zero_add, Nat.min_eq_left (by omega)] at splitAt
  rw [splitAt, List.take_append_of_le_length fit, List.drop_append_of_le_length fit,
    List.filter_append]
  have no : ((holes gone n (xs.drop n)).filter (fun i => decide (i < n))) = [] := by
    cases eq : (holes gone n (xs.drop n)).filter (fun i => decide (i < n)) with
    | nil => rfl
    | cons i is =>
      have hi : i ∈ (holes gone n (xs.drop n)).filter (fun i => decide (i < n)) := by rw [eq]; simp
      obtain ⟨h, lt⟩ := List.mem_filter.mp hi
      have := bounds gone h
      simp at lt
      omega
  rw [no, List.append_nil]
  refine ⟨rfl, List.filter_eq_self.mpr ?_⟩
  intro i hi
  have := bounds gone (List.mem_of_mem_drop hi)
  rw [List.length_take] at this
  exact decide_eq_true (by omega)

end Relr.Sparse

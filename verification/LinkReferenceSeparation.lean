import Std

/-! Check pairwise separation by sorting intervals once. Empty
intervals at a common start must precede nonempty ones. -/
namespace LinkReference.Intervals

structure Range where
  start : Nat
  size : Nat

def Range.stop (x : Range) := x.start + x.size

def earlier (x y : Range) :=
  decide (x.start < y.start ∨ x.start = y.start ∧ x.size ≤ y.size)

def Apart (x y : Range) := x.stop ≤ y.start ∨ y.stop ≤ x.start

def neighbors : List Range → Bool
  | x::y::xs => x.stop ≤ y.start && neighbors (y::xs)
  | _ => true

private theorem checked (xs : List Range)
    (order : xs.Pairwise (fun x y => earlier x y)) :
    neighbors xs ↔ xs.Pairwise Apart := by
  match xs with
  | [] => simp [neighbors]
  | [_] => simp [neighbors]
  | x::y::xs =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    rw [neighbors,Bool.and_eq_true,decide_eq_true_eq,checked (y::xs) rest,List.pairwise_cons (a := x)]
    apply and_congr_left'
    constructor
    · intro gap z inside
      apply Or.inl
      rcases List.mem_cons.mp inside with rfl | tail
      · exact gap
      have pos := (List.pairwise_cons.mp rest).1 z tail
      simp only [earlier,decide_eq_true_eq] at pos
      omega
    · intro apart
      have bound := apart y List.mem_cons_self
      have le := first y List.mem_cons_self
      simp only [earlier,decide_eq_true_eq,Apart,Range.stop] at bound le ⊢
      omega
termination_by xs.length

def check (xs : List Range) := neighbors (xs.mergeSort earlier)

theorem separated (xs : List Range) : check xs ↔ xs.Pairwise Apart := by
  have sorted := List.pairwise_mergeSort (le := earlier)
    (by simp only [earlier,decide_eq_true_eq]; intros; omega)
    (by simp only [earlier,Bool.or_eq_true,decide_eq_true_eq]; intros; omega) xs
  rw [check,checked _ sorted]
  exact List.Perm.pairwise_iff (fun h => Or.symm h) (List.mergeSort_perm ..)

end LinkReference.Intervals

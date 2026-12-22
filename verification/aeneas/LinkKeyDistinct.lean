import LinkKeyRange
import LinkKeyBases

/-! The rank of a present key is strictly smaller than the rank at
every later position. Empty regions and absent keys need no slots. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys

theorem pop_strict {xs : List Bool} {i j : Nat} (lt : i < j)
    (on : xs[i]? = some true) : pop (xs.take i) < pop (xs.take j) := by
  obtain ⟨inside,h⟩ := List.getElem?_eq_some_iff.mp on
  have prior := pop_take (xs.take j) (i+1)
  rw [List.take_take,Nat.min_eq_left lt,List.take_succ_eq_append_getElem inside,h,pop_append] at prior
  exact prior

theorem pop_bound {xs : List Bool} {i : Nat}
    (on : xs[i]? = some true) : pop (xs.take i) < pop xs := by
  have prior := pop_strict (Nat.lt_succ_self _) on
  exact Nat.lt_of_lt_of_le prior (pop_take ..)

variable {gs : Groups} {origin : Nat} {k k' : Std.Usize}

theorem dense_bound (seed : Nat) (on : (cells gs.val)[slot origin k]? = some true) :
    seed ≤ dense seed gs origin k ∧ dense seed gs origin k < seed + pop (cells gs.val) :=
  ⟨Nat.le_add_right ..,Nat.add_lt_add_left (pop_bound on) seed⟩

theorem dense_strict (seed : Nat) (inside : Covers gs origin k)
    (on : (cells gs.val)[slot origin k]? = some true) (lt : k.val < k'.val) :
    dense seed gs origin k < dense seed gs origin k' := by
  apply Nat.add_lt_add_left
  have low := inside.1
  exact pop_strict (by unfold slot; omega) on

theorem distinct {seed : Nat} (inside : Covers gs origin k)
    (on : (cells gs.val)[slot origin k]? = some true)
    (inside' : Covers gs origin k') (on' : (cells gs.val)[slot origin k']? = some true)
    (eq : dense seed gs origin k = dense seed gs origin k') : k = k' := by
  rcases Nat.lt_trichotomy k.val k'.val with lt | same | gt
  · exact False.elim (Nat.ne_of_lt (dense_strict seed inside on lt) eq)
  · exact UScalar.eq_of_val_eq same
  · exact False.elim (Nat.ne_of_lt (dense_strict seed inside' on' gt) eq.symm)

end LinkReference.Keys

import PeParts
import Mathlib.Order.Monotone.Basic

/-! Parts of a file whose places go up. An import table has rows, lookup tables, address tables, hints and names, each in the order of the libraries. -/
open PeParts
namespace TableCells

/-- The places of the libraries: rows, lookup tables, address tables, hints and names. -/
structure Cells (R I A H N : Nat → Nat) (n size : Nat) : Prop where
  rows : Monotone R
  lookups : Monotone I
  addresses : Monotone A
  hints : Monotone H
  names : Monotone N
  first : R (n+1) ≤ I 0 ∧ R (n+1) ≤ A 0
  /-- The address tables can also be before the lookup tables. -/
  second : I n ≤ A 0 ∨ A n ≤ I 0
  third : A n ≤ H 0 ∧ I n ≤ H 0
  fourth : H n ≤ N 0
  last : N n ≤ size

/-- A part is in one of the places of library `j`. -/
def Inside (R I A H N : Nat → Nat) (j : Nat) (p : Part) : Prop :=
  (R j ≤ p.off ∧ p.off+p.bytes.length ≤ R (j+1)) ∨ (I j ≤ p.off ∧ p.off+p.bytes.length ≤ I (j+1)) ∨ (A j ≤ p.off ∧ p.off+p.bytes.length ≤ A (j+1)) ∨
    (H j ≤ p.off ∧ p.off+p.bytes.length ≤ H (j+1)) ∨ (N j ≤ p.off ∧ p.off+p.bytes.length ≤ N (j+1))

variable {R I A H N : Nat → Nat} {n size : Nat}

theorem Inside.clear (c : Cells R I A H N n size) {i j : Nat} {p q : Part} (h : Inside R I A H N i p) (k : Inside R I A H N j q) (lt : i < j) (small : j < n) :
    Clear p q := by
  have all {F : Nat → Nat} (up : Monotone F) : F 0 ≤ F i ∧ F (i+1) ≤ F j ∧ F (j+1) ≤ F n := ⟨up (by omega),up (by omega),up (by omega)⟩
  have r := all c.rows
  have rn := c.rows (show n ≤ n+1 by omega)
  have l := all c.lookups
  have a := all c.addresses
  have h' := all c.hints
  have n' := all c.names
  have := c.first
  have := c.second
  have := c.third
  have := c.fourth
  have := c.rows (show j ≤ j+1 by omega)
  have := c.lookups (show j ≤ j+1 by omega)
  have := c.addresses (show j ≤ j+1 by omega)
  have := c.hints (show j ≤ j+1 by omega)
  have := c.names (show j ≤ j+1 by omega)
  have := c.lookups (show i ≤ i+1 by omega)
  have := c.addresses (show i ≤ i+1 by omega)
  have := c.hints (show i ≤ i+1 by omega)
  have := c.names (show i ≤ i+1 by omega)
  have := c.rows (show i ≤ i+1 by omega)
  unfold Clear
  rcases h with h | h | h | h | h <;> rcases k with k | k | k | k | k <;> omega

/-- Parts in places that go up one after another. -/
theorem laid_flat {α : Type} {f : α → List Part} {xs : List α} {C : Nat → Nat} (up : Monotone C)
    (each : ∀ (j : Nat) (x : α), xs[j]? = some x → (f x).Pairwise Clear ∧ ∀ p ∈ f x, C j ≤ p.off ∧ p.off+p.bytes.length ≤ C (j+1)) :
    (xs.flatMap f).Pairwise Clear ∧ ∀ p ∈ xs.flatMap f, C 0 ≤ p.off ∧ p.off+p.bytes.length ≤ C xs.length := by
  refine ⟨List.pairwise_flatMap.mpr ⟨fun x mem => ?_,?_⟩,fun p mem => ?_⟩
  · obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
    exact (each j x at_).1
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt p hp q hq
    have one := (each i _ (List.getElem?_eq_getElem hi)).2 p hp
    have two := (each j _ (List.getElem?_eq_getElem hj)).2 q hq
    have := up (show i+1 ≤ j from lt)
    unfold Clear
    omega
  · obtain ⟨x,mem,hp⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
    have small := (List.getElem?_eq_some_iff.mp at_).1
    have one := (each j x at_).2 p hp
    have := up (Nat.zero_le j)
    have := up (show j+1 ≤ xs.length from small)
    omega

theorem numbered {α : Type} {xs : List α} {j : Nat} {q : α × Nat} (at_ : xs.zipIdx[j]? = some q) : q.2 = j ∧ xs[j]? = some q.1 := by
  rw [List.getElem?_zipIdx] at at_
  obtain ⟨x,is,rfl⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨by simp,is⟩

/-- Clear parts stay so in any order. -/
theorem laid_perm {ps qs : List Part} (h : ps.Perm qs) : ps.Pairwise Clear ↔ qs.Pairwise Clear :=
  h.pairwise_iff fun {p q} c => by unfold Clear at c ⊢; omega

#print axioms Inside.clear
#print axioms laid_flat
end TableCells

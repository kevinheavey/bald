import RelrWindow

/-! X80. The two partition points for a query count sites below the
query and sites through the end of its equal run. The counts refer to
the incoming slice, before the production constructor sorts it. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted

def below (q : Nat) (xs : List Nat) := xs.countP (· < q)

private theorem position (q : Nat) (xs : List Nat) (ordered : xs.Pairwise (· ≤ ·))
    (i : Nat) (h : i < xs.length) :
    xs[i] < q ↔ i < below q xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ordered
    by_cases lt : x < q
    · cases i with
      | zero => simp [below, lt]
      | succ i =>
        simpa [below, lt] using ih rest i (by simpa using h)
    · have empty : below q (x :: xs) = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy
        have xy : x ≤ y := by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact le_rfl
          · exact first y hy
        simp
        omega
      have xy : x ≤ (x :: xs)[i] := by
        rcases List.mem_cons.mp (List.getElem_mem h) with e | mem
        · exact Nat.le_of_eq e.symm
        · exact first _ mem
      omega

private theorem seen (q : Nat) (xs : List Nat) :
    below q xs ≤ below (q + 1) xs ∧ below (q + 1) xs ≤ xs.length ∧
    (below q xs < below (q + 1) xs ↔ q ∈ xs) := by
  have count : below (q + 1) xs = below q xs + xs.count q := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold below at *
      rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
      simp only [decide_eq_true_eq, beq_iff_eq]
      split_ifs <;> omega
  exact ⟨by omega, List.countP_le_length, by rw [count]; simp⟩

/-- Swapping neighbors after any prefix preserves both ranks even after
appending a common suffix. This includes two equal sites. -/
theorem exchange (q a b : Nat) (pre post : List Nat) :
    let xs := pre ++ a :: b :: post
    let ys := pre ++ b :: a :: post
    below q xs = below q ys ∧ below (q+1) xs = below (q+1) ys ∧
    (below q xs < below (q+1) xs ↔ q ∈ pre ∨ q = a ∨ q = b ∨ q ∈ post) := by
  have perm := (List.Perm.swap b a post).append_left pre
  exact ⟨perm.countP_eq _, perm.countP_eq _, by rw [(seen _ _).2.2]; simp⟩

theorem sortRanks (s : Slice Std.U64) (q : Nat) :
    sites.SortedSites.sort s ⦃ p =>
      let xs := s.val.map UScalar.val
      let ys := p.1.val.map UScalar.val
      p.1 = p.2 ∧ ys.length = xs.length ∧
      below q ys = below q xs ∧ below (q+1) ys = below (q+1) xs ∧
      (below q xs ≤ below (q+1) xs ∧ below (q+1) xs ≤ xs.length ∧
        (below q xs < below (q+1) xs ↔ q ∈ xs)) ∧
      ∀ i (h : i < ys.length), (ys[i] < q ↔ i < below q xs) ∧
        (ys[i] ≤ q ↔ i < below (q+1) xs) ⦄ := by
  apply WP.spec_mono (sort s)
  rintro ⟨a,b⟩ ⟨eq,perm,order⟩
  change a = b at eq
  subst a
  have p := perm.map UScalar.val
  have sorted : (b.val.map UScalar.val).Pairwise (· ≤ ·) := List.pairwise_map.mpr order
  have preserve (x : Nat) : below x (b.val.map UScalar.val) = below x (s.val.map UScalar.val) :=
    p.countP_eq _
  refine ⟨rfl, p.length_eq, preserve q, preserve (q+1), seen _ _, ?_⟩
  intro i h
  rw [← preserve, ← preserve]
  exact ⟨position q _ sorted i h, (Nat.lt_succ_iff.symm).trans (position (q+1) _ sorted i h)⟩

#print axioms exchange
#print axioms sortRanks
end Relr.Extracted

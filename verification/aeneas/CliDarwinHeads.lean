import CliDarwin

/-! Relate the cut tested by a cached destination cursor to the actual
option at that position. The final cut is either EOF or a separator,
neither of which is a marker. -/
open Aeneas Aeneas.Std CliGroups
namespace CliDarwin

theorem atCut (arity : Arity) (ws : List String) (start k : Nat) (w : String) :
    (k,w) ∈ indexed start (split arity ws).options ↔
      k ∈ cuts start (split arity ws).options ∧ ws[k - start]? = some w ∧ w ≠ "--" := by
  induction ws using split.induct arity generalizing start with
  | case1 => simp [split, indexed]
  | case2 xs =>
    rw [CliGroups.stop]
    simp [indexed, cuts]
    rintro rfl
    simp [eq_comm]
  | case3 x xs head n ih =>
    let next := start + 1 + min n xs.length
    rw [split, ite_eq_right head]
    simp only [indexed, cuts, List.mem_cons, Prod.mk.injEq, List.length_take]
    rw [ih next]
    have after (h : k ∈ cuts next (split arity (xs.drop n)).options) : next ≤ k :=
      minimum _ _ _ h
    by_cases same : k = start
    · subst k
      have skip : start ∉ cuts next (split arity (xs.drop n)).options := by
        intro h
        have := after h
        unfold next at this
        omega
      simp [skip]
      grind
    · simp only [same, false_and, false_or]
      by_cases later : k ∈ cuts next (split arity (xs.drop n)).options
      · have bound := after later
        have drop : xs.drop n = xs.drop (min n xs.length) := by
          by_cases h : n ≤ xs.length
          · simp [h]
          · simp [Nat.min_eq_right (by omega : xs.length ≤ n), List.drop_eq_nil_of_le (by omega : xs.length ≤ n)]
        have eq : (xs.drop n)[k - next]? = (x :: xs)[k - start]? := by
          rw [drop, List.getElem?_drop]
          have dist : k - start = (min n xs.length + (k - next)) + 1 := by unfold next at *; omega
          rw [dist, List.getElem?_cons_succ]
        rw [eq]
      · exact ⟨fun h => False.elim (later h.1), fun h => False.elim (later h.1)⟩

theorem visible (word : String → Str)
    (ld macho : Arity) (ws : List String) :
    detect word ld macho ws = true ↔
      ∃ k x, (k,x) ∈ indexed 0 (split ld ws).options ∧
        (k,x) ∈ indexed 0 (split macho ws).options ∧ marker (word x) = true := by
  rw [shared]
  simp only [atCut]
  grind

end CliDarwin

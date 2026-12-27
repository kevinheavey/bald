import Std

/-! Checks on the tables supplied to live undefined diagnosis. -/
namespace bald_undefined_diagnose.DriverDiagnosticRoom

/-- Resolution records an ascending superset of undefined indices before
the tail. Stale entries need not still be undefined. Count only distinct
in-prefix entries that are still undefined, and compare with a rank scan. -/
def prefixCheck (ranks : List Nat) (ids : List Nat) (tail : Nat) : Bool :=
  let missing := fun i : Nat => decide (i < tail ∧ ranks[i]? = some 0)
  let hits := ids.filter missing
  decide (hits.Nodup ∧ hits.length = ((List.range ranks.length).filter missing).length)

/-- A missing index outside the tail would add one more distinct rank-zero
entry than the full prefix contains. No ordering of the shards is required. -/
theorem covered {ranks ids : List Nat} {tail i : Nat}
    (check : prefixCheck ranks ids tail = true) (zero : ranks[i]? = some 0) :
    i ∈ ids ∨ tail ≤ i := by
  by_cases past : tail ≤ i
  · exact .inr past
  left
  let missing := fun k : Nat => decide (k < tail ∧ ranks[k]? = some 0)
  let hits := ids.filter missing
  let all := (List.range ranks.length).filter missing
  have checked : hits.Nodup ∧ hits.length = all.length := of_decide_eq_true check
  apply Decidable.byContradiction
  intro absent
  have distinct : (i :: hits).Nodup := List.nodup_cons.mpr
    ⟨fun h => absent (List.mem_filter.mp h).1,checked.1⟩
  have subset : i :: hits ⊆ all := by
    intro k mem
    have found : missing k = true := by
      rcases List.mem_cons.mp mem with rfl | h
      · exact decide_eq_true ⟨by omega,zero⟩
      · exact (List.mem_filter.mp h).2
    have h : k < tail ∧ ranks[k]? = some 0 := of_decide_eq_true found
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp h.2).1,found⟩
  have le := distinct.length_le_of_subset subset
  rw [List.length_cons,checked.2] at le
  omega

/-- For a 64-bit host, even 2^32 files fit when each file's total
decoded relocation count fits in a u32. -/
theorem totalBound {α : Type} {files : List α} {count : α → Nat}
    (few : files.length ≤ 2^32) (small : ∀ file ∈ files, count file < 2^32) :
    (files.map count).sum ≤ 2^64 - 1 := by
  suffices (files.map count).sum ≤ files.length * (2^32 - 1) by omega
  clear few
  induction files with
  | nil => simp
  | cons x xs ih =>
    have head := small x List.mem_cons_self
    have rest := ih (fun y mem => small y (List.mem_cons_of_mem _ mem))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

#print axioms covered
#print axioms totalBound
end bald_undefined_diagnose.DriverDiagnosticRoom

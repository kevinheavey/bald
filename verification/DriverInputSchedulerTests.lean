import DriverInputSchedulerDrain

namespace LinkReference.Equivalence.DriverProductionRoot.Scheduler.Tests
open DirectInputOrder (Index)

private def paths (n : Nat) := List.replicate n "same.o"
private def equalSizes (n bytes : Nat) : Index (paths n) → Nat := fun _ => bytes

theorem threshold :
    priority false (equalSizes 63 16777216) = [] ∧
    priority true (equalSizes 64 16777216) = [] ∧
    priority false (equalSizes 64 16777215) = [] := by
  refine ⟨rfl,rfl,?_⟩
  unfold priority
  rw [ite_eq_right (by decide),List.filter_eq_nil_iff.mpr (by intro i _; simp [equalSizes]),
    List.mergeSort_nil]
  rfl

theorem capped :
    (priority false (equalSizes 64 16777216)).map Fin.val = List.range 32 := by
  unfold priority
  rw [ite_eq_right (by decide),List.filter_eq_self.mpr (by intro i _; simp [equalSizes]),
    List.mergeSort_of_pairwise]
  · apply List.ext_getElem
    · simp [paths]
    · intro i h h2
      simp
  · apply (List.pairwise_le_finRange _).imp
    intro i j le
    simp [equalSizes,show i.val ≤ j.val from le]

/-- Even with all names equal and a truncated priority list there is
a normal completion, and every distinct occurrence is accounted for. -/
theorem attainable (n : Nat) (bytes : Index (paths n) → Nat) :
    let spawned := jobs (priority false bytes)
    ∃ writes count, Run spawned writes count false ∧ Joined spawned.length count false ∧
      writes.Nodup ∧ ∀ i : Index (paths n), i ∈ writes := by
  intro spawned
  have join : Joined spawned.length spawned.length false := ⟨Nat.sub_self _,rfl⟩
  exact ⟨_,_,possible spawned,join,once false bytes (possible spawned) join,
    covered (possible spawned) join⟩

private abbrev I := Index ["same.o","same.o"]
private def read (i : I) : Option Nat := some i.val
private def err (i : I) : Option Nat := if i.val = 0 then none else read i

theorem reverseJoin :
    Run (jobs ([0] : List I)) [1,0] 2 false ∧
    Joined (jobs ([0] : List I)).length 2 false ∧
    drain read [1,0] = some [some 0,some 1] := by
  refine ⟨?_,⟨rfl,rfl⟩,rfl⟩
  exact Run.retire [[0]] [] [1] false (Run.retire [] [] [0] false (.stop []))

theorem incomplete :
    Run (jobs ([0] : List I)) [0] 1 false ∧
    ¬ Joined (jobs ([0] : List I)).length 1 false ∧
    drain read [0,0] = none ∧ drain err [0] = none := by
  refine ⟨?_,by unfold Joined; decide,rfl,rfl⟩
  exact Run.retire [] [[1]] [0] false (.stop [[1]])

theorem panicked :
    Run (jobs ([0] : List I)) [1] 2 true ∧
    ¬ Joined (jobs ([0] : List I)).length 2 true := by
  refine ⟨?_,fun h => Bool.noConfusion h.2⟩
  exact Run.retire [] [[1]] [0] true (Run.retire [] [] [1] false (.stop []))

theorem errors :
    drain err [1,0] = some [none,some 1] ∧
    DirectInputOrder.expandInputs err [1,0] = none ∧
    publish read [0] (fun _ => some none) 0 = some none ∧
    drain (paths := []) (α := Nat) (fun _ => none) [] = some [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms threshold
#print axioms capped
#print axioms attainable
#print axioms reverseJoin
#print axioms incomplete
#print axioms panicked
#print axioms errors
end LinkReference.Equivalence.DriverProductionRoot.Scheduler.Tests

import DriverAuditWriter

namespace DriverAuditWriter
open LinkRoutes DriverJobJoin DriverWriterReplays DriverFreshZeros

-- Inputs and empty notes share job zero. Job two is unwind.
def writers (i : Nat) : List Stores := [[(0,1)], [], [(i,2)], [], []]
def prefixLog (i : Nat) : List Event :=
  [(2,some (i,2)), (2,none), (1,none), (3,none), (4,none)]
def complete (i : Nat) : List Event :=
  prefixLog i ++ [(0,some (0,1)), (0,none)]
def premature : List Event := prefixLog 1 ++ [(0,none), (0,some (0,1))]
def lost : List Event := prefixLog 1 ++ [(0,none)]

theorem accepted (i : Nat) : joined (jobs (writers i)) (complete i) = true := by
  simp only [writers, complete, prefixLog]
  change (((some (i,2) : Action) == some (i,2)) && true) = true
  simp

theorem separate : Apart (writers 1) := by
  unfold Apart
  decide +kernel

theorem positive :
    Execution 2 (writers 1) (complete 1) (zeros 2) ∧
    visible (zeros 2) (complete 1) = (writers 1).foldl write (zeros 2) :=
  ⟨execute (mapped_eq (capacity := 2) (touches := []) (by decide) (by simp)) (accepted 1),
    final_file (accepted 1) _ separate⟩

theorem early :
    Execution 2 (writers 1) premature (zeros 2) ∧
    visible (zeros 2) premature = (writers 1).foldl write (zeros 2) ∧
    joined (jobs (writers 1)) premature = false := by
  refine ⟨execution_iff.mpr ⟨rfl, ?_⟩, ?_, by decide⟩
  · exact positive.1.trace
  · exact positive.2

theorem overlap :
    Mixed (writers 0) (stores (complete 0)) ∧
    (¬ Apart (writers 0)) ∧
    visible (zeros 2) (complete 0) ≠ (writers 0).foldl write (zeros 2) := by
  have bad : visible (zeros 2) (complete 0) ≠ (writers 0).foldl write (zeros 2) := by
    intro eq
    have e := congrArg (fun b : ByteArray => b.data[0]?) eq
    exact (by decide : (some (1 : UInt8)) ≠ some 2) e
  exact ⟨mixed (accepted 0), fun free => bad (final_file (accepted 0) _ free), bad⟩

theorem lost_store :
    visible (zeros 2) lost ≠ (writers 1).foldl write (zeros 2) ∧
    (¬ Mixed (writers 1) (stores lost)) ∧ joined (jobs (writers 1)) lost = false := by
  have bad : visible (zeros 2) lost ≠ (writers 1).foldl write (zeros 2) := by
    intro eq
    have e := congrArg (fun b : ByteArray => b.data[0]?) eq
    exact (by decide : (some (0 : UInt8)) ≠ some 1) e
  exact ⟨bad, (bad_output bad).resolve_left (fun h => h separate)⟩

-- Charge both writes to job zero. The right bytes and a valid store
-- interleaving survive, but the dispatch no longer explains those stores.
def wrongJob : List Event :=
  [(0,some (1,2)), (2,none), (1,none), (3,none), (4,none), (0,some (0,1)), (0,none)]

theorem wrong_index :
    Mixed (writers 1) (stores wrongJob) ∧
    visible (zeros 2) wrongJob = (writers 1).foldl write (zeros 2) ∧
    (¬ Execution 2 (writers 1) wrongJob (zeros 2)) ∧
    joined (jobs (writers 1)) wrongJob = false := by
  refine ⟨positive.1.mixed, positive.2, ?_, by decide⟩
  intro h
  exact (by decide : DriverThreads.trace (dispatch wrongJob) (writers 1) ≠ stores wrongJob) h.trace

def duplicate : List Event := complete 1 ++ [(0,some (0,1)), (0,none)]

theorem duplicated_job :
    visible (zeros 2) duplicate = (writers 1).foldl write (zeros 2) ∧
    (¬ Mixed (writers 1) (stores duplicate)) ∧ joined (jobs (writers 1)) duplicate = false := by
  refine ⟨?_, ?_, by decide⟩
  · exact positive.2
  · intro m
    exact (by decide : (3 : Nat) ≠ 2) (mixed_length m)

#print axioms accepted
#print axioms separate
#print axioms duplicated_job
#print axioms wrong_index
#print axioms positive
#print axioms early
#print axioms overlap
#print axioms lost_store
end DriverAuditWriter

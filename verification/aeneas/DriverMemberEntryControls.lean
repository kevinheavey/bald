import DriverMemberEntryCall

/-! A reachable two-row walk with live retry callbacks. The same
callbacks would overwrite a successful slot on a target change or
replace an error when an earlier directory is present. -/
namespace LinkReference.Equivalence.DriverMemberEntry.Controls
open DriverProductionRoot.Groups.Mutable
open DriverProductionRoot.Groups.Mutable.Snapshot

def calls : Calls Nat Unit Unit Nat where
  target := none
  binary _ := false
  resolve _ _ := .ok ()
  expand _ _ _ _ := .ok 99
  refresh _ ds _ := ds

def dirs : List (Note Nat) := [⟨8,1,4⟩,⟨3,0,2⟩,⟨3,0,1⟩]
def notes (_ : Nat) (_ : Except Unit Nat) : List (Nat × Nat) := []

theorem pair (a b : Nat) :
    Walk (slot calls notes) 2 0 [.ok a,.ok b] dirs ([.ok a,.ok b],dirs) :=
  (preserved calls notes rfl [] [] [a,b] dirs _).mpr rfl

theorem swapped :
    ¬ Walk (slot calls notes) 2 0 [.ok 1,.ok 2] dirs ([.ok 2,.ok 1],dirs) := by
  intro h
  have eq := (preserved calls notes rfl [] [] [1,2] dirs _).mp h
  cases eq

theorem retries :
    (row {calls with target := some true} notes 1 dirs (.ok 2)).1 = some (.ok 99) ∧
    (row calls notes 1 dirs (.error ())).1 = some (.ok 99) := by
  refine ⟨rfl,?_⟩
  have hit : (⟨3,0,2⟩ : Note Nat) ∈ sorted (dirs.filter fun a => a.pos = 0) :=
    List.mem_mergeSort.mpr (by simp [dirs])
  have nonempty := List.ne_nil_of_mem hit
  simp [row,changed,calls,nonempty,save,attempt,Except.bind]

/-- A failing fallback cannot mask a wrong branch or failed finish.
A second-row machine is deliberately unrestricted. -/
theorem branches (ops : Ops Nat Fields) (path : Path ops id) (big : Bool) (other : Fields) :
    let g := [(62,big),other]
    let fail := fun _ : List Fields => Except.error (α := List Fields) 1
    member ops id fail g = .ok g ∧
    member {ops with branch := fun _ _ => none} id fail g = .error 1 ∧
    member {ops with finish := fun _ => some (.error 2)} id fail g = .error 2 := by
  dsimp only
  refine ⟨(returned ops id _ path rfl rfl).2,?_⟩
  simp [member,execute,path.start,path.head,path.x86]

#print axioms pair
#print axioms swapped
#print axioms retries
#print axioms branches
end LinkReference.Equivalence.DriverMemberEntry.Controls

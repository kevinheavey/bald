import DriverKeptGate

namespace LinkReference.Equivalence.DriverKeptGate.Controls
open DriverProductionGuards

private abbrev Rows := List (Option (Array Bool))
private def view : View Rows (Array Bool) := ⟨id,Array.toList⟩
private def carrier : Carrier Nat Rows (Nat × Rows) := ⟨Prod.mk,Prod.snd,fun _ _ => rfl⟩
private def tests : Tests := ⟨true,true,true,true,true,true,true,true,true,false⟩
private def original : Rows := [none,some #[false,true]]
private def stale : Rows := [some #[false,true],none]

private def run (gc : Bool) (finish : Except Nat Nat) :=
  returned carrier gc (if gc then some () else none) tests original finish (.ok (7,stale))

/-- Same successful resolution in both arms, with different masks.
A failed finish must not expose the marked payload on the off arm. -/
theorem branches :
    run false (.ok 7) = .ok (7,original) ∧
    run false (.error 3) = .error 3 ∧
    run true (.ok 7) = .ok (7,stale) := ⟨rfl,rfl,rfl⟩

theorem defaults :
    discarded view original 0 1 = false ∧ discarded view original 1 0 = false ∧
    discarded view original 1 1 = true ∧ discarded view original 1 2 = false ∧
    discarded view original 2 1 = false := by decide

theorem swapped :
    (fun f s => !(discarded view stale f s)) ≠ DriverComdatPrep.kept (masks view original) := by
  intro same
  have bad : false = true := congrFun (congrFun same 0) 1
  contradiction

theorem flipped :
    (fun f s => !(discarded view [none,some #[false,false]] f s)) ≠
      DriverComdatPrep.kept (masks view original) := by
  intro same
  have bad : true = false := congrFun (congrFun same 1) 1
  contradiction

#print axioms branches
#print axioms defaults
#print axioms swapped
#print axioms flipped
end LinkReference.Equivalence.DriverKeptGate.Controls

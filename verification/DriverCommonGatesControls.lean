import DriverCommonGates

namespace LinkReference.Equivalence.DriverCommonGates.Controls
open DriverKeptGate (View Carrier returned discarded)
open DriverFinishGate (Tail Event run outer)

private abbrev Rows := List (Option (List Bool))
private abbrev Job := Nat × Rows
private def carrier : Carrier Nat Rows Job := ⟨Prod.mk,Prod.snd,fun _ _ => rfl⟩
private def view : View Rows (List Bool) := ⟨id,id⟩
private def original : Rows := [none,some [true]]
private def swapped : Rows := [some [true],none]
private def steps (raw : Except Nat Nat) : Steps Nat Nat :=
  ⟨raw,(· + 1),(· * 3),(· + 2)⟩

private def bind (raw : Except Nat Nat) :=
  returned carrier false none ⟨true,true,true,true,true,true,true,true,true,false⟩
    original (steps raw).finish (.ok (17,swapped))

private def tail (late : Bool) : Tail Nat Job Nat where
  resume z := if z.1 == 17 && discarded view z.2 1 0 then .ok z.1 else .error 9
  complete _ := if late then .error 9 else .ok ByteArray.empty

private def path (late : Bool) (value : Except Nat Job) :=
  outer (tail late) (run value (tail late))

theorem writes :
    (steps (.ok 4)).read carrier original Prod.fst = some 17 ∧
    (steps (.ok 4)).read carrier original Prod.fst ≠ some 4 ∧
    (steps (.error 9)).read carrier original Prod.fst = none ∧
    bind (.ok 4) = .ok (17,original) := by
  exact ⟨rfl,by decide,rfl,rfl⟩

/-- A stale binding or a swapped row sends the same payload down the
diagnostic residual instead of reaching completion. -/
theorem residuals :
    path false (bind (.error 9)) = ([.callMut,.runResidual,.finishResidual],.error 9) ∧
    path false (.ok (4,original)) = ([.callMut,.noMarking,.finishResidual],.error 9) ∧
    path false (.ok (17,swapped)) = ([.callMut,.noMarking,.finishResidual],.error 9) ∧
    path true (bind (.ok 4)) = ([.callMut,.noMarking,.unpack],.error 9) ∧
    path false (bind (.ok 4)) = ([.callMut,.noMarking,.unpack],.ok ByteArray.empty) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms writes
#print axioms residuals
end LinkReference.Equivalence.DriverCommonGates.Controls

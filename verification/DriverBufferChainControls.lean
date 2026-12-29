import DriverBufferChain

namespace LinkReference.Equivalence.DriverProductionObserve.BufferChain
private def job : Job Nat where
  cut := 2
  copy := fun b => (.ok (),b.set! 0 7)
  auxiliary := fun b => (.ok (),b.set! 1 (b[0]! + 1))
  tail := fun b => (.ok (),b.set! 0 (b[0]! + 1))
  headers := fun b => (.ok (),b.set! 0 (b[1]! + b[2]!))
  worker := none

private def start : Except Nat ByteArray := .ok ⟨#[1,2,3,4]⟩
private def failAt (n : UInt8) : Edit Nat :=
  fun b => (.error n.toNat,b.set! 0 n)

example : Borrows job start where
  split z h := by cases h; decide
  copy z h i eq := by cases h; cases eq; rfl
  auxiliary z h i eq _ := by cases h; cases eq; rfl
  finish _ _ := rfl

-- Both halves changed. The late header reads both, and the last byte survives.
#guard ((run job start).bind Except.toOption).map ByteArray.data == some #[12,8,4,4]

private def both := {job with copy := failAt 41, tail := failAt 42}

-- Err does not cancel the second closure. The failed copy bypasses auxiliary.
#guard ((join both ⟨#[1,2,3,4]⟩).map fun j => j.bytes.data) == some #[41,2,42,4]

private def errorOf (w : Job Nat) (f := start) :=
  match run w f with
  | some (.error n) => some n
  | _ => none

#guard errorOf both == some 41
#guard errorOf {both with worker := some (.error 40)} == some 40
#guard errorOf {both with worker := some (.error 40)} (.error 39) == some 39
#guard errorOf {job with auxiliary := failAt 43, tail := failAt 42} == some 43
#guard errorOf {job with tail := failAt 42, headers := failAt 44} == some 42
#guard errorOf {job with worker := some (.ok ()), headers := failAt 44} == some 44

example : written (E := Nat) ⟨.ok (),.error 45,.error 42,ByteArray.empty⟩ =
    .error 45 := rfl
end LinkReference.Equivalence.DriverProductionObserve.BufferChain

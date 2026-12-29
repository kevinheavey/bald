import DriverNoIdEmit

namespace LinkReference.Equivalence.DriverNoIdEmit.Controls
open DriverIdentifyCall DriverFinishId.Production

private def probe (nobits : Bool) (width : Option Nat) : Capture Nat Nat where
  width := width
  table := none
  place := fun n => ⟨nobits,⟨3,5,⟨Array.replicate n 7⟩⟩⟩
  digest := some ByteArray.size
  descriptor := fun pos bytes _ => .error (pos + bytes.size)

/-- A stale live note takes the descriptor exit even at zero width.
Changing just its backing restores the shared borrow. An earlier error
wins over that same descriptor failure. -/
theorem branches (b : ByteArray) :
    let run := fun (c : Capture Nat Nat) => finishBuffer c.info c.digest c.descriptor
    run (probe false none) (.ok b) = .ok (b,some (b.size.toUInt64,b.size)) ∧
    run (probe false (some 0)) (.ok b) = .error 24 ∧
    run (probe false (some 3)) (.ok b) = .error 27 ∧
    run (probe true (some 3)) (.ok b) = .ok (b,some (b.size.toUInt64,b.size)) ∧
    run (probe false (some 3)) (.error 41) = .error 41 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- No digest recorder, including on a buffer with no ELF header. -/
theorem empty :
    finishBuffer none none (probe false none).descriptor (.ok ByteArray.empty) =
      .ok (ByteArray.empty,none) := rfl

/-- Instantiating the local implementation needs no claim about the
buffer, including on an error return. A live descriptor cannot be fed
to the disabled PC32 projection. -/
theorem projected {T : LinkRoutes.Types} {G P R D L : Type}
    (r : DriverProductionObserve.Native T Nat G P R D L) (l : L) :
    (projectEmit r (fun _ => probe false none)).emit l = r.buffer l ∧
    (probe false (some 0)).width ≠ pcFinish.buildId.map LinkFinish.BuildId.size := by
  exact ⟨(missing (probe false none).digest (probe false none).descriptor (r.buffer l)).2,
    fun h => by cases h⟩

/-- Switch only the command option on the projected implementation. -/
theorem changed {T : LinkRoutes.Types} {G P R D L : Type}
    (r : DriverProductionObserve.Native T Nat G P R D L) (l : L) (b : ByteArray)
    (ok : r.buffer l = .ok b) :
    let emit := fun f : LinkFinish.Options =>
      (projectEmit r (fromLayout (fun _ => f) id (fun _ => (probe false none).toInputs))).emit l
    emit pcFinish = .ok b ∧
    emit { pcFinish with buildId := some (.bytes ⟨#[1,2,3]⟩) } = .error 27 := by
  dsimp only [projectEmit]
  rw [ok]
  exact ⟨rfl,rfl⟩

#print axioms changed
#print axioms branches
#print axioms empty
#print axioms projected
end LinkReference.Equivalence.DriverNoIdEmit.Controls

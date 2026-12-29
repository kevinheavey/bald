import DriverGroupState

/-! Corrupt the actual retry rows one at a time. In particular, a stale
first result is not a valid producer for the second store. -/
namespace LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable
open Aeneas.Control.Data Control_bald_input

def both (t : Table) := (startRow true ++ endRow (.search true)).flatMap (writes t)

def bad (pc : Nat) (w : Write) := both (data_fn_groups.withRow pc [w])

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem mutations {D E I A : Type} (c : Calls D E I A) (i : Nat) (ds : Dirs D) :
    let run := execute c i (none,ds)
    run (bad 204 ⟨"(*_135)",.use (.move "_268" .other)⟩) = none ∧
    run (bad 296 ⟨"_268",.call bindName (args "_156" "_285")⟩) = none ∧
    run (bad 298 ⟨"(*_135)",.use (.move "_155" .other)⟩) = none ∧
    run (bad 304 ⟨"_113",.use (.move "_190" .other)⟩) = none := by
  have h0 : bad 204 ⟨"(*_135)",.use (.move "_268" .other)⟩ =
      (block true ++ block false).set 2 ⟨"(*_135)",.use (.move "_268" .other)⟩ := by decide +kernel
  have h1 : bad 296 ⟨"_268",.call bindName (args "_156" "_285")⟩ =
      (block true ++ block false).set 6 ⟨"_268",.call bindName (args "_156" "_285")⟩ := by decide +kernel
  have h2 : bad 298 ⟨"(*_135)",.use (.move "_155" .other)⟩ =
      (block true ++ block false).set 7 ⟨"(*_135)",.use (.move "_155" .other)⟩ := by decide +kernel
  have h3 : bad 304 ⟨"_113",.use (.move "_190" .other)⟩ =
      (block true ++ block false).set 9 ⟨"_113",.use (.move "_190" .other)⟩ := by decide +kernel
  simp only [h0, h1, h2, h3]
  cases h : changed c i <;> simp [block, execute, guard, args, h]

#print axioms mutations
end LinkReference.Equivalence.DriverProductionRoot.Groups.Mutable

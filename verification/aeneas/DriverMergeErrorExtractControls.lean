import DriverMergeErrorExtractFinish

namespace DriverMergeErrorExtract

-- A duplicate carries both input positions, even when another encounter
-- of exactly that pair has already been recorded.
private def duplicate : Nat × Nat := (7, 11)
private def other : Nat × Nat := (7, 12)
private def inOrder : Permute (Nat × Nat) := fun xs => ⟨xs, .refl _⟩

theorem examples :
    resolve_finish inOrder [duplicate] [[], []] [] = some (false, [duplicate]) ∧
    resolve_finish inOrder [] [[], [duplicate], []] [] = some (false, [duplicate]) ∧
    resolve_finish inOrder [duplicate] [[duplicate], [], [other]] [other] =
      some (false, [duplicate, duplicate, other, other]) ∧
    resolve_finish inOrder [] [[], []] [] = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem rejects_loss :
    merge_mid [duplicate] [[other]] ≠ [other] ∧
    merge_mid [duplicate] [[other]] ≠ [duplicate] ∧
    merge_mid [duplicate] [[duplicate]] ≠ [duplicate] ∧
    merge_mid [] [[duplicate], [other]] ≠ [other, duplicate] := by
  decide

-- The projected driver can continue on a clean vector. An earlier exit,
-- or even a single extra error after a clean merge, prevents continuation.
private def bindExample (extra : Option (List (Nat × Nat))) :=
  projectedBind (fun _ => inOrder) (fun _ => []) (fun _ => [[]]) id
    (fun _ => extra) (fun _ => some 42) ()

theorem continuation :
    bindExample (some []) = some 42 ∧ bindExample none = none ∧
    bindExample (some [other]) = none := by
  exact ⟨rfl, rfl, rfl⟩

#print axioms continuation
#print axioms examples
#print axioms rejects_loss

end DriverMergeErrorExtract

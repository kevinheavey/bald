import SymbolInsertionNames

/-! A failing storage query distinguishes the early return from a
spurious reset to the same default. -/
open Aeneas Aeneas.Std Result bald_symbol_insertion_names
namespace DriverPostMaterialCases

scoped instance : Foreign Unit := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit⟩
scoped instance : Calls Unit :=
  ⟨fun _ => fail .panic, fun _ _ _ => fail .panic, fun _ _ _ => fail .panic⟩

def PostMaterialEmpty : Bool :=
  match (do
    let x ← Insertions.Insts.CoreDefaultDefault.default (σ := Unit)
    deferred.Insertions.materialize_for_link x () () (Slice.from [] (by simp))
      (Slice.from [] (by simp)) ()).match with
  | .ok _ => true
  | _ => false

end DriverPostMaterialCases

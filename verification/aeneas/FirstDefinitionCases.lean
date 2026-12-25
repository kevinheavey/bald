import DsoFirstDefinition

/-! Two libraries, and a search that takes the first thing it is given. -/
open Aeneas Aeneas.Std Result
open bald_dso_first_definition
namespace FirstDefinitionCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

instance shapes : Foreign Unit := ⟨Unit,Nat⟩

instance : Calls Unit := ⟨fun into dsos _ => do
  let it ← into.into_iter dsos
  let (first,_) ← into.iteratorInst.next it
  ok (first.map fun x => (x.1,())),fun _ _ => ok none⟩

/-- The place of the library that is asked first. -/
def NumberedLibraries : Option Nat := do
  let found ← value (FirstDefinitions.get (σ := Unit) ⟨⟨.from (α := Nat) [7,8] (by simp; scalar_tac)⟩,none⟩ (.from [] (by simp)))
  found.map (·.1.val)

end FirstDefinitionCases

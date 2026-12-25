import DsoFirstDefinition

/-! Two libraries, and a search that takes the first thing it is given. -/
open Aeneas Aeneas.Std Result
open bald_dso_first_definition
namespace FirstDefinitionCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

instance shapes : Foreign Unit := ⟨Unit,Unit,Nat⟩

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Only the search returns. -/
instance : Calls Unit := by
  constructor <;> first
    | exact fun into dsos _ => (into.into_iter dsos).bind fun it => (into.iteratorInst.next it).bind fun x => ok (x.1.map fun x => (x.1,()))
    | (intros; exact fail .undef)

/-- The place of the library that is asked first. -/
def NumberedLibraries : Option Nat := do
  let found ← value (FirstDefinitions.get (σ := Unit) ⟨⟨.from (α := Nat) [7,8] (by simp; scalar_tac)⟩,none⟩ (.from [] (by simp)))
  found.map (·.1.val)

end FirstDefinitionCases

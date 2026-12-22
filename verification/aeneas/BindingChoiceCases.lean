import ValidateBindings

/-! Two definitions of one name. -/
open Aeneas Aeneas.Std Result bald_validate_bindings
namespace BindingChoiceCases

def chosen (a b : Bool) : Option (Option Nat) :=
  match (select (some ⟨0#usize,1#usize,a⟩) ⟨1#usize,2#usize,b⟩).match with
  | .ok r => some (r.map (·.file.val))
  | _ => none

def BindingFirst := chosen false false
def BindingTwice := chosen true true

end BindingChoiceCases

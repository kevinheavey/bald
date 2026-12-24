import ElfReplaceRelink

/-! Changes whose names can reach the output. -/
open Aeneas Aeneas.Std Result bald_elf_replace_relink
namespace RelinkPrepareCases

instance : Foreign Unit := by constructor <;> intros <;> exact Unit
/-- Every foreign question has the answer no. -/
instance : Calls Unit := by constructor <;> intros <;> first | exact ok false | exact fail .undef

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- An input was renamed and none changed. -/
def RelinkNamed : Option Bool :=
  (value (named ⟨⟨none,.new _,none,false,.new _⟩,.new _,none⟩ none)).map fun
    | .Ok _ => true
    | .Err _ => false

end RelinkPrepareCases

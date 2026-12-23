import PeDriverLoad

/-! The directives of a positional file and a `/DEF:` file. -/
open Aeneas Aeneas.Std Result bald_pe_driver_load
namespace PeDefinitionCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

instance : Inhabited bald_pe_definition_types.ModuleDefinition := ⟨by
  repeat' first | exact none | exact false | exact alloc.vec.Vec.new _ | constructor!⟩

def definition (directive : String) : bald_pe_definition_types.ModuleDefinition :=
  {(default : bald_pe_definition_types.ModuleDefinition) with directives := alloc.vec.Vec.from [directive] (by simp; scalar_tac)}

def DefinitionOrigins := value do
  let d ← merge_definition none (definition "positional") .Positional true
  let d ← merge_definition d (definition "option") .DefOption true
  let v ← append_definition_directives (alloc.vec.Vec.new _) d
  ok v.val

end PeDefinitionCases

import ResolveDsoTypes

/-! The bits of two files, of which one defines a function and one an object. -/
open Aeneas Aeneas.Std Result bald_resolve_dso_types
namespace DefinedTypesCases

def BothFiles : Option Nat :=
  match (defined_types.closure_2.Insts.CoreOpsFunctionFnPairU16U16U16.call () (4#u16,2#u16)).match with
  | .ok out => some out.val
  | _ => none

end DefinedTypesCases

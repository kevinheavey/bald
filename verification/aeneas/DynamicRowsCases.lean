import OutputDynEntry

/-! The type of an IFUNC in a library, for a program that uses it. -/
open Aeneas Aeneas.Std Result
namespace DynamicRowsCases

/-- It is a function there. -/
def ImportKind : Option Nat := match (bald_output_dyn_entry.undefined_type 10#u8 0#u16).match with
  | .ok kind => some kind.val
  | _ => none

end DynamicRowsCases

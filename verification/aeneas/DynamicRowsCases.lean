import OutputDynEntry

/-! The type of an IFUNC in a library, for a program that uses it, and whether a script's symbol has an offset as its value. -/
open Aeneas Aeneas.Std Result
namespace DynamicRowsCases

/-- It is a function there. -/
def ImportKind : Option Nat := match (bald_output_dyn_entry.undefined_type 10#u8 0#u16).match with
  | .ok kind => some kind.val
  | _ => none

/-- A thread-local symbol does. -/
def ScriptThread : Option Bool :=
  match (bald_output_dyn_entry.Records.linker_value.closure.Insts.CoreOpsFunctionFnOnceTuplePairU8ScriptSectionBool.call_once ()
    (6#u8,.Absolute)).match with
  | .ok yes => some yes
  | _ => none

end DynamicRowsCases

import PeWriteTypes

/-! Observations of the extended DLL characteristics. -/
open Aeneas Aeneas.Std Result bald_pe_write_types characteristics
namespace ExtendedBitsCases

def both (first second : ExtendedFlag × Bool) : Result ExtendedCharacteristics := do
  let x ← ExtendedCharacteristics.set 0#u32 first.1 first.2
  ExtendedCharacteristics.set x second.1 second.2

/-- Turn on hot patching, and turn off a flag that was never on. -/
def ExtendedClear : Option Nat :=
  match (both (.HotpatchCompatible,true) (.CetIpValidationRelaxed,false)).match with
  | .ok x => some x.val
  | _ => none

/-- Strict CET without `/CETCOMPAT`. -/
def ExtendedBase : Option Nat :=
  match (do let x ← both (.CetCompatStrict,true) (.HotpatchCompatible,true); ExtendedCharacteristics.encoded x false).match with
  | .ok x => some x.val
  | _ => none

/-- Six bytes of padding are enough, five are not. -/
def ExtendedPadding : Option (List Bool) :=
  match (do
    let x ← both (.CetCompatStrict,true) (.HotpatchCompatible,true)
    [5#u32,6#u32].mapM fun n => ExtendedCharacteristics.accepts_function_padding x n).match with
  | .ok l => some l
  | _ => none

end ExtendedBitsCases

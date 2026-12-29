import DriverExtentCaller
import DriverProductionExtentControls

open Aeneas Aeneas.Std
namespace DriverExtentCaller.Controls
open DriverProductionExtent DriverProductionExtent.Controls

/-- Evaluate the projected MIR at the computed file cursor, with the
directory offset and mapping argument observed separately. -/
def observe (strip : Bool) (start : Std.U64) (emit := false) : Option (List Nat) := do
  let seed := input strip
  let r := if emit then
    { seed with tail.emit_relocs := .from [⟨1#u32,0#u32,()⟩] (by simp; scalar_tac) }
    else seed
  match (bald_layout_unloaded.place parts r.tail.order start).match with
  | .ok (.Ok (),ys,off) =>
    guard (off.val == fileDataEnd parts r.tail.order start.val)
    match (DriverHeaderFormation.form (request r ys off)).match with
    | .ok (p,shoff,size) =>
      some [off.val,p.tables.symtab_off.val,p.tables.first_global.val,shoff.val,size.val]
    | _ => none
  | _ => none

#guard observe false 4099#u64 == some [4117,4120,2,4240,4688]
#guard observe true 4099#u64 == some [4117,4120,0,4144,4464]
-- Stripping zeros the symbol operands, but relocation rows keep the names.
#guard observe true 4099#u64 true == some [4117,4120,0,4160,4608]
-- A loaded end one byte beyond alignment moves the debug range a full unit.
#guard observe false 4113#u64 == some [4133,4136,2,4256,4704]
-- An overflowing natural cursor cannot be used as a wrapped offset.
#guard (observe true 18446744073709551615#u64).isNone
#guard fileDataEnd parts (input true).tail.order (2^64 - 1) == 2^64 + 5

end DriverExtentCaller.Controls

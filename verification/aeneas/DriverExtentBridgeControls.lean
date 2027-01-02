import DriverExtentBridge
import DriverSymbolMetadataControls
import DriverProductionExtentControls

open Aeneas Aeneas.Std
namespace DriverExtentBridge.Controls
open DriverSymbolMetadata DriverSymbolMetadata.Controls
open DriverProductionExtent DriverProductionExtent.Controls

/-- Exercise both projections with the same nonempty layout. Reject
a mismatched metadata record before observing the actual plan. -/
def observe (strip : Bool) (d : Decode Unit) (expected : Metadata) : Option (List Nat) := do
  let m ← job layout d 9
  guard (m == expected)
  let r := seed layout d (input strip).tail strip 9
  guard (m == ⟨r.locals,r.localNames,1024,r.globalNames⟩)
  match (bald_layout_unloaded.place parts r.tail.order 4099#u64).match with
  | .ok (.Ok (),ys,off) =>
    match (DriverHeaderFormation.form (request r ys off)).match with
    | .ok (p,_,size) =>
      some [p.tables.symtab_off.val,p.tables.symtab_size.val,p.tables.strtab_size.val,
        p.tables.first_global.val,size.val]
    | _ => none
  | _ => none

def full : Metadata := ⟨2,[0,5],1024,[11]⟩
def visible : Decode Unit := ⟨fun _ => ⟨(entries,0),entries,0,by
  rw [constructor_iff]; exact ⟨Nat.zero_le _,rfl⟩⟩,decode.indexed⟩

-- The local prefix changes the index alone. Stripping keeps the same job.
#guard observe false decode full == some [4120,120,17,4,4744]
#guard observe false visible full == some [4120,120,17,3,4744]
#guard observe true decode full == some [4120,0,0,0,4464]
#guard observe false none_ ⟨2,[0,5],1024,[]⟩ == some [4120,72,6,3,4688]
#guard (observe false decode { full with n_locals := 1 }).isNone
#guard (observe false decode { full with local_bytes := [0,4] }).isNone
#guard (observe true decode { full with global_bytes := [] }).isNone

end DriverExtentBridge.Controls

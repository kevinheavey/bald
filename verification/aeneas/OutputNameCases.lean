import PeSectionDiscovery

/-! Observations of the names of output sections. -/
open Aeneas Aeneas.Std Result bald_pe_section_discovery
namespace OutputNameCases

/-- The output section, and the key. -/
def place (s : Slice Std.U8) (modes : Bool × Bool × Bool) : Option (List Nat × Nat) :=
  match (output_of s false modes).match with
  | .ok (o,k) => some (o.val.map (·.val),k.val)
  | _ => none

/-- What GNU mode makes of `.CRT$XIA`. -/
def OutputList := place (.from [46#u8,67#u8,82#u8,84#u8,36#u8,88#u8,73#u8,65#u8] (by simp; scalar_tac)) (true,false,false)

/-- What LLD's MinGW mode makes of `.foo$b`. -/
def OutputGroup := place (.from [46#u8,102#u8,111#u8,111#u8,36#u8,98#u8] (by simp; scalar_tac)) (false,true,true)

end OutputNameCases

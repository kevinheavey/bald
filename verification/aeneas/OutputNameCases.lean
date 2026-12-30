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

/-- Sections 1, 2 and 3 of an object, of which 2 is folded. The first two have long names. -/
def listed : Option (List Nat × List Nat) :=
  let at_ (i : Std.U32) : bald_pe_write_types.InputSectionRef := ⟨0#u32,i⟩
  match (do
    let x ← Listed.add ⟨.from [(at_ 2#u32,at_ 1#u32)] (by simp; scalar_tac),alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ (at_ 1#u32,0#u32,7#u64) true
    let x ← x.add (at_ 2#u32,0#u32,6#u64) true
    x.add (at_ 3#u32,0#u32,5#u64) false).match with
  | .ok x => some (x.contributions.val.map (·.1.section.val),x.long_names.val.map (·.val))
  | _ => none

def ListedFolded := listed
def ListedLong := listed

end OutputNameCases

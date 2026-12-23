import RelocScanWalk

/-! Which sections of a file with one section the scan visits. A file is the
place of its section. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_walk
namespace ScanWalkCases

instance : Foreign Unit where
  type0 := Std.U32
instance : Calls Unit where
  function0 := fun _ => ok ⟨0#usize,1#usize⟩
  function1 := fun place _ => ok (some place)

/-- Notes 0 for the parser of `.eh_frame`, and 1 or 2 for a section that is not loaded or is. -/
def hooks : Sections (List Nat) where
  frames := fun seen _ => ok (.Ok (),seen ++ [0])
  «section» := fun seen _ loaded => ok (.Ok (),seen ++ [if loaded then 2 else 1])

def visited (place : Std.U32) (output input : Std.U64) : Option (List Nat) :=
  match (walk hooks [] place ⟨0#usize,1#usize⟩ (Slice.from [output] (by simp; scalar_tac))
      (Slice.from [⟨0#u32,1#u32,input,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac))).match with
  | .ok (.Ok _,seen) => some seen
  | _ => none

/-- A dropped section, `.eh_frame`, a merged one, and one in the first output section -/
def ScanPlaces := [0#u32,1#u32,2#u32,4294967295#u32].map fun place => visited place 2#u64 2#u64
/-- An unloaded section in a loaded output section -/
def ScanUnloaded := visited 4294967295#u32 2#u64 0#u64

end ScanWalkCases

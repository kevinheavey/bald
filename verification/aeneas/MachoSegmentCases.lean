import MachoCommands

/-! A segment of one section whose last bytes are kept out of the file. -/
open Aeneas Aeneas.Std Result
open bald_macho_commands
namespace MachoSegmentCases

def part : bald_macho_core.OutSec :=
  ⟨"__DATA","__data",0#u32,3#u32,⟨10#u64,3#u64⟩,64#u64,32#u32,false,0#u32,0#u32,alloc.vec.Vec.new _⟩

/-- The size in the section's record. -/
def X113 : Option Nat :=
  match (put_segment_with_sects (Array.to_slice (Array.repeat 152#usize 0#u8)) 0#usize (.from [part] (by simp; scalar_tac)) .Arm64
    ⟨toStr "__DATA",64#u64,10#u64,32#u64,10#u64,3#i32,3#i32,0#u32,.from [0#u32] (by simp; scalar_tac)⟩).match with
  | .ok (.Ok (),out,_) => out.val[112]?.map (·.val)
  | _ => none

end MachoSegmentCases

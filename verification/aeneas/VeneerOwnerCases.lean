import VeneerRanges

/-! Nested and shared ranges. -/
open Aeneas Aeneas.Std Result bald_veneer_ranges
namespace VeneerOwnerCases

def index (starts ends : Std.U64) (alone : Bool) : AllocatedRanges :=
  { starts := ⟨(Array.make 1#usize [starts]).to_slice⟩, ends := ⟨(Array.make 1#usize [ends]).to_slice⟩
    isolated := ⟨(Array.make 1#usize [alone]).to_slice⟩ }

def source : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new Std.U8, flags := 2#u64, sh_type := 1#u32, script_command := none, align := 1#u64
    size := 10#u64, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16
    mbind_node := 0#u16, inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8
    script_input_policy := 0#u8 }

/-- The last range follows its neighbour but lies inside the first. -/
def VeneerReach : Option (List Bool) :=
  match (isolated (Array.make 3#usize [(0#u64,10#u64,0#usize),(2#u64,4#u64,1#usize),(5#u64,6#u64,2#usize)]).to_slice
    3#usize).match with
  | .ok flags => some flags.val
  | _ => none

def VeneerEnd : Option Bool :=
  match (AllocatedRanges.unique (index 0#u64 10#u64 false) 10#u64).match with
  | .ok unique => some unique
  | _ => none

def VeneerShared : Option (Option Nat) :=
  match (AllocatedRanges.local_target_offset (index 0#u64 10#u64 false) 0#u32 source 4#u64).match with
  | .ok offset => some (offset.map (·.val))
  | _ => none

end VeneerOwnerCases

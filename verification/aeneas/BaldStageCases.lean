import OutputApplyTypes

/-! Placements at the limits of each encoding, and three bytes of a file. -/
open Aeneas Aeneas.Std Result bald_output_apply_types
namespace BaldStageCases

def target (t : Std.U32) : Option (Option Nat) :=
  match (bald_layout_placement.PlacementTarget.output_section t).match with
  | .ok out => some (out.map fun o => let o : Std.U32 := o; o.val)
  | _ => none

def entries (t : Std.U32) (offset : Std.U64) : Option (Option Nat) :=
  match (bald_layout_placement.Placement.checked_merge_map ⟨t,offset⟩).match with
  | .ok out => some (out.map fun o => let o : Std.U32 := o; o.val)
  | _ => none

def PlacedOutput := [target 0#u32,target 2#u32,target 3#u32,target 4294967295#u32]
def PlacedMerge := [entries 2#u32 7#u64,entries 2#u32 4294967295#u64,entries 2#u32 4294967296#u64,entries 3#u32 7#u64]

def StoredBytes : Option (List Nat) :=
  match (bald_input_types.stored (Slice.from [10#u8,11#u8,12#u8,13#u8,14#u8,15#u8] (by simp; scalar_tac))
    ⟨0#u32,1#u32,0#u64,0#u64,1#u64,3#u64,0#u32,0#u32,1#u64,0#u64⟩).match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

end BaldStageCases

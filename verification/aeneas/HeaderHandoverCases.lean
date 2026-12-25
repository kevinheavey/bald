import OutputHeaderLayout

/-! The parts of `of` that choose something, without the rest of a layout. -/
open Aeneas Aeneas.Std Result bald_output_header_layout
namespace HeaderHandoverCases

instance : Foreign Unit := by constructor <;> intros <;> exact Unit
instance : Calls Unit where

private def output (flags : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := (Array.make 18#usize [46#u8,110#u8,111#u8,116#u8,101#u8,46#u8,103#u8,110#u8,117#u8,46#u8,112#u8,114#u8,111#u8,112#u8,
      101#u8,114#u8,116#u8,121#u8]).to_slice
    flags, sh_type := 7#u32, script_command := none, align := 8#u64, size := 1#u64, entsize := 0#u64
    addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16, inputs := 1#u8, script_name_primary := false
    backend_metadata := 0#u8, script_input_policy := 0#u8 }

/-- The offset, address and size of the protected range. -/
def HandedRelro : Option (Nat × Nat × Nat) :=
  match (relro (σ := Unit) ⟨none,10#u64,20#u64,30#u64,false,false,false,false⟩).match with
  | .ok (some r) => some (r.offset.val,r.addr.val,r.size.val)
  | _ => none

/-- Two sections have the name, and the second one is loaded. -/
def HandedProperty : Option Nat :=
  match (gnu_property true (Array.make 2#usize [0#u32,1#u32]).to_slice (Array.make 2#usize [output 0#u64,output 2#u64]).to_slice).match with
  | .ok found => found.map UScalar.val
  | _ => none

end HeaderHandoverCases

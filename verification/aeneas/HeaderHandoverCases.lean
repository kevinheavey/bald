import OutputHeaderLayout

/-! The parts of `of` that choose something, without the rest of a layout. -/
open Aeneas Aeneas.Std Result bald_output_header_layout
namespace HeaderHandoverCases

instance : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 := Unit
  type18 := Unit
  type19 := Unit
  type20 := Unit
  type21 := Unit
  type22 _ := Unit
  type23 _ := Unit
  type24 := Unit
  type25 := Unit
  type26 := Unit
  type27 _ := Unit
  type28 := Unit
  type29 := Unit
  type30 := Unit
  type31 := Unit
  type32 _ := Unit
  type33 := Unit
  type34 := Unit
  type35 := Unit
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

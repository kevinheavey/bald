import LayoutUnloaded

/-! Two sections that a link does not load, and an empty loaded one, after a file of 0x1003 bytes. -/
open Aeneas Aeneas.Std Result bald_layout_unloaded
namespace FilePlaceCases

def «section» (flags size align offset : Std.U64) (nobits : Bool) : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new Std.U8, flags, sh_type := if nobits then 8#u32 else 1#u32, script_command := none, align
    size, entsize := 0#u64, addr := 0#u64, lma := 0#u64, offset, rank := 0#u16, mbind_node := 0#u16
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def offsets (a b c : bald_layout_merge_types.OutputSection) : Option (List Nat × Nat) :=
  match (place (.from [a,b,c] (by scalar_tac)) (.from [0#u32,1#u32,2#u32] (by scalar_tac)) 4099#u64).match with
  | .ok (.Ok _,s,off) => some (s.val.map fun s => UScalar.val (ty := .U64) s.offset,off.val)
  | _ => none

/-- The padding before a section counts. -/
def FileAlign := offsets («section» 0#u64 6#u64 1#u64 0#u64 false) («section» 0#u64 16#u64 8#u64 0#u64 false)
  («section» 0#u64 3#u64 1#u64 0#u64 false)

/-- A zero-filled thread-local section past the end goes back to its alignment. -/
def FileBack := offsets («section» 0#u64 5#u64 1#u64 0#u64 false) («section» 1027#u64 16#u64 32#u64 8192#u64 true)
  («section» 3#u64 0#u64 8#u64 8192#u64 false)

end FilePlaceCases

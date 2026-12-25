import OutputPlt

/-! Observations of two areas that are just too far apart. -/
open Aeneas Aeneas.Std Result bald_output_plt
namespace StubReachCases

def area (addr size : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new Std.U8, flags := 2#u64, sh_type := 1#u32, script_command := none, align := 16#u64
    size, entsize := 0#u64, addr, lma := addr, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def near (code slots : bald_layout_merge_types.OutputSection) : Option Bool :=
  match (reach.disp32 code slots).match with
  | .ok b => some b
  | _ => none

def StubReachBack := near (area 0x80000000#u64 16#u64) (area 0#u64 8#u64)
def StubReachOn := near (area 0#u64 16#u64) (area 0x7ffffff8#u64 8#u64)

end StubReachCases

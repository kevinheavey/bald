import PePseudoReloc

/-! Observations of a 32-bit field that the MinGW runtime will fix, at bytes 1 to 4 of six. The table lists three sites, whose addresses
are in another order. -/
open Aeneas Aeneas.Std Result bald_pe_pseudo_reloc
namespace PseudoCases

def entry (site : Std.Usize × Std.Usize × Std.Usize) (offset : Std.U64) : Entry := ⟨site,(Array.make 1#usize [120#u8]).to_slice,offset,32#u32⟩

def table : Table :=
  { entries := .from [entry (0#usize,0#usize,2#usize) 8#u64,entry (0#usize,2#usize,0#usize) 0#u64,entry (1#usize,0#usize,1#usize) 4#u64] (by simp; scalar_tac)
    runtime_relocator_known := true, relocator_reference := none, loader := none, record := none }

/-- The answer, the bytes and the base relocations. The sum is 0xffffffff + 0x1000 + 0x140000000. -/
def asked (absolute : Bool) (site : Std.Usize × Std.Usize × Std.Usize) : Option (Option Bool × List Nat × List (Nat × Nat)) :=
  match (Table.apply_narrow_address table (Array.make 6#usize [7#u8,255#u8,255#u8,255#u8,255#u8,9#u8]).to_slice
      { target_absolute := absolute, machine := 0x8664#u16, field := 1#usize, rtype := 2#u16, target_rva := 0x1000#u64, target_section_offset := none,
        target_section_number := none, site_rva := 0x2004#u64, image_base := 0x140000000#u64 } site (alloc.vec.Vec.new _)).match with
  | .ok (r,file,relocations) => some (match r with | .Ok b => some b | .Err _ => none,file.val.map (·.val),relocations.val.map fun (a,b) => (a.val,b.val))
  | _ => none

/-- The last site of the table, and one that it does not have. -/
def PE3 := (asked false (0#usize,0#usize,2#usize),asked false (0#usize,0#usize,8#usize))
def PE3Emit := asked false (1#usize,0#usize,1#usize)
def PseudoAbsolute := asked true (1#usize,0#usize,1#usize)

end PseudoCases

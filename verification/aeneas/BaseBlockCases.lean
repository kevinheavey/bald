import PeWriteReloc

/-! The section for sites on one or two pages. -/
open Aeneas Aeneas.Std Result bald_pe_write_reloc
namespace BaseBlockCases

def section_ (sites : Slice (Std.U64 × Std.U16)) : Option (List Nat) :=
  match (base_blocks sites).match with
  | .ok (.Ok out) => some (out.val.map (·.val))
  | _ => none

/-- Three sites need a padding entry. -/
def BlockPadding := section_
  (Array.make 3#usize [(0x1008#u64,10#u16),(0x1010#u64,10#u16),(0x1018#u64,10#u16)]).to_slice

def BlockPage := section_ (Array.make 2#usize [(0x2008#u64,10#u16),(0x3010#u64,3#u16)]).to_slice

/-- Two sites on two pages, the later one first. -/
def BlockSort : Option (List Nat) :=
  match (build_reloc .alone (Array.make 2#usize [(0x3008#u64,3#u16),(0x2010#u64,10#u16)]).to_slice).match with
  | .ok (.Ok out) => some (out.val.map (·.val))
  | _ => none

end BaseBlockCases

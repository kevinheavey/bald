import PeFastReloc

/-! A call to 0x1020 from 0x1000 with one byte after its field, an address
that the loader moves, and the count of sections in two fields. -/
open Aeneas Aeneas.Std Result bald_pe_fast_reloc
namespace FastCases

def field (l : List Std.U8) (h : l.length ≤ 8 := by decide) : Slice Std.U8 := .from l (by scalar_tac)

def apply (kind : Std.U16) (file : Slice Std.U8) : Option (Bool × List Nat × List (Nat × Nat)) :=
  match (do apply_fast (← loaded_amd64 kind 0x1020#u64 0x140000000#u64) file 0#usize 0x1000#u64 (alloc.vec.Vec.new _)).match with
  | .ok (b,out,relocs) => some (b,out.val.map (·.val),relocs.val.map fun r => (r.1.val,r.2.val))
  | _ => none

def FastTail := apply 5#u16 (field [0#u8,0#u8,0#u8,0#u8])

def FastAddress := apply 1#u16 (field [2#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])

def FastCount : Option (List Nat) :=
  match (finish_absolute_sections (field [255#u8,0#u8,9#u8,7#u8,0#u8]) (.from [3#usize,0#usize] (by scalar_tac)) true).match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

end FastCases

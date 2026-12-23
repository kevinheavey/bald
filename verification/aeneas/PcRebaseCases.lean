import InputPatchRelocs

/-! Move fields of each width in both byte orders, and plan the moves of small x86-64 tables. -/
open Aeneas Aeneas.Std Result bald_input_patch_relocs
namespace PcRebaseCases

def move (w : width.ScalarWidth) (old new : Std.U32) (big : Bool) (bytes : List Std.U8)
    (h : bytes.length ≤ Usize.max := by simp; scalar_tac) : Option (Option (List Nat)) :=
  match (width.RelocTransplant.project_pc ⟨old,new,.Pc w⟩ (Slice.from bytes h) big).match with
  | .ok out => some (out.map fun field => field.val.map (·.val))
  | _ => none

abbrev ones : List Std.U8 := [254#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8]

def PcHalf := [move .B2 7#u32 3#u32 false [1#u8,2#u8],move .B2 7#u32 3#u32 true [1#u8,2#u8]]
def PcWord := [move .B4 7#u32 3#u32 false [1#u8,2#u8,3#u8,4#u8],move .B4 3#u32 7#u32 true [1#u8,2#u8,3#u8,4#u8]]
def PcWide := [move .B8 7#u32 3#u32 false ones,move .B8 7#u32 3#u32 true ones]
/-- The largest two-byte number cannot move up. -/
def PcEdge := [move .B2 1#u32 0#u32 false [255#u8,127#u8],move .B2 0#u32 0#u32 false [255#u8,127#u8]]

/-- A record with a one-byte offset, type, symbol and addend. -/
abbrev row (place kind symbol addend : Std.U8) : List Std.U8 :=
  [place,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,kind,0#u8,0#u8,0#u8,symbol,0#u8,0#u8,0#u8,addend,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]

def bytes : PatchReloc → Nat
  | .Abs .B8 | .Pc .B8 => 8
  | .Abs .B4 | .Pc .B4 => 4
  | _ => 0

/-- The moves with their widths, and the numbers of the changed records, in sections of 16 and 24 bytes. -/
def plan (old new : List Std.U8) (ho : old.length ≤ Usize.max := by simp; scalar_tac) (hn : new.length ≤ Usize.max := by simp; scalar_tac) :
    Option (Option (Option (List (Nat × Nat × Nat) × List Nat))) :=
  match (scalar_plan ⟨.X86_64,1#u32,0#usize,16#u64,24#u64,16#u64,false,true⟩ (Slice.from old ho) (Slice.from new hn) none).match with
  | .ok p => some (p.map (·.map fun p => (p.transplants.val.map (fun t => (t.old_offset.val,t.new_offset.val,bytes t.reloc)),p.route_changes.val.map (·.ordinal.val))))
  | _ => none

def MovedRoom := plan (row 0#u8 2#u8 1#u8 0#u8 ++ row 8#u8 1#u8 2#u8 0#u8) (row 4#u8 2#u8 1#u8 0#u8 ++ row 16#u8 1#u8 2#u8 0#u8)
def MovedRoute := plan (row 8#u8 10#u8 1#u8 0#u8 ++ row 0#u8 2#u8 2#u8 0#u8) (row 8#u8 10#u8 1#u8 0#u8 ++ row 4#u8 4#u8 2#u8 0#u8)
/-- The fields are apart in the old section and overlap in the new one. -/
def MovedOverlap := plan (row 0#u8 2#u8 1#u8 0#u8 ++ row 8#u8 2#u8 2#u8 0#u8) (row 0#u8 2#u8 1#u8 0#u8 ++ row 2#u8 2#u8 2#u8 0#u8)
def MovedType := plan (row 4#u8 24#u8 1#u8 0#u8) (row 8#u8 24#u8 1#u8 0#u8)
def MovedUnknown := plan (row 4#u8 42#u8 1#u8 0#u8) (row 8#u8 42#u8 1#u8 0#u8)

end PcRebaseCases

import PeSectionOffsets

/-! Observations of offsets in output sections. -/
open Aeneas Aeneas.Std Result bald_pe_section_offsets
namespace OffsetCases

def output (size : Std.U64) : bald_pe_write_plan.OutSec :=
  { number := none, «name» := alloc.vec.Vec.new _, chars := 0#u32, align := 16#u64, size, rva := 0#u64, file_off := 0#u64, has_raw := false, initialized_size := none }

def OffsetEnd := match (give_room (output 5#u64) 5#u64 4#u64 ⟨2#u8,0#u8,true,2#u32,8#u64⟩).match with
  | .ok (off,os) => some (off.val,os.size.val)
  | _ => none

/-- A section with the alignment 16 gets a contribution with 32. -/
def OffsetWide := match (give_room (output 5#u64) 5#u64 32#u64 ⟨5#u8,0#u8,true,2#u32,8#u64⟩).match with
  | .ok (_,os) => some os.align.val
  | _ => none

def need (align : Std.U8) (reserved : Std.U64) : Needs := ⟨align,0#u8,true,0#u32,reserved⟩

/-- A piece of the work whose second contribution has the largest alignment. -/
def OffsetPiece := match (lay_out .alone (.from [need 0#u8 3#u64,need 4#u8 1#u64,need 2#u8 2#u64] (by simp; scalar_tac))
    (.from [0#u64,0#u64,0#u64] (by simp; scalar_tac)) (5#u64,false,1#u64)).match with
  | .ok ((last,_,_),offs) => some (last.val,offs.val.map fun (o : Std.U64) => o.val)
  | _ => none

def OffsetWidest := match (lay_out .alone (.from [need 0#u8 3#u64,need 4#u8 1#u64] (by simp; scalar_tac)) (.from [0#u64,0#u64] (by simp; scalar_tac)) (5#u64,false,2#u64)).match with
  | .ok ((_,_,align),_) => some align.val
  | _ => none

def row (out : Std.U32) : bald_pe_write_types.InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64 := (⟨0#u32,0#u32⟩,out,0#u64)

/-- One contribution each for two sections, the second of which has something already. -/
def OffsetSection := match (offsets_by_output .alone (.from [row 0#u32,row 1#u32] (by simp; scalar_tac)) (.from [need 0#u8 3#u64,need 0#u8 2#u64] (by simp; scalar_tac))
    (.from [output 0#u64,output 8#u64] (by simp; scalar_tac))).match with
  | .ok (offs,oss) => some (offs.val.map fun (o : Std.U64) => o.val,oss.val.map fun (o : bald_pe_write_plan.OutSec) => o.size.val)
  | _ => none

/-- Every contribution may start where its section ends. -/
def atEnd : core.ops.function.FnMut Unit (Std.Usize × bald_pe_write_types.OutputSectionId × Std.U64) Std.U64 :=
  ⟨⟨fun _ x => ok x.2.2⟩,fun _ x => ok (x.2.2,())⟩

/-- Two sections in turn. The second contribution begins an import table, whose words have four bytes. -/
def OffsetTurn := match (offsets_in_turn atEnd (.from [row 1#u32,row 0#u32,row 1#u32] (by simp; scalar_tac))
    (.from [need 0#u8 3#u64,⟨3#u8,1#u8,true,0#u32,2#u64⟩,need 0#u8 2#u64] (by simp; scalar_tac)) (.from [output 1#u64,output 8#u64] (by simp; scalar_tac)) 4#u64 ()).match with
  | .ok (offs,oss) => some (offs.val.map fun (o : Std.U64) => o.val,oss.val.map fun (o : bald_pe_write_plan.OutSec) => o.size.val)
  | _ => none

end OffsetCases

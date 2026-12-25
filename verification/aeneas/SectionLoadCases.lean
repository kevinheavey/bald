import LayoutSegments

/-! A few sections in one or two LOADs. -/
open Aeneas Aeneas.Std Result bald_layout_segments
namespace SectionLoadCases

/-- Sections at 0x1000, 0x1010 and so on, 16 bytes each. -/
def «section» (flags : Std.U64) (nobits : Bool) (addr : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := Slice.new Std.U8, flags, sh_type := if nobits then 8#u32 else 1#u32, script_command := none, align := 8#u64
    size := 16#u64, entsize := 0#u64, addr, lma := addr, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16
    inputs := 0#u8, script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

def rodata := «section» 2#u64 false 4096#u64
def text := «section» 6#u64 false 4112#u64
def data := «section» 3#u64 false 4096#u64
def code := «section» 7#u64 false 4112#u64
def bss := «section» 3#u64 true 4112#u64
def tbss := «section» 1027#u64 true 4112#u64
def late := «section» 3#u64 false 4128#u64

def order (ids : List Std.U32) : Slice bald_layout_merge_types.OutputSectionId := .from (ids.take 4) (by scalar_tac)
def outputs (ss : List bald_layout_merge_types.OutputSection) : Slice bald_layout_merge_types.OutputSection :=
  .from (ss.take 4) (by scalar_tac)

def load (first last : Std.Usize) (flags : Std.U32) (offset filesz : Std.U64) : bald_layout_placement.Segment :=
  { flags, first, last, vaddr := 0#u64, paddr := 0#u64, offset, filesz, memsz := 0#u64, align := 0#u64 }
def loads (ss : List bald_layout_placement.Segment) : Slice bald_layout_placement.Segment := .from (ss.take 4) (by scalar_tac)

def value {α : Type} (r : Result α) : Option α := match r.match with
  | .ok x => some x
  | _ => none

/-- First and last position and the permissions of each LOAD. -/
def groups (ss : List bald_layout_merge_types.OutputSection) (ids : List Std.U32) (rosegment : Bool) : Option (List (Nat × Nat × Nat)) :=
  (value (default_segments (outputs ss) (order ids)
    { lld := false, scriptless := true, rosegment, xosegment := false, inserted := false })).map
    fun v => v.val.map fun s => (s.first.val,s.last.val,s.flags.val)

/-- File contents after `.bss` start another LOAD. -/
def LoadZeroTail := groups [data,bss,late] [0#u32,1#u32,2#u32] true
/-- Without a script, writable sections share a LOAD even if one holds code. -/
def LoadWritable := groups [data,code] [0#u32,1#u32] true
/-- Separate code. -/
def LoadSeparate := groups [rodata,text] [0#u32,1#u32] true
/-- Code first, then read-only data that joins it. -/
def LoadUnion := groups [rodata,text] [1#u32,0#u32] false

/-- An empty first LOAD without headers, then one with data. -/
def LoadHeaders : Option Nat :=
  (value (mapped_load_count (loads [load 0#usize 0#usize 4#u32 0#u64 0#u64,load 1#usize 1#usize 6#u32 0#u64 16#u64])
    (outputs [tbss,data]) (order [0#u32,1#u32]) false)).map (·.val)
/-- `.tbss` alone maps nothing. -/
def LoadThread : Option Nat :=
  (value (mapped_load_count (loads [load 0#usize 0#usize 6#u32 0#u64 0#u64]) (outputs [tbss]) (order [0#u32]) false)).map (·.val)
/-- The last LOAD goes, and with it the end of the file. -/
def LoadEnd : Option (Nat × Nat) :=
  (value (omit_empty_loads ⟨loads [load 1#usize 1#usize 6#u32 64#u64 16#u64,load 0#usize 0#usize 6#u32 4096#u64 0#u64]⟩
    (outputs [tbss,data]) (order [0#u32,1#u32]) 4096#u64 64#u64)).map fun r => (r.1.val.length,r.2.val)

/-- The second of three sections has no header. -/
def HeaderNumber : Option (List Nat) := (value (own_indices 3#usize (order [2#u32,0#u32]))).map fun v => v.val.map (·.val)
/-- Two sections that touch. -/
def OverlapTouch : Option (Option Nat) :=
  (value (next_overlap (outputs [data,bss]) (order [0#u32,1#u32]) 1#usize)).map (·.map (·.val))
/-- A LOAD at the start of the file that is too short for the headers. -/
def ExecuteOnly : Option (List Nat) :=
  (value (execute_only (loads [load 0#usize 0#usize 5#u32 0#u64 32#u64,load 0#usize 0#usize 5#u32 0#u64 64#u64]) 64#u64)).map
    fun v => v.val.map (·.flags.val)

/-- The permissions of a LOAD whose code is empty. -/
def LoadEmptyCode : Option (List Nat) :=
  (value (bald_layout_user_placement.withhold_execution (loads [load 0#usize 0#usize 5#u32 0#u64 0#u64]) (outputs [{ text with size := 0#u64 }],order [0#u32]) (false,false,.Normal))).map
    fun v => v.val.map (·.flags.val)

end SectionLoadCases

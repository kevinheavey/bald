import Sframe

/-! Small tables for stack traces: what Bald reads in them, and what it writes. -/
open Aeneas Aeneas.Std Result bald_sframe
namespace TraceTableCases
set_option linter.unusedVariables false

instance : Foreign Unit := by constructor <;> exact Unit

instance : Calls Unit := by
  constructor
  all_goals intros; exact fail .panic

/-- An empty value of a field that no case reads. -/
macro "nothing" : tactic => `(tactic| first
  | exact false
  | exact Slice.new _
  | exact alloc.vec.Vec.new _
  | exact none
  | exact 0#u16
  | exact 0#u32
  | exact 0#usize
  | exact 0#u64
  | exact ()
  | exact ⟨[]⟩
  | exact toStr ""
  | exact default)

def object : bald_input_types.ObjectFile := by
  constructor
  all_goals nothing

def owner : bald_input_types.InputSectionId := ⟨0#u32,0#u32⟩

def bytes (l : List Std.U8) (h : l.length ≤ 4294967295 := by decide) : Slice Std.U8 := .from l (Nat.le_trans h (by scalar_tac))

/-- A header with these flags, and with this many rows and bytes of steps. -/
def head (flags rows steps : Std.U8) : List Std.U8 :=
  [226#u8,222#u8,2#u8,flags,3#u8,0#u8,248#u8,0#u8,rows,0#u8,0#u8,0#u8,rows,0#u8,0#u8,0#u8,steps,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] ++
    [if rows = 0#u8 then 0#u8 else 20#u8,0#u8,0#u8,0#u8]

/-- A table with one row, which has one step of three bytes. -/
def small (steps : Std.U8) : List Std.U8 :=
  head 1#u8 1#u8 steps ++ [0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,3#u8,8#u8]

def reader (l : List Std.U8) (h : l.length ≤ 4294967295 := by decide) : Reader := ⟨bytes l h,false⟩

def row : Fde := ⟨owner,28#usize,48#usize,3#usize,1#u32,0#u32,0#i64⟩

/-- The bytes of the distance in each kind of step. -/
def TraceWidth : List (Option Nat) := [0#u8,1#u8,2#u8,3#u8].map fun k => match (address_size k).match with
  | .ok w => w.map (·.val)
  | _ => none

/-- A table whose step ends a byte behind it. -/
def TraceEnd : Option (Nat × Nat) := match (table 20#usize (reader (small 2#u8)) 0#usize).match with
  | .ok (.Ok (t,e)) => some (t.fdes.val.length,e.val)
  | _ => none

/-- Something four bytes behind a table. -/
def TraceGap : Option (Option Nat) := match (next_table (bytes [0#u8,0#u8,0#u8,0#u8,1#u8]) 0#usize).match with
  | .ok (.Ok o) => some (o.map (·.val))
  | _ => none

/-- A row whose relocation is two bytes too far. -/
def TraceSite : Option Nat :=
  match (keep object owner (.new _) 2#u32 (.Full ⟨.from [⟨30#u64,0#u64,0#i64⟩] (by scalar_tac),0⟩) (.from [row] (by scalar_tac)) (.new _)).match with
  | .ok (.Ok _,_,kept) => some kept.val.length
  | _ => none

/-- Two tables, and only the functions of the first keep a frame pointer. -/
def TracePointers : Option Bool :=
  match (tables 20#usize object owner (.new _) (reader (head 3#u8 0#u8 0#u8 ++ [0#u8,0#u8,0#u8,0#u8] ++ head 1#u8 0#u8 0#u8)) 2#u32 (.Full ⟨.new _,0⟩)).match with
  | .ok (.Ok input) => some input.frame_pointer
  | _ => none

/-- The function at 0x2000 in a table of version 3 at 0x1000. -/
def TraceFrom : List Nat := match (write_start 16#usize (bytes (List.replicate 44 0#u8)) 28#usize 8192#u64 4096#u64 false).match with
  | .ok (.Ok _,t) => ((t.val.drop 28).take 2).map (·.val)
  | _ => []

/-- The steps of a copied row. -/
def TraceStepsFrom : List Nat := match (write_input 20#usize (bytes (List.replicate 51 0#u8)) 28#usize (48#usize,0#u32) row (bytes (small 3#u8)) false).match with
  | .ok (_,t) => (t.val.drop 48).map (·.val)
  | _ => []

/-- Code with two steps of three bytes. -/
def own : Synthetic := ⟨⟨0#u32⟩,0#u64,16#u32,0#u8,0#u8,bytes [0#u8,3#u8,16#u8,6#u8,3#u8,24#u8]⟩

/-- How many steps its row has. -/
def TraceOwnCount : List Nat := match (write_synthetic 20#usize (bytes (List.replicate 54 0#u8)) 28#usize (48#usize,0#u32) own false).match with
  | .ok (_,t) => ((t.val.drop 40).take 1).map (·.val)
  | _ => []

/-- A joined table with only this row. -/
def joined : List Nat :=
  match (write_sorted 20#usize (bytes (List.replicate 54 0#u8)) ⟨.V2,.new _,.from [own] (by scalar_tac),Array.make 3#usize [3#u8,0#u8,248#u8],true,6#u64,false⟩ 4096#u64 (.new _)
    (.from [(12288#u64,0#usize)] (by scalar_tac))).match with
  | .ok (.Ok _,t) => t.val.map (·.val)
  | _ => []

/-- Where the first steps are, the bytes of all steps, and the flags. -/
def TraceOffset := (joined.drop 36).take 1
def TraceTotal := (joined.drop 16).take 1
def TraceSorted := (joined.drop 3).take 1

/-- Where a function four bytes behind its symbol starts. -/
def TraceStart : Option (List Nat) :=
  match (starts ⟨.V2,.from [{row with sym := 0#u32, addend := 4#i64}] (by scalar_tac),.new _,Array.make 3#usize [3#u8,0#u8,248#u8],true,3#u64,false⟩ (.new _)
    (.from [.from [(4096#u64 : bald_input_types.SymbolValue)] (by scalar_tac)] (by scalar_tac)) (.from [bytes [0#u8]] (by scalar_tac))).match with
  | .ok (.Ok l) => some (l.val.map (·.1.val))
  | _ => none

/-- How many rows two inputs with one row each have together. -/
def TraceBoth : Option Nat :=
  let one : Input := ⟨.V2,Array.make 3#usize [3#u8,0#u8,248#u8],true,false,.from [row] (by scalar_tac)⟩
  match (join (.new _) (.from [owner,owner] (by scalar_tac)) (.from [.Ok one,.Ok one] (by scalar_tac))).match with
  | .ok (.Ok p) => some p.fdes.val.length
  | _ => none

/-- The bytes that Bald counts, and those of the last row, once it has added rows for the lazy half of a PLT of 32 bytes. -/
def added : Option (Nat × List Nat) :=
  match (Plan.add_x86_64_ibt_lazy ⟨.V2,.new _,.new _,Array.make 3#usize [3#u8,0#u8,248#u8],true,0#u64,false⟩ ⟨0#u32⟩ 32#u64).match with
  | .ok p => some (p.fre_bytes.val,(p.synthetic.val.drop 1).flatMap fun f => f.fres.val.map (·.val))
  | _ => none
def TraceAdded := added.map (·.1)
def TraceLastStep := added.map (·.2)

/-- The size of a table with one row of an object and one for Bald's own code. -/
def TraceSize : Option Nat := match (Plan.size ⟨.V2,.from [row] (by scalar_tac),.from [own] (by scalar_tac),Array.make 3#usize [3#u8,0#u8,248#u8],true,9#u64,false⟩).match with
  | .ok n => some n.val
  | _ => none

end TraceTableCases

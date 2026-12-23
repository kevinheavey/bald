import ElfReplaceUnwind

/-! A table of three rows. Its functions are at 4, 8 and 12 from the table, and their records at 100, 101 and 102. -/
open Aeneas Aeneas.Std Result bald_elf_replace_unwind
namespace FdeTableCases

private def row (a b : Std.U8) : Array Std.U8 8#usize := Array.make 8#usize [a,0#u8,0#u8,0#u8,b,0#u8,0#u8,0#u8]
private def table : Slice (Array Std.U8 8#usize) := .from [row 4#u8 100#u8,row 8#u8 101#u8,row 12#u8 102#u8] (by simp; scalar_tac)

private def merged (gone : List Std.Usize) (small : gone.length ≤ Std.Usize.max) (added : Slice (Std.U64 × Std.U64)) : Option (List Nat) :=
  match (merge_table (.from [] (by simp)) ⟨table,.from gone small⟩ added 1000#u64 (alloc.vec.Vec.new _)).match with
  | .ok (some _,out) => some (out.val.map (·.val))
  | _ => none

/-- The low bytes of the count, then of each function and each record. -/
private def low (l : List Nat) : List Nat := (List.range (l.length / 4)).map fun i => l[4*i]?.getD 0

/-- Without the second row, and with a new one between the others. -/
def RowsMerged := (merged [1#usize] (by simp; scalar_tac) (.from [(1009#u64,1050#u64)] (by simp; scalar_tac))).map low
/-- With a new record for the first function, which belongs before the old one. -/
def RowsTied := (merged [] (by simp) (.from [(1004#u64,1050#u64)] (by simp; scalar_tac))).map low

def RowsRetired : Option (Nat × Nat) :=
  match (retired_rows table 1000#u64 1004#u64 8#u64).match with
  | .ok r => some (r.start.val,r.end.val)
  | _ => none

def RowsOnce : Option (List Nat) :=
  match (Remaining.after_retirement table (.from [2#usize,0#usize,2#usize] (by simp; scalar_tac))).match with
  | .ok (r,_) => some (r.gone.val.map (·.val))
  | _ => none

end FdeTableCases

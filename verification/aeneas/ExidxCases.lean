import ArmExidx

/-! Small `.ARM.exidx` tables. -/
open Aeneas Aeneas.Std Result bald_arm_exidx
namespace ExidxCases

abbrev Entry := Std.U64 × Std.U32 × Option Std.U64 × Bool

/-- An unwind description, two CANTUNWINDs and the end of the code. -/
def merged : List Entry :=
  [(0x1000#u64,0x80a8b0b0#u32,none,true),(0x100c#u64,1#u32,none,true),(0x1010#u64,1#u32,none,true),(0x1014#u64,1#u32,none,false)]

def rows (entries : List Entry) (slots : Std.Usize) (merge : Bool) (sentinel : Option Std.U64) (h : entries.length ≤ Std.Usize.max := by scalar_tac) :
    Option (List (Nat × Nat)) :=
  match (rows.choose (.from entries h) slots merge sentinel).match with
  | .ok (.Ok out,_) => some (out.val.map fun (f,w,_) => (f.val,w.val))
  | _ => none

/-- LLD's last row is the end of the code, even after a CANTUNWIND. -/
def X97 := rows merged 3#usize true (some 0x1014#u64) (by simp [merged]; scalar_tac)

/-- Equal inline descriptions are separate rows without merging. -/
def ExidxMerge := rows [(0x1000#u64,0x80a8b0b0#u32,none,true),(0x1010#u64,0x80a8b0b0#u32,none,true),(0x1020#u64,1#u32,none,false)] 2#usize false none

/-- A spare slot takes the first dropped boundary. -/
def ExidxSpare := rows merged 3#usize true none (by simp [merged]; scalar_tac)

/-- Slots before the first unwind program repeat it. -/
def ExidxLeading := rows [(0x1000#u64,1#u32,none,false),(0x1010#u64,0x80a8b0b0#u32,none,true),(0x1020#u64,1#u32,none,false)] 3#usize true none

/-- Fill one part of a table with a row for the code at 0x1000. -/
def written (big : Bool) : Option (List Nat) :=
  match (do
    let slots ← rows.slots (.from [(4#u64,8#u64)] (by scalar_tac))
    rows.fill (.from (List.replicate 16 0xaa#u8) (by scalar_tac)) 0x2000#u64 slots.slice
      (.from [(0x1000#u64,2#u32,some 0x3000#u64)] (by scalar_tac)) big).match with
  | .ok (.Ok _,out) => some (out.val.map (·.val))
  | _ => none

def ExidxSecond := written false
def ExidxOrder := written true

end ExidxCases

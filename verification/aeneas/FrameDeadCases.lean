import EhFrameLive

/-! Observations of a CIE at 0 and an FDE of dropped code at 8. -/
open Aeneas Aeneas.Std Result bald_eh_frame_live
namespace FrameDeadCases

/-- A record is its start, its end and whether it is a CIE. -/
instance : Foreign Unit := by
  constructor
  case type0 => exact Std.Usize × Std.Usize × Bool
  all_goals exact Unit

instance : Calls Unit := by
  constructor
  case function0 => exact fun r => ok r.1
  case function1 => exact fun r => ok r.2.1
  case function3 => exact fun r => ok r.2.2
  all_goals intros; exact fail .panic

abbrev Range := core.ops.range.Range Std.U64

def show_ (r : Result (alloc.vec.Vec Range)) : List (Nat × Nat) :=
  match r.match with
  | .ok v => v.val.map fun x => (x.start.val,x.end.val)
  | _ => []

def cie : bald_eh_frame_live.bald_eh_frame_read.Record (σ := Unit) := (0#usize,8#usize,true)
def fde : bald_eh_frame_live.bald_eh_frame_read.Record (σ := Unit) := (8#usize,24#usize,false)

/-- Nothing uses the CIE any more. -/
def FrameDeadCie := show_ (with_unused_cies (σ := Unit) (.from [cie,fde] (by scalar_tac)) ⟨[]⟩ (.from [⟨8#u64,24#u64⟩] (by scalar_tac)))

/-- The relocation at 16 of one at 8 and one at 16. -/
def FrameDeadCode : Option Nat :=
  match («at» (.Full (.from [⟨8#u64,2#u64,0#i64⟩,⟨16#u64,2#u64,0#i64⟩] (by scalar_tac))) 16#u64).match with
  | .ok (some y) => some y.r_offset.val
  | _ => none

def whole (dead : List Range) (h : dead.length ≤ 128 := by decide) : Option Bool :=
  match (all_records_dead (.from (List.replicate 24 1#u8) (by scalar_tac)) (.from dead (by scalar_tac))).match with
  | .ok b => some b
  | _ => none

def FrameDeadGap := whole [⟨8#u64,24#u64⟩]

end FrameDeadCases

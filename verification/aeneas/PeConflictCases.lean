import ArgsPeConflicts

/-! The kind of report for a size error beside each conflict. -/
open Aeneas Aeneas.Std Result bald_args_pe_conflicts
namespace PeConflictCases

/-- Errors are numbers here. -/
local instance : Foreign Unit := ⟨Nat⟩

/-- Whether the relocation conflict comes first, and the size error or the length of the text. -/
def report (conflict : Conflict) (stack heap : Option Nat) (limit : Std.Usize) (mingw : Bool) : Option (Bool × Nat × Bool) :=
  let detail : Detail → Nat × Bool := fun | .Text t => ((Slice.val t).length,false) | .Size e => ((e : Nat),true)
  match (Conflict.report conflict ⟨stack,heap⟩ limit mingw).match with
  | .ok (.Single d,_) => some (false,detail d)
  | .ok (.RelocationThen d,_) => some (true,detail d)
  | _ => none

def ConflictLimit := (report .Relocation (some 1) (some 2) 1#usize false,report .Relocation none (some 2) 2#usize false)
def ConflictHint := (report .Relocation (some 1) none 1#usize true,report .Relocation (some 1) none 1#usize false)

end PeConflictCases

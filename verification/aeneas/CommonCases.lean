import PeIncrCommon

/-! Observations of COMMON storage. The output is at 0x1000 with a reserve from 16 to 4096. -/
open Aeneas Aeneas.Std Result bald_pe_incr_common
namespace CommonCases

def output (cursor : Std.U64) : bald_pe_incr_model.OutputState :=
  ⟨alloc.vec.Vec.new _,0#u32,4096#u64,0#u64,4096#u64,0#u64,(16#u64,4096#u64),cursor⟩

/-- The address, offset and capacity of the answer and the new cursor, or only the cursor. -/
def asked (cursor : Std.U64) (prior : Option Arena) (size align : Std.U64) : Option (Option (Nat × Nat × Nat) × Nat) :=
  match (allocate 1#u32 (output cursor) prior size align).match with
  | .ok (.Ok a,o) => some (some (a.rva.val,a.arena.offset.val,a.arena.capacity.val),o.cursor.val)
  | .ok (.Err _,o) => some (none,o.cursor.val)
  | _ => none

/-- An owned arena at 0x1008 is too weakly aligned for the new symbol. -/
def CommonAlign := asked 16#u64 (some ⟨1#u32,8#u64,8#u64,8#u64⟩) 8#u64 16#u64
/-- The cursor is not aligned. -/
def CommonStart := asked 17#u64 none 8#u64 16#u64
/-- An arena past the cursor is not owned yet. -/
def CommonClaimed := asked 16#u64 (some ⟨1#u32,16#u64,8#u64,8#u64⟩) 8#u64 8#u64
/-- Eight bytes are left at the end, and nine are needed. -/
def CommonEnd := asked 4088#u64 none 9#u64 1#u64

end CommonCases

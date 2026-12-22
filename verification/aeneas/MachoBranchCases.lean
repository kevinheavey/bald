import MachoArm

/-! Branches that change instruction set, and a veneer. -/
open Aeneas Aeneas.Std Result bald_macho_arm
namespace MachoBranchCases

def value {α} (r : Result (Option α)) (f : α → Nat) : Option (Option Nat) :=
  match r.match with
  | .ok x => some (x.map f)
  | _ => none

def signed (r : Result Std.I64) : Option Int :=
  match r.match with
  | .ok x => some x.val
  | _ => none

/-- A Thumb tail jump to ARM code. -/
def ArmTail := value (branch_opcode 0x9000f000#u32 true false) (·.val)
/-- An ARM BLX whose offset has the half-word bit. -/
def ArmHalf := value (arm_set_branch_disp 0xfa000000#u32 false true 2#i128) (·.val)
def ArmHalfRead := signed (arm_branch_disp 0xfb000000#u32 false)
def ArmRound := signed (branch_pc 6#i64 true false)
def ArmImport : Option (Option Nat × Bool) :=
  match (import_entry (T0 := Unit) ⟨fun _ _ => ok (some 64#u64)⟩ 0x9000f000#u32 true 32#u64 ()).match with
  | .ok (entry,thumb) => some (entry.map (·.val),thumb)
  | _ => none
def ArmVeneer := value (thumb_tail_entry 0#u64 32#u64) fun b => b.val[4]!.val

end MachoBranchCases

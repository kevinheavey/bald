import MachoEhPrune

/-! One atom from 1 to 3 with ordinal 7, and the edges of the ordinal field. -/
open Aeneas Aeneas.Std Result bald_macho_eh_prune
namespace FramePairCases

def atoms : Slice (Std.U64 × Std.U64 × implicit.Ordinal) := .from [(1#u64,3#u64,7#u32)] (by simp; scalar_tac)

def holds (target : Std.U64) : Option Nat :=
  match (implicit.containing atoms target).match with
  | .ok o => o.map fun (n : Std.U32) => n.val
  | _ => none

def FrameStart := holds 1#u64
def FrameEnd := holds 3#u64

/-- One section too many. -/
def FrameCount : Bool :=
  match (implicit.check_ordinals 16777216#usize).match with
  | .ok (.Ok _) => true
  | _ => false

/-- The first index without an ordinal. -/
def FrameIndex : Option Nat :=
  match (implicit.Ordinal.section 16777215#usize).match with
  | .ok o => o.map fun (n : Std.U32) => n.val
  | _ => none

def FrameFlags : List Nat :=
  match (implicit.Field.pair .Signed64 4#i32 5#u32 1#u32 2#u32).match with
  | .ok p => p.val.map fun (r : bald_macho_eh_prune.bald_macho_types.RelocationInfo) => r.r_info.val
  | _ => []

def FrameWidth : Bool :=
  match (implicit.Field.decode 12#u8).match with
  | .ok o => o.isSome
  | _ => false

def FrameKind : Nat :=
  match (implicit.subtractor 16777223#i32).match with
  | .ok k => k.val
  | _ => 0

end FramePairCases

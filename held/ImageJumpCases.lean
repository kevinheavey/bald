import PeWriteImage

/-! The jump of an i386 image at 0x400000, at address 0x1000, through the slot at 0x3008. -/
open Aeneas Aeneas.Std Result bald_pe_write_image
namespace ImageJumpCases

-- Names are numbers here. The other types are not used.
instance : Foreign Unit := by constructor <;> intros <;> exact Nat
instance : Calls Unit := by constructor <;> first | exact fun (a b : Nat) => ok (a == b) | (intros; exact fail .panic)

def over {T : Type} : core.iter.traits.iterator.Iterator (List T) T where
  next l := ok (l.head?,l.tail)

def file : Slice Std.U8 := .from (List.replicate 8 0xcc#u8) (by simp; scalar_tac)

/-- The bytes and the base relocations. -/
def written : Option (List Nat × List (Nat × Nat)) :=
  match (jumps.write_all over file (.I386 0x400000#u64) [.Ok (⟨1#usize,7#usize⟩,0x1000#u64,0x3008#u64)]).match with
  | .ok (.Ok moves,out) => some (out.val.map (·.val),moves.val.map fun e => (e.1.val,e.2.val))
  | _ => none

def JumpMoved := written
def JumpSlot := written

end ImageJumpCases

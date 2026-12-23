import MachoUnwind

/-! Observations of padded sections for the mutation checks. -/
open Aeneas Aeneas.Std Result bald_macho_unwind
namespace UnwindPadCases

/-- Byte `i` of a section with a record of 9 bytes, then `n` zeros before
the next part. -/
def after (n : Nat) (small : n < 100) (i : Nat) : Option Nat :=
  let l := [5#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,9#u8] ++ List.replicate n 0#u8
  match (pad_contribution_gaps (.from l (by simp [l]; scalar_tac))
    (.from [0#usize,⟨BitVec.ofNat _ (9+n)⟩] (by simp; scalar_tac))).match with
  | .ok r => r.val[i]?.map (·.val)
  | _ => none

/-- The CIE's version. -/
def PadVersion := after 13 (by decide) 17
/-- The length of the grown record. -/
def PadGrow := after 3 (by decide) 0
/-- The length of the CIE. -/
def PadLength := after 14 (by decide) 9
/-- The length of the grown record, if only a terminator is between it and
the next part. -/
def PadCarry : Option Nat :=
  let l := [5#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,9#u8,0#u8,0#u8,0#u8,0#u8]
  match (pad_contribution_gaps (.from l (by simp [l]; scalar_tac))
    (.from [0#usize,9#usize,13#usize] (by simp; scalar_tac))).match with
  | .ok r => r.val[0]?.map (·.val)
  | _ => none

end UnwindPadCases

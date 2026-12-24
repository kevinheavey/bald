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

/-- A relative pointer of eight zero bytes at offset 1 of a section at 5. -/
def MAC6 : Option Nat :=
  match (read_encoded (.from (List.replicate 9 0#u8) (by simp; scalar_tac)) 1#usize 16#u8 5#u64).match with
  | .ok v => v.map (·.val)
  | _ => none

def FrameSize : Option Nat := match (encoded_size 11#u8).match with
  | .ok v => v.map (·.val)
  | _ => none

def nowhere : core.ops.function.FnOnce Unit Unit (Option (Std.U64 × Std.U64)) := ⟨fun _ _ => ok none⟩

/-- Whether a symbol in a section that was dropped has an offset. -/
def X151 : Option Bool :=
  match (symbol_offset nowhere ⟨0#u32,14#u8,1#u8,0#u16,0#u64⟩ (.from (List.replicate 8 0#u8) (by simp; scalar_tac)) 0#usize 0#u64 ()).match with
  | .ok v => some v.isSome
  | _ => none

end UnwindPadCases

import DebugCompress

/-! Observations on small records and on two short checksums. -/
open Aeneas Aeneas.Std Result bald_debug_compress
namespace RunRestoreCases

def bytes (l : List Nat) (h : l.length ≤ 40 := by decide) : Slice Std.U8 :=
  .from (l.map fun n => ⟨BitVec.ofNat 8 n⟩) (by have := Std.Usize.max_def; simp; scalar_tac)

/-- Unpack from the source 1, 2, 3, 4, with at least `least` bytes of output. -/
def unpack (l : List Nat) (least : Std.Usize) (h : l.length ≤ 40 := by decide) : Option (List Nat) :=
  match (store.unpack (bytes [1,2,3,4]) (bytes l h) least).match with
  | .ok (some v) => some (v.val.map (·.val))
  | _ => none

/-- Bytes 1..3 of the source, then the literal 9. -/
def mixed : Option (List Nat) := unpack [1, 3,0,0,0, 1, 1,0,0,0, 2,0,0,0, 0, 1,0,0,0, 9] 1#usize

def FrameStart := mixed
def FrameKind := mixed

/-- The runs hold one byte less than the header says. -/
def FrameLength : Option (List Nat) := unpack [1, 2,0,0,0, 0, 1,0,0,0, 9] 1#usize

def FrameMinimum : Option (List Nat) := unpack [1, 1,0,0,0, 0, 1,0,0,0, 9] 2#usize

def FrameVersion : Option (List Nat) := unpack [2, 1,0,0,0, 0, 1,0,0,0, 9] 1#usize

/-- The checksum of the byte 1 followed by the byte 2. -/
def joined : Option Nat :=
  match (adler32_combine 131074#u32 196611#u32 1#usize).match with
  | .ok v => some v.val
  | _ => none

def AdlerLow := joined
def AdlerHigh := joined

end RunRestoreCases

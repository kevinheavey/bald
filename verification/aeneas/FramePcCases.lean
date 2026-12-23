import EhFramePcBegin

/-! Observations of the decoder of an FDE's address and range. -/
open Aeneas Aeneas.Std Result bald_eh_frame_pc_begin
namespace FramePcCases

def octets (l : List Std.U8) (h : l.length ≤ 30 := by decide) : Slice Std.U8 :=
  .from l (by have := Std.Usize.max_def; scalar_tac)

def found (r : Result (core.result.Result (Std.U64 × Bool) Unit)) : Option (Nat × Bool) := match r.match with
  | .ok (.Ok (pc,empty)) => some (pc.val,empty)
  | _ => none

def extent (r : Result (Option Std.U64)) : Option Nat := match r.match with
  | .ok (some n) => some n.val
  | _ => none

/-- Sixteen bytes back, for seven bytes of code. -/
def near := octets [0xf0#u8,0xff#u8,0xff#u8,0xff#u8,7#u8,0#u8,0#u8,0#u8]

/-- A record whose header of eight bytes comes before the same fields. -/
def whole := octets [20#u8,0#u8,0#u8,0#u8,28#u8,0#u8,0#u8,0#u8,0xf0#u8,0xff#u8,0xff#u8,0xff#u8,7#u8,0#u8,0#u8,0#u8]

def FramePcSign := found (decode_pc_begin_in near 0x1b#u8 0x401020#u64 8#usize false)
def FramePcBase := found (decode_pc_begin_in near 0x1b#u8 0x401020#u64 8#usize false)
def FramePcEmpty := found (decode_pc_begin_in near 0x1b#u8 0x401020#u64 8#usize false)
def FramePcRange := extent (range_extent whole 0#usize 0x1b#u8 false false)

end FramePcCases

import EhFrameRuns

/-! Observations of the order check, of one run and of the loop that writes it. -/
open Aeneas Aeneas.Std Result bald_eh_frame_runs
namespace FrameRunsCases

/-- Records from a list. -/
def listed : Records (List (Std.U64 × Std.U64)) where
  count ps := ok (if ps.length = 3 then 3#usize else 2#usize)
  span ps i := match ps[i.val]? with
    | some p => ok p
    | none => fail .panic

def fits (ps : List (Std.U64 × Std.U64)) (size : Std.U64) : Option Bool :=
  match (in_order listed ps size).match with
  | .ok b => some b
  | _ => none

def part (first limit : Std.Usize) : Option (Nat × Nat × Nat) :=
  match (run listed [(0#u64,24#u64),(24#u64,8#u64),(40#u64,8#u64)] first limit).match with
  | .ok r => some (r.last.val,r.start.val,r.end.val)
  | _ => none

def FrameRunOverlap := fits [(0#u64,24#u64),(23#u64,8#u64)] 64#u64
def FrameRunOverrun := fits [(0#u64,24#u64),(24#u64,8#u64)] 31#u64
def FrameRunEnd := part 0#usize 2#usize
def FrameRunStart := part 1#usize 2#usize

/-- Fills a record with its number and one. -/
def numbers : Render Unit Unit where
  render _ i s := ok (.Ok (),(),.from (List.replicate s.val.length (if i.val = 0 then 1#u8 else 2#u8)) (by have := s.property; simp))
  clear s := ok (.from (List.replicate s.val.length 0#u8) (by have := s.property; simp))

def dirty : Slice Std.U8 := .from (List.replicate 8 9#u8) (by have := Std.Usize.max_def; simp; scalar_tac)

/-- The run from offset 10, of records at 11 and 15 with two bytes each. -/
def wrote (clear : Bool) : List Nat :=
  match (fill clear listed numbers [(11#u64,2#u64),(15#u64,2#u64)] () 0#usize 2#usize 10#usize dirty).match with
  | .ok (.Ok _,_,out) => out.val.map (·.val)
  | _ => []

def FrameFillKeeps := wrote true
def FrameFillPlace := wrote false
def FrameFillTail := wrote true

end FrameRunsCases

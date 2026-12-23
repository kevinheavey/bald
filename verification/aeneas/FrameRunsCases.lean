import EhFrameRuns

/-! Observations of the order check and of one run. -/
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

end FrameRunsCases

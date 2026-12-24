import EhFrameRuns

/-! Observations of the order check, of one run, of the loop that writes it of the relocations in a record
and of the CIEs of FDEs. -/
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

/-- Offsets of relocations from a list. -/
def rows : relocs.Offsets (List Std.U64) where
  count xs := ok (if xs.length = 3 then 3#usize else 2#usize)
  offset xs i := match xs[i.val]? with
    | some x => ok x
    | none => fail .panic

def taken (xs : List Std.U64) : Option Nat :=
  match (relocs.inside rows xs 0#usize 8#usize 24#usize).match with
  | .ok n => some n.val
  | _ => none

def remain (xs : List Std.U64) : Option Bool :=
  match (relocs.ordered_after rows xs 0#usize 8#usize).match with
  | .ok b => some b
  | _ => none

def FrameRelocStart := taken [8#u64,16#u64,24#u64]
def FrameRelocEnd := taken [8#u64,16#u64,24#u64]
def FrameRelocLeft := remain [4#u64,16#u64]
def FrameRelocOrder := remain [16#u64,8#u64]

/-- The rows of the second of two records. -/
def second (a b c d : Std.U64) : Option (Nat × Nat) :=
  match (do
    let (_,k) ← relocs.Cursor.take rows ⟨0#usize,none⟩ [8#u64,32#u64,40#u64] a b
    relocs.Cursor.take rows k [8#u64,32#u64,40#u64] c d).match with
  | .ok ((i,j),_) => some (i.val,j.val)
  | _ => none

def FrameCursorBack := second 24#u64 64#u64 0#u64 24#u64
def FrameCursorSearch := second 0#u64 8#u64 36#u64 64#u64
def FrameCursorEnd := second 0#u64 0#u64 0#u64 8#u64

/-- A table of CIEs from a list. -/
def cies_ : cies.Table (List (Std.U32 × Nat)) Nat where
  find t o := ok ((t.find? (·.1 = o)).map (·.2))

def copy : core.marker.Copy Nat where
  cloneInst := { clone := fun n => ok n }

def look (at_ : Std.U32) : Option Nat :=
  match (do
    let a ← cies.Near.add copy ⟨none,none⟩ 0#u32 1
    let b ← cies.Near.add copy a 24#u32 2
    cies.Near.find copy cies_ b [(72#u32,3)] at_).match with
  | .ok r => r
  | _ => none

/-- FDEs of the CIEs 3 and 1 out of four. -/
def owners : cies.Owned Unit where
  count _ := ok 3#usize
  cie _ i := ok (if i.val = 0 then some 3#u32 else if i.val = 1 then none else some 1#u32)

def renumbered : List Nat :=
  match (cies.renumber owners () (.from (List.replicate 4 cies.DEAD) (by have := Std.Usize.max_def; simp; scalar_tac))).match with
  | .ok out => out.val.map (·.val)
  | _ => []

def FrameCieOwner : Option Nat :=
  match (cies.owner 24#u32 4#u32).match with
  | .ok (some x) => some x.val
  | _ => none
def FrameCieLast := look 24#u32
def FrameCieTable := look 72#u32
def FrameCieNext := renumbered
def FrameCieMark := renumbered

end FrameRunsCases

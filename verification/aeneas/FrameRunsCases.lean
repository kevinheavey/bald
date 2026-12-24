import EhFrameRuns

/-! Observations of the order check, of one run, of the loop that writes it of the relocations in a record,
of the CIEs of FDEs and of the fields of a record. -/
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

/-- Relocations that store these values. -/
def stored (xs : List stores.Store) : stores.Relocate Unit Unit where
  store _ i _ := ok (.Ok (xs[i.val]?.getD .Nothing),())

/-- A record of 16 bytes, each 7, after these relocations and a CIE pointer of 1. -/
def record (be : Bool) (last : Std.Usize) (xs : List stores.Store) : List Nat :=
  match (do
    let sevens : Slice Std.U8 := .from (List.replicate 16 7#u8) (by have := Std.Usize.max_def; simp; scalar_tac)
    let nines : Slice Std.U8 := .from (List.replicate 16 9#u8) (by have := Std.Usize.max_def; simp; scalar_tac)
    let (_,_,out) ← stores.relocate be (stored xs) () 0#usize last sevens none nines
    stores.link be out 1#u32).match with
  | .ok out => out.val.map (·.val)
  | _ => []

def FrameStoreWord := record false 2#usize [.Nothing,.Word 8#usize 0x01020304#u32]
def FrameStoreLast := record false 2#usize [.Nothing,.Word 8#usize 0x01020304#u32]
def FrameStoreLink := record false 1#usize [.Word 8#usize 0x01020304#u32]
def FrameStorePointer := record true 1#usize [.Pointer (0#usize,5#u8) (8#usize,1#u64)]

def results (r : Result (List Nat)) : List Nat :=
  match r.match with
  | .ok l => l
  | _ => []

/-- Whether each FDE keeps a run certain, and then the span of the run in 32 bytes at 100. -/
def counted (ranges : Bool) (xs : List (Std.I64 × Std.U64)) : List Nat := results do
  let start ← spans.Starts.new 0#i64 ranges
  let (s,said) ← xs.foldlM (init := (start,[])) fun (s,said) (at_,size) => do
    let (a,s) ← spans.Starts.follow s at_
    let (b,s) ← spans.Starts.extent s (some size)
    ok (s,said ++ [(a && b).toNat])
  let high ← spans.Starts.high s
  let low ← spans.place 100#u64 0#u64 32#u64 s.first
  let high ← spans.place 100#u64 0#u64 32#u64 high
  ok (said ++ [(low.map (·.val)).getD 0,(high.map (·.val)).getD 0])

def FrameSpanFollow := counted false [(0#i64,8#u64),(0#i64,8#u64)]
def FrameSpanOverlap := counted true [(0#i64,8#u64),(6#i64,4#u64)]
def FrameSpanEmpty := counted true [(0#i64,0#u64)]
def FrameSpanHigh := counted true [(0#i64,8#u64),(8#i64,4#u64)]
def FrameSpanPlace := counted false [(0#i64,8#u64),(32#i64,4#u64)]

/-- Add a span of a section to one of section 3 from 4 to 9: whether it follows, and the end. -/
def grown (section_ : Std.Usize) (low high : Std.U64) : List Nat := results do
  let all : Slice spans.Span := .from [⟨3#usize,4#u64,9#u64⟩] (by have := Std.Usize.max_def; simp; scalar_tac)
  let (o,all) ← spans.extend all 0#usize ⟨section_,low,high⟩
  ok ((match o with | none => 2 | some b => b.toNat) :: all.val.map (·.high.val))

def FrameSpanGrow := grown 3#usize 9#u64 12#u64
def FrameSpanSection := grown 2#usize 10#u64 12#u64

def FrameSpanApart := results do
  let l : Slice (Std.U64 × Std.U64) := .from [(4#u64,6#u64),(6#u64,7#u64)] (by have := Std.Usize.max_def; simp; scalar_tac)
  let b ← spans.apart l
  ok [b.toNat]

/-- Local symbol 1 is in a dropped section and 2 in one that stays, as is each global one. -/
def symbols : live.Targets Unit where
  own _ s := ok (if s.val = 1 then some true else if s.val = 2 then some false else none)
  global _ _ := ok (some false)
  absolute _ s := ok (s.val = 3)

def stay (last : live.Last) (s : Std.U32) (first : Std.Usize) (lld : Bool) : Option Bool :=
  match (live.Last.keeps symbols last () s first lld).match with
  | .ok (b,_) => some b
  | _ => none

def FrameLiveDropped := stay none 1#u32 9#usize false
def FrameLiveLast := stay (some (2#u32,true)) 1#u32 9#usize false
def FrameLiveZero := stay none 0#u32 9#usize false

end FrameRunsCases

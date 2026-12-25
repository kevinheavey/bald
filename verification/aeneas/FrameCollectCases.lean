import EhFrameCollect

/-! Observations of the collector on two CIEs with one FDE each. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
namespace FrameCollectCases

def record (off len payload : Std.U32) (kind : RecKind) : Rec := ⟨off,len,payload,27#u8,kind⟩

def file : bald_input_types.InputSectionId := ⟨0#u32,1#u32⟩

def kept : Option Placed :=
  let run := do
    let (_,p) ← Placed.cie ⟨alloc.vec.Vec.new _,0#u64,0#usize,alloc.vec.Vec.new _⟩ file (record 0#u32 24#u32 0#u32 .Cie)
    let (_,p) ← Placed.fde p file (record 24#u32 28#u32 0#u32 .Fde)
    let (_,p) ← Placed.cie p file (record 52#u32 20#u32 1#u32 .RelativeCie)
    Placed.fde p file (record 72#u32 32#u32 1#u32 .Fde)
  match run.match with
  | .ok (true,p) => some p
  | _ => none

/-- The CIE of the last record. -/
def owner : Option Nat := do
  let f ← (← kept).frags.val.getLast?
  match f.kind with
  | .Fde c _ => some c.val
  | _ => none

def FrameCollectOffset := kept.map fun p => p.frags.val.map (·.out_off.val)
def FrameCollectNumber := owner
def FrameCollectOwner := owner

/-- Four CIEs. FDEs name the second and the fourth. -/
def pruned : Option (List Rec × List Std.U32) :=
  let records := [record 0#u32 20#u32 0#u32 .Cie,record 20#u32 20#u32 1#u32 .Cie,record 40#u32 20#u32 2#u32 .Cie,
    record 60#u32 20#u32 3#u32 .Cie,record 80#u32 24#u32 1#u32 .Fde,record 104#u32 24#u32 3#u32 .Fde]
  let keys := [1#u32,2#u32,3#u32,4#u32]
  if rs : records.length ≤ Usize.max then
    if ks : keys.length ≤ Usize.max then
      match (retain_live_cies ⟨Slice.from records rs⟩ ⟨Slice.from keys ks⟩).match with
      | .ok (rs,ks) => some (rs.val,ks.val)
      | _ => none
    else none
  else none

def FrameRetainKeys := pruned.map fun p => p.2.map (·.val)
def FrameRetainNumbers := pruned.map fun p => p.1.map (·.payload.val)

/-- Where a record starts and ends, and its CIE pointer. -/
abbrev Span := Std.Usize × Std.Usize × Std.U64

instance : Foreign Unit := by
  constructor
  case type3 => exact List Span
  case type4 => exact Span
  all_goals exact Unit

/-- The reader yields these records. -/
instance : ForeignCalls Unit where
  function0 _ := ok ()
  function1 _ := ok ()
  function2 _ _ := ok ()
  function3 r := ok r.1
  function4 r := ok r.2.1
  function5 r := ok r.2.2
  function6 _ := ok .Dwarf32
  function7
    | [] => ok (none,[])
    | r :: rs => ok (some (.Ok (.Record r)),rs)
  function8 _ _ := ok [(0#usize,20#usize,0#u64),(20#usize,44#usize,24#u64),(44#usize,68#usize,48#u64)]
  function9 _ _ _ := ok (.Ok 27#u8)
  function10 _ _ _ _ _ := ok (some 1#u64)
  function11 _ _ _ _ := ok false
  function12 _ := ok ()

def number : core.cmp.Eq Std.U32 := ⟨⟨fun a b => ok (decide (a = b)),fun a b => ok (decide (a ≠ b))⟩,fun _ => ok ()⟩

/-- Two files with the same CIE, each with an FDE: the CIE of each FDE, and the size. -/
def gathered : Option (List Nat × Nat) :=
  let one : alloc.vec.Vec Rec × alloc.vec.Vec Std.U32 :=
    (⟨Array.to_slice (Array.make 2#usize [record 0#u32 20#u32 0#u32 .Cie,record 20#u32 28#u32 0#u32 .Fde])⟩,
      ⟨Array.to_slice (Array.make 1#usize [7#u32])⟩)
  match (collect_serial number ⟨fun _ _ s => ok s⟩ (Array.to_slice (Array.make 2#usize [⟨0#u32,1#u32⟩,⟨1#u32,1#u32⟩]))
      ⟨Array.to_slice (Array.make 2#usize [one,one])⟩).match with
  | .ok (.Ok eh) => some (eh.frags.val.filterMap fun f => match f.kind with | .Fde c _ => some c.val | _ => none,eh.size.val)
  | _ => none

def FrameGatherOnce := gathered.map (·.1)
def FrameGatherEnd := gathered.map (·.2)

/-- Two files, the second with a CIE of its own and one that the first also has: the CIE of each FDE, where the records start, and the size. -/
def shared : Option (List Nat × List Nat × Nat) :=
  let one : alloc.vec.Vec Rec × alloc.vec.Vec Std.U32 :=
    (⟨Array.to_slice (Array.make 2#usize [record 0#u32 20#u32 0#u32 .Cie,record 20#u32 28#u32 0#u32 .Fde])⟩,
      ⟨Array.to_slice (Array.make 1#usize [7#u32])⟩)
  let two : alloc.vec.Vec Rec × alloc.vec.Vec Std.U32 :=
    (⟨Array.to_slice (Array.make 4#usize [record 0#u32 24#u32 0#u32 .Cie,record 24#u32 32#u32 0#u32 .Fde,record 56#u32 20#u32 1#u32 .Cie,
      record 76#u32 36#u32 1#u32 .Fde])⟩,⟨Array.to_slice (Array.make 2#usize [8#u32,7#u32])⟩)
  match (parallel.collect_parallel number ⟨fun _ _ s => ok s⟩ .alone (Array.to_slice (Array.make 2#usize [⟨0#u32,1#u32⟩,⟨1#u32,1#u32⟩]))
      (Array.to_slice (Array.make 2#usize [one,two]))).match with
  | .ok (.Ok eh) => some (eh.frags.val.filterMap fun f => match f.kind with | .Fde c _ => some c.val | _ => none,eh.frags.val.map (·.out_off.val),eh.size.val)
  | _ => none

def INIT6 := shared.map (·.1)
def INIT6.place := shared.map (·.2.1)
def INIT6.end := shared.map (·.2.2)

/-- The code of the first FDE is linked, and that of the second is not. -/
def section_ : walk.Input Unit Std.U32 where
  bald_eh_frame_runsliveTargetsInst := ⟨fun _ s => ok (some (decide (s = 2#u32))),fun _ _ => ok none,fun _ _ => ok false⟩
  bald_eh_frame_runsrelocsOffsetsInst := ⟨fun _ => ok 2#usize,fun _ i => ok (if i = 0#usize then 28#u64 else 52#u64)⟩
  data _ := ok (Array.to_slice (Array.repeat 68#usize 0#u8))
  rela _ i := ok (if i = 0#usize then ⟨28#u64,0x100000002#u64,0#i64⟩ else ⟨52#u64,0x200000002#u64,0#i64⟩)
  undefined _ _ := ok false
  empty _ _ := ok false
  prefetch _ _ := ok ()
  key _ _ _ _ _ := ok (.Ok 7#u32)

/-- Where the records start that the collector gets. -/
def walked : Option (List Nat) :=
  match (walk.records section_ (⟨fun _ _ _ => ok ()⟩ : walk.Observer Unit Unit) () () () ⟨false,false,3#usize⟩ ⟨false,false,true,false⟩
      ⟨false,false,false,false,false⟩).match with
  | .ok (.Ok (some w),_) => some (w.records.val.map (·.in_off.val))
  | _ => none

def FrameParseStays := walked
def FrameParseAlone := walked
def FrameParsePlace := walked

end FrameCollectCases

import LayoutBinMergeDedup

/-! Small sections through each part of the merge tables. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_layout_bin_merge_dedup
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table bald_layout_bin_merge_shard
namespace MergeTableCases

/-- The hash of a string is its sum, in the bits that choose the shard. -/
def total (s : Slice Std.U8) : Result Std.U64 := ok (UScalar.ofNatCore ((s.val.map (·.val)).sum % 2^32 * 2^32) (by
  have := Nat.mod_lt (s.val.map (·.val)).sum (show 0 < 2^32 by decide)
  show _ < 2^64
  omega))

instance : Foreign Unit := ⟨Slice Std.U8,Unit,fun s => ok (UScalar.cast .U32 (Slice.len s)),fun s => ok s,total,total⟩

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : Slice α := Slice.from l h

def one : Std.U64 := 0x100000000#u64
def stages : Slice FragStage := slice [⟨one,0#u64,5#u32⟩,⟨0#u64,0#u64,3000#u32⟩,⟨one,0#u64,2#u32⟩]
def sorted : Result (ScanSec 3#usize) :=
  bald_layout_bin_merge_scan.bucket_by_shard 3#usize () stages (Array.make 2#usize [1#u32,2#u32])

/-- Where the records of a sorted scan start. -/
def MergeSorted : Option (List Nat) := got (do let s ← sorted; ok (s.frags.val.map (·.in_off.val)))

/-- Shard, record, start and length in input order. -/
def MergeWalked : Option (List (Nat × Nat × Nat × Nat)) := got (do
  let s ← sorted
  let w ← s.in_order
  let (_,out) ← (List.range 3).foldlM (fun (w,out) _ => do
    let (o,w) ← InOrder.Insts.CoreIterTraitsIteratorIteratorOrderedFrag.next w
    ok (w,out ++ (o.map fun o => (o.shard.val,o.record.val,o.in_off.val,o.len.val)).toList)) (w,[])
  ok out)

def rows (r : bald_layout_merge_types.MergeFrag) : Nat × Nat × Nat × Bool := (r.in_off.val,r.out_off.val,r.len.val,r.owned)

def pick : core.ops.function.Fn Unit (OrderedFrag × Std.U32) bald_layout_merge_types.MergeFrag :=
  ⟨⟨⟨fun _ (o,t) => rebased o t (Array.make 2#usize [100#u32,200#u32])⟩,fun f (o,t) => do
    let r ← rebased o t (Array.make 2#usize [100#u32,200#u32]); ok (r,f)⟩,fun _ (o,t) => rebased o t (Array.make 2#usize [100#u32,200#u32])⟩

def MergeExpanded : Option (List (Nat × Nat × Nat × Bool)) := got (do
  let s ← sorted
  let (r,_) ← expand_table pick () s (slice [1#u32,2#u32,0x80000003#u32]) ()
  ok (r.val.map rows))

/-- Input offsets looked up in the compact table: two in the first string, two in the long one,
one in the last, its end, and one after that. -/
def looked : Option (List (Option Nat)) := got (do
  let s ← sorted
  let t ← ordered_starts () s (slice [1#u32,2#u32,0x80000003#u32]) (Array.make 2#usize [100#u32,200#u32]) false
  [0#u64,4#u64,5#u64,3004#u64,3006#u64,3007#u64,3008#u64].mapM fun off => do
    let r ← t.map_offset off
    ok (r.map (·.val)))
def MergeLooked := looked
def MergeEnded := looked
def MergeMoved := looked

def ids (l : List Std.Usize) : Result (List MergeInputId) := l.mapM MergeInputId.from_usize_unchecked

/-- Five inputs of two classes, without the first one. -/
def MergeKept : Option (List Nat) := got (do
  let l ← ids [0#usize,1#usize,0#usize,1#usize,0#usize]
  if h : l.length ≤ Std.Usize.max then do
    let r ← first_kept (Slice.from l h) (slice [1#usize,2#usize,3#usize,4#usize])
    r.val.mapM fun id => do let i ← MergeInputId.index id; ok (UScalar.val i)
  else fail .panic)

/-- The tables of four inputs, and how many there are. -/
def MergeNumbered : Option (List Nat × Nat) := got (do
  let l ← ids [0#usize,0#usize,2#usize,2#usize]
  if h : l.length ≤ Std.Usize.max then do
    let (t,owners) ← number_tables (Slice.from l h)
    ok (t.val.map fun x : Std.U32 => x.val,owners.val.length)
  else fail .panic)

/-- Notes each step, and counts the fragments. -/
def noted : SectionMerge (List (Nat × Nat)) := ⟨fun m slot own _ start _ top => do
  let t ← top + UScalar.cast .U64 (Slice.len own.1)
  ok (t,m ++ [(slot.val,start.val)])⟩

/-- Shard 1 of two sections of one name: the steps, the end and the alignment. -/
def MergeShards : Option (List (Nat × Nat) × List Nat × List Nat) := got (do
  let s ← sorted
  let l ← ids [0#usize,1#usize]
  if h : l.length ≤ Std.Usize.max then do
    let (ends,aligns,m) ← merge_shard noted 1#usize
      ⟨Slice.from l h,slice [0#usize,3#usize],slice [s,s],slice [0#u32,0#u32],slice [1#u64,4#u64]⟩ (slice [0#u64]) (slice [1#u64]) []
    ok (m,ends.val.map fun x : Std.U64 => x.val,aligns.val.map fun x : Std.U64 => x.val)
  else fail .panic)

def MergeRebased : Option (Nat × Nat × Nat × Bool) := got (do
  let r ← rebased ⟨1#usize,0#usize,7#u32,3#u32⟩ 0x80000005#u32 (Array.make 2#usize [10#u32,20#u32])
  ok (rows r))

def MergeExactWord : Option (Nat × Nat × Nat × Bool) := got (do
  let r ← exact_fragment ⟨1#usize,0#usize,7#u32,3#u32⟩ (5#u64,id)
  ok (rows r))

def table : Result Table := do
  let slots ← empty_slots 16#usize
  ok ⟨slots,alloc.vec.Vec.from [0#u64] (by first | (simp; done) | (simp; scalar_tac)),0#usize,()⟩

/-- Two fragments whose first hashes are equal. -/
def MergeProbed : Option (Nat × Bool) := got (do
  let t ← table
  let (_,t,l) ← t.get_or_insert false (one,1#u64) (slice [97#u8,0#u8]) 1#u64 0#u64
  let ((out,new),_) ← t.get_or_insert false (one,2#u64) (slice [98#u8,0#u8]) 1#u64 l
  ok (out.val,new))

def none_ : Sink Unit := ⟨fun s _ _ _ => ok s⟩
def data : Slice Std.U8 := slice [97#u8,0#u8,98#u8,0#u8]
def scans : Slice FragScan := slice [⟨one,2#u64,0#u32⟩,⟨one,0x802#u64,2#u32⟩]

/-- The end of a shard, if the results are the expected ones. -/
def MergeHashes : Option Nat := got (do
  let t ← table
  let (_,l,_) ← dedup_hashed false true none_ (scans,slice []) data t (slice [(0x80000000#u32,id),(0x80000002#u32,id)]) 1#u64 0#u64 ()
  ok l.val)

/-- A table that is a list. -/
def listed : ExactTable (List (List Std.U8 × Std.U32)) := ⟨fun t _ _ frag mask fresh =>
  let bytes := frag.val
  match t.find? fun (b,o) => b = bytes ∧ o.val &&& mask.val = 0 with
  | some (_,o) => ok ((o,false),t)
  | none => ok ((fresh,true),(bytes,fresh) :: t)⟩

def MergeBytes : Option Nat := got (do
  let (_,l,_) ← dedup_exact false listed none_ (scans,slice []) data [] (slice [(0x100000000#u64,id),(0x100000002#u64,id)]) 1#u64 0#u64 ()
  ok l.val)

/-- The callback of a scan as a list of lengths. -/
def lengths : core.ops.function.FnMut (List Nat) (Std.U64 × Std.U64 × Std.U32) Unit :=
  ⟨⟨fun _ _ => ok ()⟩,fun l (_,_,len) => ok ((),l ++ [len.val])⟩

/-- Eighteen units of two bytes. Those at 1, 4 and 17 are zero. -/
def units : Slice Std.U8 := slice ((List.range 36).map fun i => if i / 2 ∈ [1,4,17] then 0#u8 else 7#u8) (by simp; scalar_tac)

def MergeUnits : Option (Bool × List Nat) := got (bald_layout_bin_merge_scan.split lengths units true 2#usize false [])
def MergeConstants : Option (Bool × List Nat) := got (bald_layout_bin_merge_scan.split lengths data false 2#usize false [])

end MergeTableCases

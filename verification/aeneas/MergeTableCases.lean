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
  let r ← expand_table pick () s (slice [1#u32,2#u32,0x80000003#u32]) ()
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

/-- Only the middle offset points inside a string. -/
def MergeWrongStart : Option (List (Option Nat)) := got (do
  let t : bald_merge_starts.FragStarts :=
    ⟨slice [⟨0#u32,10#u32⟩,⟨4#u32,70#u32⟩,⟨9#u32,100#u32⟩,⟨18#u32,200#u32⟩,⟨21#u32,211#u32⟩,⟨33#u32,223#u32⟩],
      bald_merge_radix.Slots.Wide (slice [0#u32])⟩
  [4#u64,5#u64,18#u64].mapM fun off => do
    let r ← t.try_start off
    ok (r.map (·.val)))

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

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : alloc.vec.Vec α := alloc.vec.Vec.from l h

/-- Two sections of one name: "a", and "b" with "a". The rows of both tables and the ends of the two shards. The words that the shards write are given. -/
def MergeNamed : Option (List (List (Nat × Nat × Nat × Bool)) × List (List Nat)) := got (do
  let a ← bald_layout_bin_merge_scan.bucket_by_shard 3#usize () (slice [⟨one,0#u64,2#u32⟩]) (Array.make 2#usize [0#u32,1#u32])
  let b ← bald_layout_bin_merge_scan.bucket_by_shard 3#usize () (slice [⟨one,0#u64,2#u32⟩,⟨one,0#u64,2#u32⟩]) (Array.make 2#usize [0#u32,2#u32])
  let l ← ids [0#usize,1#usize]
  if h : l.length ≤ Std.Usize.max then do
    let r ← dedup_named 2#usize (.mk (fun _ => .whole) (fun k => [2^32,2^32+2,0].getD k 0) fun _ => .alone) () ⟨vec [a,b],vec l h,none,false⟩
      ⟨vec [1#u64,1#u64],vec [slice [97#u8,0#u8],slice [98#u8,0#u8,97#u8,0#u8]],vec [slice [120#u8]],vec [],vec [1#u64],vec [3#usize],vec [true],6#u64,vec [0#u32,0#u32]⟩
    match r with
    | .Ok d => ok (d.frag_tables.val.map fun t => t.val.map rows,d.shards.val.map fun s => s.sizes.val.map (·.val))
    | .Err _ => fail .panic
  else fail .panic)

/-- With so many strings, a table is made later if its name isn't loaded: the rows of both tables, whether they are left for later, and the ends of the two shards. -/
def TablesLater : Option (List (List (Nat × Nat × Nat × Bool)) × List Bool × List (List Nat)) := got (do
  let a ← bald_layout_bin_merge_scan.bucket_by_shard 3#usize () (slice [⟨one,0#u64,2#u32⟩]) (Array.make 2#usize [0#u32,1#u32])
  let b ← bald_layout_bin_merge_scan.bucket_by_shard 3#usize () (slice [⟨one,0#u64,2#u32⟩,⟨one,0#u64,2#u32⟩]) (Array.make 2#usize [0#u32,2#u32])
  let l ← ids [0#usize,1#usize]
  if h : l.length ≤ Std.Usize.max then do
    let r ← dedup_named 2#usize (.mk (fun _ => .whole) (fun k => [2^31,2^31].getD k 0) fun _ => .alone) () ⟨vec [a,b],vec l h,none,true⟩
      ⟨vec [1#u64,1#u64],vec [slice [97#u8,0#u8],slice [98#u8,0#u8,97#u8,0#u8]],vec [slice [120#u8],slice [121#u8]],vec [],vec [1#u64,1#u64],vec [65536#usize,2#usize],vec [true,false],6#u64,vec [0#u32,1#u32]⟩
    match r with
    | .Ok d => ok (d.frag_tables.val.map fun t => t.val.map rows,d.deferred.val,d.shards.val.map fun s => s.sizes.val.map (·.val))
    | .Err _ => fail .panic
  else fail .panic)

def MergeRebased : Option (Nat × Nat × Nat × Bool) := got (do
  let r ← rebased ⟨1#usize,0#usize,7#u32,3#u32⟩ 0x80000005#u32 (Array.make 2#usize [10#u32,20#u32])
  ok (rows r))

def MergeExactWord : Option (Nat × Nat × Nat × Bool) := got (do
  let r ← exact_fragment ⟨1#usize,0#usize,7#u32,3#u32⟩ (5#u64,id)
  ok (rows r))

def table : Result Table := do
  let slots ← empty_slots 16#usize
  ok ⟨slots,alloc.vec.Vec.from [0#u64] (by first | (simp; done) | (simp; scalar_tac)),0#usize⟩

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
def listed : ExactTable (List (List Std.U8 × Std.U32)) := ⟨fun t _ _ frag align top =>
  let bytes := frag.val
  match t.find? fun (b,o) => b = bytes ∧ o.val % align.val = 0 with
  | some (_,o) => ok ((UScalar.cast .U64 o,false),t)
  | none => do
    let fresh ← bald_arithmetic.align_up_pow2 top align
    ok ((fresh,true),(bytes,UScalar.cast .U32 fresh) :: t)⟩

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

/-- Three strings cut into parts of at least two bytes. -/
def PartsCut : Option (List (Nat × Nat)) := got (do
  let ps ← bald_layout_bin_merge_parts.cut (slice [97#u8,0#u8,98#u8,99#u8,0#u8,100#u8,0#u8]) 2#usize
  ok (ps.val.map fun r => (r.start.val,r.end.val)))

/-- Four fragments in two parts. The first part has two of the second shard. -/
def filled : Result (ScanSec 3#usize) := do
  let one_ : bald_layout_bin_merge_parts.Part 2#usize := ⟨⟨0#usize,7#usize⟩,alloc.vec.Vec.from [⟨one,0#u64,5#u32⟩,⟨one,0#u64,2#u32⟩] (by simp; scalar_tac),Array.make 2#usize [0#u32,2#u32]⟩
  let two : bald_layout_bin_merge_parts.Part 2#usize := ⟨⟨7#usize,14#usize⟩,alloc.vec.Vec.from [⟨0#u64,0#u64,3#u32⟩,⟨one,0#u64,4#u32⟩] (by simp; scalar_tac),Array.make 2#usize [1#u32,1#u32]⟩
  bald_layout_bin_merge_parts.bucket 3#usize .alone () (slice [one_,two])
def PartsFilled : Option (List Nat) := got (do let s ← filled; ok (s.frags.val.map (·.in_off.val)))
def PartsOffsets : Option (List Nat) := got (do let s ← filled; ok (s.offsets.val.map (·.val)))

/-- Two tables of four fragments each. -/
def ResultStarts : Option (List Nat) := got (do
  let s ← filled
  let l ← ids [0#usize,0#usize]
  if h : l.length ≤ Std.Usize.max then do
    let r ← result_starts (Slice.from l h) (slice [s])
    ok (r.val.map (·.val))
  else fail .panic)

def nothing : core.ops.function.Fn Unit Std.U64 Unit := ⟨⟨⟨fun _ _ => ok ()⟩,fun f _ => ok ((),f)⟩,fun _ _ => ok ()⟩

/-- The hashes and lengths of two strings. -/
def PartsScanned : Option (List (Nat × Nat)) := got (do
  let p ← bald_layout_bin_merge_scan.scan_part nothing (slice [97#u8,0#u8,98#u8,99#u8,0#u8])
    (⟨⟨0#usize,5#usize⟩,alloc.vec.Vec.new _,Array.make 2#usize [0#u32,0#u32]⟩ : bald_layout_bin_merge_parts.Part 2#usize) false ()
  ok (p.fragments.val.map fun f => (f.h.val,f.len.val)))

def MergeStays : Option (List Nat) := got (do
  let r ← bald_layout_bin_merge_names.kept.kept_positions (slice [⟨0#u32,1#u32⟩,⟨0#u32,2#u32⟩,⟨1#u32,5#u32⟩]) (slice [⟨0#u32,2#u32⟩,⟨1#u32,5#u32⟩])
  ok ((r.map fun v => v.val.map (·.val)).getD []))

def MergePicked : Option (List Nat) := got (do
  let r ← bald_layout_bin_merge_names.kept.pick core.marker.CopyU8 (slice [5#u8,6#u8,7#u8]) (slice [1#usize,2#usize])
  ok (r.val.map (·.val)))

open bald_layout_bin_merge_grouped in
/-- A record of a hash, a place, its section and its number there. -/
def rec_ (h : Std.U64) (at_ input fragment : Std.U32) : Rec := ⟨h,0#u64,2#u32,at_,input,fragment⟩

/-- Where three records start after the sort. The second shard has two of them. -/
def GroupSorted : Option (List Nat) := got (do
  let blank := rec_ 0#u64 9#u32 0#u32 0#u32
  let (_,placed) ← bald_layout_bin_merge_grouped.place_records
    (slice [rec_ one 0#u32 0#u32 0#u32,rec_ one 5#u32 0#u32 1#u32,rec_ 0#u64 7#u32 0#u32 2#u32]) (slice [blank,blank,blank])
  ok (placed.val.map (·.in_off.val)))

/-- The starts of two sections with two and three fragments. -/
def GroupNumbered : Option (List Nat) := got (do
  let starts ← bald_layout_bin_merge_grouped.frag_starts
    (slice [⟨alloc.vec.Vec.new _,Array.repeat 33#usize 0#u32,alloc.vec.Vec.from [2#u32,3#u32] (by simp; scalar_tac)⟩]) 2#usize
  ok (starts.val.map (·.val)))

/-- Rows that must be the ones given here. -/
def expected : bald_layout_bin_merge_grouped.Rows (List (Nat × Nat × Nat × Bool)) :=
  ⟨fun all slot row => if all[slot.val]? = some (rows row) then ok () else fail .undef⟩

def silent : bald_layout_bin_merge_grouped.Sink Unit := ⟨fun s _ _ => ok s,fun s _ _ _ _ => ok s⟩

/-- The bytes that one shard keeps of two equal strings. -/
def GroupPlaced : Option (List Nat) := got (do
  let t ← table
  let (_,_,sizes,_) ← bald_layout_bin_merge_grouped.place_run expected silent (slice [rec_ one 0#u32 0#u32 0#u32,rec_ one 2#u32 0#u32 1#u32]) 1#usize
    (slice [0#usize]) ⟨slice [0#u32],slice [1#u64],slice [slice [97#u8,0#u8,97#u8,0#u8]]⟩ (slice [t]) (slice [0#u64]) (slice [1#u64])
    ⟨core.num.U32.MAX,0#usize,1#u64⟩ [(0,0,2,true),(2,0,2,false)] ()
  ok (sizes.val.map (·.val)))

/-- The slots and the words of marks of a new table. -/
def MergeRoomy : Option (Nat × Nat) := got (do
  let t ← Table.with_capacity 100#usize
  ok (t.slots.val.length,t.occupied.val.length))

/-- The entries and the bases of an index over three fragments. The first one is longer than a block. -/
def MergeIndexed : Option (Nat × Nat) := got (do
  let r ← bald_merge_radix.OrderedRadix.new true 3#usize
  let r ← r.push 0#u32 0#u32
  let r ← r.push 1#u32 20000#u32
  let r ← r.push 2#u32 20001#u32
  let map ← r.finish ()
  match (map : bald_merge_radix.Slots) with
  | .Compact fine coarse => ok (fine.val.length,coarse.val.length)
  | .Wide _ => fail .panic)

/-- Two starts reach the 64-byte boundary. The last start rounds beyond
the eleven slots, leaving the intervening boundaries to fragment two.
The last two of these lie past the fixed-width fill. -/
def MergeWideGap : Option (List Nat) := got (do
  let map ← bald_merge_starts.wide () (slice [⟨0#u32,0#u32⟩,⟨7#u32,1#u32⟩,⟨64#u32,2#u32⟩,⟨641#u32,3#u32⟩])
  match (map : bald_merge_radix.Slots) with
  | .Wide slots => ok (slots.val.map (·.val))
  | .Compact _ _ => fail .panic)

/-- The compact form must keep the same owners. -/
def MergeNarrowSlot : Option (List Nat) := got (do
  let map ← bald_merge_starts.narrow () (slice [⟨0#u32,0#u32⟩,⟨7#u32,1#u32⟩,⟨64#u32,2#u32⟩,⟨257#u32,3#u32⟩])
  match (map : bald_merge_radix.Slots) with
  | .Compact slots _ => ok (slots.val.map (·.val))
  | .Wide _ => fail .panic)

/-- The length of the second long fragment. -/
def MergeListed : Option Nat := got (do
  let l ← LongFrag.at (slice [⟨0#u32,3000#u32⟩,⟨3000#u32,4000#u32⟩]) 3000#u32
  ok l.val)

/-- The number and the start of each record of two sections, with two and one fragments. -/
def GroupRecorded : Option (List (Nat × Nat × Nat)) := got (do
  let s : bald_layout_bin_merge_grouped.Recorder := ⟨alloc.vec.Vec.new _,0#u32,0#u32,0#u32,false⟩
  let s ← s.start 4#u32
  let s ← s.note one 1#u64 5#u32
  let s ← s.note one 2#u64 2#u32
  let s ← s.start 5#u32
  let s ← s.note one 3#u64 9#u32
  ok (s.records.val.map fun r => (r.input.val,r.fragment.val,r.in_off.val)))

/-- Whether padding of 2^61 and of 2^62 bytes is accepted. -/
def ShardsCounted : Option (Bool × Bool) := got (do
  let a ← bald_layout_bin_merge_core.countable 524288#usize 1#u64 4398046511104#u64
  let b ← bald_layout_bin_merge_core.countable 1048576#usize 1#u64 4398046511104#u64
  ok (a,b))

/-- A group without sections has no records, whatever was in the scratch vector. -/
def ScratchCleared : Option Nat := got (do
  let r ← bald_layout_bin_merge_grouped.scan_group (slice []) (slice []) ⟨0#usize,0#usize⟩ (alloc.vec.Vec.new _)
  match r with
  | .Ok (some g) => ok g.records.val.length
  | _ => fail .undef)

/-- No sections have one bound, and two small sections make one batch. -/
def GroupsBounded : Option (List Nat) := got (do
  let r ← bald_layout_bin_merge_grouped.group_bounds (slice []) (slice [])
  ok (r.val.map (·.val)))
def BatchEnded : Option Nat := got (do
  let r ← bald_layout_bin_merge_grouped.batch_end (slice [slice [1#u8,0#u8],slice [0#u8]]) 0#usize
  ok r.val)

/-- An object with one section, of one byte in the file and three bytes when decompressed. -/
def compressed : bald_input_types.ObjectFile := {
  «name» := toStr "a", cache_record := none, data := slice [7#u8], e_machine := 62#u16, elf32 := false, big_endian := false, e_flags := 0#u32,
  origin := (), name_flags := (), section_features := (), common_storage := none, has_deplibs := false, attributes_section := none,
  sections := slice [⟨0#u32,1#u32,0x830#u64,0#u64,0#u64,1#u64,0#u32,0#u32,1#u64,1#u64⟩], shstrtab := slice [], symbols := slice [], strtab := slice [], shndx_ext := slice [], first_global := 0#usize,
  local_frames := none
  relas := (), lazy_relas := slice [], storage := (), alloc_rela_count := 0#usize, comdat_groups := slice [], comdat_order := slice [], comdat_offsets := Array.repeat 17#usize 0#u32,
  comdat_bytes := slice [], gsym_meta := slice [], sec_name_lens := slice [], sec_class := slice [], copied_bytes := 0#u64, section_sizes := (), merge_bytes := 0#u64, versioned_globals := false,
  symbol_features := (), has_merge_symbol := false, may_have_link_order := false, unknown_alloc_type := false, nonalloc_relocations := false, link_order_sections := slice [], version_codes := slice [],
  place_hints := slice [], decompressed := some (fun _ => some (.Ok (slice [1#u8,2#u8,0#u8])),fun _ => some (3#u64,1#u64)) }

/-- The size that it is counted with, and the number of its bytes. -/
def HeaderSized : Option (Nat × Nat) := got (do
  let r ← bald_layout_bin_merge_names.read_header () (slice [compressed]) ⟨0#u32,0#u32⟩ ⟨true,false,false,false,false,false,false⟩
  match r with
  | .Ok h => ok (h.size.val,h.data.val.length)
  | _ => fail .undef)

/-- The tables of three sections with two, no and three fragments. -/
def TablesCut : Option (List Nat) := got (do
  let (tables,_) ← bald_layout_bin_merge_grouped.cut_tables (slice (List.replicate 5 default)) (slice [0#usize,2#usize,2#usize,5#usize]) (alloc.vec.Vec.new _)
  ok (tables.val.map (·.val.length)))

/-- The table that four threads wrote in the Rust test `shards_share_a_table`. -/
def shared : List (Nat × Nat × Nat × Bool × Nat) :=
  [(0,0,3,true,0),(3,0,3,true,1),(6,3,3,true,0),(0,0,3,false,1),(3,4,2,true,1),(5,0,3,false,0)]

/-- The size and the alignment of the first three shards of that test, if each finds its rows in the table. -/
def ShardPlaced : Option (List (List (Nat × Nat))) := got (do
  let records : alloc.vec.Vec bald_layout_bin_merge_grouped.Rec := .from
    [⟨5#u64,1#u64,3#u32,0#u32,0#u32,0#u32⟩,⟨4294967301#u64,2#u64,3#u32,3#u32,0#u32,1#u32⟩,⟨7#u64,3#u64,3#u32,6#u32,0#u32,2#u32⟩,
     ⟨4294967301#u64,2#u64,3#u32,0#u32,1#u32,0#u32⟩,⟨4294967303#u64,4#u64,2#u32,3#u32,1#u32,1#u32⟩,⟨5#u64,1#u64,3#u32,5#u32,1#u32,2#u32⟩] (by simp; scalar_tac)
  let group ← bald_layout_bin_merge_grouped.Group.sorted records.deref (.from [3#u32,3#u32] (by simp; scalar_tac)) (alloc.vec.Vec.new _)
  let grouped ← bald_layout_bin_merge_grouped.Grouped.new (.from [group] (by simp; scalar_tac)) 2#usize
  let inputs : bald_layout_bin_merge_grouped.Inputs := ⟨slice [0#u32,0#u32],slice [1#u64,4#u64],
    slice [slice [97#u8,98#u8,0#u8,99#u8,100#u8,0#u8,101#u8,102#u8,0#u8],slice [99#u8,100#u8,0#u8,120#u8,0#u8,97#u8,98#u8,0#u8]]⟩
  [0#usize,1#usize,2#usize].mapM fun sh => do
    let shard ← bald_layout_bin_merge_grouped.Shard.new (slice [4#usize]) false
    let after ← shard.place sh grouped inputs fun slot row =>
      decide (shared[slot.val]? = some (row.in_off.val,row.out_off.val,row.len.val,row.owned,row.shard.val))
    ok ((after.out.sizes.val.map (·.val)).zip (after.out.aligns.val.map (·.val))))

/-- Where the fragments of one scanned section start, and their number. -/
def ScanJoined : Option (List Nat) := got (do
  let (r,_) ← bald_layout_bin_merge_grouped.scan_reusing .alone (slice [compressed]) (slice [⟨0#u32,0#u32⟩]) (alloc.vec.Vec.new _)
  match r with
  | .Ok (some g) => ok (g.frag_start.val.map (·.val))
  | _ => fail .undef)

/-- The number of tables for one section. -/
def BatchesEnd : Option Nat := got (do
  let (r,_) ← bald_layout_bin_merge_grouped.place_batches .alone () (slice [compressed]) (slice [⟨0#u32,0#u32⟩]) ⟨slice [0#u32],slice [4#u64],slice [slice [1#u8,2#u8,0#u8]]⟩ (slice [])
  match r with
  | .Ok (some tables) => ok tables.val.length
  | _ => fail .undef)

/-- Whether the grouped route takes a link with five fragments. -/
def GroupsNamed : Option Bool := got (do
  let grouped ← bald_layout_bin_merge_grouped.Grouped.new (.from [] (by simp)) 0#usize
  let names : bald_layout_bin_merge_names.MergeNames := {
    sec_align := vec [], merge_data := vec [], names := vec [], name_meta := vec [], name_align := vec [], representative_frags_by_name := vec [5#usize],
    name_alloc := vec [], representative_bytes := 0#u64, sec_ni := vec [] }
  let r ← dedup_grouped .alone () grouped names (vec [])
  ok r.isSome)

/-- The string of `compressed` on that route, which goes to the fourth shard: the size and the alignment of each shard, the row, and whether the table is left for later. -/
def GroupsDeduped : Option (List (Nat × Nat) × List (Nat × Nat × Nat × Bool) × List Bool) := got (do
  let r ← bald_layout_bin_merge_grouped.scan .alone (slice [compressed]) (slice [⟨0#u32,0#u32⟩])
  let grouped ← match r with
    | .Ok (some g) => ok g
    | _ => fail .undef
  let names : bald_layout_bin_merge_names.MergeNames := {
    sec_align := vec [4#u64], merge_data := vec [slice [1#u8,2#u8,0#u8]], names := vec [slice []], name_meta := vec [], name_align := vec [4#u64], representative_frags_by_name := vec [65536#usize],
    name_alloc := vec [], representative_bytes := 3#u64, sec_ni := vec [0#u32] }
  let written : bald_par.Par := .mk (fun _ => .whole) (fun k => ([0,0,3,1,3] : List Nat).getD k 0) fun _ => .alone
  let self ← ids [0#usize]
  let r ← dedup_grouped written () grouped names (vec (self.take 1) (by rw [List.length_take]; scalar_tac))
  match r with
  | some d => ok ((d.shards.val.map fun s => ((s.sizes.val.map (·.val)).sum,(s.aligns.val.map (·.val)).sum)).take 5,d.frag_tables.val.flatMap (·.val.map rows),d.deferred.val)
  | none => fail .undef)

end MergeTableCases

import FinishSample

/-! Regions of four shards, one of them empty. -/
open Aeneas Aeneas.Std Result bald_layout_bin_merge_finish
namespace ShardRegionsCases

def RegionsLaid : Option (List Nat × Nat) :=
  match (lay_shards 10#u64 (Array.make 4#usize [(5#u64,1#u64),(0#u64,64#u64),(3#u64,8#u64),(7#u64,0#u64)])).match with
  | .ok (bases,stop) => some (bases.val.map fun x : Std.U64 => x.val,stop.val)
  | _ => none

/-- Two shards in a section with 4 GiB of other contents. -/
def NamePlaced : Option (Option (List Nat × Nat × Bool)) :=
  match (place_name 4294967296#u64 (Array.make 2#usize [(5#u64,1#u64),(3#u64,8#u64)])).match with
  | .ok r => some (r.map fun p : Array Std.U64 2#usize × Std.U64 × Bool => (p.1.val.map fun x : Std.U64 => x.val,p.2.1.val,p.2.2))
  | _ => none

/-- A row of the second shard. -/
def RowRebased : Option Nat :=
  match (rebase ⟨0#u32,7#u32,3#u32,true,1#u8⟩ (Array.make 2#usize [100#u32,200#u32])).match with
  | .ok row => some row.out_off.val
  | _ => none

/-- The bases for the first of three output sections, which has the second name. -/
def TableBased : Option (List Nat) :=
  let bases : Result (Array Std.U32 2#usize) := do
    let names ← names_of_outputs (.from [2#u32,0#u32] (by simp; scalar_tac)) 3#usize
    bases_in names.slice (.from [Array.make 2#usize [10#u64,20#u64],Array.make 2#usize [30#u64,40#u64]] (by simp; scalar_tac)) 0#u32
  match bases.match with
  | .ok bases => some (bases.val.map fun x : Std.U32 => x.val)
  | _ => none

def OutputNamed := TableBased

/-- The regions of the second name in two shards. -/
def RegionsNamed : Option (List (Nat × Nat)) :=
  let vec (a b : Std.U64) : alloc.vec.Vec Std.U64 := .from [a,b] (by simp; scalar_tac)
  let regions : Result (Array (Std.U64 × Std.U64) 2#usize) := bald_layout_bin_merge_finish.bald_layout_bin_merge_dedup.name_regions 2#usize
    (.from [⟨vec 5#u64 7#u64,vec 2#u64 1#u64,none⟩,⟨vec 6#u64 9#u64,vec 4#u64 8#u64,none⟩] (by simp; scalar_tac)) 1#usize
  match regions.match with
  | .ok r => some (r.val.map fun p => (p.1.val,p.2.val))
  | _ => none

/-- The size of a section with ten bytes and the first of two names, and the bases of both names. -/
def NamesPlaced : Option (List Nat × List (List Nat)) :=
  let vec (a b : Std.U64) : alloc.vec.Vec Std.U64 := .from [a,b] (by simp; scalar_tac)
  let sec : bald_layout_merge_types.OutputSection := {
    «name» := .from [] (by simp), flags := 2#u64, sh_type := 1#u32, script_command := none, align := 8#u64, size := 10#u64, entsize := 0#u64,
    addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16, inputs := (), script_name_primary := true,
    backend_metadata := (), script_input_policy := () }
  let placed : Result (Option Std.Usize × Slice bald_layout_merge_types.OutputSection × Slice (Array Std.U64 2#usize) ×
      alloc.vec.Vec (bald_layout_merge_types.OutputSectionId × Std.U64 × Std.U64)) := place_names (SHARDS := 2#usize) (.from [⟨vec 5#u64 7#u64,vec 2#u64 1#u64,none⟩,⟨vec 6#u64 9#u64,vec 4#u64 8#u64,none⟩] (by simp; scalar_tac))
    (.from [some 0#u32] (by simp; scalar_tac)) (.from [sec] (by simp; scalar_tac))
    (.from [Array.make 2#usize [0#u64,0#u64],Array.make 2#usize [0#u64,0#u64]] (by simp; scalar_tac)) (alloc.vec.Vec.new _)
  match placed.match with
  | .ok (none,secs,bases,_) => some (secs.val.map (fun s : bald_layout_merge_types.OutputSection => s.size.val),bases.val.map fun b : Array Std.U64 2#usize => b.val.map fun x : Std.U64 => x.val)
  | _ => none

/-- The same section and shards, whose only name is in it: its size and the bases. -/
def ShardsPlaced : Option (List Nat × List (List Nat)) :=
  let vec (a : Std.U64) : alloc.vec.Vec Std.U64 := .from [a] (by simp; scalar_tac)
  let sec : bald_layout_merge_types.OutputSection := {
    «name» := .from [] (by simp), flags := 2#u64, sh_type := 1#u32, script_command := none, align := 8#u64, size := 10#u64, entsize := 0#u64,
    addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16, inputs := (), script_name_primary := true,
    backend_metadata := (), script_input_policy := () }
  match (place_shards 2#usize (.from [⟨vec 5#u64,vec 2#u64,none⟩,⟨vec 6#u64,vec 4#u64,none⟩] (by simp; scalar_tac)) (.from [0#u32] (by simp; scalar_tac))
      (.from [sec] (by simp; scalar_tac)) (alloc.vec.Vec.new _)).match with
  | .ok (.Ok places,secs,_) => some (secs.val.map (fun s : bald_layout_merge_types.OutputSection => s.size.val),
      places.shard_base.val.map fun b : Array Std.U64 2#usize => b.val.map fun x : Std.U64 => x.val)
  | _ => none

/-- Where two rows of a table go, of the second and of the first shard. -/
def TableRebased : Option (List Nat) :=
  match (rebase_table .alone (.from [⟨0#u32,7#u32,3#u32,true,1#u8⟩,⟨3#u32,9#u32,3#u32,true,0#u8⟩] (by simp; scalar_tac)) (Array.make 2#usize [100#u32,200#u32])).match with
  | .ok rows => some (rows.val.map fun r : bald_layout_merge_types.MergeFrag => r.out_off.val)
  | _ => none

/-- Two tables with a row each, of which the second is deferred. Both are of an output section with the name whose shards start at 10 and 20. -/
def TablesRebased : Option (List (List Nat)) :=
  let table (off : Std.U32) : Slice bald_layout_merge_types.MergeFrag := .from [⟨0#u32,off,3#u32,true,1#u8⟩] (by simp; scalar_tac)
  -- Input 0, whose number is stored plus one.
  let a : bald_layout_bin_merge_core.MergeInputId := ⟨⟨1#u32,by decide⟩⟩
  let moved : Result (Slice (Slice bald_layout_merge_types.MergeFrag)) :=
    rebase_tables .alone (.from [table 7#u32,table 8#u32] (by simp; scalar_tac)) (.from [a,a] (by simp; scalar_tac)) (.from [false,true] (by simp; scalar_tac))
      (.from [0#u32] (by simp; scalar_tac)) (⟨.from [some 0#u32] (by simp; scalar_tac),.from [Array.make 2#usize [10#u64,20#u64]] (by simp; scalar_tac)⟩ : ShardPlaces 2#usize)
  match moved.match with
  | .ok tables => some (tables.val.map fun t : Slice bald_layout_merge_types.MergeFrag => t.val.map fun r : bald_layout_merge_types.MergeFrag => r.out_off.val)
  | _ => none

/-- The whole of `finish_merge_dedup` for a small link. -/
def WholeFinished := FinishSample.shown
def TablesOpen := FinishSample.shown
def InputsRouted := FinishSample.shown
def NamesFound := FinishSample.shown

/-- `merge_names`, `dedup_named` and `finish_merge_dedup` for two equal constants. -/
def CallsRun := Together.shown

/-- The same with `dedup_grouped`, as in a giant link. -/
def GroupedRun := Together.grouped_shown

/-- Ten bytes of the first section go behind the 26 merged ones. The placements are in the first section, in the second and in none. -/
def TailMoved : Option (List Nat × List (List Nat)) :=
  match (append_tails none (FinishSample.slice [(0#u32,10#u64,4#u64)]) (FinishSample.slice [FinishSample.section_ FinishSample.r 26#u64 2#u64,FinishSample.section_ FinishSample.s 6#u64 2#u64])
      (FinishSample.slice [FinishSample.slice [⟨4294967295#u32,3#u64⟩,⟨4294967294#u32,4#u64⟩,⟨2#u32,1#u64⟩]])).match with
  | .ok (sections,placements) => some (sections.val.map fun s : bald_layout_merge_types.OutputSection => s.size.val,placements.val.map fun f : Slice bald_layout_placement.Placement => f.val.map fun p => p.offset.val)
  | _ => none

def InputsCollected := bald_layout_bin_merge_finish.Two.shown

end ShardRegionsCases

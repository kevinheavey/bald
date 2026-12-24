import LayoutBinMergeFinish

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

end ShardRegionsCases

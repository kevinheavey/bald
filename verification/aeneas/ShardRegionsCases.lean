import LayoutBinMergeFinish

/-! Regions of four shards, one of them empty. -/
open Aeneas Aeneas.Std Result bald_layout_bin_merge_finish
namespace ShardRegionsCases

def RegionsLaid : Option (List Nat × Nat) :=
  match (lay_shards 10#u64 (Array.make 4#usize [(5#u64,1#u64),(0#u64,64#u64),(3#u64,8#u64),(7#u64,0#u64)])).match with
  | .ok (bases,stop) => some (bases.val.map fun x : Std.U64 => x.val,stop.val)
  | _ => none

end ShardRegionsCases

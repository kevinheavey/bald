import LayoutScriptOrder

/-! The rank of `.lbss`. -/
open Aeneas Aeneas.Std Result
open bald_layout_script_order
namespace RankBandsCases

def LargeZeros : Option Nat :=
  match (rank.section_rank (Array.make 5#usize [46#u8,108#u8,98#u8,115#u8,115#u8]).to_slice 3#u64 8#u32).match with
  | .ok a => some a.val
  | _ => none

end RankBandsCases

import PeIcfRefine

/-! Observations of folded sections. -/
open Aeneas Aeneas.Std Result bald_pe_icf_refine
namespace FoldCases

/-- The first two nodes are in one class, and the second is the more aligned one. -/
def FoldBest : Option (List Nat) :=
  let word (w : Std.U64) : core.sync.atomic.Atomic Std.U64 (core.sync.atomic.private.Align8 Std.U64) := (w,id)
  match (represent .alone (.from [0#u32,0#u32,2#u32] (by simp; scalar_tac)) (.from [word 73014444030#u64,word 0#u64,word 0#u64] (by simp; scalar_tac))).match with
  | .ok r => some (r.val.map (·.val))
  | _ => none

def FoldRows : Option (List (Nat × Nat)) :=
  let node (i : Std.U32) : bald_pe_icf_types.Node := ⟨⟨i,0#u32⟩,⟨0#u32,0#u32⟩⟩
  match (rows .alone (.from [node 0#u32,node 1#u32,node 2#u32] (by simp; scalar_tac)) (.from [1#u32,1#u32,2#u32] (by simp; scalar_tac))).match with
  | .ok r => some (r.val.map fun p => (p.1.object.val,p.2.object.val))
  | _ => none

end FoldCases

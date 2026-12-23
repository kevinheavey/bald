import ResolveLoadOrder

/-! An object, two members of an archive that is scanned in a second pass
too, and an object that the archive's group reads between the passes. -/
open Aeneas Aeneas.Std Result bald_resolve_load_order
namespace LoadRanksCases

def list {T : Type} (l : List T) (h : l.length ≤ Usize.max := by scalar_tac) : Slice T := Slice.from l h

def visits : Slice bald_resolve_scan_order.Visit :=
  list [⟨2#u32,0#u32,0#u32⟩,⟨4#u32,1#u32,1#u32⟩,⟨4#u32,0#u32,1#u32⟩,⟨4#u32,0#u32,3#u32⟩,⟨4#u32,0#u32,1#u32⟩]

def shown (live : List Bool) (extracted : List Std.Usize) (h : live.length ≤ Usize.max) (g : extracted.length ≤ Usize.max) :
    Option (List Nat) :=
  match (ranks (Slice.from live h) (Slice.from extracted g) (some visits) none).match with
  | .ok (.Ok v) => some (v.val.map (·.val))
  | _ => none

/-- Input 1 is found in the second pass. Inputs 4 and 2 load in one visit, 4 first. -/
def RankPlace := shown [true,true,true,true,true] [4#usize,2#usize,1#usize] (by scalar_tac) (by scalar_tac)
def RankClear := shown [true,false,true,true,false] [2#usize] (by scalar_tac) (by scalar_tac)

def RankPass := RankPlace

end LoadRanksCases

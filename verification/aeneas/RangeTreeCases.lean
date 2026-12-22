import RangeIndex

/-! Overlapping, touching and repeated ranges in one built index. -/
open Aeneas Aeneas.Std Result bald_range_index
namespace RangeTreeCases

def index : Index := ⟨alloc.vec.Vec.from
  [⟨1#usize,9#usize,7#usize,0#usize⟩,⟨2#usize,3#usize,5#usize,0#usize⟩,⟨4#usize,6#usize,5#usize,0#usize⟩,
    ⟨5#usize,8#usize,2#usize,0#usize⟩] (by scalar_tac)⟩

def search (low high : Std.Usize) : Option (List Nat) :=
  match (do
      let (_,built) ← Index.build index 0#usize 4#usize
      Index.overlapping built ⟨low,high⟩).match with
  | .ok r => some (r.val.map UScalar.val)
  | _ => none

def RangeMaximum := search 8#usize 9#usize
def RangeTouch := (search 3#usize 4#usize,search 6#usize 7#usize)
def RangeStart := search 1#usize 5#usize

def RangeOnce := RangeStart

end RangeTreeCases

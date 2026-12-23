import LayoutCommonStorage

/-! Three COMMON symbols from offset 17. -/
open Aeneas Aeneas.Std Result bald_layout_common_storage
namespace CommonPackCases

/-- The offsets, then the end and the alignment of the block. -/
def packed : Option (List Nat × Nat × Nat) :=
  match (pack_checked (Slice.from [(5#u32,31#u64,64#u64),(1#u32,43#u64,128#u64),(6#u32,2#u64,4#u64)]
      (by simp; scalar_tac)) 17#u64 (alloc.vec.Vec.new _)).match with
  | .ok (some (stop,align),out) => some (out.val.map (·.2.val),stop.val,align.val)
  | _ => none

def CommonStep := packed
def CommonAlign := packed

end CommonPackCases

import LayoutCommonStorage

/-! Three COMMON symbols from offset 17, alone and in an output section. -/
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

instance : Foreign Unit := ⟨Unit⟩

private def section_ : bald_layout_merge_types.OutputSection where
  «name» := Slice.from [] (by simp)
  flags := 3#u64
  sh_type := 8#u32
  script_command := none
  align := 8#u64
  size := 17#u64
  entsize := 0#u64
  addr := 0#u64
  lma := 0#u64
  offset := 0#u64
  rank := 0#u16
  mbind_node := 0#u16
  inputs := 1#u8
  script_name_primary := false
  backend_metadata := 0#u8
  script_input_policy := 0#u8

/-- The offsets, and the size and the alignment of the output section. -/
def CommonBlock : Option (List Nat × Nat × Nat) :=
  match (append_block (Slice.from [(5#u32,31#u64,64#u64),(1#u32,43#u64,128#u64),(6#u32,2#u64,4#u64)]
      (by simp; scalar_tac)) section_ (alloc.vec.Vec.new _)).match with
  | .ok (_,new,out) => some (out.val.map (·.2.val),new.size.val,new.align.val)
  | _ => none

end CommonPackCases

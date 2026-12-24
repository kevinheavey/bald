import LayoutDefaultOrder

/-! `arrange` with calls that keep every rank and reverse the order: `.tdata` and `.tbss` with other alignments. -/
open Aeneas Aeneas.Std Result bald_layout_default_order
namespace DefaultOrderCases

private def reversed (order : Slice bald_layout_merge_types.OutputSectionId) : Slice bald_layout_merge_types.OutputSectionId :=
  .from order.val.reverse (by rw [List.length_reverse]; exact order.property)

instance : Foreign Unit where
instance : Calls Unit where
  function0 _ _ order _ _ := ok (reversed order)
  function1 r _ _ _ _ := ok r
  function2 _ _ order _ _ := ok ⟨order⟩
  function3 _ _ _ := ok 30#u32

private def output (flags : Std.U64) (align : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := (Array.make 1#usize [97#u8]).to_slice, flags, sh_type := 1#u32, script_command := none, align, size := 1#u64, entsize := 0#u64
    addr := 0#u64, lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16, inputs := 1#u8, script_name_primary := false
    backend_metadata := 0#u8, script_input_policy := 0#u8 }

private def ranks : core.ops.function.FnOnce Unit Unit (alloc.vec.Vec Std.Usize) := ⟨fun _ _ => ok (alloc.vec.Vec.new _)⟩

/-- The order, and the alignment of each section. -/
def placed (a b c : Std.U64) : Option (List Nat × List Nat) :=
  match (arrange (σ := Unit) ranks (Array.make 3#usize [output 1027#u64 a,output 1027#u64 b,output 3#u64 c]).to_slice
    ⟨false,false,false,false,false,false⟩ 62#u16 false ()).match with
  | .ok (order,outs) => some (order.val.map UScalar.val,outs.val.map fun s => s.align.val)
  | _ => none

/-- The second section starts the block, and gets the alignment of the first one. -/
def ThreadAlign := placed 64#u64 8#u64 1#u64
/-- The third section is not thread-local, so its alignment does not count. -/
def ThreadOnly := placed 8#u64 16#u64 4096#u64

end DefaultOrderCases

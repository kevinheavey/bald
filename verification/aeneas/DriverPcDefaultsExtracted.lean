import LayoutAssignAddresses

/- Checked by verification/driver_pc_defaults.py in both modes.
Use the caller's types and bind the foreign HashMap default explicitly.
All other calls and both result records are the extracted Aeneas code. -/
open Aeneas Aeneas.Std Result bald_layout_assign_addresses
namespace DriverPcDefaults.Extracted
variable {σ : Type} [Foreign σ]

def scriptWith
    (mapDefault : (K V : Type) → {S : Type} → core.default.Default S →
      Result (std.collections.hash.map.HashMap K V))
  : Result bald_layout_assign_state.PreparedScript := do
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default
      (bald_layout_merge_types.OutputSectionId × Std.U64 × Std.U64)
  let hm ←
    mapDefault
      bald_input_types.GlobalId Std.U64
      rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
  let o ←
    core.option.Option.Insts.CoreDefaultDefault.default
      (std.collections.hash.map.HashMap bald_script_expr.AssignId (Option
      bald_script_name.Name))
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default
      bald_layout_script_types.ScriptWrite
  let o1 ←
    core.option.Option.Insts.CoreDefaultDefault.default (alloc.vec.Vec
      bald_elf_abi.Phdr)
  let v2 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default
      bald_layout_script_types.MemoryRegionUsage
  let o2 ←
    core.option.Option.Insts.CoreDefaultDefault.default (alloc.vec.Vec Std.U8)
  let o3 ← core.option.Option.Insts.CoreDefaultDefault.default String
  ok
    {
      arm_exidx_spans := v,
      branch_expressions := hm,
      type_choices := o,
      script_writes := v1,
      script_phdrs := o1,
      script_regions := v2,
      assertion_failure := o2,
      overlap := o3
    }

def blocks
  : Result bald_layout_script_types.BlockBases := do
  let o ←
    core.option.Option.Insts.CoreDefaultDefault.default
      (bald_layout_merge_types.OutputSectionId × Std.U64)
  let v ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.U32 ×
      bald_layout_merge_types.OutputSectionId × Std.U64)
  let v1 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default
      (bald_layout_merge_types.OutputSectionId × Std.U64 × Std.U64)
  ok
    {
      commons := o,
      merged := v,
      eh_frame := (core.default.DefaultU64.default),
      linker_contents := v1
    }

-- LLBC projection of std HashMap.default.base.table.table.items.
def items : Nat := 0

end DriverPcDefaults.Extracted

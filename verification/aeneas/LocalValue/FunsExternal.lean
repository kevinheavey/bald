module
public import LocalValue.Types
@[expose] public section

/-! Fail if an operation outside the proved static cases is reached. -/
open Aeneas Aeneas.Std Result

namespace Locals

def core.mem.maybe_uninit.MaybeUninit.impl.new {T : Type} (x : T) :
    Result (core.mem.maybe_uninit.MaybeUninit T) := ok (some x)

def std.collections.hash.map.HashMap.impl.len {K V S A : Type}
    (m : std.collections.hash.map.HashMap K V S A) : Result Std.Usize := ok m.size

def std.collections.hash.set.HashSet.impl.len {T : Type}
    (s : Aeneas.Std.std.collections.hash.set.HashSet T) : Result Std.Usize :=
  if s.keys.length ≤ Std.Usize.max then ok ⟨BitVec.ofNat _ s.keys.length⟩ else fail .panic

def bald_layout_assign_symbols.unsupported_section_index
    (_ : Std.U16) :
    Result anyhow.Error := fail .panic

def bald_layout_assign_symbols.discarded_section
    (_ : bald_input_types.ObjectFile) (_ : Std.Usize) :
    Result anyhow.Error := fail .panic

def bald_performance_policy.merge.MergePolicy.impl.direct_fragment_search
    (_ : bald_performance_policy.merge.MergePolicy) (_ : Std.Usize) :
    Result Bool := fail .panic

def bald_performance_policy.merge.PRODUCTION :
    Result bald_performance_policy.merge.MergePolicy := fail .panic

def bald_layout_placement.Deletions.impl.remap
    (_ : bald_layout_placement.Deletions) (_ : bald_input_types.InputSectionId) (_ : bald_layout_placement.InputOffset) :
    Result bald_layout_placement.RelaxedOffset := fail .panic

def bald_layout_placement.Placement.impl.merge_map
    (_ : bald_layout_placement.Placement) :
    Result bald_layout_merge_types.MergeMapId := fail .panic

def bald_layout_merge_types.FragMap.impl.map_addr
    (_ : bald_layout_merge_types.FragMap) (_ : Slice bald_layout_merge_types.OutputSection) (_ : Std.U64) :
    Result (core.result.Result Std.U64 anyhow.Error) := fail .panic

def bald_layout_merge_types.FragMap.impl.fragments
    (_ : bald_layout_merge_types.FragMap) :
    Result (Slice bald_layout_merge_types.MergeFrag) := fail .panic

def bald_layout_merge_types.FragMap.impl.first_fragment
    (_ : bald_layout_merge_types.FragMap) :
    Result (Option bald_layout_merge_types.MergeFrag) := fail .panic

def bald_layout_merge_types.FragMap.impl.fragment_count
    (_ : bald_layout_merge_types.FragMap) :
    Result Std.Usize := fail .panic

def SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index
    (_ : Slice bald_layout_merge_types.OutputSection) (_ : bald_layout_merge_types.OutputSectionId) :
    Result bald_layout_merge_types.OutputSection := fail .panic

def bald_layout_merge_types.MergeMapId.impl.index
    (_ : bald_layout_merge_types.MergeMapId) :
    Result Std.Usize := fail .panic

def bald_layout_placement.Deletions.Insts.CoreDefaultDefault.default :
    Result bald_layout_placement.Deletions := ok ⟨⟨0#usize⟩,⟨[]⟩⟩

def bald_layout_script_types.EhFrames.impl.label
    (_ : bald_layout_script_types.EhFrames) (_ : ((Option bald_layout_merge_types.OutputSectionId) × (Slice bald_layout_merge_types.OutputSection))) (_ : bald_input_types.InputSectionId) (_ : Std.U64) :
    Result (Option Std.U64) := fail .panic

end Locals

import LinkBindingGnu

/-! Before any GNU unique definition, the two duplicate policies
agree on every non-unique binding. Both callbacks remain arbitrary. -/
open Aeneas Aeneas.Std Result bald_resolve_binding
open bald_resolve_binding.bald_resolve_types bald_resolve_binding.bald_input_types
namespace LinkBinding.Extracted
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem policies {g : Global} (clean : g.unique = 0#u8) (source : InputSymbolId)
    {binding : Std.U8} (plain : binding ≠ 10#u8) (allow extracted : Bool)
    (load : InputSymbolId → Result Bool) (notify : Displaced → Result Unit) :
    bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) g source binding
        ⟨true,allow⟩ extracted load notify =
      bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) g source binding
        ⟨false,allow⟩ extracted load notify := by
  by_cases weak : binding = 2#u8 <;>
    simp +decide [bald_resolve_binding.select,clean,bald_elf_types.STB_GNU_UNIQUE,
      RANK_STRONG,RANK_WEAK,bald_elf_types.STB_WEAK,plain,weak,UniqueState.SELECTED,UniqueState.NONE,
      UniqueState.is_lost,UniqueState.Insts.CoreCmpPartialEqUniqueState.eq]
  split <;> try rfl
  split <;> simp

open Displaced.previous.closure.Insts

/-- With a weak section first, the same ordinary (non-extracted)
GNU unique input replaces it in GNU mode and loses in LLD mode. -/
theorem weak_first {g : Global} {old : InputSymbolId} (prior : g.def = .Section old)
    (weak : g.rank = 1#u8) (clean : g.unique = 0#u8) (source : InputSymbolId) :
    ∃ lost, UniqueState.lost (UScalar.cast .Usize source.file) = ok lost ∧
      bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) g source 10#u8
        ⟨false,false⟩ false (fun _ => ok false) (fun _ => ok ()) =
        ok (none,{g with «def» := .Section source,rank := 3#u8}) ∧
      bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) g source 10#u8
        ⟨true,false⟩ false (fun _ => ok false) (fun _ => ok ()) =
        ok (none,{g with unique := lost}) := by
  obtain ⟨lost,state⟩ : ∃ x, UniqueState.lost (UScalar.cast .Usize source.file) = ok x := by
    simp [UniqueState.lost,lift]
  refine ⟨lost,state,?_,?_⟩ <;>
    simp +decide [bald_resolve_binding.select,weak,prior,clean,bald_elf_types.STB_GNU_UNIQUE,
      RANK_STRONG,RANK_WEAK,RANK_UNDEF,bald_elf_types.STB_WEAK,UniqueState.SELECTED,UniqueState.NONE,
      UniqueState.is_lost,UniqueState.Insts.CoreCmpPartialEqUniqueState.eq,Displaced.previous,
      FileId.index,state,BuiltinFn,BuiltinFnOnce,core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default]
  simp [UScalar.ofNatCore,Definition.section,
    CoreOpsFunctionFnOnceTupleInputSymbolIdDisplaced,CoreOpsFunctionFnOnceTupleInputSymbolIdDisplaced.call_once]

end LinkBinding.Extracted

module
public import GlobalSlot.Types
@[expose] public section

/-! Fail if an operation outside the proved static cases is reached. -/
open Aeneas Aeneas.Std Result

namespace Slots

def core.mem.maybe_uninit.MaybeUninit.impl.new {T : Type} (x : T) :
    Result (core.mem.maybe_uninit.MaybeUninit T) := ok (some x)

def bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq
    (_ : bald_input_types.GlobalId) (_ : bald_input_types.GlobalId) :
    Result Bool := fail .panic

def bald_input_types.SymbolValue.Insts.CoreCloneClone.clone
    (x : bald_input_types.SymbolValue) :
    Result bald_input_types.SymbolValue := ok x

def bald_layout_types.GlobalSet.impl.contains
    (_ : bald_layout_types.GlobalSet) (_ : bald_input_types.GlobalId) :
    Result Bool := fail .panic

def bald_resolve_types.DynamicSource.Insts.CoreCmpPartialEqDynamicSource.eq
    (_ : bald_resolve_types.DynamicSource) (_ : bald_resolve_types.DynamicSource) :
    Result Bool := fail .panic

def bald_resolve_types.DynamicSource.impl.UNRESOLVED :
    Result bald_resolve_types.DynamicSource := fail .panic

def bald_resolve_types.Global.impl.name
    (_ : bald_resolve_types.Global) :
    Result (Slice Std.U8) := fail .panic

def bald_resolve_types.Resolution.impl.script_symbol
    (_ : bald_resolve_types.Resolution) (_ : bald_input_types.GlobalId) :
    Result (Option bald_resolve_types.ScriptSymbol) := fail .panic

def global_slot.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleShared8CopyRelocationBool.call_once
    (WIDE MIXED_TLS : Bool)
    (_ : global_slot.closure_2.closure WIDE MIXED_TLS) (_ : bald_layout_types.CopyRelocation) :
    Result Bool := fail .panic

end Slots

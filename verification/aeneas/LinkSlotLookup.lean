import GlobalSlot.Funs

/-! The value array may end before the symbol array. A missing entry
is the implicit zero used by the production linker. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types Slots.bald_resolve_types
namespace LinkReference.Slots
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

abbrev index (id : GlobalId) := UScalar.cast .Usize id

variable {c : FileSymbolContext} {g : Global} {id : GlobalId} {v : Std.U64}

theorem get (vs : GlobalValues) (id : GlobalId) :
    GlobalValues.impl.get vs id = ok (vs.val[(index id).val]?.getD 0#u64) := by
  simp [GlobalValues.impl.get, GlobalId.impl.index, alloc.vec.Vec.deref, core.slice.Slice.get,
    core.option.Option.copied, core.option.Option.unwrap_or, SymbolValue.impl.ZERO, index]
  cases vs.val[id.val]? <;> rfl

theorem value (resolved : g.def ≠ .DeferredUndef) (x : Std.U64) :
    Global.impl.value g x = ok (some x) := by
  cases h : g.def <;>
    simp [Global.impl.value, h, core.bool.Bool.then,
      Global.value.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once,
      SymbolValue.impl.resolved_value]
  exact False.elim (resolved h)

end LinkReference.Slots

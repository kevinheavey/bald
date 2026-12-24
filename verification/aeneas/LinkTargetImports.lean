import LinkTargetLookup

/-! Cases in which a preemptible definition precedes the changed table,
a missing name resolves to an import, or the retained image forces a
fallback to a full link. These cases stop before the static writer proof. -/
open Aeneas Aeneas.Std Result
open bald_elf_replace_resolve
namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def imported (i : slots.LinkedImport) (own : Option Pinned) (canonical : Option Std.U64) : Target :=
  ⟨(own.map (·.address)).getD i.address,0#u64,false,i.got.or i.plt_got,some i.index,canonical,
    false,false,false,false,false,none,none⟩

private theorem slotsFor (i : slots.LinkedImport) :
    slots.LinkedImport.impl.address_slot i = ok (i.got.or i.plt_got) := by
  rw [slots.LinkedImport.impl.address_slot,core.option.Option.or,bind_ok]
  cases i.got.or i.plt_got <;> simp [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleU64LinkedSlot.call_once,
    slots.LinkedSlot.constructor]

private theorem addressFor (s : Option slots.LinkedSlot) :
    core.option.Option.map P.Insts.CoreOpsFunctionFnOnceTupleLinkedSlotU64 s
      slots.LinkedSlot.impl.address = ok s := by
  cases s <;> simp [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleLinkedSlotU64.call_once,
    slots.LinkedSlot.impl.address]

private theorem ownFor (q : Query) (p : Option Pinned) :
    core.option.Option.map
      (Bindings.target.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared5PinnedU64
        q.changed q.globals q.imports q.callback) p () = ok (p.map (·.address)) := by
  cases p <;> simp [core.option.Option.map,
    Bindings.target.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared5PinnedU64.call_once]

theorem preemptible {q : Query} {s : Sym} {i : slots.LinkedImport} {p : Option Pinned}
    (sym : External s)
    (preempt : q.imports.preemptible q.context.imports q.key = ok (some i))
    (own : q.changed.named q.context.changed q.key = ok p) :
    q.run s = ok (.Ok (imported i p none)) := by
  enter_lookup sym preempt
  simp only [own,ownFor q,bind_ok,slots.LinkedImport.impl.address,slotsFor,
    addressFor,slots.LinkedImport.impl.index,defaults,lift]
  cases p <;> rfl

theorem imported_fallback {q : Query} {s : Sym} {i : slots.LinkedImport} (sym : External s)
    (preempt : q.imports.preemptible q.context.imports q.key = ok none)
    (own : q.changed.named q.context.changed q.key = ok none)
    (image : q.globals.named q.context.globals q.key = ok none)
    (found : q.imports.get q.context.imports q.key = ok (some i)) :
    q.run s = ok (.Ok (imported i none (if i.address = 0#u64 then none else some i.address))) := by
  enter_lookup sym preempt
  simp only [own,image,found,bind_ok,slots.LinkedImport.impl.address,slotsFor,
    addressFor,slots.LinkedImport.impl.index,defaults,core.option.Option.filter,
    Bindings.target.closure_4.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool.call_once]
  by_cases zero : i.address = 0#u64 <;> simp [zero,imported]

theorem escaped {q : Query} {s g : Sym} (sym : External s)
    (preempt : q.imports.preemptible q.context.imports q.key = ok none)
    (own : q.changed.named q.context.changed q.key = ok none)
    (image : q.globals.named q.context.globals q.key = ok (some g))
    (bound : bounds.data_bound q.key = ok true) (escape : q.callback.call q.escape () = ok true) :
    q.run s = ok (.Err .Bounds) := by
  enter_lookup sym preempt
  simp only [own,image,bind_ok,bound,escape,ite_true]

theorem retained_ifunc {q : Query} {s g : Sym} (sym : External s)
    (preempt : q.imports.preemptible q.context.imports q.key = ok none)
    (own : q.changed.named q.context.changed q.key = ok none)
    (image : q.globals.named q.context.globals q.key = ok (some g))
    (within : Within q) (indirect : tag g = 10#u8) :
    q.run s = ok (.Err (.Unsupported (toStr "an image indirect function needs a full link"))) := by
  enter_lookup sym preempt
  simp only [own,image,bind_ok,kind,ite_eq_left indirect]
  rcases within with h | ⟨h,escape⟩
  · rw [h,bind_ok,ite_eq_right (by decide)]
  · rw [h,bind_ok,ite_eq_left rfl,escape,bind_ok,ite_eq_right (by decide)]

end LinkReference.Binding

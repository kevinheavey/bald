import Aeneas
import DriverNoDynamicInfoProjection
import Control_bald_layout_script_input_order

/-! The frame ID fields from DynShape to the synthetic fields borrowed
by the writer. The empty script iterator is the only mutable borrow of
the first local on this path. This is a projection of the named moves
and the normal call sites, with the same intervening-call and phase
handoff boundary as DriverNoDynamicInfoProjection.

Additional manifest for scripts/aeneas-control.sh control_program
layout-script-input-order hosts bald_layout_script_input_order::own::script_hosts
-/
open Aeneas Aeneas.Std Aeneas.Control Aeneas.Control.Data
open Control_bald_layout_script_input_order Control_bald_layout_assign_sections
open Control_bald_layout_assign_finish
namespace LinkReference.Equivalence.DriverWriterFrameJoin
open DriverNoDynamicInfo (field localName moved)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def block (p : Aeneas.Control.Program) (n : Nat) := p[n]?.join

/-- At the empty slice, IterMut::next returns None. Check every
operation of this entry-to-return path, including the two borrows. -/
def emptyPlans (p : Aeneas.Control.Program) : Bool := Id.run do
  let some ⟨[.assign "_5" "move _2",.call "_4" first],.jump 1⟩ := block p 0 | return false
  let some ⟨[.assign "_6" "move _4"],.jump 2⟩ := block p 1 | return false
  let some ⟨[.assign "_9" "&mut _6",.assign "_8" "&two-phase-mut (*_9)",.call "_7" next],.jump 3⟩ :=
    block p 2 | return false
  let some ⟨[],.switch (.variant "_7") arms _⟩ := block p 3 | return false
  let some pc := arms.lookup "core::option::Option::None" | return false
  let some ⟨[.assign "_0" "()"],.ret⟩ := block p pc | return false
  return first == "core::slice::iter::{impl core::iter::traits::collect::IntoIterator<&'a mut T, core::slice::iter::IterMut<'a, T>> for &'a mut [T]}::into_iter<'78, bald_layout_script_types::ScriptSecPlan>(move _5)" &&
    next == "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a mut T> for core::slice::iter::IterMut<'a, T>}::next<'83, '87, bald_layout_script_types::ScriptSecPlan>(move _8)"

def stores (prepare finish : Table) : Bool :=
  let synthetic := localName "_1958" "_1940"
  at? prepare 133 "_190" == some (.use (.copy "_6.9" .other)) &&
  at? prepare 133 "_191" == some (.use (.copy "_6.10" .other)) &&
  at? prepare 142 "_218" == some (.other "&mut _190") &&
  at? prepare 142 "_217" == some (.other "&two-phase-mut (*_218)") &&
  at? prepare 142 "_210" == some (.call "bald_layout_script_input_order::own::script_hosts"
    [.move "_211" .other,.move "_213" .other,.move "_217" .other]) &&
  field prepare 1130 (localName "_1921" "_1903") 2 == some (.move synthetic .other) &&
  moved finish 0 "_10" "_2.prepared" && moved finish 0 "_23" "_10.synthetic" &&
  field finish 237 "_285" 3 == some (.move "_341" .other)

abbrev Slot := Option Std.U32

/-- Read the operand of each synthetic constructor. Keep distinct
inputs even when both are present. A missing move is a failed projection. -/
def slotValue (prepare finish : Table) (i : Nat) (frame hdr : Slot) : Option Slot := do
  let .copy label .other ← field finish 206 "_341" i | none
  let target ← if label == "_23.eh_sec" then some 9 else if label == "_23.eh_hdr_sec" then some 10 else none
  let .move localId .other ← field prepare 1119 (localName "_1958" "_1940") target | none
  let .use (.copy src .other) ← at? prepare 1119 localId | none
  if src == "_190" then some frame else if src == "_191" then some hdr else none

def storeIds (ids : Slot × Slot) : Option (Slot × Slot) := do
  guard (emptyPlans fn_hosts && stores data_fn_prepare data_fn_finish)
  let getId := fun i => slotValue data_fn_prepare data_fn_finish i ids.1 ids.2
  return (← getId 9,← getId 10)

theorem hosts : emptyPlans fn_hosts = true := by decide +kernel
theorem copies : stores data_fn_prepare data_fn_finish = true := by decide +kernel

theorem copied (ids : Slot × Slot) : storeIds ids = some ids := by
  unfold storeIds
  rw [hosts,copies]
  rfl

#print axioms hosts
#print axioms copies
#print axioms copied
end LinkReference.Equivalence.DriverWriterFrameJoin

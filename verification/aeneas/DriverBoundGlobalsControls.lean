import DriverBoundGlobals
import DriverUndefinedCopyControls

/-! Run the real diagnosis on the return projection with both kinds of
growth. AssignedNamesCases provides a name table with no initial hits. -/
open Aeneas Aeneas.Std Result bald_resolve_assign DriverUndefinedCopy
open bald_undefined_diagnose.DriverProductionEligibility
open bald_undefined_diagnose.DriverDiagnosticRoom
open LinkReference.Equivalence.DriverFinishFields (decode)
open private callbacks from DriverUndefinedCopyControls
open private inputs resolution from DriverDiagnosticRoomControls
namespace DriverBoundGlobals.Controls
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def observe (bounds forced : Bool) : Option (Nat × List Nat × Nat × Bool × Nat) := do
  let more := if forced then Slice.from [alloc.vec.Vec.new Std.U8] (by scalar_tac) else Slice.new _
  let plan : order.Plan := ⟨bounds,Slice.from [("a",5#u64)] (by scalar_tac),more⟩
  -- GlobalValues.set writes the numeric definition at slot zero or three.
  let .ok zero := (bald_input_types.SymbolValue.resolved 0#u64).match | none
  let values := alloc.vec.Vec.from [zero,zero,zero,zero] (by scalar_tac)
  let .ok (_,_,gs,_,t) := (order.settle (hooks callbacks) () ⟨alloc.vec.Vec.new _,none⟩
    (alloc.vec.Vec.new _) values () plan ⟨[],0,alloc.vec.Vec.new _⟩).match | none
  let shell := resolution (alloc.vec.Vec.from [99#u32] (by scalar_tac)) 0#usize 0#u32
  let res ← (decode Control_bald_resolve_run.data_fn_finish).bind
    (read (σ := Unit) rfl shell gs t.undefined)
  guard (t.core == ids res.undefined && checkedPrefix res)
  guard ((res.globals.val.take t.first).all fun g =>
    match g.def with | .LinkerDefined => g.rank == 3#u8 | _ => false)
  let .ok cs := (bald_undefined_diagnose.bald_undefined_collect.candidates.undefined_candidates
    res.globals.deref (res.undefined.deref,res.undefined_tail) res.start_stop_defined.deref
    ⟨false,false,false,false⟩).match | none
  if ready res then
    let .ok (.Ok (),_,_) :=
      (bald_undefined_diagnose.diagnose_live_undefined .alone () res inputs).match | none
    pure ()
  return (t.first,ids res.undefined,res.undefined_tail.val,ready res,cs.val.length)

-- A numeric definition after reset still gets an ID. A fresh forced
-- reference must be found even when all three bounds were skipped.
#guard observe false false == some (0,[0],1,true,0)
#guard observe true false == some (3,[3],4,true,0)
#guard observe true true == some (3,[3,4],5,false,1)
end DriverBoundGlobals.Controls

import DriverUndefinedCopyPrefix
import AssignedNamesCases
import ShardListsCases
import DriverDiagnosticRoomControls

/-! One old candidate receives a numeric definition. In GNU mode the
three new bounds precede the reset. A later forced request must follow
the stale ID, with no entry for any of the bounds. -/
open Aeneas Aeneas.Std Result bald_resolve_assign
open bald_undefined_diagnose.DriverDiagnosticRoom
open bald_undefined_diagnose.DriverProductionEligibility
open bald_resolve_shard_state (ShardLists)
open LinkReference.Equivalence.DriverFinishFields (decode)
open private resolution from DriverDiagnosticRoomControls
namespace DriverUndefinedCopy.Controls
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

-- The one-letter spelling is already interned at slot zero.
local instance names : Calls Unit :=
  { (inferInstance : Calls Unit) with
    function4 := fun _ _ _ _ n => ok (if n.val = 1 then some 0#u32 else none) }

-- Record the vector actually passed to classification, independently
-- of the vector returned by resolve_finish.
private def observer : order.Others (σ := Unit) (List Nat) where
  target_bounds s sh gs xs := ok (sh,gs,s,xs)
  before_numbers s a sh gs v := ok (a,sh,gs,s,v)
  before_forced s a sh gs v := ok (a,sh,gs,s,v)
  after_forced s a sh gs v := ok (a,sh,gs,s,v)
  bind s sh gs v := ok (sh,gs,s,v)
  «alias» s sh gs v _ := ok (sh,gs,s,v)

private def callbacks : CallsOn Unit (List Nat) where
  other := observer
  classify w := { observer with bind := fun _ sh gs v => ok (sh,gs,ids w,v) }

private def run (bounds forced : Bool) : Option (List Nat × Nat × Bool × Bool) := do
  let .ok lists := (ShardLists.gather (σ := Unit)
    (Slice.from [ShardListsCases.shard false [0#u32] [] (by simp)] (by scalar_tac))).match | none
  let .ok g := (bald_resolve_types.Global.undefined (σ := Unit) (Slice.new Std.U8)).match | none
  let .ok zero := (bald_input_types.SymbolValue.resolved 0#u64).match | none
  let more := if forced then Slice.from [alloc.vec.Vec.new Std.U8] (by scalar_tac) else Slice.new _
  let plan : order.Plan := ⟨bounds,Slice.from [("a",5#u64)] (by scalar_tac),more⟩
  let .ok (_,_,gs,_,t) := (order.settle (hooks callbacks) () ⟨alloc.vec.Vec.new _,none⟩
    (alloc.vec.Vec.from [g] (by scalar_tac)) (alloc.vec.Vec.from [zero] (by scalar_tac))
    () plan ⟨[],1,lists.undefined⟩).match | none
  let shell := resolution (alloc.vec.Vec.from [99#u32] (by scalar_tac)) 0#usize 0#u32
  let res ← (decode Control_bald_resolve_run.data_fn_finish).bind
    (read (σ := Unit) rfl shell gs t.undefined)
  guard (t.core == ids res.undefined)
  let some x := res.globals.val[0]? | none
  let .Absolute v _ _ _ := x.def | none
  guard (v.val == 5 && x.rank.val == 3)
  return (ids res.undefined,res.undefined_tail.val,checkedPrefix res,ready res)

#guard run false false == some ([0],1,true,true)
#guard run true false == some ([0],4,true,true)
#guard run false true == some ([0,1],2,true,false)
#guard run true true == some ([0,4],5,true,false)

-- The projection must not wrap a GlobalId at the unchecked cast.
theorem overflow : extend (alloc.vec.Vec.new _) (2^32) (2^32+1) = fail .panic := by
  unfold extend
  rw [dite_eq_right]
  intro h
  exact Nat.lt_irrefl _ (h (2^32) (List.mem_range'_1.mpr (by omega)))

#print axioms overflow
end DriverUndefinedCopy.Controls

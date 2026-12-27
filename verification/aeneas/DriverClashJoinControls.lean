import DriverClashJoin
import DriverClashesBridgeJoint
import ShardListsCases

/-! Execute the same two-object GNU walk through collection, publication
and the projected bind. Keep the successful continuation fixed. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases DriverClashesBridge
namespace LinkReference.Equivalence.DriverClashJoin.Controls
open DriverProductionDuplicate DriverMergeErrorExtract

private def worker (flags : Std.U32) : Worker Unit Unit Unit where
  T := Option (bald_resolve_types.Global (σ := Unit))
  inst := { table with
    number := fun state f _ =>
      ok (⟨if f = 0#usize then 1#usize else 2#usize,0#u32,false⟩,state) }
  t := none
  sections := list []
  notes := ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩
  start := Production.start 1#u16 1#u16 flags 0#u32
  names := fun _ => Sample.x
  frame := ShardListsCases.shard false [] [] (by simp)

private def check (flags : Std.U32) (warnings : Option Unit) :
    Option (List Bool × List Bool × Option Nat) := do
  let i := Walk.inputs 1#u16 1#u16 flags 0#u32
  let items := Drain.work (.from [()] (by scalar_tac)) [()] [()]
  let raw ← got (bald_par.each (fun _ => ((worker flags).job i).call) items.val)
  let suffix := fun l k j : Nat => if (l,k,j) = (7,0,0) then " at x" else "wrong slot"
  let rows := Drain.shard_out warnings false 7 suffix raw
  let sort : Permute _ := fun es => ⟨es,.refl _⟩
  let bound := projectedBind (fun _ => sort) (fun _ => []) (fun _ => rows)
    DriverFinishBridge.errors (fun _ => some []) (fun _ => some 7) ()
  let emitted := raw.flatMap DriverFinishBridge.errors
  let sent := resolve_finish sort [] (rows.map DriverFinishBridge.errors) []
  let checks := match sent with
    | none => []
    | some (passed,es) => es.map fun e =>
        !passed && isDuplicate e && emitted.map (·.message ++ " at x") == [e.message]
  return (emitted.map isDuplicate,checks,bound)

#guard check 0#u32 none == some ([true],[true],none)
#guard check 0#u32 (some ()) == some ([true],[],some 7)
#guard check 32#u32 none == some ([],[],some 7)

/-- Change only the warning edge on the very same collection. With no
other errors and a successful continuation this reverses the result. -/
theorem warning {i : Between} {ρ σ τ υ : Type} [bald_resolve_shard_state.Foreign ρ]
    [bald_resolve_walk.Foreign σ] [reporter_walk.Foreign τ] [reporter_walk.Calls τ]
    [bald_output_apply_types.Foreign υ] (b : Bindings i ρ) {x : i.Settings}
    {us : List i.Object} {d : i.Dropped} {w : i.Winners} {result : i.Binding}
    (s : Site σ τ (b.collected w)) (parse : i.Object → BaldStage.Parsed υ)
    (offers : Pair b s parse us) (initial : b.initial w = [])
    (early : b.earlier x us d w = some []) (late : b.later x us d w = some result) :
    let changed := fun w =>
      let a := b.collected w
      Drain.shard_out (some ()) a.empty a.limit a.text a.v.val
    b.calls.bind x us d w = none ∧
      (DriverFinishBridge.withFinish b.c b.sort b.initial changed b.earlier b.later).bind
        x us d w = some result := by
  intro changed
  refine ⟨(bind_none b s parse offers).1,?_⟩
  apply (DriverFinishBridge.success (b.sort x us d) b.initial changed
    (b.earlier x us d) (b.later x us d) w result).mpr
  refine ⟨early,initial,?_,late⟩
  intro row mem
  obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp mem
  have h := List.getElem?_eq_some_iff.mp atK
  have lt := h.choose
  dsimp only [changed] at lt
  rw [Drain.count] at lt
  obtain ⟨_,found,empty⟩ := Drain.drained (b.collected w).empty (b.collected w).limit
    (b.collected w).text (List.getElem?_eq_getElem lt)
  exact Option.some.inj (found.symm.trans atK) ▸ empty

#print axioms warning
end LinkReference.Equivalence.DriverClashJoin.Controls

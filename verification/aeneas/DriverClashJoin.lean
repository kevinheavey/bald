import DriverClashJoinShard
import DriverFinishBridgeBind

/-! Bind and refuse at the reached winner. The finish input is computed
from the collection, and the error in the permutation is the error traced
to a successful GNU push, with exactly the suffix at its two indices. -/
namespace LinkReference.Equivalence.DriverClashJoin
open LinkRoutes DriverProductionDuplicate DriverMergeErrorExtract DriverClashesBridge
open bald_resolve_shard_state.bald_args_diagnostics (ResolveError)
open private pair from DriverProductionDuplicate

structure Bindings (i : Between) (ρ : Type) [bald_resolve_shard_state.Foreign ρ] where
  c : Calls i.types
  sort : i.Settings → List i.Object → i.Dropped → i.Winners → Permute ResolveError
  initial : i.Winners → List ResolveError
  collected : i.Winners → Collection ρ
  earlier : i.Settings → List i.Object → i.Dropped → i.Winners → Option (List ResolveError)
  later : i.Settings → List i.Object → i.Dropped → i.Winners → Option i.Binding

variable {i : Between} {ρ σ τ υ : Type} [bald_resolve_shard_state.Foreign ρ]
  [bald_resolve_walk.Foreign σ] [reporter_walk.Foreign τ] [reporter_walk.Calls τ]
  [bald_output_apply_types.Foreign υ] (b : Bindings i ρ)

def Bindings.calls : Calls i.types :=
  DriverFinishBridge.withFinish b.c b.sort b.initial (fun w => (b.collected w).rows)
    b.earlier b.later

variable {x : i.Settings} {us : List i.Object} {d : i.Dropped} {w : i.Winners}
  (s : Site σ τ (b.collected w)) (parse : i.Object → BaldStage.Parsed υ)

/-- Distinct file/symbol occurrences of the same interned name. -/
def Pair (objs : List i.Object) : Prop :=
  ∃ id f j g k, Located (objs.map parse) s.inputs s.on id f j ∧
    Located (objs.map parse) s.inputs s.on id g k ∧ (f,j) ≠ (g,k)

/-- Earlier failure can bypass delivery. Any reached final check sees
this very payload, including when the permutation contains equal errors. -/
def Delivery (settings : i.Settings) (objs : List i.Object) (drop : i.Dropped) : Prop :=
  let a := b.collected w
  ∃ run : Run s.inputs s.on a.rows, run.index = s.q.1 ∧
    ∃ j e, Origin s run j e ∧ ∀ extra, b.earlier settings objs drop w = some extra →
      ∃ sent, resolve_finish (b.sort settings objs drop w) (b.initial w)
        (a.rows.map DriverFinishBridge.errors) extra = some (false,sent) ∧
        sent.Perm (b.initial w ++ a.rows.flatMap DriverFinishBridge.errors ++ extra) ∧
        a.enrich s.q.1 j (Production.error e) ∈ sent

theorem bind_none (offers : Pair b s parse us) :
    b.calls.bind x us d w = none ∧ Delivery b s x us d := by
  obtain ⟨id,f,j,g,k,left,right,ne⟩ := offers
  have two := pair left.member right.member ne
  obtain ⟨run,index,n,e,origin⟩ := joined s two
  let rows := fun w => (b.collected w).rows
  refine ⟨DriverFinishBridge.bind_none b.c b.sort b.initial rows b.earlier b.later run two,
    run,index,n,e,origin,?_⟩
  intro extra ok
  obtain ⟨_,_,_,_,dup,_,atError⟩ := origin
  have hit : true ∈ kinds run.shard :=
    List.mem_map.mpr ⟨_,List.mem_of_getElem? atError,by
      simp [Collection.enrich, Production.error, dup, isDuplicate]⟩
  obtain ⟨sent,eq,perm,_,_⟩ := DriverFinishBridge.delivered (b.sort x us d) b.initial
    rows (b.earlier x us d) (b.later x us d) w run.found hit extra ok
  exact ⟨sent,eq,perm,perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨run.shard,List.mem_of_getElem? run.found,List.mem_of_getElem? atError⟩)))⟩

theorem refused {fs : CoreLink.Files} {args : List String} {paths}
    (cmd : Ideal.command b.calls fs args = some (x,paths))
    (objects : Ideal.objects b.calls fs args = some us)
    (dropped : Ideal.dropped b.calls fs args = some d)
    (wins : Ideal.winners b.calls fs args = some w)
    (offers : Pair b s parse us) :
    Ideal.binding b.calls fs args = none ∧ (driven b.calls).link fs args = none ∧
      Delivery b s x us d := by
  obtain ⟨bound,delivered⟩ := bind_none (x := x) (d := d) b s parse offers
  have failed : Ideal.binding b.calls fs args = none := by
    simp only [Ideal.binding,cmd,Option.bind_eq_bind,objects,dropped,wins]
    exact bound
  refine ⟨failed,?_,delivered⟩
  rw [driven_link]
  apply link_none_inputs
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro p ok
  have reached := (known ok).2.2.1
  rw [failed] at reached
  cases reached

#print axioms bind_none
#print axioms refused
end LinkReference.Equivalence.DriverClashJoin

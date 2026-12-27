import DriverClashJoin
import DriverClashNativeBases

/-! Keep the actual ordered argument of definition_errors. A permutation
of just the duplicate bits would lose the message, location and suffix. -/
namespace LinkReference.Equivalence.DriverClashNative
open DriverClashJoin DriverMergeErrorExtract DriverClashesBridge DriverProductionDuplicate
open bald_resolve_shard_state.bald_args_diagnostics (ResolveError)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

abbrev Pushes (i : Between) :=
  i.Settings → List i.Object → i.Dropped → i.Winners → List ResolveError

variable {i : Between} {ρ σ τ ε R : Type} [bald_resolve_shard_state.Foreign ρ]
  [bald_resolve_walk.Foreign σ] [reporter_walk.Foreign τ] [reporter_walk.Calls τ]
  (b : Bindings i ρ) (extra : Pushes i)

/-- Static GNU, non-relocatable. Parameterize the pushes between merge and
sort, including the possibility of unrelated errors. -/
def reached : Bindings i ρ :=
  { b with earlier := fun x us d w => some (extra x us d w) }

variable {x : i.Settings} {us : List i.Object} {d : i.Dropped} {w : i.Winners}
  (s : Site σ τ (b.collected w))

theorem preflight : (reached b extra).earlier x us d w =
    (bases Control_bald_elf_reserved_symbols.fn_bases false false).map (fun _ => extra x us d w) := by
  simp only [reached,staticBases]
  rfl

/-- Reuse a delivery even if its original earlier call failed. Origin
records the actual push independently of that conditional continuation. -/
theorem specialize (h : Delivery b s x us d) : Delivery (reached b extra) s x us d := by
  obtain ⟨run,index,j,e,origin,_⟩ := h
  refine ⟨run,index,j,e,origin,?_⟩
  intro more ok
  obtain ⟨_,_,_,_,dup,_,atError⟩ := origin
  have hit : true ∈ kinds run.shard :=
    List.mem_map.mpr ⟨_,List.mem_of_getElem? atError,by
      simp [Collection.enrich, Production.error, dup, isDuplicate]⟩
  obtain ⟨sent,eq,perm,_,_⟩ := DriverFinishBridge.delivered (b.sort x us d) b.initial
    (fun v => (b.collected v).rows) ((reached b extra).earlier x us d)
    (b.later x us d) w run.found hit more ok
  exact ⟨sent,eq,perm,perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨run.shard,List.mem_of_getElem? run.found,List.mem_of_getElem? atError⟩)))⟩

def finish (x : i.Settings) (us : List i.Object) (d : i.Dropped) (w : i.Winners) :=
  resolve_finish (b.sort x us d w) (b.initial w)
    ((b.collected w).rows.map DriverFinishBridge.errors) (extra x us d w)

/-- Both foreign leaves are explicit. The receiver is captured by render. -/
def report (render : List ResolveError → Bool → String) (resolution : String → ε)
    (later : Unit → Except ε R) : Option (Bool × List ResolveError) → Except ε R
  | some (lld,es) => .error (resolution (render es lld))
  | none => later ()

def Sent (x : i.Settings) (us : List i.Object) (d : i.Dropped) (sent : List ResolveError) : Prop :=
  let a := b.collected w
  finish b extra x us d w = some (false,sent) ∧
    sent.Perm (b.initial w ++ a.rows.flatMap DriverFinishBridge.errors ++ extra x us d w) ∧
    ∃ run : Run s.inputs s.on a.rows, run.index = s.q.1 ∧
      ∃ j e, Origin s run j e ∧ a.enrich s.q.1 j (Production.error e) ∈ sent

theorem payload (h : Delivery b s x us d) :
    ∃ sent, Sent b extra s x us d sent ∧ (reached b extra).calls.bind x us d w = none := by
  obtain ⟨run,index,j,e,origin,deliver⟩ := specialize b extra s h
  have pass := preflight b extra (x := x) (us := us) (d := d) (w := w)
  rw [staticBases] at pass
  obtain ⟨sent,eq,perm,member⟩ := deliver (extra x us d w) pass
  refine ⟨sent,⟨eq,perm,run,index,j,e,origin,member⟩,?_⟩
  change finish b extra x us d w = some (false,sent) at eq
  unfold finish at eq
  simp only [Bindings.calls,DriverFinishBridge.withFinish,projectedBind,reached,
    Option.bind_eq_bind,Option.bind_some,eq]

#print axioms preflight
#print axioms specialize
#print axioms payload
end LinkReference.Equivalence.DriverClashNative

import DriverIndexedClashSite

/-! Use the same command, eager expansion, materialization, COMDAT
and shard calls as the driver whose bind field is withFinish. -/
namespace LinkReference.Equivalence.DriverIndexedClash
open DriverClashJoin LinkRoutes
open DriverProductionRoot DriverProductionRoot.Bald
open DriverGnuDomain (argv inv)

variable {ρ σ υ : Type} [bald_resolve_shard_state.Foreign ρ]
  [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ] [bald_output_apply_types.Foreign υ]
  {i : BaldStage.Inner} {r : DriverReadJoin.Reader σ υ} {cmd : DriverReadJoin.Command}
  {fs : CoreLink.Files} {paths : List String} {strip : Bool} {x : BaldStage.Settings}
  {raw : Inputs (BaldStage.Parsed υ)}

abbrev Stage (i : BaldStage.Inner) (υ : Type) [bald_output_apply_types.Foreign υ] :=
  between (i.types υ)

structure Reached {j : Between} (b : Bindings j ρ) (fs : CoreLink.Files) (args : List String)
    (x : j.Settings) (raw : j.Inputs) (us : List j.Object) (d : j.Dropped) (w : j.Winners) : Prop where
  command : Ideal.command b.calls fs args = some (x,raw)
  objects : Ideal.objects b.calls fs args = some us
  dropped : Ideal.dropped b.calls fs args = some d
  wins : Ideal.winners b.calls fs args = some w

theorem reached (b : Bindings (Stage i υ) ρ)
    (tail : Calls (i.types υ)) (frontEnd : b.c = production (DriverReadJoin.source r cmd) tail)
    (command : cmd inv fs (argv strip paths) = some (x,paths))
    (batch : DriverReadJoin.Batch r cmd i fs x paths raw)
    {d : i.Dropped} {z : i.Shards}
    (comdat : b.calls.comdat x (raw.map Raw.object) = some d)
    (globals : b.calls.globals x (raw.map Raw.object) = some z) :
    Reached b fs (argv strip paths) x raw (raw.map Raw.object) d
      (b.calls.winners x (raw.map Raw.object) d z) := by
  have start : Ideal.command b.calls fs (argv strip paths) = some (x,raw) := by
    change b.c.openInputs _ _ = _
    rw [frontEnd]
    change openInputs (front i (DriverReadJoin.source r cmd)) _ _ = _
    unfold openInputs
    have h : (front i (DriverReadJoin.source r cmd)).command fs (argv strip paths) = _ := command
    rw [h]
    change (expand (front i (DriverReadJoin.source r cmd)) fs x paths).map (x,·) = _
    rw [batch.run]; rfl
  have objs : Ideal.objects b.calls fs (argv strip paths) = some (raw.map Raw.object) := by
    simp only [Ideal.objects,Ideal.raw,start,Option.bind_eq_bind]
    change (b.c.select fs x raw >>= fun us => us.mapM b.c.parse) = _
    rw [frontEnd]
    exact materialized _ tail raw
  have drop : Ideal.dropped b.calls fs (argv strip paths) = some d := by
    simp only [Ideal.dropped,start,objs,Option.bind_eq_bind]
    exact comdat
  refine ⟨start,objs,drop,?_⟩
  simp only [Ideal.winners,Ideal.shards,start,objs,drop,Option.bind_eq_bind]
  change (b.calls.globals x (raw.map Raw.object) >>= fun z => some (b.calls.winners x (raw.map Raw.object) d z)) = _
  rw [globals]; rfl

/-- This branch needs neither a worker nor a reported error. -/
theorem earlier {j : Between} {b : Bindings j ρ} {args : List String}
    {y : j.Settings} {rs : j.Inputs} {us : List j.Object} {d : j.Dropped} {w : j.Winners}
    (h : Reached b fs args y rs us d w)
    (error : b.earlier y us d w ≠ some [] ∨ b.initial w ≠ []) :
    b.calls.bind y us d w = none ∧ Ideal.binding b.calls fs args = none ∧
      (driven b.calls).link fs args = none := by
  have stop : b.calls.bind y us d w = none := by
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro v ok
    have clean := (DriverFinishBridge.success (b.sort y us d) b.initial
      (fun a => (b.collected a).rows) (b.earlier y us d) (b.later y us d) w v).mp ok
    exact error.elim (· clean.1) (· clean.2.1)
  have failed : Ideal.binding b.calls fs args = none := by
    simp only [Ideal.binding,h.command,Option.bind_eq_bind,h.objects,h.dropped,h.wins]
    exact stop
  refine ⟨stop,failed,?_⟩
  rw [driven_link]
  apply link_none_inputs
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro p ok
  have ran := (known ok).2.2.1
  rw [failed] at ran
  cases ran

#print axioms reached
#print axioms earlier
end LinkReference.Equivalence.DriverIndexedClash

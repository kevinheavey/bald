import DriverProductionRefusalRoot
import DriverProductionEligibilityTables

/-! The actual diagnostic output and its local projection in the driver.
A passing guard says nothing about whether scanning succeeds. -/
namespace LinkReference.Equivalence.DriverDiagClosed
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal
open bald_undefined_collect.candidates (undefined_candidates)
open DriverProductionEligibility (ShardTable)
open bald_resolve_shard_state (ShardLists ShardOut Placed)

variable {δ β : Type} [Foreign δ] [bald_resolve_shard_state.Foreign β]

/-- The remaining index handoff from Rest. The old count is supplied by
the size of the merged table. No bounds or prefix invariant on IDs. -/
structure Gathered (j : Job δ) (first : Nat) (tables : List (ShardTable β))
    (out : Slice (ShardOut (σ := β))) (lists : ShardLists) : Prop where
  placed : Placed 0 tables out.val
  gather : ShardLists.gather out = ok lists
  size : (tables.flatMap (·.val)).length = first
  indices : (j.res.undefined.val.map fun id => (show Std.U32 from id).val) =
    (lists.undefined.val.map fun id => (show Std.U32 from id).val) ++
      List.range' first (j.res.globals.val.length - first)

variable [Calls δ] {j : Job δ}

/-- All three observations are about the identical job. In particular,
the Rust result is not inferred from an accepting fallback. -/
structure Success (j : Job δ) : Prop where
  candidates : undefined_candidates j.res.globals.deref (j.res.undefined.deref,j.res.undefined_tail)
    j.res.start_stop_defined.deref ⟨j.args.relocatable,false,false,false⟩ = ok (alloc.vec.Vec.new _)
  call : j.call = ok (.Ok (),j.res,fun later => { j.res with file_globals := later.file_globals })
  observed : observe (some j) = .returned (.ok ())

theorem success (h : Clear j) : Success j := by
  obtain ⟨all,ids⟩ := Bool.and_eq_true_iff.mp h.ready
  refine ⟨?_,DriverPositiveDiag.serial h.required j.diagnostics j.res j.args h.gnu h.fixed
    h.exe h.empty h.ready,h.success⟩
  exact DriverPositiveDiag.noCandidates rfl rfl
    (fun g mem => (DriverPositiveDiag.quiet_iff g).mp
      (List.all_eq_true.mp all g (by simpa [alloc.vec.Vec.deref] using mem)))
    (fun id mem => by simpa [alloc.vec.Vec.deref] using
      of_decide_eq_true (List.all_eq_true.mp ids id (by simpa [alloc.vec.Vec.deref] using mem)))
    j.res.undefined_tail

/-- In particular no returning live missing PC32 hit can coexist with
this result. Completion follows from success itself. -/
theorem Success.noHit (h : Success j) : ¬Nonempty (Hit j) := by
  rintro ⟨hit⟩
  obtain ⟨_,bad⟩ := hit.error ⟨_,_,_,h.call⟩
  rw [h.observed] at bad
  cases bad

variable {i : Between} {calls : LinkRoutes.Calls i.types}
  {x : LinkRoutes.Program i.types} {read : Read i δ}

/-- Also usable on existing calls that project this one job. -/
theorem Success.wired (h : Success j) (wire : Wired calls read x) (job : read x = some j) :
    calls.undefined x.settings x.files x.binding x.live = some () ∧
    (driven calls).scan x = LinkRoutes.Stage.slots calls x (LinkRoutes.Stage.last calls x) := by
  have yes : calls.undefined x.settings x.files x.binding x.live = some () :=
    wire (.ok ()) (by rw [job]; exact h.observed)
  exact ⟨yes,by simp [driven,yes]; rfl⟩

theorem Success.gate (h : Success j) {fs args}
    (reached : LinkRoutes.Stage.inputs calls fs args = some x) (job : read x = some j) :
    let next := connect calls read
    LinkRoutes.Stage.inputs next fs args = some x ∧
    run calls read x = .ok () ∧ next.undefined x.settings x.files x.binding x.live = some () ∧
    (driven next).scan x = LinkRoutes.Stage.slots next x (LinkRoutes.Stage.last next x) := by
  refine ⟨(sameInputs calls read fs args).trans reached,?_,h.wired (connected calls read x) job⟩
  rw [run,job,h.observed]
  rfl

#print axioms success
#print axioms Success.noHit
#print axioms Success.wired
#print axioms Success.gate
end LinkReference.Equivalence.DriverDiagClosed

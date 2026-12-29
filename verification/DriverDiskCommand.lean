import DriverScopeJoin
import DriverCallerSelection

/-! The direct command boundary on the stripped ld.bfd scope. The
reference prefix computes the context for the worker comparison. The
native front below continues to use DriverCallerSelection.projected.
In particular, a native expansion error still gives no command. -/
namespace LinkReference.Equivalence.DriverDiskCommand
open CoreLink (Files Snapshot)
open LinkEvaluate (go go_bind go_is ok_bind)
open LinkRoutes (Types Calls)
open DriverProductionRoot (Front calls expand)
open DriverProductionObserve (Native serialGroups paths groups)
open DriverScopeJoin (Caller Execution)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads)
open DriverUnifiedScope (InputKind)
open DriverRouteEvidence.Witness (j1 src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

abbrev Context := Command.Job × ScriptSource.State × SystemLink.Options

/-- Keep the retained job as well as the script reader's resolved inputs
and the options computed for its detected machine. -/
noncomputable def context (args : List String) : Snapshot Context := do
  let job ← (do (← DriverGnuDomain.inv.interpret args).job.retained : Snapshot Command.Job)
  return (job,← DriverStripParity.prepare job)

variable {fs disk : Files} {k : InputKind}

theorem prepared (h : Reads fs k) :
    go (context argv) fs = .ok (j1,src,o1) := by
  have job : go (DriverStripParity.job true paths) fs = .ok j1 := by
    rw [DriverStripParity.exactJob (strip := true) h.domain,go_is]
    exact congrArg Except.ok DriverRouteEvidence.Witness.job_
  have start : go (DriverStripParity.prepare j1) fs = .ok (src,o1) := by
    unfold DriverStripParity.prepare
    simp only [go_bind,h.front.source,ok_bind,h.front.target,h.front.settings]
    rw [go_is]; rfl
  change go (DriverStripParity.job true paths >>= fun j => do
    return (j,← DriverStripParity.prepare j)) fs = _
  rw [go_bind,job,ok_bind,go_bind,start,ok_bind,go_is]
  rfl

/-- Keep group, start-lib, search and whole-archive semantics outside
the direct handoff. Check the resolved arguments, including their flags. -/
def direct : ScriptSource.Argument → Option String
  | .file p flags => if flags.whole || flags.searched then none else some p
  | _ => none

theorem resolved : src.files.mapM direct = some paths := by
  rw [DriverRouteEvidence.Witness.named]
  kernel_rfl

variable {T : Types} (settings : Context → T.Settings) (f : Front T)

/-- Reference input to the comparison. The projection can use the
whole context but cannot inspect the surrounding disk. -/
noncomputable def front : Front T :=
  { f with command := fun d args => do
      let c ← (go (context args) d).toOption
      return (settings c,← c.2.1.files.mapM direct) }

theorem command (h : Reads fs k) :
    (front settings f).command fs argv = some (settings (j1,src,o1),paths) := by
  simp only [front,prepared h,Except.toOption,Option.bind_eq_bind,Option.bind,resolved]
  rfl

/-- Pointwise comparison before collecting the results preserves
failures at either index, even for a parser that distinguishes positions. -/
theorem workers (a : Reads fs k) (b : Reads disk k) (x : T.Settings) :
    groups f fs x = groups f disk x := by
  have same : DriverProductionRoot.worker f fs x paths =
      DriverProductionRoot.worker f disk x paths := by
    funext i
    have read : fs.read (paths.get i) = disk.read (paths.get i) := by
      obtain ⟨_ | _ | n,hi⟩ := i
      · exact a.readA.trans b.readA.symm
      · exact a.readB.trans b.readB.symm
      · simp [paths] at hi; omega
    simp only [DriverProductionRoot.worker,read]
  rw [groups,groups,same]

theorem opened (a : Reads fs k) (b : Reads disk k) :
    DriverProductionRoot.openInputs (front settings f) fs argv =
      DriverProductionRoot.openInputs (front settings f) disk argv := by
  unfold DriverProductionRoot.openInputs
  rw [command settings f a,command settings f b]
  let x := settings (j1,src,o1)
  change (expand f fs x paths).map (x,·) = (expand f disk x paths).map (x,·)
  rw [← serialGroups,← serialGroups,workers f a b]

variable {ε G P R D L : Type} {r : Native T ε G P R D L}
  {t : Calls T} {u : Caller r}

theorem transport (a : Reads fs k) (b : Reads disk k)
    (e : Execution u (front settings f) t fs) :
    let c := front settings f
    Execution.check c t fs = Execution.check c t disk ∧
    LinkRoutes.Stage.link (calls c t) fs argv = LinkRoutes.Stage.link (calls c t) disk argv :=
  e.transport a b ((command settings f a).trans (command settings f b).symm)

#print axioms prepared
#print axioms resolved
#print axioms command
#print axioms workers
#print axioms opened
#print axioms transport
end LinkReference.Equivalence.DriverDiskCommand

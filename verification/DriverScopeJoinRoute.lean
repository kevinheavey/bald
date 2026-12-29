import DriverProductionObserveInput

/-! The two caller sites may capture the current disk (notably for error
context). Keep the entire population path, including checked, fixed.
DriverRefusalDisk.entry supplies the Entry below for project/install.
DriverSuccessGatesDisk uses Delivered for Gates and both successful returns. -/
namespace LinkReference.Equivalence.DriverScopeJoin
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionObserve
open DriverProductionRoot (Front calls Inputs Raw expand)
open DriverFreshExits (argv)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L : Type}

/-- Only the registers replaced by DriverDriveSites.project. -/
structure Caller (r : Native T ε G P R D L) where
  run : Files → List String → Except ε ByteArray
  expanded : Files → G → Except ε ByteArray

variable {r : Native T ε G P R D L} {u : Caller r} {f : Front T} {t : Calls T} {fs : Files}

def Caller.link (u : Caller r) : Linker := fun disk args => (u.run disk args).toOption

structure Execution (u : Caller r) (f : Front T) (t : Calls T) (fs : Files) where
  g : G
  pop : P
  entry : Entry {r with run := u.run, expanded := u.expanded fs} fs argv g pop
  cmd : f.command fs argv = some (r.settings g,paths)
  batch : Inputs T.Object
  opened : expand f fs (r.settings g) paths = some batch
  files : r.objects pop = batch.map Raw.object
  prep : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)
  gates : Gates r pop prep

namespace Execution
variable (e : Execution u f t fs)

theorem inputs :
    LinkRoutes.Stage.inputs (calls f t) fs argv =
      (r.bind e.pop).toOption.map fun a =>
        ⟨r.settings e.g,r.objects e.pop,r.binding a,t.kept e.prep.dropped⟩ := by
  have start := DriverProductionRoot.inputs f t e.cmd e.opened e.prep.off
  change LinkRoutes.Stage.inputs _ _ _ = _ at start
  have drop : t.comdat (r.settings e.g) (r.objects e.pop) = some e.prep.dropped := e.prep.comdat
  have globals : t.globals (r.settings e.g) (r.objects e.pop) = some e.prep.shards := e.prep.globals
  have bind : t.bind (r.settings e.g) (r.objects e.pop) e.prep.dropped
      (t.winners (r.settings e.g) (r.objects e.pop) e.prep.dropped e.prep.shards) =
      (r.bind e.pop).toOption.map r.binding := e.gates.bind
  rw [start]
  erw [← e.files]
  simp only [drop,globals,Option.bind_eq_bind,Option.bind,bind,Option.pure_def]
  cases r.bind e.pop <;> rfl

/-- Keep the two failure sites distinct, even when their errors coincide. -/
def check (f : Front T) (t : Calls T) (fs : Files) : Option (Option Unit) :=
  (LinkRoutes.Stage.inputs (calls f t) fs argv).map fun p =>
    t.undefined p.settings p.files p.binding p.live

include e in
theorem check_eq : check f t fs =
    (r.bind e.pop).toOption.map fun a => (r.diagnose e.pop a).toOption.map fun _ => () := by
  rw [check,e.inputs]
  cases h : r.bind e.pop with
  | error => rfl
  | ok a => exact congrArg some (e.gates.diagnose a h)

theorem run :
    u.run fs argv = (r.bind e.pop).bind fun a => (r.diagnose e.pop a).bind r.checked := by
  have start : u.run fs argv = r.finish e.pop := e.entry.result
  rw [start,e.gates.finish]
  cases h : r.bind e.pop with
  | error => rfl
  | ok a => exact e.gates.bound a h

theorem clash (bad : check f t fs = none) :
    ∃ err, r.bind e.pop = .error err ∧ u.run fs argv = .error err := by
  rw [e.check_eq] at bad
  cases h : r.bind e.pop with
  | error err => exact ⟨err,rfl,by rw [e.run,h]; rfl⟩
  | ok a => rw [h] at bad; cases bad

theorem missing (bad : check f t fs = some none) :
    ∃ a err, r.bind e.pop = .ok a ∧ r.diagnose e.pop a = .error err ∧
      u.run fs argv = .error err := by
  rw [e.check_eq] at bad
  cases h : r.bind e.pop with
  | error => rw [h] at bad; cases bad
  | ok a =>
    rw [h] at bad
    change some ((r.diagnose e.pop a).toOption.map fun _ => ()) = some none at bad
    cases d : r.diagnose e.pop a with
    | error err => exact ⟨a,err,rfl,d,by rw [e.run,h]; change (r.diagnose _ _).bind _ = _; rw [d]; rfl⟩
    | ok => rw [d] at bad; cases bad

theorem passed (yes : check f t fs = some (some ())) :
    ∃ a d, r.bind e.pop = .ok a ∧ r.diagnose e.pop a = .ok d := by
  rw [e.check_eq] at yes
  cases h : r.bind e.pop with
  | error => rw [h] at yes; cases yes
  | ok a =>
    rw [h] at yes
    change some ((r.diagnose e.pop a).toOption.map fun _ => ()) = some (some ()) at yes
    cases d : r.diagnose e.pop a with
    | error => rw [d] at yes; cases yes
    | ok v => exact ⟨a,v,rfl,d⟩

end Execution
end LinkReference.Equivalence.DriverScopeJoin

import DriverEntryTransport

/-! Controls on the same projected caller, before erasing Except errors. -/
namespace LinkReference.Equivalence.DriverEntryTransport.Controls
open CoreLink (Files)
open DriverProductionObserve (Native Entry)
open DriverDriveSites
open DriverFreshExits (argv)
open DriverScopeDisk (Scope)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
attribute [local irreducible] callFull callExpanded

variable {T : LinkRoutes.Types} {ε G P R D L : Type}
  (r : Native T ε G P R D L) (root : Option String) (other : String → String)
  (s : Aux ε G) (display : ε → String) {fs : Files} {g : G} {pop : P} {e : ε}

/-- Even a successful expansion, load and finish cannot justify entering
when setup fails. The outer call returns the setup payload. -/
theorem early (failed : s.setup fs argv = .error e)
    (success : ∃ b, r.finish pop = .ok b) :
    let c := caller r root other s display
    c.run fs argv = .error e ∧
    ¬Entry {r with run := c.run, expanded := c.expanded fs} fs argv g pop := by
  intro c
  have stop : c.run fs argv = .error e := by
    let a := DriverDriveRefusal.install s fs (DriverRefusalDisk.resolve root other) display
    let l := leaves r a fs argv
    change linkFull l = _
    apply Option.some.inj
    unfold linkFull
    rw [Option.some_get,fullResult,show l.setup = .error e from failed]
    rfl
  refine ⟨stop,fun entry => ?_⟩
  obtain ⟨b,ok⟩ := success
  have impossible := stop.symm.trans (entry.result.trans ok)
  cases impossible

/-- On either refusal, even a display that triggers the script search
must preserve the original error on this very disk. -/
theorem late (scope : Scope fs argv) (ready : s.setup fs argv = .ok ())
    (op : r.expand fs argv = .ok g)
    (direct : s.implicitArgs g = .ok () ∧ s.member g = .ok g)
    (load : r.load g = .ok pop) (failed : r.finish pop = .error e) :
    let c := caller r root other s display
    c.run fs argv = .error e ∧ c.expanded fs g = .error e := by
  have reached := site r root other s display ready op direct load scope
  refine ⟨reached.result.trans failed,reached.expanded.trans ?_⟩
  change (r.load g).bind r.finish = _
  rw [load]
  exact failed

#print axioms early
#print axioms late
end LinkReference.Equivalence.DriverEntryTransport.Controls

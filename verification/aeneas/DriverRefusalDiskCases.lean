import DriverRefusalDisk
import DriverScopeDiskMeaning

/-! Transport local LinkRoutes failures through the two native caller
sites. The reference comparison uses only the disk observations, even
before discharging the separate archive condition on MeantFor. -/
namespace LinkReference.Equivalence.DriverRefusalDisk
open CoreLink (Files)
open DriverProductionObserve DriverProductionRoot DriverDriveSites
open DriverDriveRefusal (install)
open DriverFreshExits (argv)
open DriverGnuDomain (inv)
open LinkRoutes (Calls Types)
open DriverScopeDisk (Scope Reads)

set_option maxRecDepth 8192
attribute [local irreducible] callExpanded callFull linkFull linkExpanded

variable {T : Types} {ε G P R D L : Type} {d : Files}
variable (root : Option String) (other : String → String) (s : Aux ε G) (display : ε → String)
variable (r : Native T ε G P R D L) {g : G} {pop : P}
variable {front : Front T} {tail : Calls T}
  {p : DriverProductionObserve.Prepared (calls front tail) (r.settings g) (r.objects pop)}
variable (ready : s.setup d argv = .ok ()) (opened : r.expand d argv = .ok g)
  (direct : s.implicitArgs g = .ok () ∧ s.member g = .ok g)
  (loaded : r.load g = .ok pop)

include ready opened direct loaded

theorem entry (h : Scope d argv) :
    Entry (project r (install s d (resolve root other) display) d) d argv g pop := by
  have pass : ∀ a, r.expand d argv = .ok a → s.implicitArgs a = .ok () ∧ s.member a = .ok a := by
    intro a ha
    rw [Except.ok.inj (ha.symm.trans opened)]
    exact direct
  exact ⟨DriverDriveSites.run r (install s d (resolve root other) display)
    d ready pass, opened, expanded root other s display r h g, loaded⟩

/-- The bind call fails. Recover the exact error from the native site. -/
theorem clash (h : Reads d .repeated) (gates : Gates r pop p)
    (refused : tail.bind (r.settings g) (r.objects pop) p.dropped p.winners = none) :
    referenceFor inv d argv = none ∧
    ∃ e, r.bind pop = .error e ∧
      (project r (install s d (resolve root other) display) d).run d argv = .error e := by
  have scope : Scope d argv := ⟨rfl,_,h⟩
  constructor
  · rw [DriverScopeDisk.referenceCases scope,h.kind]
  have run : (project r (install s d (resolve root other) display) d).run d argv = r.finish pop :=
    (entry root other s display r ready opened direct loaded scope).result
  have eq := gates.bind.symm.trans refused
  cases site : r.bind pop with
  | ok a => rw [site] at eq; cases eq
  | error e =>
    refine ⟨e,rfl,?_⟩
    rw [run,gates.finish,site]
    rfl

/-- A successful binding supplies the very argument to diagnosis. -/
theorem missing (h : Reads d .renamed) (gates : Gates r pop p) {b : T.Binding}
    (bound : tail.bind (r.settings g) (r.objects pop) p.dropped p.winners = some b)
    (refused : tail.undefined (r.settings g) (r.objects pop) b (tail.kept p.dropped) = none) :
    referenceFor inv d argv = none ∧
    ∃ a e, r.bind pop = .ok a ∧ r.binding a = b ∧ r.diagnose pop a = .error e ∧
      (project r (install s d (resolve root other) display) d).run d argv = .error e := by
  have scope : Scope d argv := ⟨rfl,_,h⟩
  constructor
  · rw [DriverScopeDisk.referenceCases scope,h.kind]
  have run : (project r (install s d (resolve root other) display) d).run d argv = r.finish pop :=
    (entry root other s display r ready opened direct loaded scope).result
  have eq := gates.bind.symm.trans bound
  cases site : r.bind pop with
  | error e => rw [site] at eq; cases eq
  | ok a =>
    rw [site] at eq
    have value : r.binding a = b := Option.some.inj eq
    subst b
    have diag := (gates.diagnose a site).symm.trans refused
    cases fail : r.diagnose pop a with
    | ok v => rw [fail] at diag; cases diag
    | error e =>
      refine ⟨a,e,rfl,rfl,fail,?_⟩
      rw [run,gates.finish,site]
      change r.bound pop a = _
      rw [gates.bound a site,fail]
      rfl

#print axioms entry
#print axioms clash
#print axioms missing
end LinkReference.Equivalence.DriverRefusalDisk

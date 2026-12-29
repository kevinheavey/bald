import DriverExistingSetup

/-! Connect DriverEntryExisting.full to the native caller projections.
The projected run can equal the expected answer even after an early stop
if the finish error is identical. Keep this separate from reaches. -/
namespace LinkReference.Equivalence.DriverExistingSetup
open CoreLink (Files)
open DriverProductionObserve (Native Entry)
open DriverDriveSites (Aux leaves project)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads Scope)
open DriverUnifiedScope (InputKind)
open DriverSetupEntry (View)
open DriverEntryExisting (before)
open DriverScopeJoin (Caller)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] DriverDriveSites.callFull DriverDriveSites.callExpanded
  DriverDriveSites.linkFull DriverDriveSites.linkExpanded

variable {T : LinkRoutes.Types} {ε H X Stage G C E U P R D L : Type}
  {d : Files} {k : InputKind} {g : G} {pop : P}
  (io : IOAt ε H X Stage) (tx : X) (estimate : Option UInt64) (mode : Bool)
  (s : Aux ε G) (v : G → View C E U H X)
  (root : Option String) (other : String → String) (display : ε → String)
  (r : Native T ε G P R D L)

def actions (disk : Files) :=
  DriverDriveRefusal.install (aux io tx estimate mode s v disk) disk
    (DriverRefusalDisk.resolve root other) display

local notation "act" => actions io tx estimate mode s v root other display

def caller : Caller r :=
  ⟨fun disk => (project r (act disk) disk).run disk,
    fun disk => (project r (act disk) disk).expanded⟩

local notation "u" => caller io tx estimate mode s v root other display r

def implicitSite (h : Option H) :=
  (DriverDriveImplicit.install s (DriverSetupEntry.frame tx h v)).implicitArgs

/-- No hypotheses on expansion, its group, the implicit scripts or the
member action. Even their errors must propagate through the same sites. -/
theorem outer (d : Files) (fallback : Except ε (Option H)) :
    (u).run d argv = DriverEntryExisting.full (u) d mode (atDisk io tx d)
      fallback (implicitSite tx s v) s.member := by
  let l := leaves r (act d) d argv
  have ready : l.setup = DriverDriveSetup.erase (before (atDisk io tx d) d) :=
    setup io tx estimate mode s v d
  change DriverDriveSites.linkFull l = _
  rw [DriverEntryExisting.full,DriverEntryExisting.installed_eq]
  apply Option.some.inj
  unfold DriverDriveSites.linkFull
  rw [Option.some_get,DriverDriveSites.fullResult,ready]
  cases h : before (atDisk io tx d) d with
  | error => rfl
  | ok handle =>
    have same : l.implicitArgs = implicitSite tx s v handle ∧ l.member = s.member := by
      change (aux io tx estimate mode s v d).implicitArgs = _ ∧
        (aux io tx estimate mode s v d).member = _
      rw [aux,prepared,h]
      exact ⟨rfl,rfl⟩
    have inputs : l.inputs = r.expand d argv := rfl
    rw [inputs,same.1,same.2]
    cases r.expand d argv with
    | error => rfl
    | ok a =>
      simp only [DriverDriveSetup.erase,Except.bind]
      cases implicitSite tx s v handle a with
      | error => rfl
      | ok =>
        cases s.member a with
        | error => rfl
        | ok b =>
          change DriverDriveSites.observe (DriverDriveSites.callExpanded l b) =
            some (DriverDriveSites.linkExpanded l b)
          unfold DriverDriveSites.linkExpanded
          exact (Option.some_get (DriverDriveSites.expandedTotal l b)).symm

theorem stop {e : ε} (failure : before (atDisk io tx d) d = .error e) :
    (u).run d argv = .error e := by
  rw [outer io tx estimate mode s v root other display r d (.ok none),
    DriverEntryExisting.full,DriverEntryExisting.installed_eq,failure]
  rfl

/-- The load and finish are the very ones used by the disk-indexed
resolver. No equation for either old caller field. -/
theorem inner (read : Reads d k) (a : G) :
    (u).expanded d a = (r.load a).bind r.finish :=
  DriverRefusalDisk.expanded root other (aux io tx estimate mode s v d) display r
    ⟨rfl,k,read⟩ a

variable (read : Reads d k) (opened : r.expand d argv = .ok g)
  (fresh : DriverDriveImplicit.Fresh (v g))
  (member : s.member g = .ok g) (loaded : r.load g = .ok pop)
include read opened fresh member loaded

theorem entry (safe : Safe io tx d) :
    Entry {r with run := (u).run, expanded := (u).expanded d} d argv g pop := by
  obtain ⟨h,ok⟩ := (DriverEntryExisting.before_iff (atDisk io tx d)).mpr safe
  obtain ⟨_,passed,same⟩ := beforeMember io tx estimate mode s v ok fresh
  have e := DriverRefusalDisk.entry root other (aux io tx estimate mode s v d) display r
    ((reaches io tx estimate mode s v d).mpr safe) opened
    ⟨passed,by rw [same,member]⟩ loaded ⟨rfl,k,read⟩
  exact ⟨e.run,opened,e.expanded,loaded⟩

/-- Exact coverage of the extensional Entry field. The second disjunct
alone does not license reasoning as if expansion had been reached. -/
theorem criterion :
    Entry {r with run := (u).run, expanded := (u).expanded d} d argv g pop ↔
      Safe io tx d ∨ ∃ e, before (atDisk io tx d) d = .error e ∧ r.finish pop = .error e := by
  constructor
  · intro e
    cases h : before (atDisk io tx d) d with
    | ok a => exact .inl ((DriverEntryExisting.before_iff _).mp ⟨a,h⟩)
    | error err =>
      exact .inr ⟨err,rfl,e.result.symm.trans (stop io tx estimate mode s v root other display r h)⟩
  · rintro (safe | ⟨err,h,finish⟩)
    · exact entry io tx estimate mode s v root other display r read opened fresh member loaded safe
    · have inside := inner io tx estimate mode s v root other display r read g
      refine ⟨?_,opened,inside,loaded⟩
      change (u).run d argv = (r.expand d argv).bind ((u).expanded d)
      rw [stop io tx estimate mode s v root other display r h,opened,Except.bind,inside,
        loaded,Except.bind,finish]

#print axioms outer
#print axioms inner
#print axioms stop
#print axioms entry
#print axioms criterion
end LinkReference.Equivalence.DriverExistingSetup

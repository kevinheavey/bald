import DriverMemberEntrySites
import DriverRefusalDiskCases
import DriverDriveImplicit

/-! Install the disk resolver on the invocation that actually runs. The
member and implicit paths share the expanded group. No agreement with
the old run or expanded fields of the native record is used. -/
namespace LinkReference.Equivalence.DriverEntryTransport
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry Gates paths serial)
open DriverProductionRoot (Front calls between Inputs Raw)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads Scope)
open DriverUnifiedScope (InputKind snapshot)
open DriverScopeJoin (Within Execution)
open DriverGnuDomain (inv)
open DriverDriveSites (Aux project)
open DriverMemberEntry (Ops Fields Path member pair Observed)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L C E U H X : Type}
  (r : Native T ε G P R D L) (root : Option String) (other : String → String)
  (s : Aux ε G) (display : ε → String)

def native (fs : Files) :=
  project r (DriverDriveRefusal.install s fs (DriverRefusalDisk.resolve root other) display) fs

def caller := DriverScopeJoin.projected r
  (fun fs => (native r root other s display fs).run)
  (fun fs => (native r root other s display fs).expanded)

/-- The site law of DriverMemberEntry.sites, before taking the diagonal
of the full call. Both fields come from one installation. -/
theorem site {fs g pop} (ready : s.setup fs argv = .ok ())
    (op : r.expand fs argv = .ok g)
    (direct : s.implicitArgs g = .ok () ∧ s.member g = .ok g)
    (load : r.load g = .ok pop) (scope : Scope fs argv) :
    Entry (native r root other s display fs) fs argv g pop :=
  DriverRefusalDisk.entry root other s display r ready op direct load scope

variable (ops : Ops ε (Raw T.Object)) (raw : G → Inputs T.Object)
  (fields : Raw T.Object → Fields) (view : G → DriverDriveImplicit.Entry C E U H X)

def aux := DriverDriveImplicit.install {s with member := member ops raw s.member} view

/-- The enter argument of ofExpansion for owners that already supply
expansion stability. Only inspect the script fields and first machine
on the representative. The loaded population need not be inspected. -/
theorem enter (path : Path ops fields)
    (front : ∀ fs k, Reads fs k → Within k →
      s.setup fs argv = .ok () ∧ r.expand fs argv = r.expand (snapshot k) argv)
    (sample : ∀ k, Within k → ∀ g, r.expand (snapshot k) argv = .ok g →
      DriverDriveImplicit.Fresh (view g) ∧ ∃ u v, raw g = pair k u v ∧
        (fields ⟨"a.o",DriverScopeDisk.first k,u⟩).1 =
          Relr.Elf.number (DriverScopeDisk.first k) 18 2) :
    let c := caller r root other (aux s ops raw view) display
    ∀ fs k, Reads fs k → Within k → ∀ g pop, r.expand fs argv = .ok g → r.load g = .ok pop →
      Entry {r with run := c.run, expanded := c.expanded fs} fs argv g pop := by
  intro c fs k read within g pop op load
  obtain ⟨ready,same⟩ := front fs k read within
  obtain ⟨fresh,u,v,rows,header⟩ := sample k within g (same.symm.trans op)
  have passed := (DriverMemberEntry.returned ops raw s.member path rows
    (header.trans (DriverMemberEntry.firstHeader k))).2
  have reached := site r root other (aux s ops raw view) display ready op
    ⟨DriverDriveImplicit.implicitArgs {s with member := member ops raw s.member} view g fresh,
      passed⟩ load ⟨rfl,k,read⟩
  exact ⟨reached.run,op,reached.expanded,load⟩

/-- Alternatively derive stability from the ordered workers. The
representative still owes load, preparation, gates and the local exit.
Fresh describes the original script fields. -/
theorem sites (f : Front T) (t : Calls T) (pack : T.Settings → Inputs T.Object → G)
    (path : Path ops fields) (settings : InputKind → T.Settings)
    (front : ∀ fs k, Reads fs k → Within k →
      s.setup fs argv = .ok () ∧ f.command fs argv = some (settings k,paths) ∧
      Observed r f pack fs (settings k))
    (sample : ∀ k, Within k → ∃ (u v : T.Object) (pop : P),
      let x := settings k
      let g := pack x (pair k u v)
      f.eager x 0 "a.o" (DriverScopeDisk.first k) = some u ∧
      f.eager x 1 "b.o" LinkShared.second = some v ∧
      r.settings g = x ∧ raw g = pair k u v ∧
      (fields ⟨"a.o",DriverScopeDisk.first k,u⟩).1 = Relr.Elf.number (DriverScopeDisk.first k) 18 2 ∧
      DriverDriveImplicit.Fresh (view g) ∧ r.load g = .ok pop ∧ r.objects pop = [u,v] ∧
      ∃ p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop),
        Gates r pop p ∧ Execution.Exit r f t g pop p k) :
    let c := caller r root other (aux s ops raw view) display
    SystemEquivalentIfFor inv Scope c.link ∧
    DrivesFor (i := between T) (calls f t) inv serial Scope c.link := by
  let a := aux s ops raw view
  refine DriverMemberEntry.sites r f t pack ops raw s.member fields
    (fun fs => (native r root other a display fs).run)
    (fun fs => (native r root other a display fs).expanded)
    s.setup a.implicitArgs path (site r root other a display) settings front ?_
  intro k within
  obtain ⟨u,v,pop,left,right,x,rows,header,fresh,load,objects,rest⟩ := sample k within
  exact ⟨u,v,pop,left,right,x,rows,header,
    DriverDriveImplicit.implicitArgs {s with member := member ops raw s.member} view _ fresh,
    load,objects,rest⟩

#print axioms site
#print axioms enter
#print axioms sites
end LinkReference.Equivalence.DriverEntryTransport

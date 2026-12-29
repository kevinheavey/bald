import DriverScopeJoin

/-! Specialization to the two projected caller fields. Instantiate full and
expanded with the projections of DriverDriveSites.project after installing
the resolver and display on the first argument. The outer application
forces this disk to be the very disk passed to full. -/
namespace LinkReference.Equivalence.DriverScopeJoin
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry Gates serial paths)
open DriverProductionRoot (Front calls between Inputs Raw expand)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads Scope original)
open DriverUnifiedScope (snapshot)
open DriverGnuDomain (inv)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L : Type}
  (r : Native T ε G P R D L) (f : Front T) (t : Calls T)
  (full : Files → Files → List String → Except ε ByteArray)
  (expanded : Files → G → Except ε ByteArray)

def projected : Caller r := ⟨fun fs => full fs fs,expanded⟩

/-- The input shape of DriverSuccessGates.Delivered, with its particular
binding and mask projections left implicit. No second proof of Gates,
successful checked, or equality of the driver result is required. -/
theorem delivered {g : G} {pop : P}
    {p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)}
    {a : R} {d : D} {binding : T.Binding} {kept : Nat → Nat → Bool}
    (h : Gates r pop p ∧ r.bind pop = .ok a ∧ r.binding a = binding ∧ r.kept a = kept ∧
      r.diagnose pop a = .ok d ∧ r.finish pop = r.checked d)
    (o : DriverProductionObserve.Output r p a d) (fields : Image o.jobs.image) :
    Gates r pop p ∧ Execution.Exit r f t g pop p .caller := by
  obtain ⟨gs,bound,_,_,ok,_⟩ := h
  exact ⟨gs,a,d,bound,ok,o,⟨fields⟩⟩

/-- Partially apply DriverRefusalDisk.entry to one root, resolver,
auxiliary record, display and native implementation for the site law.
The direct argument checks are needed once per reached group. The disk
may affect setup and error handling on every invocation. -/
theorem sites
    (setup : Files → List String → Except ε Unit)
    (implicitArgs : G → Except ε Unit) (member : G → Except ε G)
    (site : ∀ {fs g pop}, setup fs argv = .ok () → r.expand fs argv = .ok g →
      implicitArgs g = .ok () ∧ member g = .ok g → r.load g = .ok pop → Scope fs argv →
      Entry {r with run := full fs, expanded := expanded fs} fs argv g pop)
    (front : ∀ fs k, Reads fs k → Within k →
      setup fs argv = .ok () ∧ f.command fs argv = f.command (snapshot k) argv ∧
      r.expand fs argv = r.expand (snapshot k) argv)
    (localSites : ∀ k, Within k → ∃ (g : G) (pop : P) (batch : Inputs T.Object)
      (p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop)),
      r.expand (snapshot k) argv = .ok g ∧ (implicitArgs g = .ok () ∧ member g = .ok g) ∧
      r.load g = .ok pop ∧ f.command (snapshot k) argv = some (r.settings g,paths) ∧
      expand f (snapshot k) (r.settings g) paths = some batch ∧
      r.objects pop = batch.map Raw.object ∧ Gates r pop p ∧ Execution.Exit r f t g pop p k) :
    SystemEquivalentIfFor inv Scope (projected r full expanded).link ∧
    DrivesFor (i := between T) (calls f t) inv serial Scope (projected r full expanded).link := by
  have enter (fs k) (read : Reads fs k) (within : Within k) (g pop)
      (op : r.expand fs argv = .ok g) (load : r.load g = .ok pop) :
      Entry {r with run := (projected r full expanded).run, expanded := expanded fs} fs argv g pop := by
    obtain ⟨ready,_,same⟩ := front fs k read within
    obtain ⟨x,_,_,_,group,direct,_⟩ := localSites k within
    cases Except.ok.inj (op.symm.trans (same.trans group))
    have reached := site ready op direct load ⟨rfl,k,read⟩
    exact ⟨reached.run,op,reached.expanded,load⟩
  apply ofExpansion _ (fun fs k h w => (front fs k h w).2) enter
  intro k within
  obtain ⟨g,pop,batch,p,op,_,load,cmd,opened,files,gs,exit⟩ := localSites k within
  exact ⟨⟨g,pop,enter _ k (original k) within g pop op load,cmd,batch,opened,files,p,gs⟩,exit⟩

#print axioms delivered
#print axioms sites
end LinkReference.Equivalence.DriverScopeJoin

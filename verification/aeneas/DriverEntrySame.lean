import DriverEntrySameBatch
import DriverEntryTransport

/-! One caller for stripped ld.bfd. Installation precedes quantification
over disks. Setup is a return on the actual disk, even when an identical
expansion permits reuse of the representative's loaded population. -/
namespace LinkReference.Equivalence.DriverEntrySame
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionRoot (Front Raw calls between)
open DriverProductionObserve (Native Gates serial)
open DriverCallerSelection (projected)
open DriverDiskCommand (Context Workers)
open DriverExpandStable (Fields Complete Observed stable)
open DriverScopeDisk (Reads Scope original first)
open DriverScopeJoin (Within Execution)
open DriverUnifiedScope (snapshot)
open DriverFreshExits (argv)
open DriverGnuDomain (inv)
open DriverRouteEvidence.Witness (j1 src o1)
open DriverEntryTransport (aux caller)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {T : Types} {ε G P R D L Script C E U H X : Type}
  {r : Native T ε G P R D L} {f : Front T} {t : Calls T}
  {settings : Context → T.Settings} {view : G → Fields T.Object Script}
  (root : Option String) (other : String → String) (s : DriverDriveSites.Aux ε G)
  (display : ε → String) (ops : DriverMemberEntry.Ops ε (Raw T.Object))
  (header : Raw T.Object → DriverMemberEntry.Fields)
  (entry : G → DriverDriveImplicit.Entry C E U H X)

/-- Only the first eager object needs header fidelity. The implicit
interpreter must see the script count of this expansion. The two ELF
options are separate observations of the original configuration. -/
theorem joined (complete : Complete r view) (path : DriverMemberEntry.Path ops header)
    (setup : ∀ fs k, Reads fs k → Within k → s.setup fs argv = .ok ())
    (seen : ∀ fs k, Reads fs k → Within k →
      Observed r f view fs (settings (j1,src,o1)))
    (machine : ∀ k, Within k → ∀ u,
      f.eager (settings (j1,src,o1)) 0 "a.o" (first k) = some u →
      (header ⟨"a.o",first k,u⟩).1 = Relr.Elf.number (first k) 18 2)
    (sample : ∀ k, Within k →
      Workers settings f (rows view) r (snapshot k) ∧
      ∃ g pop, r.expand (snapshot k) argv = .ok g ∧
        (entry g).scripts.length = (view g).scripts.length ∧
        (entry g).cliOrder = none ∧ (entry g).sections = none ∧
        r.load g = .ok pop ∧ r.objects pop = (rows view g).map Raw.object ∧
        ∃ p : DriverProductionObserve.Prepared (calls (projected r (rows view) f) t)
            (r.settings g) (r.objects pop),
          Gates r pop p ∧ Execution.Exit r (projected r (rows view) f) t g pop p k) :
    let c := caller r root other (aux s ops (rows view) entry) display
    SystemEquivalentIfFor inv Scope c.link ∧
    DrivesFor (i := between T) (calls (projected r (rows view) f) t) inv serial Scope c.link := by
  intro c
  have same (fs k) (read : Reads fs k) (within : Within k) :
      r.expand fs argv = r.expand (snapshot k) argv := by
    obtain ⟨w,g,_,op,_⟩ := sample k within
    exact stable complete read (original k) w op
      (seen fs k read within) (seen _ k (original k) within)
  have enter := DriverEntryTransport.enter r root other s display ops (rows view) header entry
    path (fun fs k h w => ⟨setup fs k h w,same fs k h w⟩) (by
      intro k within g op
      obtain ⟨w,h,_,ok,count,order,sections,_⟩ := sample k within
      cases Except.ok.inj (ok.symm.trans op)
      obtain ⟨_,_,empty,u,v,units,left⟩ :=
        batch view (original k) w (seen _ k (original k) within) ok
      rw [empty] at count
      exact ⟨⟨List.length_eq_zero_iff.mp count,order,sections⟩,u,v,units,machine k within u left⟩)
  apply DriverScopeJoin.ofExpansion (u := c) _ _ enter
  · intro k within
    obtain ⟨w,g,pop,op,_,_,_,load,files,p,gates,exit⟩ := sample k within
    have read := original k
    obtain ⟨cmd,opened,_⟩ := batch view read w (seen _ k read within) op
    exact ⟨⟨g,pop,enter _ k read within g pop op load,cmd,rows view g,opened,files,p,gates⟩,exit⟩
  · intro fs k read within
    have eq := same fs k read within
    exact ⟨by unfold projected; simp only [eq],eq⟩

#print axioms joined
end LinkReference.Equivalence.DriverEntrySame

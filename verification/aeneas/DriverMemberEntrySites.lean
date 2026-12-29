import DriverMemberEntry
import DriverScopeJoinSites

/-! Replace the native expansion, stability and member-return hypotheses
in DriverScopeJoin.sites. The site law is still DriverRefusalDisk.entry
for the installed caller. Setup, implicit arguments, load and everything
after load stay with their respective callers. -/
namespace LinkReference.Equivalence.DriverMemberEntry
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry Gates paths serial)
open DriverProductionRoot (Front calls between Inputs Raw)
open DriverFreshExits (argv)
open DriverScopeDisk (Reads Scope original)
open DriverUnifiedScope (InputKind snapshot)
open DriverScopeJoin (Within Execution)
open DriverGnuDomain (inv)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L : Type}
  (r : Native T ε G P R D L) (f : Front T) (t : Calls T)
  (pack : T.Settings → Inputs T.Object → G)
  (ops : Ops ε (Raw T.Object)) (raw : G → Inputs T.Object)
  (fallback : G → Except ε G) (fields : Raw T.Object → Fields)
  (full : Files → Files → List String → Except ε ByteArray)
  (expanded : Files → G → Except ε ByteArray)
  (setup : Files → List String → Except ε Unit) (implicitArgs : G → Except ε Unit)

/-- Only the command and the local expansion observations need to be
made on every disk. Retry callbacks and directory histories may differ. -/
theorem sites (path : Path ops fields)
    (site : ∀ {fs g pop}, setup fs argv = .ok () → r.expand fs argv = .ok g →
      implicitArgs g = .ok () ∧ member ops raw fallback g = .ok g →
      r.load g = .ok pop → Scope fs argv →
      Entry {r with run := full fs, expanded := expanded fs} fs argv g pop)
    (settings : InputKind → T.Settings)
    (front : ∀ fs k, Reads fs k → Within k →
      setup fs argv = .ok () ∧ f.command fs argv = some (settings k,paths) ∧
      Observed r f pack fs (settings k))
    (sample : ∀ k, Within k → ∃ (u v : T.Object) (pop : P),
      let x := settings k
      let g := pack x (pair k u v)
      f.eager x 0 "a.o" (DriverScopeDisk.first k) = some u ∧
      f.eager x 1 "b.o" LinkShared.second = some v ∧
      r.settings g = x ∧ raw g = pair k u v ∧
      (fields ⟨"a.o",DriverScopeDisk.first k,u⟩).1 = Relr.Elf.number (DriverScopeDisk.first k) 18 2 ∧
      implicitArgs g = .ok () ∧ r.load g = .ok pop ∧ r.objects pop = [u,v] ∧
      ∃ p : DriverProductionObserve.Prepared (calls f t) (r.settings g) (r.objects pop),
        Gates r pop p ∧ Execution.Exit r f t g pop p k) :
    SystemEquivalentIfFor inv Scope (DriverScopeJoin.projected r full expanded).link ∧
    DrivesFor (i := between T) (calls f t) inv serial Scope
      (DriverScopeJoin.projected r full expanded).link := by
  apply DriverScopeJoin.sites r f t full expanded setup implicitArgs (member ops raw fallback) site
  · intro fs k read within
    obtain ⟨ready,cmd,here⟩ := front fs k read within
    obtain ⟨_,cmd',there⟩ := front _ k (original k) within
    obtain ⟨u,v,_,a,b,_⟩ := sample k within
    exact ⟨ready,cmd.trans cmd'.symm,(opened r f pack read here a b).1.trans
      (opened r f pack (original k) there a b).1.symm⟩
  · intro k within
    obtain ⟨_,cmd,seen⟩ := front _ k (original k) within
    obtain ⟨u,v,pop,a,b,x,units,machine,implicitOk,loaded,objects,p,gates,exit⟩ := sample k within
    obtain ⟨op,batch,_,same⟩ :=
      direct r f pack ops raw fallback fields path (original k) seen a b units machine
    exact ⟨_,pop,pair k u v,p,op,⟨implicitOk,same⟩,loaded,by rw [x]; exact cmd,
      by rw [x]; exact batch,objects,gates,exit⟩

#print axioms sites
end LinkReference.Equivalence.DriverMemberEntry

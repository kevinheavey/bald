import DriverKeptGate
import DriverComdatPrepPilot

/-! Discharge the COMDAT and kept fields together for the disk pilot.
The other fork results can come from any Prepared witness. -/
namespace LinkReference.Equivalence.DriverKeptGate
open LinkRoutes (Types Calls)
open DriverProductionObserve (Native Entry Intake)
open DriverProductionRoot (Front calls)
open DriverProductionGuards (Inspect connect)
open DriverComdatPrep (Projection Transfer Branches dedup untouched table)
open DriverFreshExits (argv)
open DriverGnuDomain (inv)
open CoreLink (Files Snapshot)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L M V A : Type}
  {front : Front T} {x : T.Settings} {bytes : T.Object → ByteArray}
  {r : Native T ε G P R D L} {fs : Files} {kind : DriverUnifiedScope.InputKind}

/-- Use the very same slice projection for the table rows and the
WithoutGc payload. The native deduplicator can have different slow
branches. Neither binding success nor an all-live mask is an input. -/
theorem pilot (v : View M V) (k : Carrier A M R) (slice : T.Dropped → M)
    (q : Projection T ε) (view : q.masks = masks v ∘ slice)
    (t : Calls T) (layout : T.Settings → Bool) (tests : Inspect T)
    (reads : DriverScopeDisk.Reads fs kind)
    (workers : DriverProductionObserve.Reads front fs x bytes)
    (intake : Intake r front fs x) (transfer : Transfer q r fs bytes)
    (settings : ∀ state, (inv.interpret argv : Snapshot _).run fs = .ok state →
      layout x = state.job.gc) :
    let c := calls front (table q (connect t layout tests))
    let n := observe v k r
    ∃ g pop, Entry n fs argv g pop ∧ n.settings g = x ∧
      c.collects (n.settings g) = false ∧
      ∀ (native : Branches T.Object ε),
        r.comdat pop = (dedup q.header native (r.objects pop)).map q.pack →
        Site k r pop slice (layout (r.settings g)) →
        ∀ p : DriverProductionObserve.Prepared c (n.settings g) (n.objects pop),
          n.comdat pop = .ok p.dropped ∧ p.dropped = q.pack (untouched 2) ∧
          (∀ a, n.bind pop = .ok a → k.read a = slice p.dropped) ∧
          (∀ a, n.bind pop = .ok a → n.kept a = c.kept p.dropped) ∧
          (∀ a, n.bind pop = .ok a → n.kept a = fun _ _ => true) := by
  obtain ⟨g,pop,e,cmd,drop,fast,live,off,_⟩ :=
    DriverComdatPrep.pilot q t layout tests reads workers intake transfer settings
  refine ⟨g,pop,⟨e.run,e.opened,e.expanded,e.loaded⟩,cmd,off,?_⟩
  intro native atSite site p
  have eq := Option.some.inj (p.comdat.symm.trans drop)
  have comdat : r.comdat pop = .ok p.dropped := by
    rw [atSite,fast native,eq]
    rfl
  have gate := kept (v := v) p site comdat q.masks (congrFun view.symm p.dropped) rfl
  refine ⟨comdat,eq,payload (r := r) p site comdat,gate,?_⟩
  intro a ok
  exact (gate a ok).trans (by rw [eq]; exact live)

#print axioms pilot
end LinkReference.Equivalence.DriverKeptGate

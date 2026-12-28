import DriverExitPair
import DriverRouteReadyControls

namespace LinkReference.Equivalence.DriverExitPair
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverRouteFresh (machines)
open DriverFreshExits (argv branch)
open DriverFreshExits.Cases (cold)
open DriverPositiveExample.PC (files program first)
open DriverRouteEvidence.Witness (j1)
open DriverRouteReady.Controls (model types input meaning)
open DriverWitness (passes mix)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Construct a witness only after proving the guards. The same checked
schedule works at all three sites. This is the RouteReady model, which
checks ELF magic and writes an empty buffer, not the Rust linker. -/
theorem positive :
    DriverFreshExits.Guards files cold j1 ∧
    (∀ pool, branch files cold j1 pool = .proceed false) ∧
    ∃ s extra kept t f a,
      (∀ pool, DriverRouteFresh.observed files j1 program cold pool checks (machines (i := types) id s) passes) ∧
      Returns table .link true passes ∧ Does (model 1) mix files argv (start (model 1)) passes s ∧
      Atom.foreign ∉ passes ∧ .call .again true ∉ passes ∧ s.out = some ByteArray.empty ∧
      DriverRouteReady.retained s = some input ∧
      LinkReference.Equivalence.Ready (driven (model 1)) meaning files argv program extra
        kept input t ((model 1).sections f,a) := by
  obtain ⟨guards,early,_,risks,done⟩ := DriverExitPair.exits cold (by decide) (by decide)
  obtain ⟨s,extra,kept,run,out,same,_,_,_,ready⟩ := DriverRouteReady.Controls.success
  -- The retained program identifies the objects of this very replay.
  have objs : s.objects = some [first,LinkShared.second] := by
    simp only [DriverRouteReady.retained,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at same
    obtain ⟨_,_,_,h,_,_,_,_,eq⟩ := same
    exact h.trans (congrArg (fun p => some p.files) eq)
  obtain ⟨_,_,_,_,schedule,valid,_,pure_,_⟩ := DriverRouteFresh.Cases.positive
  refine ⟨guards,early,s,extra,kept,(1 : Nat),(8 : Nat),DriverLastHint.Examples.base+8,?_,valid,
    replay_sound run,pure_,by decide +kernel,out,same,ready⟩
  intro pool
  have ms : machines (i := types) id s = targets := by rw [machines,objs]; rfl
  rw [ms]
  -- Rewrite the branch before specializing to the concrete file reads.
  suffices ∀ fs j (p : SystemLink.Meaning.Selection) st d ts,
      branch fs st j pool = .proceed false →
      DriverRouteFresh.risk j d ts = DriverRouteFresh.clear →
      next (DriverRouteFresh.layout j p.options d) = .settled →
      DriverRouteFresh.observed fs j p st pool d ts passes from
    this _ _ _ _ _ _ (early pool) risks done
  intro fs j p st d ts proceed safe settled
  unfold DriverRouteFresh.observed
  rw [proceed,safe,settled]
  exact schedule

/-- Alias the resolved cache with an existing file. With this permissive
decoder even the stripped job now takes the repair exit in every pool. -/
theorem aliasRepair (pool : DriverFreshExits.Pool) :
    branch files {cold with cache := some "a.o"} j1 pool = .leave .repair := by
  rw [classify]
  rfl

theorem fallback :
    "a second layout without room for patches" ∈ LinkRoutes.exits ∧
    let p : Pins := ⟨false,[],none,some 4096⟩
    let attempt := finishLayout (ε := String) (α := Nat)
    attempt (enabled true false false) p (.error "overflow") (.ok 2) = .ok 2 ∧
    attempt (enabled true false false) p (.ok 1) (.ok 2) = .ok 1 ∧
    attempt (enabled true false false) {p with ldata := none} (.error "overflow") (.ok 2) =
      .error "overflow" ∧
    attempt (enabled false false false) p (.error "overflow") (.ok 2) = .error "overflow" := by
  exact ⟨by decide,rfl,rfl,rfl,rfl⟩

theorem gotRetry :
    next { DriverRouteFresh.layout j1 program.options checks with
      relaxableGot := [mayRelax [2,9],false] } = .check "extend_far_targets" := by

  kernel_rfl

#print axioms positive
#print axioms aliasRepair
#print axioms fallback
#print axioms gotRetry
end LinkReference.Equivalence.DriverExitPair

import DriverExitPair
import DriverRouteReadyControls

namespace LinkReference.Equivalence.DriverExitPair
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverRouteFresh (Materialized machines DirectOrder)
open DriverFreshExits (argv branch)
open DriverFreshExits.Cases (cold pick)
open DriverPositiveExample.PC (files program first)
open DriverRouteEvidence.Witness (j1)
open DriverRouteReady.Controls (model types play input meaning)
open DriverWitness (passes mix follow_within)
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
  have actual : ∃ s, play (model 1) = some s ∧ s.objects = some [first,LinkShared.second] ∧
      s.out = some ByteArray.empty := by
    refine ⟨(play (model 1)).getD (start (model 1)),?_,?_,?_⟩ <;> kernel_rfl
  obtain ⟨s,run,objs,out⟩ := actual
  have material : Materialized (i := types) files id s := by
    refine ⟨⟨first,LinkShared.second,objs,rfl,rfl⟩,?_⟩
    intro path mem b read
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> simp [DriverPositiveExample.PC.files] at read <;>
      subst b <;> kernel_rfl
  have obs : ∀ pool, DriverRouteFresh.observed files j1 program cold pool checks
      (machines (i := types) id s) passes := by
    intro pool
    have ms : machines (i := types) id s = targets := by rw [machines,objs]; rfl
    unfold DriverRouteFresh.observed
    rw [early,ms,risks,done]
    exact ⟨40,follow_within (pick := pick) (by decide +kernel)⟩
  have enough : ∀ extra kept p t, Chose meaning files argv program extra kept p →
      (driven (model 1)).scan p = some t →
      (meaning.slots t).Enough (program.grown extra) (meaning.changes p) kept := by
    intro extra kept p t chosen _
    rw [chosen.knows.2.1,chosen.knows.2.2]
    exact DriverNoSlotPC.Examples.accepted.2.2.2.2
  have extracted : DirectOrder checks.extracted := by unfold DirectOrder; decide
  have visits : DirectOrder checks.visits := by unfold DirectOrder; decide
  obtain ⟨valid,exec,pure_,no,result,p,t,f,a,extra,kept,same,hp,_,ready⟩ :=
    DriverRouteReady.ready rfl DriverRouteReady.Controls.linked hands DriverRouteFresh.Cases.fresh
      material extracted visits got (obs .caller) run out DriverRouteReady.Controls.faithful
      DriverWitness.together.2.2.1 DriverRouteReady.Controls.policy DriverRouteReady.Controls.fits
      DriverRouteReady.Controls.choose enough
  cases Option.some.inj (hp.symm.trans DriverRouteReady.Controls.selected)
  exact ⟨guards,early,s,extra,kept,t,f,a,obs,valid,exec,pure_,no,result,same,ready⟩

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
      relaxableGot := [mayRelax [2,9],false] } = .check "extend_far_targets" := by kernel_rfl

#print axioms positive
#print axioms aliasRepair
#print axioms fallback
#print axioms gotRetry
end LinkReference.Equivalence.DriverExitPair

import DriverRouteGuardsModel

/-! Specialize RouteReady with no assumed successful decisions, schedule,
replay or output. The final linker is a model on one snapshot and argv.
It uses the Lean image writer as a fixture, not Bald's writer. -/
namespace LinkReference.Equivalence.DriverRouteGuards
open LinkRoutes LinkSchedule DriverRouteEvidence
open DriverFreshExits (argv Pool)
open DriverPositiveExample.PC (files program first image own bfd)
open DriverRouteEvidence.Witness (j1)
open DriverRouteReady.Controls (types meaning)
open DriverRouteFresh (Materialized DirectOrder machines)
open DriverExitPair (hands checks got)
open DriverWitness (passes mix)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem choice (b : ByteArray) (p) (hp : (driven (calls b)).select files argv = some p) :
    ∃ extra kept, Chose meaning files argv program extra kept p := by
  cases Option.some.inj (hp.symm.trans (selected b))
  refine ⟨[],fun _ => true,DriverRouteReady.Controls.linked,by kernel_rfl,?_,rfl,rfl⟩
  change input.files = program.link.source.files.toList.map (·.bytes)
  rw [DriverPositiveExample.PC.selected,DriverPositiveExample.PC.one_is,LinkShared.Run.two_is]
  rfl

theorem materialized {s : State types.types} (objs : s.objects = some [first,LinkShared.second]) :
    Materialized (i := types) files id s := by
  refine ⟨⟨first,LinkShared.second,objs,rfl,rfl⟩,?_⟩
  intro path mem b read
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> simp [DriverPositiveExample.PC.files] at read <;>
    subst b <;> kernel_rfl

variable {disk : DriverFreshExits.State}

/-- The driver proof does not rely on the bytes being correct. Even a
different writer payload leaves the decisions and retained inputs intact. -/
theorem execution (missing : disk.cache.bind files.read = none) (b : ByteArray) :
    ∃ s, play (calls b) = some s ∧
      (∀ pool, schedule disk pool = some passes ∧
        DriverRouteFresh.observed files j1 program disk pool checks (machines (i := types) id s) passes) ∧
      Returns table .link true passes ∧ Does (calls b) mix files argv (start (calls b)) passes s ∧
      Atom.foreign ∉ passes ∧ .call .again true ∉ passes ∧ s.out = some b ∧
      DriverRouteReady.retained s = some input ∧
      ∃ t f a extra kept, DriverRouteLast.Exact (calls b) s input t f a ∧
        Ready (driven (calls b)) meaning files argv program extra kept input t
          ((calls b).sections f,a) := by
  obtain ⟨s,run,objs,out⟩ := played b
  have material := materialized objs
  have routeOk := fun pool => (observation missing material pool passes).mpr
    (scheduled missing pool).2
  have extracted : DirectOrder checks.extracted := by unfold DirectOrder; decide
  have visits : DirectOrder checks.visits := by unfold DirectOrder; decide
  obtain ⟨valid,exec,pure_,no,result,p,t,f,a,extra,kept,same,hp,exact_,ready⟩ :=
    DriverRouteReady.ready rfl DriverRouteReady.Controls.linked hands (guards missing).1 material extracted visits got
      (routeOk .caller) run out (faithful b) DriverWitness.together.2.2.1 (policy b)
      (ordinary b) (choice b) (fun _ _ _ t chosen _ => DriverSlotPair.sound rfl chosen t)
  cases Option.some.inj (hp.symm.trans (selected b))
  exact ⟨s,run,fun pool => ⟨(scheduled missing pool).1,routeOk pool⟩,
    valid,exec,pure_,no,result,same,t,f,a,extra,kept,exact_,ready⟩

/-- Propagate a missing schedule, failed reference write or failed replay.
Only the fixed command in meaning.on is covered by the theorem below. -/
noncomputable def linker (s : DriverFreshExits.State) (pool : Pool) : Linker :=
  fun fs args => do
    let xs ← schedule s pool
    let b ← image.write.toOption
    let t ← replay (calls b) mix fs args xs (start (calls b))
    t.out

theorem positive (missing : disk.cache.bind files.read = none) (pool : Pool) :
    DrivesFor (calls own) DriverFreshExits.driver mix meaning.on (linker disk pool) ∧
    linker disk pool files argv = some own ∧ Stage.link (calls own) files argv = some own ∧
    referenceFor DriverFreshExits.driver files argv = some own ∧ ¬ Excused program ∧
    Shows program own ∧ Relr.Elf.number own 4099 4 = 1 := by
  obtain ⟨s,run,all,valid,exec,pure_,_,out,_⟩ := execution missing own
  have result : linker disk pool files argv = some own := by
    rw [linker,(all pool).1,DriverPositiveExample.PC.writes]
    change (play (calls own)).bind (fun t => t.out) = _
    rw [run]
    exact out
  obtain ⟨b,hb,stage⟩ := (LinkRoutes.driver (faithful own) DriverWitness.together.2.2.1
    valid exec).1 rfl
  cases Option.some.inj (hb.symm.trans out)
  refine ⟨?_,result,stage,bfd.2.1,bfd.2.2,reference_shows bfd.1 bfd.2.1,
    DriverFramesPair.Example.pair.2.2.1⟩
  rintro _ _ ⟨rfl,rfl⟩ _
  exact ⟨true,passes,s,valid,exec,fun _ => pure_,result.trans out.symm⟩

theorem cold :
    ∀ pool, linker DriverFreshExits.Cases.cold pool files argv = some own :=
  fun pool => (positive (disk := DriverFreshExits.Cases.cold) (by kernel_rfl) pool).2.1

#print axioms execution
#print axioms positive
#print axioms cold
end LinkReference.Equivalence.DriverRouteGuards

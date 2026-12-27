import DriverIntakeJoinRun
import DriverEagerPopulationIntake

/-! Instantiate the load boundary with the existing eager prepare_loaded
projection. Selection, reporting and the materializer contract are
required on the very same rows that survived both earlier calls. -/
namespace LinkReference.Equivalence.DriverIntakeJoin
open DriverProductionRoot DriverProductionObserve DriverDriveSites
open DriverDriveMember (Workers ReadPair Leading)
open DriverFreshExits (argv)
open CoreLink (Files)

set_option maxRecDepth 8192
attribute [local irreducible] callFull callExpanded DriverDriveImplicit.original DriverDriveMember.call

variable {τ : Type} [bald_output_apply_types.Foreign τ]
  {ε G R D L C E H X : Type} {i : BaldStage.Inner}
  (s : Aux ε G) (view : G → View τ C E H X)
  (resolve : String → String) (display : ε → String)
  (r : Native (Bald.Types i τ) ε G (DriverEagerPopulation.Prepared (BaldStage.Parsed τ)) R D L)
  (c : G → DriverEagerPopulation.Calls (BaldStage.Parsed τ)) (unsupported : ε)
  {src : Bald.Source τ} {x : BaldStage.Settings} {fs : Files}
  {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  {state : DriverFreshExits.State}

local notation "eager" => eagerSites r (raw view) c unsupported
local notation "caller" => project eager (aux s view fs resolve display) fs

def eagerIntake (layouts : bald_input_parse.Layouts σ)
    (scope : DriverUnifiedScope.Scope fs argv) (miss : state.cache.bind fs.read = none)
    (reads : ReadPair i src fs x) (lead : Leading σ src fs x)
    (workers : Workers r src fs x (raw view))
    (flags : ∀ g, r.expand fs argv = .ok g → DriverDriveImplicit.Fresh (view g))
    (ready : s.setup fs argv = .ok ())
    (population : ∀ g, r.expand fs argv = .ok g →
      DriverEagerPopulation.Fresh (c g) ((raw view g).map Raw.object)) :
    Intake caller (Bald.front i src) fs x :=
  DriverIntakeJoin.intake s view resolve display eager layouts scope miss reads lead workers
    flags ready fun g start => by
      obtain ⟨p,load,objs,_⟩ := eagerLoaded r (raw view) c unsupported g (population g start)
      exact ⟨p,load,objs⟩

theorem indexed (layouts : bald_input_parse.Layouts σ)
    (scope : DriverUnifiedScope.Scope fs argv) (miss : state.cache.bind fs.read = none)
    (reads : ReadPair i src fs x) (lead : Leading σ src fs x)
    (workers : Workers r src fs x (raw view))
    (flags : ∀ g, r.expand fs argv = .ok g → DriverDriveImplicit.Fresh (view g))
    (ready : s.setup fs argv = .ok ())
    (population : ∀ g, r.expand fs argv = .ok g →
      DriverEagerPopulation.Fresh (c g) ((raw view g).map Raw.object)) :
    ∃ g p, Entry caller fs argv g p ∧ p.files = (view g).units.map Raw.object ∧
      p.fileIndices = [0,1] ∧ (caller).run fs argv = r.finish p ∧
      callFull (leaves eager (aux s view fs resolve display) fs argv) =
        some (.returned (r.finish p)) := by
  let t := DriverIntakeJoin.eagerIntake s view resolve display r c unsupported layouts scope miss
    reads lead workers flags ready population
  obtain ⟨g,h,len,_⟩ := sameBatch s view resolve display r layouts
    (DriverProductionObserve.fresh scope state miss).1 reads lead workers flags
  obtain ⟨p,load,objs,indices⟩ := eagerLoaded r (raw view) c unsupported g (population g h)
  have entry : Entry caller fs argv g p := ⟨t.run,h,t.expanded g h,load⟩
  have ret := (handoff s view fs resolve display eager layouts scope miss reads lead workers
    flags ready g h).2.1
  rw [load] at ret
  have ids : p.fileIndices = [0,1] := indices.trans (congrArg List.range len)
  exact ⟨g,p,entry,objs,ids,entry.result,ret⟩

#print axioms DriverIntakeJoin.eagerIntake
#print axioms indexed
end LinkReference.Equivalence.DriverIntakeJoin

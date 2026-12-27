import DriverIntakeJoin
import DriverDriveSitesSetup

/-! Keep the return/drop distinction visible before observing the answer.
No statement about completion, unwinding or persistence of the handle. -/
namespace LinkReference.Equivalence.DriverIntakeJoin
open DriverProductionRoot DriverProductionObserve DriverDriveSites
open DriverDriveMember (Workers ReadPair Leading)
open DriverFreshExits (argv)
open CoreLink (Files)

set_option maxRecDepth 8192
attribute [local irreducible] callFull callExpanded DriverDriveImplicit.original DriverDriveMember.call

variable {τ : Type} [bald_output_apply_types.Foreign τ]
  {ε G P R D L C E H X : Type} {i : BaldStage.Inner}
  (s : Aux ε G) (view : G → View τ C E H X) (fs : Files)
  (resolve : String → String) (display : ε → String)
  (r : Native (Bald.Types i τ) ε G P R D L)

local notation "joined" => aux s view fs resolve display
local notation "sites" => leaves r joined fs argv

/-- Inspect the actual setup path with the same opaque warm result
that feeds the caller. An error here does not drop a started handle. -/
theorem setupError (stripDebug : Bool) (e : ε) (bad : s.setup fs argv = .error e) :
    setupRun stripDebug ((joined).setup fs argv) = some (.error e) ∧
    callFull sites = some (.returned (.error e)) := by
  have h : (sites).setup = .error e := bad
  constructor
  · rw [setupReturn,startReturn,setup,bad]
  · rw [fullResult,h]

theorem workersError (ready : s.setup fs argv = .ok ()) (e : ε)
    (bad : r.expand fs argv = .error e) : callFull sites = some (.dropped e) := by
  have h : (sites).setup = .ok () := ready
  have w : (sites).inputs = .error e := bad
  rw [fullResult,h,w]

/- Expose the continuation before loading, so a failed preparation
is covered too. The worker equation is needed only for a reached g. -/
variable {src : Bald.Source τ} {x : BaldStage.Settings}
  {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  {state : DriverFreshExits.State}
  (layouts : bald_input_parse.Layouts σ)
  (scope : DriverUnifiedScope.Scope fs argv) (miss : state.cache.bind fs.read = none)
  (reads : ReadPair i src fs x) (lead : Leading σ src fs x)
  (workers : Workers r src fs x (raw view))
  (flags : ∀ g, r.expand fs argv = .ok g → DriverDriveImplicit.Fresh (view g))
  (ready : s.setup fs argv = .ok ())

include layouts scope miss reads lead workers flags ready

theorem handoff (g : G) (start : r.expand fs argv = .ok g) :
    callFull sites = callExpanded sites g ∧
    callFull sites = some (.returned ((r.load g).bind r.finish)) ∧
    (project r joined fs).run fs argv = (r.load g).bind r.finish := by
  have h : (sites).setup = .ok () := ready
  have w : (sites).inputs = .ok g := start
  have d := direct s view resolve display r layouts scope miss reads lead workers flags
  have a : (sites).implicitArgs g = .ok () := (d g start).1
  have m : (sites).member g = .ok g := (d g start).2
  have f : callFull sites = callExpanded sites g := by simp only [fullResult,h,w,a,m]
  have ctx (e : ε) : (sites).context e = e :=
    DriverDriveRefusal.contextEq _ fs resolve display (DriverDriveRefusal.ordinary scope) e
  have tag (v : Answer ε) : tagged sites v = v := by
    cases v <;> simp [tagged,ctx]
  have ret : callFull sites = some (.returned ((r.load g).bind r.finish)) := by
    rw [f,expandedResult]
    simp only [tag]
    rfl
  refine ⟨f,ret,?_⟩
  change linkFull sites = _
  apply Option.some.inj
  unfold linkFull
  rw [Option.some_get,ret]
  rfl

/-- Supply the exact reached Entry, including the path to finish.
An arbitrary successful image is handed back without altering its bytes. -/
theorem reached
    (loaded : ∀ g, r.expand fs argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw view g).map Raw.object) :
    ∃ g pop, Entry (project r joined fs) fs argv g pop ∧
      r.objects pop = (raw view g).map Raw.object ∧
      callFull sites = some (.returned (r.finish pop)) ∧
      ∀ image, r.finish pop = .ok image → (project r joined fs).run fs argv = .ok image := by
  let t := intake s view resolve display r layouts scope miss reads lead workers flags ready loaded
  obtain ⟨g,h,_⟩ := sameBatch s view resolve display r layouts
    (DriverProductionObserve.fresh scope state miss).1 reads lead workers flags
  obtain ⟨pop,load,objs⟩ := loaded g h
  have entry : Entry (project r joined fs) fs argv g pop :=
    ⟨t.run,h,t.expanded g h,load⟩
  have ret := (handoff s view fs resolve display r layouts scope miss reads lead workers flags
    ready g h).2.1
  rw [load] at ret
  exact ⟨g,pop,entry,objs,ret,fun _ ok => entry.result.trans ok⟩

#print axioms setupError
#print axioms workersError
#print axioms handoff
#print axioms reached
end LinkReference.Equivalence.DriverIntakeJoin

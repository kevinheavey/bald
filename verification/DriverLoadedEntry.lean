import DriverCallerSelection
import DriverEagerPopulationIntake

/-! Transfer the one worker observation to the eager load. The paths
may coincide. Only the last step into CallerSelection uses a.o b.o. -/
namespace LinkReference.Equivalence.DriverLoadedEntry
open DriverProductionObserve DriverProductionRoot
open DriverCallerSelection (projected selected)
open DriverFreshExits (argv)
open DriverEagerPopulation (Fresh)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : LinkRoutes.Types} {ε G R D L : Type}
  {r : Native T ε G (DriverEagerPopulation.Prepared T.Object) R D L}
  {view : G → Inputs T.Object} {fs : CoreLink.Files} {x : T.Settings}
  {args : List String} {rows : Inputs T.Object} {workers : Option (Inputs T.Object)}
  {c : DriverEagerPopulation.Calls T.Object} (unsupported : ε)

local notation "s" => eagerSites r view (fun _ => c) unsupported

/-- Supply the load obligation of OriginPair.enter at every successful
expansion. The callback facts concern just the worker return, before
there is a group or a prepared population to compare it to. -/
theorem loadAt
    (project : (r.expand fs args).toOption.map (fun g => (r.settings g,view g)) =
      workers.map (x,·))
    (returned : workers = some rows) (ready : Fresh c (rows.map Raw.object))
    (g : G) (opened : r.expand fs args = .ok g) :
    ∃ pop, (s).load g = .ok pop ∧ pop.files = rows.map Raw.object ∧
      pop.fileIndices = List.range rows.length := by
  rw [opened,returned] at project
  have eq : view g = rows := congrArg Prod.snd (Option.some.inj project)
  rw [← eq] at ready ⊢
  exact eagerLoaded r view (fun _ => c) unsupported g ready

variable {g : G} {pop : DriverEagerPopulation.Prepared T.Object}
  {f : Front T} {tail : LinkRoutes.Calls T}

/-- Recover Intake from this Entry alone. No worker or load premise
about a second expansion, and no success premise for finish. -/
def intake (entry : Entry r fs argv g pop)
    (batch : expand f fs (r.settings g) paths = some (view g))
    (files : r.objects pop = (view g).map Raw.object) :
    Intake r f fs (r.settings g) where
  raw := view
  run := entry.run
  workers := by erw [entry.opened,serialGroups (front := f) (fs := fs) (x := r.settings g),batch]; rfl
  expanded := by
    intro i hi
    cases Except.ok.inj (entry.opened.symm.trans hi)
    exact entry.expanded
  loaded := by
    intro i hi
    cases Except.ok.inj (entry.opened.symm.trans hi)
    exact ⟨pop,entry.loaded,files⟩

/-- Use the actual command as well as its projection. The native
binding and kept mask refer to the very files returned by load. -/
theorem selection (entry : Entry r fs argv g pop)
    (cmd : f.command fs argv = some (r.settings g,paths))
    (batch : expand f fs (r.settings g) paths = some (view g))
    (files : r.objects pop = (view g).map Raw.object)
    {prep : DriverProductionObserve.Prepared (calls f tail) (r.settings g) (r.objects pop)}
    (gates : Gates r pop prep) {a : R} (bound : r.bind pop = .ok a) :
    LinkRoutes.Stage.inputs (calls f tail) fs argv = some (selected r g pop a) ∧
    LinkRoutes.Stage.inputs (calls (projected r view f) tail) fs argv =
      some (selected r g pop a) := by
  let h := intake entry batch files
  have result := DriverCallerSelection.inputs h entry.opened entry.loaded gates bound
  have same : (calls f tail).openInputs fs argv =
      (calls (projected r view f) tail).openInputs fs argv := by
    erw [opened f tail cmd,opened (projected r view f) tail (DriverCallerSelection.commandOf h entry.opened entry.loaded)]
    rfl
  refine ⟨?_,result⟩
  unfold LinkRoutes.Stage.inputs
  rw [same]
  exact result

#print axioms loadAt
#print axioms intake
#print axioms selection
end LinkReference.Equivalence.DriverLoadedEntry

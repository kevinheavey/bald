import DriverEagerPopulationIntake
import DriverLoadedObjects

/-! Specialize the reached-group obligations to production materialization.
The native driver equations, selection and reports remain separate. -/
namespace LinkReference.Equivalence.DriverLoadedObjects
open _root_.DriverLoadedObjects
open DriverProductionObserve
open CoreLink (Files)
open LinkRoutes (Types)
open DriverProductionRoot (Front Inputs Raw)
open DriverFreshExits (argv)
open DriverEagerPopulation (Calls Ordinary)

variable {T : Types} {σ ε G R D L : Type}
  [bald_input_materialize.Foreign σ] [bald_input_materialize.Calls σ]
  (v : View σ T.Object) (par : G → bald_par.Par)
  (storage : G → SharedTypes.bald_input_storage.LinkStorage (σ := σ))
  (kind : G → DriverPrepareLoaded.OutputKind)
  (r : Native T ε G (DriverEagerPopulation.Prepared T.Object) R D L)
  (raw : G → Inputs T.Object) (c : G → Calls T.Object) (unsupported : ε)

def sites := eagerSites r raw
  (fun g => production v (par g) (storage g) (kind g) (c g)) unsupported

theorem loaded (wide : System.Platform.numBits = 64) (g : G)
    (h : Ordinary (c g) ((raw g).map Raw.object)) :
    let s := sites v par storage kind r raw c unsupported
    ∃ p, s.load g = .ok p ∧ s.objects p = (raw g).map Raw.object ∧
      p.fileIndices = List.range (raw g).length :=
  eagerLoaded r raw (fun i => production v (par i) (storage i) (kind i) (c i))
    unsupported g (fresh v _ _ _ wide h)

variable {front : Front T} {fs : Files} {x : T.Settings}

def intake (wide : System.Platform.numBits = 64)
    (run : r.run fs argv = (r.expand fs argv).bind r.expanded)
    (workers : (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups front fs x).mapM id).map (x,·))
    (expanded : ∀ g, r.expand fs argv = .ok g →
      r.expanded g = ((sites v par storage kind r raw c unsupported).load g).bind r.finish)
    (ordinary : ∀ g, r.expand fs argv = .ok g → Ordinary (c g) ((raw g).map Raw.object)) :
    Intake (sites v par storage kind r raw c unsupported) front fs x :=
  eagerIntake r raw (fun g => production v (par g) (storage g) (kind g) (c g))
    unsupported run workers expanded (fun g reached => fresh v _ _ _ wide (ordinary g reached))

#print axioms loaded
#print axioms intake
end LinkReference.Equivalence.DriverLoadedObjects

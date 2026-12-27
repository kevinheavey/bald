import DriverEagerPopulation
import DriverProductionObserveInput

/-! The loaded branch of the native driver. Only the population call and
its object projection change here. In particular, the two equations for
the driver before and after expansion remain separate obligations. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open CoreLink (Files)
open LinkRoutes (Types)
open DriverProductionRoot (Front Inputs Raw)
open DriverFreshExits (argv)
open DriverEagerPopulation (Calls Fresh prepareLoaded)

variable {T : Types} {ε G R D L : Type}
  (r : Native T ε G (DriverEagerPopulation.Prepared T.Object) R D L)
  (raw : G → Inputs T.Object) (c : G → Calls T.Object) (unsupported : ε)

/-- The projected caller consumes the actual eager objects in occurrence
order. The fallback error for an unsupported execution is unreachable
under the hypotheses of `eagerLoaded`. -/
def eagerSites : Native T ε G (DriverEagerPopulation.Prepared T.Object) R D L :=
  { r with
    load := fun g => match prepareLoaded (c g) ((raw g).map Raw.object) with
      | some p => .ok p
      | none => .error unsupported
    objects := fun p => p.files }

/-- This is the obligation of `Intake.loaded` with the indices retained. -/
theorem eagerLoaded (g : G) (h : Fresh (c g) ((raw g).map Raw.object)) :
    let s := eagerSites r raw c unsupported
    ∃ p, s.load g = .ok p ∧ s.objects p = (raw g).map Raw.object ∧
      p.fileIndices = List.range (raw g).length := by
  obtain ⟨p,run,files,indices⟩ := DriverEagerPopulation.loaded h
  refine ⟨p,?_,files,by simpa using indices⟩
  simp only [eagerSites,run]

variable {front : Front T} {fs : Files} {x : T.Settings}

/-- Selection, reporting and materialization are required only on
reached groups. No equation for the result of loading is assumed. -/
def eagerIntake
    (run : r.run fs argv = (r.expand fs argv).bind r.expanded)
    (workers : (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups front fs x).mapM id).map (x,·))
    (expanded : ∀ g, r.expand fs argv = .ok g →
      r.expanded g = ((eagerSites r raw c unsupported).load g).bind r.finish)
    (fresh : ∀ g, r.expand fs argv = .ok g → Fresh (c g) ((raw g).map Raw.object)) :
    Intake (eagerSites r raw c unsupported) front fs x where
  raw := raw
  run := run
  workers := workers
  expanded := expanded
  loaded := by
    intro g reached
    obtain ⟨p,ok,files,_⟩ := eagerLoaded r raw c unsupported g (fresh g reached)
    exact ⟨p,ok,files⟩

/-- In the two-object driver, keep both disk observations and the actual
file index vector, even when the two inputs have equal bytes. -/
theorem eagerPair {bytes : T.Object → ByteArray} {a b}
    (reads : Reads front fs x bytes)
    (left : fs.read "a.o" = some a) (right : fs.read "b.o" = some b)
    (workers : (r.expand fs argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups front fs x).mapM id).map (x,·))
    (fresh : ∀ g, r.expand fs argv = .ok g → Fresh (c g) ((raw g).map Raw.object)) :
    let s := eagerSites r raw c unsupported
    ∃ g p u v, s.expand fs argv = .ok g ∧ s.load g = .ok p ∧ s.objects p = [u,v] ∧
      p.fileIndices = [0,1] ∧ bytes u = a ∧ bytes v = b := by
  obtain ⟨u,v,one,two,made⟩ := batch reads left right
  rw [serialGroups,made] at workers
  cases reached : r.expand fs argv with
  | error e => rw [reached] at workers; cases workers
  | ok g =>
    rw [reached] at workers
    have same := congrArg Prod.snd (Option.some.inj workers)
    obtain ⟨p,ok,files,indices⟩ := eagerLoaded r raw c unsupported g (fresh g reached)
    refine ⟨g,p,u,v,reached,ok,files.trans (congrArg (List.map Raw.object) same),?_,one,two⟩
    exact indices.trans (congrArg (fun xs => List.range xs.length) same)

#print axioms eagerLoaded
#print axioms eagerPair
#print axioms eagerIntake
end LinkReference.Equivalence.DriverProductionObserve

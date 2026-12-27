import DriverProductionObserveScope
import DriverScopeDisk

/-! The early guards on a single surrounding disk. The resolved cache
path includes a possible default user cache. Stripping turns off the
incremental request, but does not turn off reads of an earlier cache. -/
namespace LinkReference.Equivalence.DriverPollFresh
open CoreLink (Files)
open DriverFreshExits
open DriverRouteEvidence.Witness (j1)
open DriverScopeDisk (Scope)
open DriverUnifiedScope (InputKind)

variable {fs : Files} {xs : List String} {s : DriverFreshExits.State}

/-- Only the resolved pathname matters. An inaccessible file also suffices. -/
def Missing (fs : Files) (path : Option String) : Prop :=
  ∀ p, path = some p → ∀ bytes, fs.read p ≠ some bytes

theorem Missing.bind (h : Missing fs s.cache) : s.cache.bind fs.read = none := by
  cases e : s.cache with
  | none => rfl
  | some p =>
    change fs.read p = none
    cases r : fs.read p with
    | none => rfl
    | some b => exact (h p e b r).elim

private theorem eagerA (k : InputKind) : plain (DriverScopeDisk.first k) := by
  obtain ⟨⟨_,read,good⟩,_⟩ :=
    DriverProductionObserve.operands (DriverUnifiedScope.inhabited k)
  rw [(DriverScopeDisk.original k).readA] at read
  exact (Option.some.inj read).symm ▸ good

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem command (h : Scope fs xs) (s : DriverFreshExits.State) :
    HandsFor driver fs xs j1 ∧ request xs = none ∧
    incremental j1 (request xs) s.eligible = false ∧
    inputs fs s j1 = some [.object 0 false,.object 0 false] := by
  obtain ⟨rfl,k,r⟩ := h
  have paths : j1.inputs.mapM DriverFreshExits.operand = some ["a.o","b.o"] := by kernel_rfl
  refine ⟨r.hands,rfl,?_,?_⟩
  · cases e : s.eligible <;> kernel_rfl
  · have a := eagerA k
    unfold plain at a
    unfold inputs
    rw [paths]
    simp [r.readA,r.readB,a,DriverFreshExits.Cases.right]
    rfl

theorem guards (h : Scope fs xs) (cold : DriverFreshExits.loaded fs s = false) : Guards fs s j1 := by
  have eq := h.1
  have same : xs = argv := eq
  obtain ⟨_,_,off,units⟩ := command h s
  rw [same] at off
  exact ⟨off,cold,fun _ => by simp [repair,cold,off],_,units,rfl,rfl,rfl⟩

/-- With a fixed decoder, even a readable file may suffice. This
characterizes the precise exclusion uniformly over the probe policy. -/
theorem fixed (h : Scope fs xs) (s : DriverFreshExits.State) :
    (∀ p, s.cache = some p → ∀ b, fs.read p = some b → s.decode b = false) ↔
    ∀ probes pool, branch fs {s with probes} j1 pool = .proceed false := by
  constructor
  · intro reject probes pool
    apply proceeds
    apply guards h
    change DriverFreshExits.loaded fs s = false
    unfold DriverFreshExits.loaded
    cases e : s.cache with
    | none => rfl
    | some p =>
      change (fs.read p).any s.decode = false
      cases r : fs.read p with
      | none => rfl
      | some b => exact reject p e b r
  · intro all p path b read
    apply Bool.eq_false_iff.mpr
    intro yes
    have pass := all (fun _ => ⟨false,false,true,false,false⟩) .caller
    simp [branch,repair,DriverFreshExits.loaded,path,read,yes] at pass

/-- The exact disk-only requirement for uniform progress in the existing
guard model when neither the decoder nor the probes are constrained. -/
theorem cacheMiss (h : Scope fs xs) (s : DriverFreshExits.State) :
    Missing fs s.cache ↔ ∀ decode probes pool,
      branch fs {s with decode,probes} j1 pool = .proceed false := by
  constructor
  · intro miss decode probes pool
    apply proceeds
    apply guards h
    simp [DriverFreshExits.loaded,Missing.bind miss]
  · intro all p path b read
    have yes := all (fun _ => true) (fun _ => ⟨true,true,true,true,true⟩) .caller
    simp [branch,repair,DriverFreshExits.loaded,path,read] at yes

#print axioms cacheMiss
#print axioms command
#print axioms guards
#print axioms fixed
end LinkReference.Equivalence.DriverPollFresh

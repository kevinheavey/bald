import DriverGuardBoundCommand
import DriverGuardBoundObjects
import DriverExitPair

/-! The inspected early-exit model, for any direct path list in the
stripped GNU slice. No premise about success of selection or layout. -/
namespace LinkReference.Equivalence.DriverGuardBound
open CoreLink (Files)
open DriverGnuDomain
open DriverFreshExits hiding argv
open DriverExitPair (Pins finishLayout enabled noSecond)

/-- Only the inputs need readable directories. Other files, including
the default cache path when enabled, are queried on the same snapshot. -/
structure Raw (fs : Files) (ps : List String) : Prop where
  domain : Domain fs (argv true ps)
  readable : ∀ p ∈ ps, ∀ b, fs.read p = some b → directory b = true

structure Cold (fs : Files) (s : State) : Prop where
  missing : s.cache.bind fs.read = none
  output : fs.read "out" = none

variable {fs : Files} {ps : List String} {s : State}

/-- The fallback is unreachable on every named operand. -/
def bytesAt (fs : Files) (p : String) := (fs.read p).getD ByteArray.empty

theorem Raw.file (h : Raw fs ps) {p : String} (hp : p ∈ ps) :
    fs.read p = some (bytesAt fs p) ∧ regular (bytesAt fs p) = true ∧
    plain (bytesAt fs p) ∧ Relr.Elf.number (bytesAt fs p) 18 2 = 62 := by
  have d := DriverDomainOpen.directOfDomain h.domain p hp
  obtain ⟨_,_,_,b,r,reg⟩ := d
  have ea := plainOf reg (h.readable p hp b r)
  have raw := reg
  simp only [regular,header,Bool.and_eq_true,beq_iff_eq,and_assoc] at raw
  obtain ⟨_,_,_,_,_,_,_,_,_,machine,_⟩ := raw
  rw [bytesAt,r,Option.getD_some]
  exact ⟨rfl,reg,ea,machine⟩

/-- Recover the original pair-specific premise for arbitrary bytes and
probe policies without requiring either eager result from the caller. -/
theorem freshPair (h : Raw fs ["a.o","b.o"]) (cold : Cold fs s) : Fresh fs s := by
  obtain ⟨a,_,left,_⟩ := h.file (p := "a.o") (by simp)
  obtain ⟨b,_,right,_⟩ := h.file (p := "b.o") (by simp)
  exact ⟨cold.missing,cold.output,⟨_,a,left⟩,⟨_,b,right⟩⟩

private theorem units {paths : List String}
    (all : ∀ p ∈ paths, (fs.read p).bind eager = some (.object 0 false)) :
    paths.mapM (fun p => (fs.read p).bind eager) =
      some (List.replicate paths.length (.object 0 false)) := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    rw [List.mapM_cons,all p List.mem_cons_self,ih (fun q h => all q (.tail _ h)),
      List.length_cons,List.replicate_succ]
    rfl

theorem populationOf (h : Raw fs ps) (s : State) :
    inputs fs s (command ps) = some (List.replicate ps.length (.object 0 false)) := by
  have read : ∀ p ∈ ps, (fs.read p).bind eager = some (.object 0 false) := by
    intro p hp
    obtain ⟨r,_,ea,_⟩ := h.file hp
    rw [r]
    exact ea
  unfold inputs
  rw [operands]
  change (ps.mapM (fun p => (fs.read p).bind eager) >>= _) = _
  rw [units read]
  have same (n : Nat) : population (List.replicate n (.object 0 false)) s.libraries s.copies =
      List.replicate n (.object 0 false) := by
    simp [population]
  exact congrArg some (same ps.length)

private theorem directUnits (n : Nat) (hit : Bool) :
    let us := List.replicate n (UnitKind.object 0 false)
    originalIR us = false ∧ directRaw us = false ∧ retained us hit = false := by
  refine ⟨?_,?_,?_⟩
  · simp [originalIR,List.mem_replicate]
  · simp [directRaw,originalIR,List.count_eq_zero_of_not_mem,List.mem_replicate]
  · simp [retained]

theorem disabled (h : Domain fs (argv true ps)) (s : State) :
    incremental (command ps) (request (argv true ps)) s.eligible = false := by
  rw [(switches h).1]
  cases s.eligible <;> rfl

/-- Even on a warm disk, the only possible early exit is repair.
The model's literal request has the same value as the actual word scan. -/
theorem classify (h : Raw fs ps) (s : State) (pool : Pool) :
    branch fs s (command ps) pool =
      if (repair (DriverFreshExits.loaded fs s) false (s.probes pool)).isSome then .leave .repair
      else .proceed false := by
  have same : request DriverFreshExits.argv = request (argv true ps) :=
    (switches h.domain).1.symm
  obtain ⟨ir,raw,hit⟩ := directUnits ps.length s.selectionHit
  simp [branch,same,disabled h.domain,populationOf h,ir,hit,raw]

/-- Cache absence suffices for these particular guards, independently
of whether the output already exists. -/
theorem early (h : Raw fs ps) (missing : s.cache.bind fs.read = none) :
    Guards fs s (command ps) := by
  have off := disabled h.domain s
  rw [(switches h.domain).1] at off
  have miss : DriverFreshExits.loaded fs s = false := by simp [DriverFreshExits.loaded,missing]
  refine ⟨off,miss,fun pool => ?_,_,populationOf h s,directUnits ps.length s.selectionHit⟩
  change repair _ (incremental (command ps) none s.eligible) _ = _
  simp [repair,off,miss]

theorem exits (h : Raw fs ps) (cold : Cold fs s) :
    (∀ pool, branch fs s (command ps) pool = .proceed false) ∧
    (∀ {ε α : Type} (p : Pins) (other : Bool) (initial retry : Except ε α),
      finishLayout (enabled (incremental (command ps) (request (argv true ps)) s.eligible)
        (command ps).finish.relocatable other) p initial retry = initial) := by
  have g := early h cold.missing
  refine ⟨proceeds g,?_⟩
  rw [(switches h.domain).1]
  exact fun {_ _} => noSecond g

#print axioms freshPair
#print axioms populationOf
#print axioms classify
#print axioms early
#print axioms exits
end LinkReference.Equivalence.DriverGuardBound

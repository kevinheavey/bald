import DriverExitPair

/-! The direct GNU PC32 route. The only disk premise is a missing cache
entry on the very snapshot used for both reads. The guard interpretation
is still by inspection. The schedule below serializes forks left first. -/
namespace LinkReference.Equivalence.DriverRouteGuards
open LinkRoutes LinkSchedule DriverRouteEvidence DriverRouteFresh
open DriverFreshExits (argv branch Pool)
open DriverPositiveExample.PC (files program first)
open DriverRouteEvidence.Witness (j1)
open DriverExitPair (checks targets hands)
open DriverWitness (passes follow follow_within)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

variable {disk : DriverFreshExits.State}

theorem missing_iff :
    disk.cache.bind files.read = none ↔
    disk.cache ≠ some "a.o" ∧ disk.cache ≠ some "b.o" := by
  constructor
  · intro h
    constructor <;> intro eq <;> rw [eq] at h <;> contradiction
  · exact fun h => (DriverExitPair.fresh disk h.1 h.2).missing

noncomputable def words : Words :=
  route (guarded (risk j1 checks targets)) (next (DriverRouteFresh.layout j1 program.options checks))

/-- On an early exit observed is vacuous. Keep the branch test in the
scheduler, so such an exit can never certify a successful trace. -/
noncomputable def schedule (s : DriverFreshExits.State) (pool : Pool) :=
  match branch files s j1 pool with
  | .proceed false => follow words (fun f => ((words f).find? (fun w : Path => w.ok)).getD ⟨[],false⟩) 40 .link
  | _ => none

theorem guards (missing : disk.cache.bind files.read = none) :
    DriverFreshExits.Fresh files disk ∧
    (∀ pool, branch files disk j1 pool = .proceed false) ∧
    words = route (guarded clear) .settled := by
  obtain ⟨a,b⟩ := missing_iff.mp missing
  obtain ⟨_,early,_,safe,done⟩ := DriverExitPair.exits disk a b
  exact ⟨DriverExitPair.fresh disk a b,early,by rw [words,safe,done]⟩

/-- Search the restricted words themselves. No path choices, path
membership proofs or successful call results are supplied by the caller. -/
theorem scheduled (missing : disk.cache.bind files.read = none) (pool : Pool) :
    schedule disk pool = some passes ∧ Returns words .link true passes := by
  obtain ⟨_,early,eq⟩ := guards missing
  unfold schedule
  rw [early,eq]
  let t := route (guarded clear) .settled
  have found : follow t (fun f => ((t f).find? (fun w : Path => w.ok)).getD ⟨[],false⟩) 40 .link =
      some passes := by decide +kernel
  exact ⟨found,40,follow_within found⟩

variable {i : Between} {s : State i.types} {bytes : i.Object → ByteArray}

/-- Identify the actual machine list, including order and cardinality.
This works for any object representation with the two read-back laws. -/
theorem machines_eq (material : Materialized files bytes s) :
    machines bytes s = targets := by
  obtain ⟨a,b,objs,left,right⟩ := material.files
  have one : first = bytes a := Option.some.inj left
  have two : LinkShared.second = bytes b := Option.some.inj right
  rw [machines,objs,DriverExitPair.targets,one,two]
  rfl

theorem observation (missing : disk.cache.bind files.read = none)
    (material : Materialized files bytes s) (pool : Pool) (xs : List (Atom Call)) :
    DriverRouteFresh.observed files j1 program disk pool checks (machines bytes s) xs ↔
      Returns words .link true xs := by
  unfold DriverRouteFresh.observed
  rw [(guards missing).2.1,machines_eq material]
  rfl

/-- The decoder accepts either operand as a cache entry in this control.
In particular the vacuous observation cannot masquerade as a schedule. -/
theorem alias (pool : Pool) :
    let warm := {DriverFreshExits.Cases.cold with cache := some "b.o"}
    branch files warm j1 pool = .leave .repair ∧ schedule warm pool = none := by
  dsimp only
  rw [schedule,DriverExitPair.classify]
  exact ⟨rfl,rfl⟩

#print axioms scheduled
#print axioms observation
#print axioms alias
end LinkReference.Equivalence.DriverRouteGuards

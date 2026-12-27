import DriverDrainBridgeCollect
import DriverProductionDuplicate

/-! Assemble the existing Run at the enumerated shard. Table, initial-state,
input and reporter contracts are those of Run. The collection itself supplies
the successful walk. Neither the final shard nor its error bits are premises. -/
open Aeneas Aeneas.Std bald_resolve_walk
open bald_resolve_walk.bald_resolve_types (Global)
open _root_.bald_resolve_shard_state (ShardOut)
open DriverDrainExtract (Suffix)
namespace LinkReference.Equivalence.DriverProductionDuplicate.Drain

variable {σ ρ N G S : Type} [bald_resolve_walk.Foreign σ] [bald_resolve_shard_state.Foreign ρ]
  {inputs : Inputs (σ := σ)} {on : bald_resolve_walk.Contents} {jobs : Item N G S → Job inputs ρ}
  {numbers : alloc.vec.Vec N} {regions : List G} {sections : List S}
  {v : alloc.vec.Vec (ShardOut (σ := ρ))} {i : Nat} {n : N} {g : G} {s : S}

/-- The ordinary strict GNU caller can use the returned Run directly.
Warnings are absent independently of the walk's allow_multiple_def flag. -/
theorem run_at (empty : Bool) (limit : Nat) (text : Suffix)
    (col : Collected jobs (work numbers regions sections) v)
    (hn : numbers.val[i]? = some n) (hg : regions[i]? = some g) (hs : sections[i]? = some s)
    (shows : (jobs (i, ((n,g),s))).T → Nat → Option (Global (σ := σ)))
    (Inv : (jobs (i, ((n,g),s))).T → Option Nat → List Place → Prop)
    (Does : Place → Global (σ := σ) → Global (σ := σ) → Prop)
    (laws : LawfulFor Does (jobs (i, ((n,g),s))).inst on shows Inv)
    (steady : Steady Does inputs on) (regular : Regular inputs on)
    (few : inputs.files.val.length ≤ 2^32) (strict : inputs.policy.allow_multiple_def = false)
    (clashes : Clashes inputs (jobs (i, ((n,g),s))).hears (jobs (i, ((n,g),s))).vector)
    (inv : Inv (jobs (i, ((n,g),s))).t none [])
    (initial : ∀ k, shows (jobs (i, ((n,g),s))).t k = none) :
    ∃ run : Run inputs on (shard_out none empty limit text v.val),
      run.index = i ∧ run.shard.errors.val =
        ((run.vector run.out.2.2.2).val.mapIdx fun j e =>
          { e with message := e.message ++ (if empty then "" else text limit i j) }) := by
  have pos := work_index hn hg hs
  obtain ⟨out, ran, _⟩ := collected_at col pos
  obtain ⟨shard, found, identity, bits⟩ := sent empty limit text col pos ran
  let job := jobs (i, ((n,g),s))
  exact ⟨{ T := job.T, R := job.R, inst := job.inst, hears := job.hears,
           shows, Inv, Does, laws, steady, regular, few, strict,
           vector := job.vector, clashes, t := job.t, inv, empty := initial,
           sections := job.sections, notes := job.notes, r := job.r, out, ran,
           index := i, shard, found, sent := bits }, rfl, identity⟩

#print axioms run_at
end LinkReference.Equivalence.DriverProductionDuplicate.Drain

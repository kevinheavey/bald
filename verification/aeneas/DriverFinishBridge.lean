import DriverProductionDuplicateSink
import DriverMergeErrorExtractFinish

/-! Use the normal-return MIR projection for strict GNU resolution.
The vectors are those of the translated shard-state crate. An earlier
failure has no push trace. A successful trace can still be empty. -/
namespace LinkReference.Equivalence.DriverFinishBridge

open bald_resolve_shard_state bald_resolve_shard_state.bald_args_diagnostics
open DriverProductionDuplicate DriverMergeErrorExtract

variable {ρ W B : Type} [bald_resolve_shard_state.Foreign ρ]

def errors (s : ShardOut (σ := ρ)) : List ResolveError := s.errors.val

/-- Project the permutation of full errors on the actual input. The
interface also asks for a permutation on hypothetical lists of bits.
Only those other lists use the identity permutation. -/
def bitOrder (sort : Permute ResolveError) (xs : List ResolveError) : Permute Bool :=
  fun bits =>
    if h : bits = xs.map isDuplicate then
      ⟨(sort xs).val.map isDuplicate, by rw [h]; exact (sort xs).property.map _⟩
    else ⟨bits, .refl _⟩

variable (sort : W → Permute ResolveError) (initial : W → List ResolveError)
  (shards : W → List (ShardOut (σ := ρ))) (earlier : W → Option (List ResolveError))
  (later : W → Option B)

private def orderAt (w : W) : Permute Bool :=
  bitOrder (sort w) (merge_mid (initial w) ((shards w).map errors) ++ (earlier w).getD [])

/-- Supply every field of Finish, including its uniform equation. The
continuation returns a binding only on the Ok branch of resolve_finish. -/
def strict : Finish (projectedBind sort initial shards errors earlier later) shards false where
  initial w := (initial w).map isDuplicate
  earlier w := (earlier w).map (List.map isDuplicate)
  sort w es := (orderAt sort initial shards earlier w es).val
  sorted w es := (orderAt sort initial shards earlier w es).property
  later := later
  run := finish_run sort initial shards errors earlier later isDuplicate
    (orderAt sort initial shards earlier)

/-- The bits seen by the final check come from precisely the payload order
of this run, even when multiple diagnostics share a kind. -/
theorem sorted_kinds (w : W) (extra : List ResolveError) (ok : earlier w = some extra) :
    let f := strict sort initial shards earlier later
    let merged := merge_mid (initial w) ((shards w).map errors)
    f.sort w (extend (f.initial w) ((shards w).map kinds) ++ extra.map isDuplicate) =
      (sort w (merged ++ extra)).val.map isDuplicate := by
  have eq : extend ((initial w).map isDuplicate) ((shards w).map kinds) ++ extra.map isDuplicate =
      (merge_mid (initial w) ((shards w).map errors) ++ extra).map isDuplicate := by
    simp only [extended, merge_exact, List.map_append, List.map_flatten, List.map_map]
    rfl
  dsimp only [strict, orderAt]
  rw [eq, ok]
  simp [bitOrder]

/-- A reached shard contributes the actual duplicate to definition_errors.
Preserve every other occurrence, including equal messages in the prefix
and any later pushes. An earlier failure needs no such witness. -/
theorem delivered (w : W) {n : Nat} {s : ShardOut (σ := ρ)}
    (found : (shards w)[n]? = some s) (hit : true ∈ kinds s)
    (extra : List ResolveError) (ok : earlier w = some extra) :
    ∃ sent, resolve_finish (sort w) (initial w) ((shards w).map errors) extra = some (false, sent) ∧
      sent.Perm (initial w ++ (shards w).flatMap errors ++ extra) ∧
      (∃ e ∈ s.errors.val, isDuplicate e = true ∧ e ∈ sent) ∧
      (strict sort initial shards earlier later).sort w
        (extend ((initial w).map isDuplicate) ((shards w).map kinds) ++ extra.map isDuplicate) =
        sent.map isDuplicate := by
  obtain ⟨e, mem, dup⟩ := List.mem_map.mp hit
  let xs := merge_mid (initial w) ((shards w).map errors) ++ extra
  have perm := (sort w xs).property
  have before : e ∈ xs := by
    unfold xs
    rw [merge_exact]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨errors s, List.mem_map.mpr ⟨s, List.mem_of_getElem? found, rfl⟩, mem⟩))
  have after := perm.mem_iff.mpr before
  refine ⟨_, ?_, ?_, ⟨e, mem, dup, after⟩, sorted_kinds sort initial shards earlier later w extra ok⟩
  · dsimp only [resolve_finish]
    rw [pushes, List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem before),
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem after)]
    rfl
  · simpa [xs, merge_exact, List.flatMap_def] using perm

theorem failed (w : W) {n : Nat} {s : ShardOut (σ := ρ)}
    (found : (shards w)[n]? = some s) (hit : true ∈ kinds s) :
    projectedBind sort initial shards errors earlier later w = none :=
  (strict sort initial shards earlier later).failed found (es := kinds s) rfl hit

/-- No restriction on what the continuation returns. It is reached only
with an empty global vector, empty shard vectors and no later pushes. -/
theorem success (w : W) (b : B) :
    projectedBind sort initial shards errors earlier later w = some b ↔
      earlier w = some [] ∧ initial w = [] ∧
      (∀ s ∈ shards w, s.errors.val = []) ∧ later w = some b := by
  unfold projectedBind
  cases earlier w with
  | none => simp
  | some extra =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    dsimp only [resolve_finish]
    rw [pushes, (sort w _).property.isEmpty_eq, merge_exact]
    simp [List.isEmpty_iff, errors]
    split <;> simp_all
    rename_i h
    exact fun noExtra noInitial noShard => (h.1 noInitial noShard noExtra).elim

#print axioms success
#print axioms strict
#print axioms sorted_kinds
#print axioms delivered
#print axioms failed

end LinkReference.Equivalence.DriverFinishBridge

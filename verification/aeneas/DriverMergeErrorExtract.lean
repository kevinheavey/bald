import Std

/-!
Run `python3 verification/driver_merge_error_extract.py` to regenerate and check
the marked region from both dev MIR builds. The trusted lowering projects
normal execution from the move into merge_mid, after preflight. Vec contents
are lists of entire ResolveError values, parametric in their representation.
Vec into_iter / map / collect visits every element once in order.

The second projection specializes ResolveOptions.noinhibit_exec and
SymbolPolicy.ld_lld to false. "later" is the trace of push operands after
the merge. The extractor checks the allowed writes through Rest and the
orphan and TLS calls. We quantify over all such traces, including empty.
Sort is abstracted only by the standard slice permutation guarantee.

Some records the Err return and the arguments (ld_lld, errors) to
Diagnostics.definition_errors. None records the Ok path past an empty test.
This says nothing about message rendering, panic freedom, or which errors
resolve_mid produces.
-/
namespace DriverMergeErrorExtract

variable {E : Type}

abbrev Permute (E : Type) := (xs : List E) → {ys : List E // ys.Perm xs}

-- BEGIN MIR
def merge_mid (globalErrors : List E) (shards : List (List E)) : List E :=
  shards.foldl (fun acc payload => acc ++ payload) globalErrors

def resolve_finish (sort : Permute E) (globalErrors : List E) (shards : List (List E))
    (later : List E) : Option (Bool × List E) :=
  let errors := merge_mid globalErrors shards
  let errors := later.foldl (fun acc e => acc ++ [e]) errors
  if errors.isEmpty then none else
    let sorted := (sort errors).val
    if sorted.isEmpty then none else some (false, sorted)
-- END MIR

theorem merge_exact (globalErrors : List E) (shards : List (List E)) :
    merge_mid globalErrors shards = globalErrors ++ shards.flatten := by
  induction shards generalizing globalErrors with
  | nil => simp [merge_mid]
  | cons xs rest ih =>
    change merge_mid (globalErrors ++ xs) rest = _
    rw [ih, List.flatten_cons, List.append_assoc]

theorem pushes (xs later : List E) :
    later.foldl (fun acc e => acc ++ [e]) xs = xs ++ later := by
  induction later generalizing xs with
  | nil => simp
  | cons e rest ih => simp [ih]

variable (sort : Permute E) (globalErrors : List E) (shards : List (List E)) (later : List E)

/-- The two sources stay separate up to sort. Equal payloads from different
shards and the prefix all contribute to the multiplicity at refusal. -/
theorem strict_refuses (e : E)
    (reached : e ∈ globalErrors ∨ ∃ shard ∈ shards, e ∈ shard) :
    ∃ sent, resolve_finish sort globalErrors shards later = some (false, sent) ∧
      e ∈ sent ∧ sent.Perm (globalErrors ++ shards.flatten ++ later) := by
  let all := globalErrors ++ shards.flatten ++ later
  have mem : e ∈ all := List.mem_append_left _ (List.mem_append.mpr
    (reached.imp_right List.mem_flatten.mpr))
  have perm := (sort all).property
  have kept := perm.mem_iff.mpr mem
  refine ⟨_, ?_, kept, perm⟩
  have before : all.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)
  have after : (sort all).val.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem kept)
  dsimp only [resolve_finish]
  rw [merge_exact, pushes, before, after]
  rfl

theorem global_refuses (e : E) (h : e ∈ globalErrors) :
    ∃ sent, resolve_finish sort globalErrors shards later = some (false, sent) ∧ e ∈ sent := by
  obtain ⟨sent, err, kept, _⟩ := strict_refuses sort globalErrors shards later e (.inl h)
  exact ⟨sent, err, kept⟩

theorem shard_refuses (shard : List E) (atShard : shard ∈ shards) (e : E) (h : e ∈ shard) :
    ∃ sent, resolve_finish sort globalErrors shards later = some (false, sent) ∧ e ∈ sent := by
  obtain ⟨sent, err, kept, _⟩ :=
    strict_refuses sort globalErrors shards later e (.inr ⟨shard, atShard, h⟩)
  exact ⟨sent, err, kept⟩

#print axioms merge_exact
#print axioms strict_refuses
#print axioms global_refuses
#print axioms shard_refuses

end DriverMergeErrorExtract

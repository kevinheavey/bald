import DriverMergeErrorExtract

/-!
The equation for DriverProductionDuplicate.Finish.run at noinhibit = false.
Instantiate S with ShardOut, errors with (·.errors.val), and bit with
isDuplicate. The folds and guard below are definitionally extend and
checkErrors false. Neither catalog types nor the other branch are imports.

The Rust projection starts at merge_mid. An earlier exit gives none.
Otherwise earlier supplies just the intervening pushes. The continuation
projects the Ok path to Binding and includes the remaining driver checks.
-/
namespace DriverMergeErrorExtract

variable {W S E B : Type}

def projectedBind (sort : W → Permute E) (initial : W → List E)
    (shards : W → List S) (errors : S → List E)
    (earlier : W → Option (List E)) (later : W → Option B) (w : W) : Option B := do
  let extra ← earlier w
  match resolve_finish (sort w) (initial w) ((shards w).map errors) extra with
  | some _ => none
  | none => later w

private theorem map_merge (bit : E → Bool) (initial : List E) (rows : List S)
    (errors : S → List E) :
    (merge_mid initial (rows.map errors)).map bit =
      (rows.map (fun s => (errors s).map bit)).foldl (· ++ ·) (initial.map bit) := by
  induction rows generalizing initial with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [← List.map_append]
    exact ih _

private theorem empty_perm (xs : List E) (sort : Permute E) :
    (sort xs).val.isEmpty = xs.isEmpty := by
  exact (sort xs).property.isEmpty_eq

/-- Any permutation on bits works for the strict emptiness test. The
payload sort may distinguish equal bits by file, message or location. -/
theorem finish_run (sort : W → Permute E) (initial : W → List E)
    (shards : W → List S) (errors : S → List E)
    (earlier : W → Option (List E)) (later : W → Option B)
    (bit : E → Bool) (bitSort : W → Permute Bool) (w : W) :
    projectedBind sort initial shards errors earlier later w = (do
      let extra ← (earlier w).map (List.map bit)
      let merged := ((shards w).map (fun s => (errors s).map bit)).foldl (· ++ ·) ((initial w).map bit)
      guard (bitSort w (merged ++ extra)).val.isEmpty
      later w) := by
  unfold projectedBind
  cases earlier w with
  | none => rfl
  | some extra =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ← map_merge,
      ← List.map_append, empty_perm, List.isEmpty_map]
    dsimp only [resolve_finish]
    rw [pushes, empty_perm]
    cases (merge_mid (initial w) ((shards w).map errors) ++ extra).isEmpty <;> rfl

#print axioms finish_run

end DriverMergeErrorExtract

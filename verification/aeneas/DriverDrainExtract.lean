import DriverDrainExtractMir

/-! Normal returns from the serial/parallel collect join in resolve_mid_exclusions.
The second projection records entry to the warning collection and its contents
before sorting. No claim about successful printing or later merge behavior. -/
namespace DriverDrainExtract

variable {K D : Type} (empty : Bool) (limit : Nat) (text : Suffix) (rows : List (ShardOut K))

theorem strict (D : Type) :
    resolve_mid_exclusions (none : Option D) empty limit text rows =
      (⟨if empty then rows else appendPlaces text limit rows, []⟩, none) := by
  cases empty <;> rfl

/-- The very same shard and error indices still find the original kind and
message, up to a suffix. This includes entries beyond the display limit. -/
theorem preserved (D : Type) (i j : Nat) (row : ShardOut K) (e : ResolveError K)
    (hi : rows[i]? = some row) (hj : row.errors[j]? = some e) :
    let mid := (resolve_mid_exclusions (none : Option D) empty limit text rows).1
    (mid.shard_out[i]?.bind fun out => out.errors[j]?) =
      some { e with message := e.message ++ (if empty then "" else text limit i j) } := by
  rw [strict]
  cases empty <;> simp [appendPlaces, hi, hj]

theorem nonempty (D : Type) (i : Nat) (row : ShardOut K)
    (hi : rows[i]? = some row) (h : row.errors ≠ []) :
    let mid := (resolve_mid_exclusions (none : Option D) empty limit text rows).1
    ∃ out, mid.shard_out[i]? = some out ∧ out.errors ≠ [] := by
  rw [strict]
  cases empty <;> simp [appendPlaces, hi, h]

/-- DriverProductionDuplicate.Run.found and .sent on the MIR projection.
Take E to be the catalog ResolveError, isDuplicate its kind test, and es
to be (vector out.2.2.2).val. The RHS is publish false reduced. The
input lists are the post-walk vectors in collection order. -/
theorem sent (D : Type) {E : Type} (isDuplicate : E → Bool) (message : E → String)
    (vectors : List (List E)) (index : Nat) (es : List E) (atWalk : vectors[index]? = some es) :
    let collected := vectors.map fun v =>
      resolve_shard_out (v.map fun e => ⟨message e, isDuplicate e⟩)
    let mid := (resolve_mid_exclusions (none : Option D) empty limit text collected).1
    ∃ shard, mid.shard_out[index]? = some shard ∧
      shard.errors.map ResolveError.kind = es.map isDuplicate := by
  dsimp only
  rw [strict]
  cases empty <;> simp [appendPlaces, atWalk, resolve_shard_out, Function.comp_def]
  apply List.ext_getElem?
  intro j
  simp [Option.map_map, Function.comp_def]

theorem warning (diagnostics : D) :
    let beforeSort := if empty then rows else appendPlaces text 0 rows
    resolve_mid_exclusions (some diagnostics) empty limit text rows =
      (⟨beforeSort.map (fun _ => ⟨[]⟩), []⟩, some (beforeSort.flatMap ShardOut.errors)) := by
  cases empty <;> rfl

/-- Same reached vector and nonempty places path in both modes. -/
theorem witness :
    let rows : List (ShardOut Unit) := [⟨[⟨"duplicate", ()⟩]⟩]
    let text : Suffix := fun _ _ _ => " at x"
    let run := fun d : Option Unit => resolve_mid_exclusions d false 1 text rows
    (run none).1.shard_out.map ShardOut.errors = [[⟨"duplicate at x", ()⟩]] ∧
    (run (some ())).1.shard_out.map ShardOut.errors = [[]] ∧
    (run (some ())).2 = some [⟨"duplicate at x", ()⟩] := by
  exact ⟨rfl, rfl, rfl⟩

#print axioms strict
#print axioms preserved
#print axioms nonempty
#print axioms sent
#print axioms warning
#print axioms witness

end DriverDrainExtract

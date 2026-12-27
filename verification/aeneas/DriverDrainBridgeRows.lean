import DriverDrainExtract
import DriverProductionDuplicateSink

/-! Decode the extracted error fields back into catalog ShardOuts. Other fields
come from the worker. No supplied final vector, truncation or size premise. -/
open Aeneas Aeneas.Std
open bald_resolve_shard_state bald_resolve_shard_state.bald_args_diagnostics
open DriverDrainExtract (Suffix)
namespace LinkReference.Equivalence.DriverProductionDuplicate.Drain

variable {ρ : Type} [bald_resolve_shard_state.Foreign ρ]

private abbrev Row := DriverDrainExtract.ShardOut ResolveErrorKind
private abbrev ErrorField := DriverDrainExtract.ResolveError ResolveErrorKind

private def encode (e : ResolveError) : ErrorField := ⟨e.message, e.kind⟩
private def decode (e : ErrorField) : ResolveError := ⟨e.message, e.kind⟩

private def project (row : ShardOut (σ := ρ)) : Row :=
  DriverDrainExtract.resolve_shard_out (row.errors.val.map encode)

variable (warnings : Option Unit) (empty : Bool) (limit : Nat) (text : Suffix)
  (rows : List (ShardOut (σ := ρ)))

private def fields : List Row :=
  (DriverDrainExtract.resolve_mid_exclusions warnings empty limit text (rows.map project)).1.shard_out

private theorem fits : ∀ r ∈ fields warnings empty limit text rows, r.errors.length ≤ Usize.max := by
  intro r hr
  unfold fields at hr
  cases warnings with
  | some d =>
    rw [DriverDrainExtract.warning] at hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    exact Nat.zero_le _
  | none =>
    rw [DriverDrainExtract.strict] at hr
    have bound : ∀ s ∈ rows.map project, s.errors.length ≤ Usize.max := by
      intro s hs
      obtain ⟨orig, _, rfl⟩ := List.mem_map.mp hs
      simpa only [project, DriverDrainExtract.resolve_shard_out, List.length_map] using
        orig.errors.property
    cases empty
    · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
      simpa only [List.length_mapIdx] using bound _ (List.getElem_mem hi)
    · exact bound _ hr

private def unpack (r : Row) (h : r.errors.length ≤ Usize.max) : alloc.vec.Vec ResolveError :=
  .from (r.errors.map decode) (by simpa only [List.length_map] using h)

/-- The actual MIR return determines every error vector. -/
def shard_out : List (ShardOut (σ := ρ)) :=
  rows.zipWith (fun row es => { row with errors := es })
    ((fields warnings empty limit text rows).pmap unpack (fits warnings empty limit text rows))

theorem count : (shard_out warnings empty limit text rows).length = rows.length := by
  have len : (fields warnings empty limit text rows).length = rows.length := by
    unfold fields
    cases warnings <;> cases empty <;>
      simp [DriverDrainExtract.strict, DriverDrainExtract.warning, DriverDrainExtract.appendPlaces]
  simp only [shard_out, List.length_zipWith, List.length_pmap, len, min_self]

variable {rows} {i : Nat} {row : ShardOut (σ := ρ)}

private theorem read_back (here : rows[i]? = some row) {r : Row}
    (atField : (fields warnings empty limit text rows)[i]? = some r) :
    ∃ s, (shard_out warnings empty limit text rows)[i]? = some s ∧
      s.errors.val = r.errors.map decode := by
  have h := fits warnings empty limit text rows r (List.mem_of_getElem? atField)
  refine ⟨{ row with errors := unpack r h }, List.getElem?_zipWith_eq_some.mpr
    ⟨row, unpack r h, here, ?_, rfl⟩, ?_⟩
  · rw [List.getElem?_pmap]
    exact Option.pmap_eq_some_iff.mpr ⟨r, h, atField, rfl⟩
  · exact alloc.vec.Vec.from_val _ _

/-- Retain the full kind, including the distinction among non-duplicates.
Suffixes include the empty string for errors without printed locations. -/
theorem identity_at (here : rows[i]? = some row) :
    ∃ s, (shard_out none empty limit text rows)[i]? = some s ∧
      s.errors.val = row.errors.val.mapIdx fun j e =>
        { e with message := e.message ++ (if empty then "" else text limit i j) } := by
  obtain ⟨r, hr⟩ : ∃ r, (fields none empty limit text rows)[i]? = some r := by
    unfold fields
    rw [DriverDrainExtract.strict]
    cases empty <;> simp [DriverDrainExtract.appendPlaces, here]
  obtain ⟨s, hs, eq⟩ := read_back none empty limit text here hr
  refine ⟨s, hs, eq.trans ?_⟩
  apply List.ext_getElem?
  intro j
  cases he : row.errors.val[j]? with
  | none =>
    unfold fields at hr
    rw [DriverDrainExtract.strict] at hr
    cases empty <;> simp [DriverDrainExtract.appendPlaces, here] at hr <;>
      subst r <;> simp [project, DriverDrainExtract.resolve_shard_out, he]
  | some e =>
    have hit := DriverDrainExtract.preserved empty limit text (rows.map project) Unit i j
      (project row) (encode e) (by simp [here])
      (by simp [project, DriverDrainExtract.resolve_shard_out, he])
    change ((fields none empty limit text rows)[i]?.bind fun out => out.errors[j]?) = _ at hit
    rw [hr] at hit
    simp only [Option.bind_some] at hit
    simp [hit, he, encode, decode]

theorem drained (here : rows[i]? = some row) :
    ∃ s, (shard_out (some ()) empty limit text rows)[i]? = some s ∧ s.errors.val = [] := by
  apply read_back (some ()) empty limit text here (r := ⟨[]⟩)
  unfold fields
  rw [DriverDrainExtract.warning]
  cases empty <;> simp only [Bool.false_eq_true, ↓reduceIte, DriverDrainExtract.appendPlaces,
    List.getElem?_map, List.getElem?_mapIdx, here, Option.map_some]

#print axioms count
#print axioms identity_at
#print axioms drained
end LinkReference.Equivalence.DriverProductionDuplicate.Drain

import DriverRepeatInstall

/-! Error fields at the two sides of the ordered collect and the strict
MIR join. Keep the full worker records until projecting the merge input. -/
namespace LinkReference.Equivalence.DriverRepeatCollected
open DriverRepeatInstall DriverRepeatShard DriverDrainExtract

variable {N H B S C : Type}

abbrev Item (N H B : Type) := Nat × ((N × H) × B)

/-- The successful branch projects the worker return, including empty
vectors. The fallback only totalizes Join.publish outside a normal run. -/
def join (numbers : List N) (regions : List H) (sections : List B)
    (call : Item N H B → Option S) (project : S → ShardOut C) : Join N H B (ShardOut C) :=
  ⟨numbers,regions,sections,fun i x => ((call (i,x)).map project).getD ⟨[]⟩⟩

variable {numbers : List N} {regions : List H} {sections : List B}
  {call : Item N H B → Option S} {v : List S}

private theorem returns {A : Type} {f : A → Option S} {xs : List A}
    (ran : xs.mapM f = some v) (project : S → ShardOut C) :
    v.map project = xs.map fun x => ((f x).map project).getD ⟨[]⟩ := by
  induction xs generalizing v with
  | nil => simp at ran; simp [← ran]
  | cons x xs ih =>
    rw [List.mapM_cons] at ran
    cases h : f x <;> simp [h] at ran
    cases tail : xs.mapM f <;> simp [tail] at ran
    subst v
    simp [h,ih tail]

/-- Enumeration is after both zips. This also works when one input
ends early and does not identify workers by comparing their errors. -/
theorem rows (ran : (((numbers.zip regions).zip sections).zipIdx.map Prod.swap).mapM call = some v)
    (project : S → ShardOut C) :
    v.map project = (join numbers regions sections call project).rows := by
  rw [returns ran,Join.rows,List.mapIdx_eq_zipIdx_map,List.map_map]
  rfl

/-- Lift the native drain's count and identity_at results to equality
of the complete MIR projection. Both indices and the kind survive. -/
theorem strictRows (d : Drain) (project : S → ShardOut C) {out : List S}
    (count : out.length = v.length)
    (readback : ∀ i x, v[i]? = some x → ∃ y, out[i]? = some y ∧
      (project y).errors = (project x).errors.mapIdx fun j e =>
        { e with message := e.message ++ (if d.empty then "" else d.text d.limit i j) }) :
    out.map project =
      (resolve_mid_exclusions (none : Option Unit) d.empty d.limit d.text (v.map project)).1.shard_out := by
  rw [ordered]
  apply List.ext_getElem?
  intro i
  cases h : v[i]? with
  | none =>
    have missing : out[i]? = none := List.getElem?_eq_none (count ▸ List.getElem?_eq_none_iff.mp h)
    simp [missing,h]
  | some x =>
    obtain ⟨y,pos,eq⟩ := readback i x h
    simp only [List.getElem?_map,List.getElem?_mapIdx,pos,h,Option.map_some]
    apply congrArg some
    cases hx : project x with
    | mk xs =>
      cases hy : project y with
      | mk ys =>
        cases he : d.empty <;> simp [hx,hy,he] at eq <;> simp [enrich,eq]
        apply List.ext_getElem?
        intro j
        simp

#print axioms rows
#print axioms strictRows
end LinkReference.Equivalence.DriverRepeatCollected

import MaterializeExtract
import DriverIndexedBodies
import DriverEagerPopulationTypes
import DriverPrepareLoadedTypes

/-! The two generated namespaces agree on ObjectFile. The indexed call sees
the same arena, member and DSO types. Its opaque PreParsed argument is
observed by presence as in prepare_population. No eager arm reads it. -/
namespace DriverLoadedObjects
open Aeneas Aeneas.Std Result alloc.vec
open bald_input_materialize
open DriverEagerPopulation (Materialized)

variable {σ α : Type} [Foreign σ]

abbrev File (σ : Type) [Foreign σ] := SharedTypes.bald_input_types.ObjectFile (σ := σ)

@[reducible] def indexedEnv (σ : Type) [Foreign σ] : indexed_rust.Foreign σ :=
  { toForeign := inferInstance, type0 := Foreign.type0 (model := σ),
    type1 := Foreign.type1 (model := σ), type2 := Unit }

attribute [local instance] indexedEnv

/-- Caller-side data such as Parsed.rows stays with the original occurrence.
When reading back the result, install the returned file at that occurrence. -/
structure View (σ α : Type) [Foreign σ] where
  file : α → File σ
  install : α → File σ → α
  same : ∀ a, install a (file a) = a
  installed : ∀ a f, file (install a f) = f

def files (σ : Type) [Foreign σ] : View σ (File σ) := ⟨id,fun _ f => f,fun _ => rfl,fun _ _ => rfl⟩

variable (v : View σ α)

def recover (xs : List α) (fs : List (File σ)) (ids : List Nat) : Option (List α) :=
  if fs.length = ids.length then
    (fs.zip ids).mapM fun (f,i) => xs[i]?.map fun a => v.install a f
  else none

theorem recover_range (xs : List α) :
    recover v xs (xs.map v.file) (List.range xs.length) = some xs := by
  simp only [recover,List.length_map,List.length_range,ite_true]
  apply List.mapM_eq_some_iff_forall₂.mpr
  rw [List.forall₂_iff_get]
  refine ⟨by simp,?_⟩
  intro i h k
  simp [k,v.same]

/-- Reject non-object outputs in this projection. Both vectors of indices
are read from the MaterializedInputs returned by Rust. -/
def project (xs : List α) (out : indexed_rust.MaterializedInputs (σ := σ)) :
    Option (Materialized α) := do
  guard out.dsos.val.isEmpty
  let ids := out.file_indices.val.map (·.val)
  let objects ← recover v xs out.files.val ids
  return ⟨objects, [], ids, out.dso_indices.val.map (·.val)⟩

abbrev Loaded (σ : Type) [Foreign σ] := bald_input_types.LoadedFile (σ := σ)

def convert : Loaded σ → indexed_rust.bald_input_types.LoadedFile (σ := σ)
  | .Eager f => .Eager f
  | .Dso d => .Dso d
  | .Lazy u => .Lazy u

def converted (ys : Vec (Loaded σ)) :=
  Vec.from (ys.val.map convert) (by simp)

variable (par : bald_par.Par) (storage : bald_input_storage.LinkStorage (σ := σ))

def indexed (ys : Vec (Loaded σ)) (xs : List α) (live : List Bool) (pre : Bool) :
    Option (Materialized α) :=
  if h : live.length ≤ Usize.max then
    match (indexed_rust.materialize_pre_indexed par storage (converted ys)
      (Slice.from live h) (if pre then some () else none)).match with
    | .ok (.Ok out) => project v xs out
    | _ => none
  else none

theorem eager (ys : Vec (Loaded σ)) (xs : List α) (pre : Bool)
    (shape : ys.val = (xs.map v.file).map bald_input_types.LoadedFile.Eager) :
    indexed v par storage ys xs (List.replicate xs.length true) pre =
      some ⟨xs, [], List.range xs.length, []⟩ := by
  have fits : (List.replicate xs.length true).length ≤ Usize.max := by
    simpa [shape] using ys.property
  obtain ⟨out,run,objs,ids,empty,dids⟩ := DriverIndexedBodies.all_eager par storage
    (if pre then some () else none) (converted ys) (Slice.from _ fits) (xs.map v.file)
    (by simp [converted,shape,List.map_map,Function.comp_def,convert]) (by simp)
  rw [indexed, dite_eq_left fits, run]
  simp [project,empty,ids,objs,dids,recover_range]

variable [Calls σ]

/-- The exact materialize_partial response, with the optional boxed
vector observed at its usize values. Errors do not reach prepare_loaded. -/
def materialize (lld capture : Bool) (xs : List α) :
    Option (Vec (Loaded σ) × DriverPrepareLoaded.Unclaimed) :=
  if h : xs.length ≤ Usize.max then
    let raw := Vec.from ((xs.map v.file).map bald_input_types.RawInput.Object) (by simpa using h)
    match (materialize_partial par storage raw lld capture).match with
    | .ok (.Ok (ys,ir)) => some (ys,ir.map fun ns => ns.val.map (·.val))
    | _ => none
  else none

theorem direct (lld capture : Bool) (xs : List α) (fits : xs.length ≤ Usize.max) :
    materialize v par storage lld capture xs =
      some (.from ((xs.map v.file).map bald_input_types.LoadedFile.Eager) (by simpa using fits),none) := by
  rw [materialize, dite_eq_left fits]
  simp only [MaterializeExtract.direct_objects par storage lld capture _ (xs.map v.file)
    (alloc.vec.Vec.from_val _ _)]
  rfl

#print axioms recover_range
#print axioms eager
#print axioms direct
end DriverLoadedObjects

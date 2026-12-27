import DriverEagerSelectionPath
import DriverOnepassRouteOps
import DriverEagerPopulationTypes

/-! The selection observation at the .engine cut. Object identities in the
onepass projection are the actual (opaque) ObjectFile payloads. Decode the
whole slice in order or decline the observation. In particular a member
cannot disappear and shift the remaining occurrence coordinates. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_types
open Control_bald_resolve_extract Control_bald_resolve_extract_expressions

namespace LinkReference.Equivalence.DriverEagerSelected
open DriverEagerSelection DriverEagerSelection.Control

variable {σ : Type} [Foreign σ]

abbrev Obj := bald_input_types.ObjectFile
abbrev File := bald_input_types.LoadedFile

def decode : DriverOnepassRoute.LoadedFile Obj → Option File
  | .eager x => some (.Eager x)
  | _ => none

def slice (xs : List Obj) (bound : xs.length ≤ Std.U32.max) : Slice File :=
  .from (xs.map bald_input_types.LoadedFile.Eager) (by
    rw [List.length_map]
    exact bound.trans (by scalar_tac))

theorem decoded (xs : List Obj) :
    (xs.map DriverOnepassRoute.LoadedFile.eager).mapM decode =
      some (xs.map bald_input_types.LoadedFile.Eager) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, decode, ih]

theorem direct (xs : List Obj) (bound : xs.length ≤ Std.U32.max) :
    Direct (slice xs bound) := by
  intro file mem
  rw [slice, Slice.from_val] at mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨x, rfl⟩

/-- The normal control certificates needed with an all-live mask.
They check all typed writes including the absence of expansion, empty
unneeded vector, and return of the same selection without replay. -/
def paths (roots : Roots) (live : alloc.vec.Vec Bool) : Prop :=
  run fn_loaded data_fn_loaded [] = some loadedWrites ∧
  run fn_prepare data_fn_prepare prepareTests = some prepareWrites ∧
  run fn_engine data_fn_engine
    (engineTests (live.val.all id) roots.expressions.isNone
      (core.option.Option.is_some (none : Option (Slice expressions.Provide)))) =
      some engineWrites ∧
  run fn_wrapper data_fn_wrapper (wrapperTests true) = some wrapperWrites

/-- Read only the normal result of the two translated calls on this
certified path. Error means the observation is unavailable. It makes no
claim about a Rust error code or selection on other paths. -/
noncomputable def reached [Calls σ] (roots : Roots) (files : Slice File) :
    Except Unit Selection := by
  classical
  exact match (eager_inputs loaded files).match with
    | .ok live =>
      if paths roots live then
        match (Selection.eager live).match with
        | .ok selected => .ok selected
        | _ => .error ()
      else .error ()
    | _ => .error ()

/-- No why slot or other callback is passed on the supported route. -/
noncomputable def engine [Calls σ] (roots : Roots) (args : DriverOnepassRoute.Inputs Obj) :
    Except Unit Selection :=
  if args.why.isSome || args.catalog.isSome || args.pre.isSome || args.onParsed.isSome ||
      args.globs.isSome || args.roots.expressions.isSome || args.roots.ldLld then .error ()
  else match args.files.mapM decode with
    | none => .error ()
    | some fs =>
      if h : fs.length ≤ Std.U32.max then
        reached roots (.from fs (h.trans (by scalar_tac)))
      else .error ()

theorem reached_exact [Calls σ] (xs : List Obj) (roots : Roots)
    (plan : roots.expressions = none) (bound : xs.length ≤ Std.U32.max) :
    ∃ live, eager_inputs loaded (slice xs bound) = ok live ∧
      live.val = List.replicate xs.length true ∧
      paths roots live ∧
      reached roots (slice xs bound) = .ok ⟨none, none, .new _, live, .new _, none, .new _⟩ := by
  have len : (slice xs bound).val.length = xs.length := by simp [slice]
  obtain ⟨entry, _, prep, _, _, live, _, unneeded, selected, mask, bits, _, body,
    ctor, fields, _, empty, _, wrapper⟩ :=
    select_live_inputs (slice xs bound) roots (direct xs bound) plan (by rw [len]; exact bound)
  rw [empty] at wrapper
  have cert : paths roots live := ⟨entry, prep, body, wrapper⟩
  rw [len] at bits
  refine ⟨live, mask, bits, cert, ?_⟩
  simp only [reached, mask, Result.match.ok, ite_eq_left cert, ctor, fields]

#print axioms reached_exact
end LinkReference.Equivalence.DriverEagerSelected

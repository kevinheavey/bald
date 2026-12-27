import DriverEagerSelection
import DriverEagerSelectionControl

/-! The concrete LoadedFile entry and its first select_live_inputs call.
The path certificates are for normal ULLBC control with typed writes. They
identify the calls and operands at the functional boundary. In particular,
engineWrites records the projection from _3 (files) through _55 (mask) to
_87 (Selection), paired with _89 (fresh Vec<usize>). wrapperWrites unpacks
that pair into _21 and _22 and returns _21 without replay. -/

open Aeneas Aeneas.Std Result bald_resolve_extract_types
open Control_bald_resolve_extract Control_bald_resolve_extract_expressions

namespace LinkReference.Equivalence.DriverEagerSelection
open Control

/-- Only accept the two writes of the extracted shared-bool copy predicate. -/
def copyBit (b : Bool) : Result Bool :=
  if run fn_predicate data_fn_predicate [] = some predicateWrites then ok b else fail .undef

def predicate : core.ops.function.FnMut Unit Bool Bool where
  FnOnceInst := ⟨fun _ => copyBit⟩
  call_mut := fun _ b => do let bit ← copyBit b; ok (bit, ())

theorem call_copy (b : Bool) : predicate.call_mut () b = ok (b, ()) := by
  simp [predicate, copyBit, predicate_copy]

theorem all_bits (live : alloc.vec.Vec Bool) :
    ∃ rest, core.slice.iter.IteratorSliceIter.all predicate ⟨live.deref, 0⟩ () =
      ok (live.val.all id, rest) := by
  have eq := core.slice.iter.IteratorSliceIter.all_eq predicate () id call_copy live.deref 0
  rw [List.drop_zero] at eq
  rw [eq, show live.deref.val = live.val by simp [alloc.vec.Vec.deref]]
  exact ⟨_, rfl⟩

theorem fits (v : Std.Usize) (h : v.val ≤ Std.U32.max) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from v =
      ok (.Ok (UScalar.cast .U32 v)) := by
  simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from, core.num.tryFromUScalar]
  rw [ite_eq_left (show v.val ≤ UScalar.max .U32 by scalar_tac)]

theorem overflow (v : Std.Usize) (h : Std.U32.max < v.val) :
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from v = ok (.Err ()) := by
  simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from, core.num.tryFromUScalar]
  rw [ite_eq_right (show ¬v.val ≤ UScalar.max .U32 by scalar_tac)]

variable {σ : Type} [Foreign σ]

/-- In prepare's None arm the needs_expansion closure is never evaluated.
This holds even for failing predicates. The engine then restores None by or,
so is_none_or likewise skips the externs check. -/
theorem absent_plan (roots : Roots) (h : roots.expressions = none) :
    (∀ {P : Type} (test : core.ops.function.FnOnce P expressions.Plan Bool) (p : P),
      core.option.Option.filter test roots.expressions p = ok none ∧
      core.option.Option.is_none_or test roots.expressions p = ok true) ∧
    core.option.Option.or none roots.expressions = ok none := by
  rw [h]
  exact ⟨fun _ _ => ⟨rfl, rfl⟩, rfl⟩

/-- The normal-path projection at the LoadedFile entry. The engine count
check and slice all are functional library calls. The two continued edges
in engineTests correspond to prepare's Ok(None) and the successful conversion.
The wrapper supplies None for values independently of all other arguments. -/
theorem select_live_inputs [Calls σ] (files : Slice bald_input_types.LoadedFile)
    (roots : Roots) (direct : Direct files) (plan : roots.expressions = none)
    (bound : files.val.length ≤ Std.U32.max) :
    run fn_loaded data_fn_loaded [] = some loadedWrites ∧
    (∀ {P : Type} (test : core.ops.function.FnOnce P expressions.Plan Bool) (p : P),
      core.option.Option.filter test roots.expressions p = ok none ∧
      core.option.Option.is_none_or test roots.expressions p = ok true) ∧
    run fn_prepare data_fn_prepare prepareTests = some prepareWrites ∧
    core.option.Option.or none roots.expressions = ok none ∧
    core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from files.len =
      ok (.Ok (UScalar.cast .U32 files.len)) ∧
    ∃ (live : alloc.vec.Vec Bool) (rest : core.slice.iter.Iter Bool)
      (unneeded : alloc.vec.Vec Std.Usize) (selected : Selection),
      eager_inputs loaded files = ok live ∧
      live.val = List.replicate files.val.length true ∧
      core.slice.iter.IteratorSliceIter.all predicate ⟨live.deref, 0⟩ () =
        ok (true, rest) ∧
      run fn_engine data_fn_engine
        (engineTests (live.val.all id) roots.expressions.isNone
          (core.option.Option.is_some (none : Option (Slice expressions.Provide)))) =
        some engineWrites ∧
      Selection.eager live = ok selected ∧
      selected = ⟨none, none, .new _, live, .new _, none, .new _⟩ ∧
      unneeded = .new _ ∧ unneeded.val = [] ∧ unneeded.is_empty = ok true ∧
      run fn_wrapper data_fn_wrapper (wrapperTests unneeded.val.isEmpty) =
        some wrapperWrites := by
  obtain ⟨live, mask, bits⟩ := eager_exact files direct
  obtain ⟨rest, allEq⟩ := all_bits live
  have allTrue : live.val.all id = true := by simp [bits]
  rw [allTrue] at allEq
  have len : files.len.val ≤ Std.U32.max := by rw [Slice.len_val]; exact bound
  obtain ⟨skipped, restored⟩ := absent_plan roots plan
  refine ⟨loaded_path, skipped, no_expansion, restored, fits files.len len,
    live, rest, .new _, ⟨none, none, .new _, live, .new _, none, .new _⟩,
    mask, bits, allEq, ?_, selection_exact live, rfl, rfl, rfl, rfl, wrapper_path⟩
  rw [allTrue, plan]
  exact engine_path

/-- Witness all three entry hypotheses simultaneously, preserving duplicates. -/
theorem admissible_pair (a : bald_input_types.ObjectFile) :
    ∃ (files : Slice bald_input_types.LoadedFile) (roots : Roots),
      Direct files ∧ roots.expressions = none ∧ files.val.length ≤ Std.U32.max ∧
      files.val = [.Eager a, .Eager a] := by
  let empty (α : Type) : Slice α := .from [] (by simp)
  let lto : LtoObjects :=
    ⟨empty _, none, none, false, 0#usize, 0#usize, empty _, empty _⟩
  let roots : Roots := ⟨empty _, none, empty _, empty _, empty _, empty _, lto,
    false, false, false, false, false⟩
  exact ⟨_, roots, direct_pair a a, rfl, by simp; scalar_tac, by simp⟩

#print axioms admissible_pair
#print axioms all_bits
#print axioms overflow
#print axioms absent_plan
#print axioms select_live_inputs

end LinkReference.Equivalence.DriverEagerSelection

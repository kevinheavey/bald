import DriverSectionEditsStateMir

/-! Projected entry points for ResolutionState. The only live arguments
used on these paths are the script options, the resolution (including its
COMMON flag), mode bits and the file slice. The diagnostics reference is
copied but never dereferenced. Omitted arguments have no
binding, so reading one would prevent a successful execution. -/

open Aeneas Aeneas.Std Result Control_bald_elf_section_edits
namespace bald_elf_section_edits.DriverSectionEditsState
open bald_input_types (ObjectFile)
open bald_resolve_types (Resolution)
open Mir

variable {σ : Type} [Foreign σ]
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def discardCommon (script : Option Unit) (r : Resolution (σ := σ)) :=
  run fn_common data_fn_common "_6" 4 0 [("_3", .script script), ("_6", .live r)]

def checkReferences (script : Option (Option Unit)) (lld relocatable : Bool)
    (files : Slice (ObjectFile (σ := σ))) (r : Resolution (σ := σ)) :=
  run fn_refs data_fn_refs "_8" 15 0
    [("_2.0", .inert), ("_2.1", .bit lld), ("_2.2", .bit relocatable),
     ("_5", .nested script), ("_6", .files (scan files)), ("_8", .live r)]

theorem discard_common_none (r : Resolution (σ := σ)) :
    discardCommon none r = some (.returned r) := by
  rfl

/-- Execute the first block up to its Option result. The closure reads
the actual COMMON field through the shared borrow of _6. With a script
and COMMON, the next call is outside this projection (none). -/
theorem common_filter (r : Resolution (σ := σ)) :
    discardCommon (some ()) r =
      if r.has_common then none else some (.returned r) := by
  let m : Locals σ := [("_11", .common r.has_common), ("_12", .bit r.has_common),
    ("_10", .script (some ())), ("_3", .script (some ())), ("_6", .live r)]
  let row := (data_fn_common.row? 0).getD []
  let initial : Locals σ := [("_3", .script (some ())), ("_6", .live r)]
  have step : discardCommon (some ()) r = (do
      let next ← row.foldlM write initial
      run fn_common data_fn_common "_6" 3 1 next) := by rfl
  let store (result : Result (Option Unit)) : Option (Locals σ) := do
    let x ← (do return Val.script (σ := σ) (← value? result))
    return ("_9", x) :: m
  have last : row.foldlM write initial =
      Option.bind (store (core.option.Option.filter keep (some ()) r.has_common))
        (fun xs => some xs) := by rfl
  have readFlag : keep.call_once r.has_common () = ok r.has_common := rfl
  have filtered : core.option.Option.filter keep (some ()) r.has_common =
      ok (if r.has_common then some () else none) := by
    simp [core.option.Option.filter, readFlag]
  rw [step, last, filtered]
  cases r.has_common <;> rfl

theorem references_partial (files : Slice (ObjectFile (σ := σ))) (r : Resolution (σ := σ)) :
    checkReferences (some none) false true files r = some (.returned r) := by
  rfl

theorem references_final (files : Slice (ObjectFile (σ := σ))) (r : Resolution (σ := σ))
    (h : ClearGNU files) :
    checkReferences (some none) false false files r = some (.returned r) := by
  have eq : scan files = fun b => if b then scan files true else ok false := by
    funext b
    cases b
    · rw [scan_gnu, (clear_iff files).mp h]
      rfl
    · rfl
  unfold checkReferences
  rw [eq]
  rfl

/-- GNU always passes the outer Some. Expose the inner no-layout
argument and both production results at the ResolutionState boundary. -/
theorem ordinary (files : Slice (ObjectFile (σ := σ))) (r : Resolution (σ := σ))
    (relocatable : Bool) (clear : relocatable = true ∨ ClearGNU files) :
    core.bool.Bool.then_some (!relocatable || !false) (none : Option Unit) = ok (some none) ∧
    discardCommon none r = some (.returned r) ∧
    checkReferences (some none) false relocatable files r = some (.returned r) := by
  refine ⟨by cases relocatable <;> rfl, discard_common_none r, ?_⟩
  cases relocatable
  · exact references_final files r (clear.resolve_left (by decide))
  · exact references_partial files r

/-- A flagged file takes the search to block 13, outside the fast return.
This does not say that Rust rejects such a link. -/
theorem excluded_path (files : Slice (ObjectFile (σ := σ))) (r : Resolution (σ := σ))
    (hit : ¬ ClearGNU files) :
    run fn_refs data_fn_refs "_8" 10 0
      [("_2.0", .inert), ("_2.1", .bit false), ("_2.2", .bit false),
       ("_5", .nested (some none)), ("_6", .files (scan files)), ("_8", .live r)] =
      some (.pending 13) ∧ checkReferences (some none) false false files r = none := by
  have eq : scan files = fun b => if b then scan files true else ok true := by
    funext b
    cases b
    · rw [scan_gnu, Bool.eq_true_of_not_eq_false (mt (clear_iff files).mpr hit)]
      rfl
    · rfl
  unfold checkReferences
  rw [eq]
  exact ⟨rfl, rfl⟩

/-- Exact condition for this certificate. In particular no property of
the discarded masks, relocation indices or globals is required. -/
theorem references_iff (files : Slice (ObjectFile (σ := σ))) (r : Resolution (σ := σ))
    (relocatable : Bool) :
    checkReferences (some none) false relocatable files r = some (.returned r) ↔
      relocatable = true ∨ ClearGNU files := by
  refine ⟨fun returned => ?_, fun h => (ordinary files r relocatable h).2.2⟩
  cases relocatable
  · right
    by_contra hit
    rw [(excluded_path files r hit).2] at returned
    contradiction
  · exact .inl rfl

#print axioms references_iff
#print axioms excluded_path
#print axioms ordinary
#print axioms discard_common_none
#print axioms common_filter
#print axioms references_partial
#print axioms references_final
end bald_elf_section_edits.DriverSectionEditsState

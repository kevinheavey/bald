import RelrRetell

/-! Read the optional rebuild inputs and run the actual import decisions
before constructing a plan. Rejection is an ordinary outcome of the step. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes

-- Header compatibility and index representability are still explicit
-- checks of the model. A failed classification never reaches the sorter.
private def importsReady (x : Selection.Inputs) : Result Bool := do
  let found ← Selection.collect (x.hash.map Prod.fst) x.symbols.val 0 {}
  if found.isSome then ok (decide (Selection.Checks x)) else ok false

private theorem importsReadyEq (x : Selection.Inputs) :
    importsReady x = ok (decide (Selection.Checks x)) := by
  simp only [importsReady, Selection.collectEq, bind_ok]
  change (if x.selection.isSome then _ else _) = _
  split
  · rfl
  · rename_i bad
    simp [show ¬Selection.Checks x from fun h => bad h.valid]

noncomputable def checkExports (parts : Directory.Parts) (patch : Candidates.Patch) : Result Bool := do
  match parts.strings, parts.hash with
  | some strings, some table =>
    if 2^36 ≤ Std.Usize.max then
      let raw ← Gnu.runInputs parts.dynsym ⟨patch, strings⟩ table
      match raw with
      | none => ok false
      | some inputs =>
        let out ← Candidates.build inputs
        match out with
        | none => ok false
        | some x => importsReady x
    else ok false
  | _, _ => ok false

theorem checkExportsEq (parts : Directory.Parts) (patch : Candidates.Patch) :
    checkExports parts patch = ok (exportPlan parts patch).isSome := by
  cases hs : parts.strings with
  | none => simp [checkExports, exportPlan, hs]
  | some strings =>
    cases ht : parts.hash with
    | none => simp [checkExports, exportPlan, hs, ht]
    | some table =>
      by_cases wide : 2^36 ≤ Std.Usize.max
      · simp only [checkExports, exportPlan, hs, ht, Option.bind_eq_bind, Option.bind_some, ite_eq_left wide,
          dite_eq_left wide, Gnu.inputsEq _ _ _ wide, bind_ok]
        by_cases valid : (Gnu.inputs parts.dynsym ⟨patch, strings⟩ table).isSome
        · rw [dite_eq_left valid]
          let raw := (Gnu.inputs parts.dynsym ⟨patch, strings⟩ table).get valid
          have eq : Gnu.inputs parts.dynsym ⟨patch, strings⟩ table = some raw := by simp [raw]
          conv => lhs; rw [eq]
          simp only [Candidates.buildEq, bind_ok]
          by_cases success : (Candidates.spec raw).isSome
          · rw [dite_eq_left success]
            let selected := (Candidates.spec raw).get success
            have got : Candidates.spec raw = some selected := by simp [selected]
            conv => lhs; rw [got]
            simp only [importsReadyEq]
            by_cases h : Selection.Checks selected
            · rw [dite_eq_left h, decide_eq_true h]; rfl
            · rw [dite_eq_right h, decide_eq_false h]; rfl
          · rw [dite_eq_right success, Option.not_isSome_iff_eq_none.mp success]
            rfl
        · rw [dite_eq_right valid, Option.not_isSome_iff_eq_none.mp valid]
          rfl
      · simp only [checkExports, exportPlan, hs, ht, Option.bind_eq_bind, Option.bind_some,
          ite_eq_right wide, dite_eq_right wide]
        rfl

-- Keep the early Ok(None) distinct from errors reading a present table.
def readRequest (parts : Directory.Parts) (patch : Option Candidates.Patch) :
    Result (Option Candidates.Patch) := do
  let found ← decode.export_table parts.symbolHeader
  match found with
  | .Err _ => fail .panic
  | .Ok none => ok none
  | .Ok (some _) => ok patch

theorem readRequestEq (parts : Directory.Parts) (patch : Option Candidates.Patch) :
    readRequest parts patch = ok (requested parts patch) := by
  cases h : parts.symbolHeader <;> simp [readRequest, decode.export_table, requested, h]

#print axioms readRequestEq

-- The pure successful plan packages the witnesses needed to call the
-- index builder. Use it only after the fallible pass above has succeeded.
noncomputable def resolveRust (settings : Settings) (patch : Option Candidates.Patch)
    (parts : Directory.Parts) : Result (Option Plan) := do
  let change ← readRequest parts patch
  match change with
  | none => ok (some ⟨settings, parts.plt, parts.dynsym, none⟩)
  | some change =>
    let ready ← checkExports parts change
    if ready then ok (resolve settings patch parts) else ok none

theorem resolveEq (settings : Settings) (patch : Option Candidates.Patch) (parts : Directory.Parts) :
    resolveRust settings patch parts = ok (resolve settings patch parts) := by
  simp only [resolveRust, readRequestEq, bind_ok, resolve]
  cases requested parts patch with
  | none => rfl
  | some change =>
    simp only [checkExportsEq, bind_ok]
    cases exportPlan parts change <;> rfl

#print axioms checkExportsEq
#print axioms resolveEq
end Relr.Extracted.Changes

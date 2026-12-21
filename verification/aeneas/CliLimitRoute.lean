import CliLimitGate

/-! The limit handler runs on the original switch, before COFF question
mark normalization, validation and cursor preparation. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator CliText
open bald_args_pe_gnu (ParserDriver)
open CliDriver.Parser CliWidths.Check CliNumeric
namespace CliLimit
variable {σ : Type} [CliWidths.Tables σ] {I : Type}

theorem fromWord (it : Iterator I Str) (p : ParserDriver) (i : I) (w src : Str)
    (gold retry modeLld coffOnly old : Bool) (prepend : Str → Str)
    {v : Option Str} {j : I} (valid : AsciiEdges w)
    (prepared : AsciiEdges (CliGuard.normalized prepend (dialect (model p).1) w))
    (read : it.next i = ok (v,j)) :
    (do
      let role ← CliPath.inspect p w modeLld coffOnly
      match role with
      | .Switch =>
        let d ← (do let raw ← p.grammar; ok (translate raw))
        let limitChange ← handle d w old
        match limitChange with
        | some s => ok (role, some s, none)
        | none =>
          let arg ← CliGuard.normalize prepend d w
          let out ← CliGuard.evaluate it p i arg src gold retry
          ok (role, none, some out)
      | _ => ok (role, none, none)) =
    ok (CliPath.plan p w modeLld coffOnly, match CliPath.plan p w modeLld coffOnly with
      | .Switch =>
        match selected (dialect (model p).1) w old with
        | some s => (some s, none)
        | none => (none, some (CliGuard.forecast p i (CliGuard.normalized prepend (dialect (model p).1) w)
            src gold retry v j))
      | _ => (none, none)) := by
  rw [CliPath.inspect_eq, bind_ok]
  cases CliPath.plan p w modeLld coffOnly <;> try rfl
  rw [CliWidths.Check.selected, bind_ok, gate _ _ _ valid, bind_ok]
  cases selected (dialect (model p).1) w old with
  | some => rfl
  | none =>
    simp [CliGuard.normalized_eq, CliGuard.route it p i _ src gold retry prepared read]

end CliLimit

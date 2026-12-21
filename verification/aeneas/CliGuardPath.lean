import CliRoleRun
import CliGuardCoff
import CliGuardRun

/-! Follow the selected parser across the switch path. The parser has
already handled platform-specific transport words. The COFF error-limit
handler may stop a switch before normalization (see CliLimitRoute).
Formatting a slash and
the selected suffix is a parameter. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator CliText
open bald_args_pe_gnu (ParserDriver)
open CliDriver.Parser CliWidths.Check CliNumeric

namespace CliGuard
variable {σ : Type} [CliWidths.Tables σ] {I : Type}

def normalized (slash : Str → Str) (d : CliWidths.Driver) (w : Str) :=
  ((question d w).map slash).getD w

def normalize (slash : Str → Str) (d : CliWidths.Driver) (w : Str) : Result Str := do
  if (bytes w)[1]? = some 63#u8 then
    let suffix ← CliWidths.coff_question d w
    ok ((suffix.map slash).getD w)
  else ok w

theorem normalized_eq (slash : Str → Str) (d : CliWidths.Driver) (w : Str) :
    normalize slash d w = ok (normalized slash d w) := by
  rw [normalize, normalized]
  split
  · rw [rewriteQuestion, bind_ok]
  · rename_i missing
    cases d <;> simp [question, questionBody, missing]

theorem fromWord (it : Iterator I Str) (p : ParserDriver) (i : I) (w src : Str)
    (gold retry modeLld coffOnly handled : Bool) (slash : Str → Str)
    {v : Option Str} {j : I} (valid : AsciiEdges (normalized slash (dialect (model p).1) w))
    (read : it.next i = ok (v,j)) :
    (do
      let role ← CliPath.inspect p w modeLld coffOnly
      match role with
      | .Switch =>
        if handled then ok (role, none) else do
          let d ← (do let raw ← p.grammar; ok (translate raw))
          let arg ← normalize slash d w
          let out ← evaluate it p i arg src gold retry
          ok (role, some out)
      | _ => ok (role, none)) =
    ok (CliPath.plan p w modeLld coffOnly, match CliPath.plan p w modeLld coffOnly with
      | .Switch =>
        if handled then none else
          some (forecast p i (normalized slash (dialect (model p).1) w) src gold retry v j)
      | _ => none) := by
  rw [CliPath.inspect_eq, bind_ok]
  cases CliPath.plan p w modeLld coffOnly <;>
    simp [selected, normalized_eq, route it p i _ src gold retry valid read]
  cases handled <;> rfl

end CliGuard

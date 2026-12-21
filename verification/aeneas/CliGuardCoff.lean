import CliValidateCoff

/-! COFF treats both /? and -? as option introducers. The native driver
allows an unrecognized /?name to remain a path. This checks the decision
and the exact suffix to prepend a slash to. -/
open Aeneas Aeneas.Std Result CliText
namespace CliWidths.Check
attribute [local implicit_reducible] Str
set_option maxHeartbeats 2200000

def questionBody (w : Str) : Option Str :=
  if ((bytes w).head? = some 47#u8 ∨ (bytes w).head? = some 45#u8) ∧
      (bytes w).tail.head? = some 63#u8 then some (Str.dropBytes (Str.dropBytes w 1) 1)
  else none

variable {σ : Type} [Tables σ]

def question (d : Driver) (w : Str) : Option Str :=
  match d with
  | .Coff => questionBody w
  | .Native => (questionBody w).filter fun rest => !(bytes rest).isEmpty && Tables.coff.accepts true w
  | _ => none

theorem rewriteQuestion (d : Driver) (w : Str) :
    coff_question d w = ok (question d w) := by
  have mark := fun s => stripByte s '?' 63#u8 (by decide +kernel)
  by_cases h : CliSlot.introduced (bytes w)
  · obtain ⟨s,read,rest⟩ := (CliSlot.introducer w).1 h
    have drop : s = Str.dropBytes w 1 := by
      rw [same, rest]
      simp [Str.dropBytes, bytes]
    unfold CliSlot.introduced at h
    by_cases key : (bytes w).tail.head? = some 63#u8
    · cases d <;> simp [coff_question, read, core.option.Try.branch, mark, rest, key,
        eqDriver, matchSchema .Coff w rfl, core.option.Option.is_none,
        question, questionBody, h, Tables.map, folded, core.str.Str.is_empty]
      all_goals simp [drop, bytes, Option.filter]
      split_ifs <;> simp_all
    · simp at key
      cases d <;> simp [coff_question, read, core.option.Try.branch,
        core.option.FromResidual.from_residual, mark, rest, key, question, questionBody]
  · have read := (CliSlot.introducer w).2 h
    unfold CliSlot.introduced at h
    cases d <;> simp [coff_question, read, core.option.Try.branch,
      core.option.FromResidual.from_residual, question, questionBody, h]

end CliWidths.Check

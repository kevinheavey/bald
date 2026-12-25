import CliGuard.Funs
import CliConflict
import CliSlotRefines
import CliSpelling
import CliReservedRefines

/-! Decisions on switch spellings before consuming any operand.
The GNU conflict check removes one dash and the first joined value.
A second dash is therefore always significant. -/
open Aeneas Aeneas.Std Result CliText CliChoice.Extracted
open CliSlot (eqFold foldCase introducer)
namespace CliGuard
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1600000

def ignored (w : Str) :=
  decide (w ∈ [toStr "--stats", toStr "-stats", toStr "-print_statistics", toStr "--no-fork"]) ||
  (bytes (toStr "-plugin-opt=-fresolution=")).isPrefixOf (bytes w)

theorem relink (w : Str) : switch.ignore_in_relink w = ok (ignored w) := by
  rw [ignored, ← lookup]
  simp only [switch.ignore_in_relink, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, ← distribute, starts, listed]
  split_ifs <;> simp_all

def summary (w : Str) : Bool :=
  if (bytes w).head? = some 47#u8 ∨ (bytes w).head? = some 45#u8 then
    decide (foldCase (bytes w).tail = foldCase (bytes (toStr "summary")))
  else false

theorem report (w : Str) :
    (do
      let o ← core.str.Str.strip_prefix (core.str.pattern.PatternArrayChar 2#usize) w
        (Array.make 2#usize ['/', '-'])
      core.option.Option.is_some_and switch.validated.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool o ()) =
      ok (summary w) := by
  by_cases h : CliSlot.introduced (bytes w)
  · obtain ⟨s,read,rest⟩ := (introducer w).1 h
    unfold CliSlot.introduced at h
    simp [read, core.option.Option.is_some_and,
      switch.validated.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool.call_once,
      eqFold, rest, summary, h]
  · rw [(introducer w).2 h, bind_ok]
    unfold CliSlot.introduced at h
    simp [core.option.Option.is_some_and, summary, h]

def conflicts : List (Str × Char) :=
  [(toStr "export-dynamic-symbol", 'e'), (toStr "export-dynamic-symbol-list", 'e'),
   (toStr "library", 'l'), (toStr "library-path", 'l'), (toStr "mri-script", 'm'),
   (toStr "undefined-version", 'u'), (toStr "optimize-bb-jumps", 'o'), (toStr "opt-remarks-", 'o'),
   (toStr "opt-remarks-filename", 'o'), (toStr "opt-remarks-format", 'o'),
   (toStr "opt-remarks-hotness-threshold", 'o'), (toStr "opt-remarks-passes", 'o'),
   (toStr "opt-remarks-with-hotness", 'o')]

def letter (word : Str) : List (Str × Char) → Option Char
  | [] => none
  | (key,c) :: xs => if word = key then some c else letter word xs

def collision (w : Str) : Option Char := do
  let rest ← CliSpelling.undash w
  letter (before rest) conflicts

theorem ok_ite {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b) = ok (if c then a else b) := by
  split <;> rfl

theorem misread (w : Str) : CliConflict.misread_long_option w = ok (collision w) := by
  rw [CliConflict.misread_long_option, CliSpelling.strip, bind_ok, collision]
  cases CliSpelling.undash w with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | some rest =>
    have first : CliConflict.bald_args_spelling.scan.before_equals rest = ok (before rest) :=
      first_equals rest
    simp only [core.option.Try.branch, first, bind_ok, core.str.traits.PartialEqStr.eq,
      decide_eq_true_eq, conflicts, Option.bind_eq_bind, Option.bind_some, letter, ok_ite]

end CliGuard

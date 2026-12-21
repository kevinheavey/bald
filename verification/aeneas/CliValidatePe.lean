import CliValidateNames

/-! GNU PE handles a nonempty -l suffix before long-option dispatch.
MinGW requires the table to have recognized a joined short spelling.
The GNU-compatible -T extension excludes the three section addresses. -/
open Aeneas Aeneas.Std Result CliChoice.Extracted CliText
namespace CliWidths.Check

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def suffix (w key : Str) : Option Str :=
  if begins w key then some (Str.dropBytes w (bytes key).length) else none

theorem takeSuffix (w key : Str) :
    core.str.Str.strip_prefix core.str.pattern.PatternStr w key = ok (suffix w key) := by
  simp [core.str.Str.strip_prefix, core.str.pattern.width, suffix, begins, bytes]

def attached (w key : Str) := (suffix w key).filter (fun rest => !(bytes rest).isEmpty)

def library (d : Driver) (short : Bool) (w : Str) : Option Str :=
  if d = .GnuPe ∨ d = .Mingw ∧ short then attached w (toStr "-l") else none

theorem selectLibrary (m : Matched) (d : Driver) (w : Str) :
    Matched.pe_library m d w = ok (library d m.short_joined w) := by
  simp only [Matched.pe_library, eqDriver, bind_ok, takeSuffix, library, attached]
  cases found : suffix w (toStr "-l") with
  | none => cases d <;> simp [core.option.Option.filter]
  | some v =>
    simp only [core.option.Option.filter,
      Matched.pe_library.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1StrBool.call_once,
      core.str.Str.is_empty, Option.filter, bytes, bind_ok, decide_eq_true_eq]
    split_ifs <;> simp_all

def scripts (w : Str) : Bool :=
  decide (w = toStr "-T" ∨ w = toStr "--script" ∨ w = toStr "-script") ||
    begins w (toStr "--script=") || begins w (toStr "-script=")

def address (file : Str) :=
  begins file (toStr "text") || begins file (toStr "data") || begins file (toStr "bss")

def script (d : Driver) (w : Str) : Option Matched :=
  if d ≠ .Mingw then none else if scripts w then plain else
  match attached w (toStr "-T") with
  | none => none
  | some file => if address file then none else some ⟨true⟩

private abbrev keep := mingw_script.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1StrBool

private theorem scriptValue (w : Str) :
    core.option.Option.filter keep (suffix w (toStr "-T")) () = ok (attached w (toStr "-T")) := by
  unfold attached
  cases suffix w (toStr "-T") <;>
    simp [core.option.Option.filter,
      mingw_script.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1StrBool.call_once,
      core.str.Str.is_empty, bytes, Option.filter]

theorem scriptOverride (d : Driver) (w : Str) :
    mingw_script d w = ok (script d w) := by
  have exactNames :
      (if w = toStr "-T" then true else if w = toStr "--script" then true else
        if w = toStr "-script" then true else false) =
        decide (w = toStr "-T" ∨ w = toStr "--script" ∨ w = toStr "-script") := by
    split_ifs <;> simp_all
  simp only [mingw_script, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq,
    eqDriver, neDriver, starts, takeSuffix, scriptValue, ← distribute, exactNames, script,
    scripts, begins, core.bool.Bool.then_some, plain]
  by_cases md : d = .Mingw
  · subst d
    cases attached w (toStr "-T") with
    | none =>
      simp [core.option.Try.branch, core.option.FromResidual.from_residual]
      split_ifs <;> simp_all
    | some v =>
      simp [core.option.Try.branch, address, begins]
      split_ifs <;> simp_all
  · simp [md]

end CliWidths.Check

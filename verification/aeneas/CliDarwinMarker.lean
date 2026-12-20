import CliDarwin
import CliReservedRefines

/-! Reduce the Rust marker test to the explicit name catalogue and
the prefix and suffix rule for version switches. -/
open Aeneas Aeneas.Std Result core.str.pattern
open CliChoice.Extracted CliText
namespace CliDarwin
attribute [local implicit_reducible] Str

theorem spelling (w : Str) :
    bald_driver_options.bald_args_spelling.program.macho_option w = ok (marker w) := by
  have dash : character '-' = [45#u8] := by decide +kernel
  unfold marker
  rw [← lookup]
  simp only [bald_driver_options.bald_args_spelling.program.macho_option,
    core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq, names, listed,
    ← distribute, startsChar, dash]
  have choice (known starts : Bool) (rest : Result Bool) (b : Bool) (h : rest = ok b) :
      (if known then ok true else if starts then rest else ok false) =
        ok (known || (starts && b)) := by
    cases known <;> cases starts <;> simp [h]
  apply choice
  simp [core.str.Str.ends_with, bytes]

end CliDarwin

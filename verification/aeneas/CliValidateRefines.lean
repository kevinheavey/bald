import CliValidatePe
import CliValidateGnu

/-! Validation decides rejection and whether a joined short spelling
must survive normalization. Bald and driver extensions have priority.
Only the LLVM table and MinGW's script exception can demand a short
joined interpretation. The PE library check runs on that decision. -/
open Aeneas Aeneas.Std Result CliText CliNumeric CliChoice.Extracted
namespace CliWidths.Check

attribute [local implicit_reducible] Str
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000

def specials : List Str :=
  [toStr "--section-ordering-file", toStr "--fix-cortex-a53-835769", toStr "--no-fix-cortex-a53-835769",
   toStr "--no-enum-size-warning", toStr "--no-wchar-size-warning"]

def elfExtra (w : Str) :=
  begins w (toStr "--section-ordering-file=") || begins w (toStr "--demangle=") || decide (w ∈ specials)

variable {σ : Type} [Tables σ]

def llvm (d : Driver) (w : Str) : Option Matched :=
  let t := Tables.map d
  if t.accepts (folded d) w then some ⟨t.short (folded d) w⟩ else fallback d (bytes w)

def regular (d : Driver) (w : Str) : Option Matched :=
  match d with
  | .Gnu | .Ld | .GnuPe => if gnu d w then plain else none
  | _ => llvm d w

def verdict (d : Driver) (w : Str) : Option Matched :=
  if d = .Native ∨ extra d w ∨ d = .Elf ∧ elfExtra w then plain else
  match script d w with
  | some m => some m
  | none => regular d w

private theorem table (d : Driver) (w : Str) (h : d.llvm = ok true) :
    (do
      let result ← matched d w
      core.option.Option.or_else validate.closure.Insts.CoreOpsFunctionFnOnceTupleOptionMatched result (d,w)) =
        ok (llvm d w) := by
  rw [matchSchema d w h, bind_ok]
  simp only [llvm]
  split <;> simp [core.option.Option.or_else, lastChance]

theorem classify (d : Driver) (w : Str) (h : AsciiEdges w) :
    validate d w = ok (verdict d w) := by
  have special := lookup w specials
  simp only [specials, listed] at special
  cases d <;> simp only [validate, eqDriver, bind_ok, extensions _ w h, scriptOverride, checkGnu,
    core.str.traits.PartialEqStr.eq, starts, core.bool.Bool.then_some, decide_eq_true_eq, ← distribute,
    special, table .Macho w rfl, table .Coff w rfl, table .Elf w rfl, table .Mingw w rfl,
    verdict, regular, plain, elfExtra, begins, reduceCtorEq, ↓reduceIte, false_and, true_and,
    true_or, false_or, or_false]
  all_goals cases script _ w <;> simp [specials] <;> grind

end CliWidths.Check

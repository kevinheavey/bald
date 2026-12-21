import CliShortOperand
import CliCanonical

/-! Decisions at the parser's normalization boundary. Use the original
word for an ordinary split, the expanded head and original value for
a retry, and neither split for a joined short option. The driver-specific
treatment of -undefined precedes all three cases. -/
open Aeneas Aeneas.Std Result CliSpelling CliText
open bald_args_pe_gnu bald_args_spelling core.iter.traits.iterator
open CliDriver CliDriver.Parser
namespace CliNormalize

attribute [local implicit_reducible] Str
set_option maxHeartbeats 3200000

inductive Split
  | unchanged
  | symbol
  | ordinary
  | retry

def strategy (g : Grammar) (arg : Str) (retry short : Bool) : Split :=
  let usual : Split := if short || !([45#u8].isPrefixOf (bytes arg)) then .unchanged
    else if retry then .retry else .ordinary
  if arg = toStr "-undefined" then
    match g with
    | .macho => .unchanged
    | .bfd | .ld | .gnuPe => .symbol
    | _ => usual
  else usual

variable {I : Type} (it : Iterator I Str)

theorem choose (driver : ParserDriver) (c : ArgumentCursor I) (arg src : Str) (retry short : Bool) :
    ParserDriver.split_argument it driver c arg src retry short =
      match strategy (model driver).1 arg retry short with
      | .unchanged => ok (arg,c)
      | .symbol => ok (toStr "--undefined",c)
      | .ordinary => ArgumentCursor.split it c src
      | .retry => ArgumentCursor.split_expanded it c arg src := by
  have dash : core.str.pattern.character '-' = [45#u8] := by decide +kernel
  simp only [ParserDriver.split_argument, strategy, core.str.traits.PartialEqStr.eq,
    bind_ok, startsChar, dash, decide_eq_true_eq]
  cases driver
  case' GnuPe table => cases table
  all_goals
    simp only [model]
    by_cases u : arg = toStr "-undefined" <;>
      cases short <;> cases retry <;> cases [45#u8].isPrefixOf (bytes arg) <;>
      simp only [u, Bool.false_eq_true, Bool.or_false, Bool.true_or,
        Bool.false_or, Bool.not_true, Bool.not_false, ↓reduceIte]

variable {σ : Type} [CliWidths.Tables σ]

def replacement (g : Grammar) (arg : Str) (short : Bool) : Option (Str × Str) :=
  if short then none else
  match g with
  | .macho | .coff => none
  | .bfd | .ld => if protect arg then none else CliCanonical.plan arg false
  | .native | .gnuPe => CliCanonical.plan arg false
  | .elf | .mingw => CliCanonical.plan arg true

theorem canonical (driver : ParserDriver) (arg : Str) (short : Bool) :
    driver.canonical_parts arg short = ok (replacement (model driver).1 arg short) := by
  cases driver
  case' GnuPe table => cases table
  all_goals
    cases short <;> simp [ParserDriver.canonical_parts, replacement, model, ParserDriver.elf_lld_syntax,
      CliCanonical.classify, guarded]
  all_goals
    cases CliCanonical.plan arg false <;> cases CliCanonical.plan arg true <;> cases protect arg <;> simp

end CliNormalize

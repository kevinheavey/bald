import CliRoleRefines
import CliValidateThread

/-! Use the same selected driver for the initial word, validation and
preparation. For a switch the composition assumes the intervening special
handlers leave the word alone. Branches that skip a word, consume a file
or return information stop before validation. -/
open Aeneas Aeneas.Std Result CliText core.iter.traits.iterator
open bald_args_parser (WordRole word_role)
open bald_args_pe_gnu (ParserDriver)
open CliDriver.Parser CliWidths.Check

namespace CliPath

def convert : CliWidths.Driver → bald_args_parser.bald_driver_options.Driver
  | .Native => .Native
  | .Gnu => .Gnu
  | .Ld => .Ld
  | .GnuPe => .GnuPe
  | .Elf => .Elf
  | .Macho => .Macho
  | .Coff => .Coff
  | .Mingw => .Mingw

def inspect (p : ParserDriver) (w : Str) (lld coffOnly : Bool) : Result WordRole := do
  let d ← (do let raw ← p.grammar; ok (translate raw))
  let syntaxMode ← p.elf_lld_syntax
  word_role (convert d) w (syntaxMode || lld) coffOnly

def plan (p : ParserDriver) (w : Str) (lld coffOnly : Bool) : WordRole :=
  let g := (model p).1
  role (convert (dialect g)) w (CliDriver.elfSyntax g || lld) coffOnly

theorem inspect_eq (p : ParserDriver) (w : Str) (lld coffOnly : Bool) :
    inspect p w lld coffOnly = ok (plan p w lld coffOnly) := by
  have syntaxMode : p.elf_lld_syntax = ok (CliDriver.elfSyntax (model p).1) := (decisions p).2.2.1
  rw [inspect, selected, bind_ok, syntaxMode, bind_ok, classify]; rfl

variable {σ : Type} [CliWidths.Tables σ] {I : Type}

theorem dispatch (it : Iterator I Str) (p : ParserDriver) (w src : Str) (lld coffOnly retry : Bool)
    (i : I) {v : Option Str} {j : I} (edges : CliNumeric.AsciiEdges w) (read : it.next i = ok (v,j)) :
    (do
      let action ← inspect p w lld coffOnly
      match action with
      | .Switch =>
        let syntaxMode ← p.elf_lld_syntax
        let out ← run it p i syntaxMode w src retry
        ok (action, some out)
      | _ => ok (action, none)) =
    ok (plan p w lld coffOnly, match plan p w lld coffOnly with
      | .Switch => some (result p i (CliDriver.elfSyntax (model p).1) w src retry v j)
      | _ => none) := by
  have syntaxMode : p.elf_lld_syntax = ok (CliDriver.elfSyntax (model p).1) := (decisions p).2.2.1
  rw [inspect_eq, bind_ok]
  cases plan p w lld coffOnly <;> simp [syntaxMode, prepare it p i _ w src retry edges read]

theorem workers (arg v : Str) (bfd lld coffOnly : Bool) (input : CliThreads.attached arg v) :
    inspect (.Elf bfd) arg lld coffOnly = ok .Switch := by
  rw [inspect_eq]
  simp [plan, role, model, convert, dialect, information, ordinary, show bytes arg = _ from input,
    CliThreads.prefixBytes]

end CliPath

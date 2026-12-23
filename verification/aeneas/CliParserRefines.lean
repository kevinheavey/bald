import CliParser.Funs
import CliDriver

/-! Keep syntax, semantics, emulation and script lookup independent.
Quantify over every constructed parser personality, including mixed aliases. -/
open Aeneas Aeneas.Std Result bald_args_pe_gnu
namespace CliDriver.Parser

def driver : Grammar → bald_args_pe_gnu.bald_driver_options.Driver
  | .native => .Native
  | .bfd => .Gnu
  | .ld => .Ld
  | .gnuPe => .GnuPe
  | .elf => .Elf
  | .mingw => .Mingw
  | .macho => .Macho
  | .coff => .Coff

def script : Search → ScriptSearch
  | .before => .BeforeParsing
  | .first => .AtExplicitScript
  | .parsed => .ParsedDirectories

/-- The PE bit carried by Mach-O/COFF is independent of the grammar.
Only a GNU PE table identifies an x86 word size. -/
def model : ParserDriver → Grammar × Target × Bool
  | .Native => (.native, .other, false)
  | .Gnu => (.bfd, .other, false)
  | .Ld => (.ld, .other, false)
  | .GnuPe .Unspecified => (.gnuPe, .pe, false)
  | .GnuPe .I386 => (.gnuPe, .pe32, false)
  | .GnuPe .Amd64 => (.gnuPe, .pe64, false)
  | .Elf bfdAlias => (.elf, .other, bfdAlias)
  | .Macho pe _ => (.macho, if pe then .pe else .other, false)
  | .Coff pe => (.coff, if pe then .pe else .other, false)
  | .Mingw => (.mingw, .pe, false)

theorem decisions (d : ParserDriver) :
    let (g, target, bfdAlias) := model d
    d.grammar = ok (driver g) ∧
    d.is_pe = ok target.isPe ∧
    d.elf_lld_syntax = ok (elfSyntax g) ∧
    d.lld_semantics = ok (lldSemantics g bfdAlias) ∧
    d.script_search = ok (script (search g)) ∧
    d.gnu_pe_i386 = ok (table g target) := by
  cases d with
  | GnuPe t => cases t <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | Elf b | Macho b _ | Coff b => cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | _ => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end CliDriver.Parser
